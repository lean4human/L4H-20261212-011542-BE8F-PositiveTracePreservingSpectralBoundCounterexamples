import Target

open scoped BigOperators ComplexOrder MatrixOrder
open Matrix

def SpectralCounterexample.selector {d : ℕ} (a b i : Fin d) : ℂ :=
  if i = a ∨ i = b then 1 else 0

noncomputable def SpectralCounterexample.weight {d : ℕ} (a b i : Fin d) (s : ℝ) : ℂ :=
  if i = a ∨ i = b then (s : ℂ) else 1

noncomputable def SpectralCounterexample.map {d : ℕ} (a b : Fin d) (s : ℝ) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ where
  toFun X := fun i j =>
    SpectralCounterexample.weight a b i s * SpectralCounterexample.weight a b j s * X i j +
      ((1 - s ^ 2 : ℝ) : ℂ) * SpectralCounterexample.selector a b i *
        SpectralCounterexample.selector a b j * X j i
  map_add' X Y := by
    ext i j
    change _ * (X i j + Y i j) + _ * (X j i + Y j i) =
      (_ * X i j + _ * X j i) + (_ * Y i j + _ * Y j i)
    ring
  map_smul' c X := by
    ext i j
    change _ * (c * X i j) + _ * (c * X j i) = c * (_ * X i j + _ * X j i)
    ring

theorem SpectralCounterexample.map_apply {d : ℕ} (a b : Fin d) (s : ℝ)
    (X : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    SpectralCounterexample.map a b s X i j =
      SpectralCounterexample.weight a b i s * SpectralCounterexample.weight a b j s * X i j +
        ((1 - s ^ 2 : ℝ) : ℂ) * SpectralCounterexample.selector a b i *
          SpectralCounterexample.selector a b j * X j i := rfl

theorem SpectralCounterexample.positive {d : ℕ} (a b : Fin d) (s : ℝ)
    (hs : 0 ≤ 1 - s ^ 2) (X : Matrix (Fin d) (Fin d) ℂ) (hX : X.PosSemidef) :
    (SpectralCounterexample.map a b s X).PosSemidef := by
  let K := Matrix.diagonal (fun i => SpectralCounterexample.weight a b i s)
  let P := Matrix.diagonal (SpectralCounterexample.selector a b)
  have hK : Kᴴ = K := by
    dsimp only [K]
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    by_cases hi : i = a ∨ i = b <;> simp [SpectralCounterexample.weight, hi]
  have hP : Pᴴ = P := by
    dsimp only [P]
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext i
    by_cases hi : i = a ∨ i = b <;> simp [SpectralCounterexample.selector, hi]
  have h := (hX.mul_mul_conjTranspose_same K).add
    ((hX.transpose.mul_mul_conjTranspose_same P).smul hs)
  rw [hK, hP] at h
  convert h using 1
  ext i j
  rw [SpectralCounterexample.map_apply]
  simp only [K, P, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.transpose_apply, Complex.real_smul]
  ring

theorem SpectralCounterexample.preserves_trace {d : ℕ} (a b : Fin d) (s : ℝ)
    (X : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.trace (SpectralCounterexample.map a b s X) = Matrix.trace X := by
  apply Finset.sum_congr rfl
  intro i _
  change SpectralCounterexample.map a b s X i i = X i i
  rw [SpectralCounterexample.map_apply]
  by_cases hi : i = a ∨ i = b
  · simp [SpectralCounterexample.weight, SpectralCounterexample.selector, hi]
    ring
  · simp [SpectralCounterexample.weight, SpectralCounterexample.selector, hi]

theorem SpectralCounterexample.repr {d : ℕ}
    (X : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    (Matrix.stdBasis ℂ (Fin d) (Fin d)).repr X (i, j) = X i j := by
  classical
  let B := Matrix.stdBasis ℂ (Fin d) (Fin d)
  have h := congrArg (fun Y : Matrix (Fin d) (Fin d) ℂ => Y i j) (B.sum_repr X)
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  rw [Finset.sum_eq_single (i, j)] at h
  · simpa [B, Matrix.stdBasis_eq_single] using h
  · intro p _ hp
    obtain ⟨p, q⟩ := p
    have hpq : p ≠ i ∨ q ≠ j := by
      by_cases hpi : p = i
      · exact Or.inr (fun hq => hp (Prod.ext hpi hq))
      · exact Or.inl hpi
    rcases hpq with hp | hq
    · simp [B, Matrix.stdBasis_eq_single, hp]
    · simp [B, Matrix.stdBasis_eq_single, hq]
  · simp

theorem SpectralCounterexample.selector_sum {d : ℕ} (a b : Fin d) (hab : a ≠ b) :
    (∑ i : Fin d, SpectralCounterexample.selector a b i) = 2 := by
  classical
  have h i : SpectralCounterexample.selector a b i =
      (if i = a then (1 : ℂ) else 0) + (if i = b then 1 else 0) := by
    by_cases ha : i = a
    · subst i
      simp [SpectralCounterexample.selector, hab]
    · by_cases hb : i = b <;> simp [SpectralCounterexample.selector, ha, hb, Ne.symm hab]
  simp_rw [h]
  rw [Finset.sum_add_distrib]
  simp
  norm_num

theorem SpectralCounterexample.weight_sum {d : ℕ} (a b : Fin d) (hab : a ≠ b)
    (s : ℝ) :
    (∑ i : Fin d, SpectralCounterexample.weight a b i s) =
      (d : ℂ) - 2 + 2 * (s : ℂ) := by
  classical
  have h i : SpectralCounterexample.weight a b i s =
      1 + ((s : ℂ) - 1) * SpectralCounterexample.selector a b i := by
    by_cases hi : i = a ∨ i = b <;>
      simp [SpectralCounterexample.weight, SpectralCounterexample.selector, hi]
  simp_rw [h]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, SpectralCounterexample.selector_sum a b hab]
  simp
  ring

theorem SpectralCounterexample.superoperator_trace {d : ℕ} (a b : Fin d) (hab : a ≠ b)
    (s : ℝ) :
    LinearMap.trace ℂ (Matrix (Fin d) (Fin d) ℂ) (SpectralCounterexample.map a b s) =
      ((d : ℂ) - 2 + 2 * (s : ℂ)) ^ 2 + 2 * ((1 - s ^ 2 : ℝ) : ℂ) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ (Matrix.stdBasis ℂ (Fin d) (Fin d))]
  change (∑ p : Fin d × Fin d,
    LinearMap.toMatrix (Matrix.stdBasis ℂ (Fin d) (Fin d))
      (Matrix.stdBasis ℂ (Fin d) (Fin d)) (SpectralCounterexample.map a b s) p p) = _
  rw [Fintype.sum_prod_type]
  simp only [LinearMap.toMatrix_apply, SpectralCounterexample.repr, Matrix.stdBasis_eq_single,
    SpectralCounterexample.map_apply]
  have h (i j : Fin d) : Matrix.single i j (1 : ℂ) i j = 1 := by simp
  have h' (i j : Fin d) :
      ((1 - s ^ 2 : ℝ) : ℂ) * SpectralCounterexample.selector a b i *
        SpectralCounterexample.selector a b j * Matrix.single i j (1 : ℂ) j i =
      if i = j then ((1 - s ^ 2 : ℝ) : ℂ) * SpectralCounterexample.selector a b i else 0 := by
    by_cases hij : i = j
    · subst j
      by_cases hi : i = a ∨ i = b <;> simp [SpectralCounterexample.selector, hi]
    · simp [hij, Ne.symm hij]
  simp_rw [h, mul_one, h']
  calc
    _ = ∑ i : Fin d, (SpectralCounterexample.weight a b i s *
        (∑ j : Fin d, SpectralCounterexample.weight a b j s) +
        ((1 - s ^ 2 : ℝ) : ℂ) * SpectralCounterexample.selector a b i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hij
        simp [Ne.symm hij]
      · simp
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        SpectralCounterexample.weight_sum a b hab, SpectralCounterexample.selector_sum a b hab]
      ring

theorem SpectralCounterexample.eigenvalue {d : ℕ} (a b : Fin d) (hab : a ≠ b)
    (s : ℝ) :
    Module.End.HasEigenvalue (SpectralCounterexample.map a b s) ((2 * s ^ 2 - 1 : ℝ) : ℂ) := by
  let V : Matrix (Fin d) (Fin d) ℂ := Matrix.single a b 1 - Matrix.single b a 1
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := V)
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  constructor
  · ext i j
    rw [SpectralCounterexample.map_apply]
    by_cases hia : i = a <;> by_cases hib : i = b <;>
      by_cases hja : j = a <;> by_cases hjb : j = b <;>
      simp_all [V, Matrix.single_apply, SpectralCounterexample.weight,
        SpectralCounterexample.selector, Matrix.smul_apply, smul_eq_mul, eq_comm] <;>
      ring
  · intro h
    have h' := congrArg (fun Y : Matrix (Fin d) (Fin d) ℂ => Y a b) h
    simp [V, hab, Ne.symm hab] at h'

theorem wishpool_solution : wishpool_target_prop := by
  intro d hd
  let a : Fin d := ⟨0, by omega⟩
  let b : Fin d := ⟨1, by omega⟩
  have hab : a ≠ b := by
    intro h
    have h' := congrArg Fin.val h
    change 0 = 1 at h'
    omega
  let D : ℝ := (d : ℝ) - 1
  have hD : 0 < D := by
    dsimp [D]
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hDtwo : 2 ≤ D := by
    dsimp [D]
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  let s : ℝ := 1 - 1 / D
  have hinv : 0 < 1 / D := one_div_pos.mpr hD
  have hs : 0 ≤ 1 - s ^ 2 := by
    have hlow : 0 ≤ s := by
      dsimp [s]
      have : (1 : ℝ) / D ≤ 1 := (div_le_iff₀ hD).2 (by linarith)
      linarith
    have hhigh : s ≤ 1 := by dsimp [s]; linarith
    nlinarith
  let Φ := SpectralCounterexample.map a b s
  refine ⟨Φ, SpectralCounterexample.positive a b s hs, SpectralCounterexample.preserves_trace a b s, ?_, ?_⟩
  · change (LinearMap.trace ℂ _ (SpectralCounterexample.map a b s)).im = 0
    rw [SpectralCounterexample.superoperator_trace a b hab]
    push_cast
    simp [pow_two, Complex.mul_im]
  · let root : ℂ := ((2 * s ^ 2 - 1 : ℝ) : ℂ)
    have hne : Φ.charpoly ≠ 0 := Φ.charpoly_monic.ne_zero
    have hroot : root ∈ Φ.charpoly.roots :=
      (Polynomial.mem_roots hne).2 ((Module.End.hasEigenvalue_iff_isRoot_charpoly Φ root).1
        (SpectralCounterexample.eigenvalue a b hab s))
    have hfinite : ({z : ℂ | z ∈ Φ.charpoly.roots} : Set ℂ).Finite := by
      refine Φ.charpoly.roots.toFinset.finite_toSet.subset ?_
      intro z hz
      exact Multiset.mem_toFinset.mpr hz
    have hinf : sInf (Complex.re '' {z : ℂ | z ∈ Φ.charpoly.roots}) ≤ 2 * s ^ 2 - 1 := by
      have hr : root ∈ {z : ℂ | z ∈ Φ.charpoly.roots} := hroot
      have h := csInf_le (hfinite.image Complex.re).bddBelow (Set.mem_image_of_mem Complex.re hr)
      change _ ≤ (((2 * s ^ 2 - 1 : ℝ) : ℂ)).re at h
      rwa [Complex.ofReal_re] at h
    calc
      (d : ℝ) * sInf (Complex.re '' {z : ℂ | z ∈ Φ.charpoly.roots}) +
          ((d : ℝ) ^ 2 - d) ≤ (d : ℝ) * (2 * s ^ 2 - 1) + ((d : ℝ) ^ 2 - d) := by
            gcongr
      _ < (LinearMap.trace ℂ _ Φ).re := by
        change _ < (LinearMap.trace ℂ _ (SpectralCounterexample.map a b s)).re
        rw [SpectralCounterexample.superoperator_trace a b hab]
        have hre : ((((d : ℂ) - 2 + 2 * (s : ℂ)) ^ 2 +
            2 * ((1 - s ^ 2 : ℝ) : ℂ))).re =
            ((d : ℝ) - 2 + 2 * s) ^ 2 + 2 * (1 - s ^ 2) := by
          norm_cast
        rw [hre]
        have hsD : D * (1 - s) = 1 := by
          dsimp [s]
          field_simp
          ring
        have heq :
            ((d : ℝ) - 2 + 2 * s) ^ 2 + 2 * (1 - s ^ 2) -
              ((d : ℝ) * (2 * s ^ 2 - 1) + ((d : ℝ) ^ 2 - d)) =
              2 * (1 - s) * (2 - D * (1 - s)) := by
          dsimp [D]
          ring
        rw [hsD] at heq
        have : 0 < 1 - s := by dsimp [s]; linarith
        nlinarith
