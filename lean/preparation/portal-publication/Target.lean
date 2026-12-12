import Mathlib

open Set
open scoped ComplexOrder MatrixOrder

def wishpool_target_prop : Prop :=
  ∀ (d : ℕ), 3 ≤ d →
    ∃ Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ,
      let superoperatorTrace := LinearMap.trace ℂ (Matrix (Fin d) (Fin d) ℂ) Φ
      let leastRealPart := sInf (Complex.re '' {z : ℂ | z ∈ Φ.charpoly.roots})
      (∀ (X : Matrix (Fin d) (Fin d) ℂ), X.PosSemidef → (Φ X).PosSemidef) ∧
        (∀ (X : Matrix (Fin d) (Fin d) ℂ), Matrix.trace (Φ X) = Matrix.trace X) ∧
        superoperatorTrace.im = 0 ∧
        (d : ℝ) * leastRealPart + ((d : ℝ) ^ 2 - d) < superoperatorTrace.re
