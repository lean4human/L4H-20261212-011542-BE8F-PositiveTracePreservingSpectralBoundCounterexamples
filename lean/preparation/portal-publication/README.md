# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Counterexamples to the spectral trace bound for positive trace-preserving maps in dimensions three and higher

## Original statement

    For every integer $d\ge 3$, can one construct a positive trace-preserving complex-linear map $\Phi\colon M_d(\mathbb{C})\to M_d(\mathbb{C})$ satisfying
    $$
    \operatorname{Tr}(\Phi)>d\min_{\lambda\in\sigma(\Phi)}\operatorname{Re}(\lambda)+d^2-d
    $$
    and thereby violating the spectral trace bound of Theorem One?

## Source or original work

    Frederik vom Ende, Dariusz Chruściński, Gen Kimura, and Paolo Muratore-Ginanneschi. Universal Bound on the Eigenvalues of 2-Positive Trace-Preserving Maps. First arXiv version, 2025. Section Three, Outlook, final paragraph beginning Finally, on page eleven. See also Remark One, part two, on page five.

## Definitions and assumptions

    $M_d(\mathbb{C})$ is the space of complex $d\times d$ matrices. Positivity means $\Phi(X)\succeq 0$ for every positive semidefinite $X\in M_d(\mathbb{C})$. Trace preservation means $\operatorname{tr}(\Phi(X))=\operatorname{tr}(X)$ for every $X\in M_d(\mathbb{C})$, where $\operatorname{tr}$ is the matrix trace. The spectrum $\sigma(\Phi)$ and the trace $\operatorname{Tr}(\Phi)$ are those of $\Phi$ as a linear operator on the $d^2$-dimensional complex space $M_d(\mathbb{C})$. The operator trace is real because a positive map preserves Hermitian matrices.
