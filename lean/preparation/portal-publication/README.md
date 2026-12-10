# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Failure of data processing for fixed-parameter geodesic Rényi divergences above order two

## Original statement

    For positive definite density matrices $\rho,\sigma$, let $D_\alpha^t$ be the geodesic Rényi divergence of Capel and Costa Rico.
    
    $$
    B_t(\rho,\sigma)=\sigma^{-1/2}\rho^t\sigma^{-1/2},
    \qquad
    D_\alpha^t(\rho\|\sigma)=\frac{1}{\alpha-1}
    \log\operatorname{Tr}\!\bigl[\sigma^{1/2}\rho^{\alpha(1-t)}\sigma^{1/2}B_t(\rho,\sigma)^\alpha\bigr].
    $$
    
    Prove or disprove that for every real order $\alpha>2$ and each fixed $t\in[0,1]$, there exist finite-dimensional input and output spaces, a quantum channel $\Phi$ between their matrix algebras, and positive definite input density matrices $\rho,\sigma$ with positive definite outputs, such that
    
    $$
    D_\alpha^t(\Phi(\rho)\|\Phi(\sigma))>D_\alpha^t(\rho\|\sigma).
    $$
    
    This is the obstruction in the power-family clause of Open Problem 2, with the two endpoint parameters included as in the TrureTuring dossier.

## Source or original work

    Ángela Capel and Pablo Costa Rico, Geodesic Quantum f-Divergences, arXiv:2608.15833v1, 16 August 2026. §12.1, Open Problem 2, power-family clause (PDF p. 110). Proposition 3.1, Eq. (52) (p. 14), and Definition 3.6, Eqs. (69)–(70) (p. 16), specify the divergence. §6, Eq. (216) (p. 41), specifies the channel domain.

## Definitions and assumptions

    The spaces are finite-dimensional complex Hilbert spaces, possibly of different dimensions. The matrices $\rho,\sigma$ and $\Phi(\rho),\Phi(\sigma)$ are positive definite with trace one. The map $\Phi$ is complex-linear, completely positive and trace-preserving. Matrix powers are taken by spectral functional calculus and the logarithm is natural. The witnesses may depend on both $\alpha$ and $t$.
