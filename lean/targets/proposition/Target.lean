import Mathlib

open scoped ComplexOrder CStarAlgebra Matrix MatrixOrder Matrix.Norms.L2Operator

abbrev CapelCostaRicoFixedTRenyi.Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

abbrev CapelCostaRicoFixedTRenyi.Channel (dIn dOut : ℕ) :=
  CapelCostaRicoFixedTRenyi.Mat dIn →ₗ[ℂ] CapelCostaRicoFixedTRenyi.Mat dOut

def CapelCostaRicoFixedTRenyi.isFaithfulDensity {d : ℕ}
    (A : CapelCostaRicoFixedTRenyi.Mat d) : Prop :=
  A.PosDef ∧ Matrix.trace A = 1

/-- Tensor the map with the identity on the ancillary matrix algebra. -/
noncomputable def CapelCostaRicoFixedTRenyi.amplify {dIn dOut : ℕ}
    (Φ : CapelCostaRicoFixedTRenyi.Channel dIn dOut) (k : ℕ) :
    Matrix (Fin dIn × Fin k) (Fin dIn × Fin k) ℂ →ₗ[ℂ]
      Matrix (Fin dOut × Fin k) (Fin dOut × Fin k) ℂ :=
  let ancillaryBasis := Matrix.stdBasis ℂ (Fin k) (Fin k)
  let inputBasis := (Matrix.stdBasis ℂ (Fin dIn) (Fin dIn)).tensorProduct ancillaryBasis
  let outputBasis := (Matrix.stdBasis ℂ (Fin dOut) (Fin dOut)).tensorProduct ancillaryBasis
  let coefficients := LinearMap.toMatrix inputBasis outputBasis
    (TensorProduct.map Φ (LinearMap.id : CapelCostaRicoFixedTRenyi.Channel k k))
  let inputPairs := Equiv.prodProdProdComm (Fin dIn) (Fin dIn) (Fin k) (Fin k)
  let outputPairs := Equiv.prodProdProdComm (Fin dOut) (Fin dOut) (Fin k) (Fin k)
  Matrix.toLin
    (Matrix.stdBasis ℂ (Fin dIn × Fin k) (Fin dIn × Fin k))
    (Matrix.stdBasis ℂ (Fin dOut × Fin k) (Fin dOut × Fin k))
    (Matrix.reindex outputPairs inputPairs coefficients)

def CapelCostaRicoFixedTRenyi.isCPTP {dIn dOut : ℕ}
    (Φ : CapelCostaRicoFixedTRenyi.Channel dIn dOut) : Prop :=
  (∀ (k : ℕ) (X : Matrix (Fin dIn × Fin k) (Fin dIn × Fin k) ℂ),
    X.PosSemidef → (CapelCostaRicoFixedTRenyi.amplify Φ k X).PosSemidef) ∧
  ∀ A, Matrix.trace (Φ A) = Matrix.trace A

noncomputable def CapelCostaRicoFixedTRenyi.matrixPower {d : ℕ}
    (exponent : ℝ) (A : CapelCostaRicoFixedTRenyi.Mat d) :
    CapelCostaRicoFixedTRenyi.Mat d :=
  cfc (fun z : ℝ => z ^ exponent) A

/-- The trace formula in Definition 3.6, equations (69) and (70). -/
noncomputable def CapelCostaRicoFixedTRenyi.divergence {d : ℕ}
    (α t : ℝ) (ρ σ : CapelCostaRicoFixedTRenyi.Mat d) : ℝ :=
  let sqrtSigma := cfc Real.sqrt σ
  let invSqrtSigma := cfc (fun z : ℝ => (Real.sqrt z)⁻¹) σ
  let B := invSqrtSigma * CapelCostaRicoFixedTRenyi.matrixPower t ρ * invSqrtSigma
  let Q := (Matrix.trace (sqrtSigma * CapelCostaRicoFixedTRenyi.matrixPower (α * (1 - t)) ρ *
    sqrtSigma * CapelCostaRicoFixedTRenyi.matrixPower α B)).re
  Real.log Q / (α - 1)

/-- The power-family obstruction corresponding to Open Problem 2. -/
def wishpool_target_prop : Prop :=
  ∀ (α t : ℝ), 2 < α → 0 ≤ t → t ≤ 1 →
    ∃ (dIn dOut : ℕ) (ρ σ : CapelCostaRicoFixedTRenyi.Mat dIn)
      (Φ : CapelCostaRicoFixedTRenyi.Channel dIn dOut),
      CapelCostaRicoFixedTRenyi.isFaithfulDensity ρ ∧
      CapelCostaRicoFixedTRenyi.isFaithfulDensity σ ∧
      CapelCostaRicoFixedTRenyi.isCPTP Φ ∧
      CapelCostaRicoFixedTRenyi.isFaithfulDensity (Φ ρ) ∧
      CapelCostaRicoFixedTRenyi.isFaithfulDensity (Φ σ) ∧
      CapelCostaRicoFixedTRenyi.divergence α t ρ σ <
        CapelCostaRicoFixedTRenyi.divergence α t (Φ ρ) (Φ σ)
