import Mathlib
import Target

lemma matrix_aeval_conj_diag {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U * U.conjTranspose = 1) (hU' : U.conjTranspose * U = 1)
    (d : Fin n → ℝ) (p : Polynomial ℝ) :
    Polynomial.aeval (U * Matrix.diagonal (fun i => (d i : ℂ)) * U.conjTranspose) p =
      U * Matrix.diagonal (fun i => ((p.eval (d i) : ℝ) : ℂ)) * U.conjTranspose := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, hp, hq, Polynomial.eval_add, Complex.ofReal_add]
    rw [← Matrix.add_mul, ← Matrix.mul_add]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij]
  | monomial k r =>
    simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial]
    have hpow : ∀ m : ℕ, (U * Matrix.diagonal (fun i => (d i : ℂ)) * U.conjTranspose) ^ m =
        U * Matrix.diagonal (fun i => ((d i ^ m : ℝ) : ℂ)) * U.conjTranspose := by
      intro m
      induction m with
      | zero =>
        simp [hU]
      | succ m hm =>
        rw [pow_succ, hm]
        have hmul : (U * Matrix.diagonal (fun i => ((d i ^ m : ℝ) : ℂ)) * U.conjTranspose) *
            (U * Matrix.diagonal (fun i => (d i : ℂ)) * U.conjTranspose) =
            U * (Matrix.diagonal (fun i => ((d i ^ m : ℝ) : ℂ)) *
              (U.conjTranspose * U) * Matrix.diagonal (fun i => (d i : ℂ))) * U.conjTranspose := by
          simp [Matrix.mul_assoc]
        rw [hmul, hU', Matrix.mul_one, Matrix.diagonal_mul_diagonal]
        congr 2
        ext i j
        by_cases hij : i = j <;> simp [hij, pow_succ]
    rw [hpow k, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
      ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij, Algebra.smul_def]

lemma cfc_conj_diag {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U * U.conjTranspose = 1) (hU' : U.conjTranspose * U = 1)
    (d : Fin n → ℝ) (f : ℝ → ℝ) :
    cfc f (U * Matrix.diagonal (fun i => (d i : ℂ)) * U.conjTranspose) =
      U * Matrix.diagonal (fun i => (f (d i) : ℂ)) * U.conjTranspose := by
  set A := U * Matrix.diagonal (fun i => (d i : ℂ)) * U.conjTranspose
  have hA : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose]
    simp only [A, Matrix.mul_assoc]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hA.cfc_eq f, Matrix.IsHermitian.cfc]
  set S : Finset ℝ := Finset.univ.image d ∪ Finset.univ.image hA.eigenvalues
  let p : Polynomial ℝ := Lagrange.interpolate S id f
  have hp : ∀ x ∈ S, p.eval x = f x := fun x hx =>
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) hx
  have hpd : ∀ i, p.eval (d i) = f (d i) := fun i =>
    hp (d i) (Finset.mem_union_left _ (Finset.mem_image_of_mem d (Finset.mem_univ i)))
  have hpe : ∀ i, p.eval (hA.eigenvalues i) = f (hA.eigenvalues i) := fun i =>
    hp (hA.eigenvalues i) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have h1 : Polynomial.aeval A p = U * Matrix.diagonal (fun i => (f (d i) : ℂ)) * U.conjTranspose := by
    rw [matrix_aeval_conj_diag U hU hU' d p]
    simp [hpd]
  let V : Matrix (Fin n) (Fin n) ℂ := hA.eigenvectorUnitary
  have hV : V * V.conjTranspose = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hV' : V.conjTranspose * V = 1 := by
    simpa [V, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hspec : A = V * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * V.conjTranspose := by
    simpa [V, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hA.spectral_theorem
  have h2 : Polynomial.aeval A p =
      V * Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * V.conjTranspose := by
    conv_lhs => rw [hspec]
    rw [matrix_aeval_conj_diag V hV hV' hA.eigenvalues p]
    simp [hpe]
  have hgoal : ((Unitary.conjStarAlgAut ℂ (Matrix (Fin n) (Fin n) ℂ)) hA.eigenvectorUnitary)
      (Matrix.diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues)) =
      V * Matrix.diagonal (fun i => (f (hA.eigenvalues i) : ℂ)) * V.conjTranspose := by
    simp [V, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
  rw [hgoal, ← h2, h1]

lemma cfc_diag_real {n : ℕ} (d : Fin n → ℝ) (f : ℝ → ℝ) :
    cfc f (Matrix.diagonal (fun i => (d i : ℂ))) = Matrix.diagonal (fun i => (f (d i) : ℂ)) := by
  have h := cfc_conj_diag (1 : Matrix (Fin n) (Fin n) ℂ) (by simp) (by simp) d f
  simpa using h

lemma posDef_conj_diag {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U * U.conjTranspose = 1) (d : Fin n → ℝ) (hd : ∀ i, 0 < d i) :
    @Matrix.PosDef (Fin n) ℂ _ Complex.partialOrder _
      (U * Matrix.diagonal (fun i => (d i : ℂ)) * U.conjTranspose) := by
  let _ := Complex.partialOrder
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose]
    simp only [Matrix.mul_assoc]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [hij]
  · intro x hx
    set y : Fin n → ℂ := U.conjTranspose.mulVec x
    have hy : y ≠ 0 := by
      intro hy0
      apply hx
      have h1 := congr_arg U.mulVec hy0
      simpa [y, Matrix.mulVec_mulVec, hU] using h1
    have hquad : star x ⬝ᵥ (U * Matrix.diagonal (fun i => (d i : ℂ)) * U.conjTranspose).mulVec x =
        ∑ i : Fin n, ((d i : ℂ) * (star (y i) * y i)) := by
      have h1 : (U * Matrix.diagonal (fun i => (d i : ℂ)) * U.conjTranspose).mulVec x =
          U.mulVec ((Matrix.diagonal (fun i => (d i : ℂ))).mulVec y) := by
        simp [y, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [h1, Matrix.dotProduct_mulVec]
      have h2 : Matrix.vecMul (star x) U = star y := by
        ext i
        simp [y, Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
      rw [h2, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.star_apply, Matrix.mulVec_diagonal]
      ring
    rw [hquad, Complex.lt_def]
    have hterm : ∀ i : Fin n, ((d i : ℂ) * (star (y i) * y i)) =
        (((d i * Complex.normSq (y i)) : ℝ) : ℂ) := by
      intro i
      rw [show star (y i) * y i = (Complex.normSq (y i) : ℂ) by
        rw [Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq]; norm_cast]
      push_cast
      ring
    simp_rw [hterm]
    constructor
    · simp only [Complex.zero_re, Complex.re_sum, Complex.ofReal_re]
      obtain ⟨i₀, hi₀⟩ : ∃ i, y i ≠ 0 := Function.ne_iff.mp hy
      exact Finset.sum_pos' (fun i _ => mul_nonneg (le_of_lt (hd i)) (Complex.normSq_nonneg _))
        ⟨i₀, Finset.mem_univ _, mul_pos (hd i₀) (Complex.normSq_pos.mpr hi₀)⟩
    · simp

def kraus0 : Matrix (Fin 6) (Fin 3) ℂ :=
  Matrix.of fun i j => if i = j.castAdd 3 then 1 else 0

def kraus1 : Matrix (Fin 6) (Fin 3) ℂ :=
  Matrix.of fun i j => if i = j.addNat 3 then 1 else 0

def blockSumChannel : CapelCostaRicoFixedTRenyi.Channel 6 3 where
  toFun X := kraus0.conjTranspose * X * kraus0 + kraus1.conjTranspose * X * kraus1
  map_add' X Y := by
    simp only [Matrix.mul_add, Matrix.add_mul]
    abel
  map_smul' c X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add, RingHom.id_apply]

lemma blockSumChannel_apply (X : CapelCostaRicoFixedTRenyi.Mat 6) (i j : Fin 3) :
    blockSumChannel X i j = X (i.castAdd 3) (j.castAdd 3) + X (i.addNat 3) (j.addNat 3) := by
  simp only [blockSumChannel, LinearMap.coe_mk, AddHom.coe_mk, Matrix.add_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, kraus0, kraus1, Matrix.of_apply]
  simp [Finset.sum_ite_eq', Finset.mem_univ]

lemma blockSumChannel_trace (X : CapelCostaRicoFixedTRenyi.Mat 6) :
    Matrix.trace (blockSumChannel X) = Matrix.trace X := by
  simp only [Matrix.trace, Matrix.diag_apply, blockSumChannel_apply, Finset.sum_add_distrib]
  have h := Fin.sum_univ_add (a := 3) (b := 3) (fun i : Fin (3 + 3) => X i i)
  simpa [Fin.natAdd_eq_addNat] using h.symm

def ampKraus0 (k : ℕ) : Matrix (Fin 6 × Fin k) (Fin 3 × Fin k) ℂ :=
  Matrix.of fun p q => if p.1 = q.1.castAdd 3 ∧ p.2 = q.2 then 1 else 0

def ampKraus1 (k : ℕ) : Matrix (Fin 6 × Fin k) (Fin 3 × Fin k) ℂ :=
  Matrix.of fun p q => if p.1 = q.1.addNat 3 ∧ p.2 = q.2 then 1 else 0

lemma ampKraus_sum_apply (k : ℕ) (X : Matrix (Fin 6 × Fin k) (Fin 6 × Fin k) ℂ)
    (p q : Fin 3 × Fin k) :
    ((ampKraus0 k).conjTranspose * X * ampKraus0 k +
      (ampKraus1 k).conjTranspose * X * ampKraus1 k) p q =
      X (p.1.castAdd 3, p.2) (q.1.castAdd 3, q.2) +
      X (p.1.addNat 3, p.2) (q.1.addNat 3, q.2) := by
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, ampKraus0, ampKraus1,
    Matrix.of_apply]
  have h0 : ∀ (a : Fin 3 × Fin k) (f : Fin 6 × Fin k → ℂ),
      ∑ x : Fin 6 × Fin k, (if x.1 = a.1.castAdd 3 ∧ x.2 = a.2 then (1 : ℂ) else 0) * f x =
      f (a.1.castAdd 3, a.2) := by
    intro a f
    rw [Finset.sum_eq_single (a.1.castAdd 3, a.2)]
    · simp
    · intro b _ hb
      have : ¬ (b.1 = a.1.castAdd 3 ∧ b.2 = a.2) := fun ⟨h1, h2⟩ => hb (Prod.ext h1 h2)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h1 : ∀ (a : Fin 3 × Fin k) (f : Fin 6 × Fin k → ℂ),
      ∑ x : Fin 6 × Fin k, (if x.1 = a.1.addNat 3 ∧ x.2 = a.2 then (1 : ℂ) else 0) * f x =
      f (a.1.addNat 3, a.2) := by
    intro a f
    rw [Finset.sum_eq_single (a.1.addNat 3, a.2)]
    · simp
    · intro b _ hb
      have : ¬ (b.1 = a.1.addNat 3 ∧ b.2 = a.2) := fun ⟨h1, h2⟩ => hb (Prod.ext h1 h2)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h0r : ∀ (a : Fin 3 × Fin k) (f : Fin 6 × Fin k → ℂ),
      ∑ x : Fin 6 × Fin k, f x * (if x.1 = a.1.castAdd 3 ∧ x.2 = a.2 then (1 : ℂ) else 0) =
      f (a.1.castAdd 3, a.2) := by
    intro a f
    simpa [mul_comm] using h0 a f
  have h1r : ∀ (a : Fin 3 × Fin k) (f : Fin 6 × Fin k → ℂ),
      ∑ x : Fin 6 × Fin k, f x * (if x.1 = a.1.addNat 3 ∧ x.2 = a.2 then (1 : ℂ) else 0) =
      f (a.1.addNat 3, a.2) := by
    intro a f
    simpa [mul_comm] using h1 a f
  simp only [apply_ite star, star_one, star_zero, h0r, h1r, h0, h1]

lemma stdBasis_repr_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (M : Matrix m n ℂ) (p : m × n) :
    (Matrix.stdBasis ℂ m n).repr M p = M p.1 p.2 := by
  have h := (Matrix.stdBasis ℂ m n).sum_repr M
  have h1 := congr_fun (congr_fun h p.1) p.2
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h1
  rw [Finset.sum_eq_single p] at h1
  · rw [Matrix.stdBasis_eq_single, Matrix.single_apply_same, mul_one] at h1
    exact h1
  · intro q _ hq
    rw [Matrix.stdBasis_eq_single, Matrix.single_apply]
    have hne : ¬ (q.1 = p.1 ∧ q.2 = p.2) := fun ⟨h1, h2⟩ => hq (Prod.ext h1 h2)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma amplify_blockSumChannel (k : ℕ) (X : Matrix (Fin 6 × Fin k) (Fin 6 × Fin k) ℂ) :
    CapelCostaRicoFixedTRenyi.amplify blockSumChannel k X =
      (ampKraus0 k).conjTranspose * X * ampKraus0 k +
      (ampKraus1 k).conjTranspose * X * ampKraus1 k := by
  let rhs : Matrix (Fin 6 × Fin k) (Fin 6 × Fin k) ℂ →ₗ[ℂ]
      Matrix (Fin 3 × Fin k) (Fin 3 × Fin k) ℂ :=
    { toFun := fun M =>
        (ampKraus0 k).conjTranspose * M * ampKraus0 k +
        (ampKraus1 k).conjTranspose * M * ampKraus1 k
      map_add' := fun A B => by simp only [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun c A => by simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add, RingHom.id_apply] }
  change CapelCostaRicoFixedTRenyi.amplify blockSumChannel k X = rhs X
  have heq : CapelCostaRicoFixedTRenyi.amplify blockSumChannel k = rhs := by
    apply (Matrix.stdBasis ℂ (Fin 6 × Fin k) (Fin 6 × Fin k)).ext
    intro ⟨⟨i, a⟩, ⟨j, b⟩⟩
    dsimp only [CapelCostaRicoFixedTRenyi.amplify]
    rw [Matrix.toLin_self]
    ext ⟨i', a'⟩ ⟨j', b'⟩
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rhs, LinearMap.coe_mk,
      AddHom.coe_mk, ampKraus_sum_apply]
    rw [Finset.sum_eq_single ((i', a'), (j', b'))]
    · rw [Matrix.stdBasis_eq_single, Matrix.single_apply_same, mul_one,
        Matrix.reindex_apply, Matrix.submatrix_apply, LinearMap.toMatrix_apply]
      simp only [Equiv.prodProdProdComm_symm, Equiv.prodProdProdComm_apply]
      rw [Module.Basis.tensorProduct_apply, TensorProduct.map_tmul, LinearMap.id_apply,
        Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, stdBasis_repr_eq,
        stdBasis_repr_eq, blockSumChannel_apply, Matrix.stdBasis_eq_single,
        Matrix.stdBasis_eq_single, Matrix.stdBasis_eq_single]
      simp only [Matrix.single_apply]
      by_cases ha : a = a' <;> by_cases hb : b = b' <;>
        by_cases hi0 : i = i'.castAdd 3 <;> by_cases hj0 : j = j'.castAdd 3 <;>
        by_cases hi1 : i = i'.addNat 3 <;> by_cases hj1 : j = j'.addNat 3 <;>
        simp [ha, hb, hi0, hj0, hi1, hj1]
    · intro x _ hx
      rw [Matrix.stdBasis_eq_single, Matrix.single_apply]
      have hne : ¬ (x.1 = (i', a') ∧ x.2 = (j', b')) := fun ⟨h1, h2⟩ => hx (Prod.ext h1 h2)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [heq]

lemma posSemidef_add_complex {m : Type*} [Fintype m] {A B : Matrix m m ℂ}
    (hA : @Matrix.PosSemidef m ℂ _ Complex.partialOrder _ A)
    (hB : @Matrix.PosSemidef m ℂ _ Complex.partialOrder _ B) :
    @Matrix.PosSemidef m ℂ _ Complex.partialOrder _ (A + B) := by
  let _ := Complex.partialOrder
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hA hB ⊢
  refine ⟨hA.1.add hB.1, fun x => ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add, Complex.le_def]
  have h1 := Complex.le_def.mp (hA.2 x)
  have h2 := Complex.le_def.mp (hB.2 x)
  simp only [Complex.zero_re, Complex.zero_im] at h1 h2 ⊢
  exact ⟨by simp; linarith, by simp [← h1.2, ← h2.2]⟩

lemma blockSumChannel_isCPTP : CapelCostaRicoFixedTRenyi.isCPTP blockSumChannel := by
  let _ := Complex.partialOrder
  refine ⟨fun k X hX => ?_, blockSumChannel_trace⟩
  rw [amplify_blockSumChannel]
  exact posSemidef_add_complex
    (hX.conjTranspose_mul_mul_same (ampKraus0 k))
    (hX.conjTranspose_mul_mul_same (ampKraus1 k))

def blockDiag6 (A B : CapelCostaRicoFixedTRenyi.Mat 3) : CapelCostaRicoFixedTRenyi.Mat 6 :=
  kraus0 * A * kraus0.conjTranspose + kraus1 * B * kraus1.conjTranspose

lemma kraus0_ct_mul_kraus0 : kraus0.conjTranspose * kraus0 = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, kraus0, Matrix.of_apply,
    Matrix.one_apply, apply_ite star, star_one, star_zero]
  rw [Finset.sum_eq_single (i.castAdd 3)]
  · simp [Fin.ext_iff]
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma kraus1_ct_mul_kraus1 : kraus1.conjTranspose * kraus1 = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, kraus1, Matrix.of_apply,
    Matrix.one_apply, apply_ite star, star_one, star_zero]
  rw [Finset.sum_eq_single (i.addNat 3)]
  · simp [Fin.ext_iff]
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma kraus0_ct_mul_kraus1 : kraus0.conjTranspose * kraus1 = 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, kraus0, kraus1, Matrix.of_apply,
    Matrix.zero_apply, apply_ite star, star_one, star_zero]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases h1 : x = i.castAdd 3
  · subst h1
    have h2 : i.castAdd 3 ≠ j.addNat 3 := by
      intro heq
      have := congr_arg Fin.val heq
      simp at this
      omega
    simp [h2]
  · simp [h1]

lemma kraus1_ct_mul_kraus0 : kraus1.conjTranspose * kraus0 = 0 := by
  have h := congr_arg Matrix.conjTranspose kraus0_ct_mul_kraus1
  simpa [Matrix.conjTranspose_mul] using h

lemma blockSumChannel_blockDiag6 (A B : CapelCostaRicoFixedTRenyi.Mat 3) :
    blockSumChannel (blockDiag6 A B) = A + B := by
  simp only [blockSumChannel, LinearMap.coe_mk, AddHom.coe_mk, blockDiag6,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have h00 : kraus0.conjTranspose * (kraus0 * (A * (kraus0.conjTranspose * kraus0))) = A := by
    rw [← Matrix.mul_assoc kraus0.conjTranspose kraus0, kraus0_ct_mul_kraus0, Matrix.one_mul,
      Matrix.mul_one]
  have h01 : kraus0.conjTranspose * (kraus1 * (B * (kraus1.conjTranspose * kraus0))) = 0 := by
    rw [← Matrix.mul_assoc kraus0.conjTranspose kraus1, kraus0_ct_mul_kraus1, Matrix.zero_mul]
  have h10 : kraus1.conjTranspose * (kraus0 * (A * (kraus0.conjTranspose * kraus1))) = 0 := by
    rw [← Matrix.mul_assoc kraus1.conjTranspose kraus0, kraus1_ct_mul_kraus0, Matrix.zero_mul]
  have h11 : kraus1.conjTranspose * (kraus1 * (B * (kraus1.conjTranspose * kraus1))) = B := by
    rw [← Matrix.mul_assoc kraus1.conjTranspose kraus1, kraus1_ct_mul_kraus1, Matrix.one_mul,
      Matrix.mul_one]
  rw [h00, h01, h10, h11, add_zero, zero_add]

lemma blockDiag6_mul (A₁ B₁ A₂ B₂ : CapelCostaRicoFixedTRenyi.Mat 3) :
    blockDiag6 A₁ B₁ * blockDiag6 A₂ B₂ = blockDiag6 (A₁ * A₂) (B₁ * B₂) := by
  simp only [blockDiag6, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have h1 : kraus0.conjTranspose * (kraus0 * (A₂ * kraus0.conjTranspose)) = A₂ * kraus0.conjTranspose := by
    rw [← Matrix.mul_assoc, kraus0_ct_mul_kraus0, Matrix.one_mul]
  have h2 : kraus0.conjTranspose * (kraus1 * (B₂ * kraus1.conjTranspose)) = 0 := by
    rw [← Matrix.mul_assoc, kraus0_ct_mul_kraus1, Matrix.zero_mul]
  have h3 : kraus1.conjTranspose * (kraus0 * (A₂ * kraus0.conjTranspose)) = 0 := by
    rw [← Matrix.mul_assoc, kraus1_ct_mul_kraus0, Matrix.zero_mul]
  have h4 : kraus1.conjTranspose * (kraus1 * (B₂ * kraus1.conjTranspose)) = B₂ * kraus1.conjTranspose := by
    rw [← Matrix.mul_assoc, kraus1_ct_mul_kraus1, Matrix.one_mul]
  rw [h1, h2, h3, h4]
  simp

lemma blockDiag6_conjTranspose (A B : CapelCostaRicoFixedTRenyi.Mat 3) :
    (blockDiag6 A B).conjTranspose = blockDiag6 A.conjTranspose B.conjTranspose := by
  simp [blockDiag6, Matrix.conjTranspose_mul, Matrix.mul_assoc]

lemma blockDiag6_one : blockDiag6 1 1 = 1 := by
  ext i j
  simp only [blockDiag6, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    kraus0, kraus1, Matrix.of_apply, Matrix.one_apply, apply_ite star, star_one, star_zero,
    Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp

lemma blockDiag6_diagonal (d₁ d₂ : Fin 3 → ℝ) :
    blockDiag6 (Matrix.diagonal (fun i => (d₁ i : ℂ))) (Matrix.diagonal (fun i => (d₂ i : ℂ))) =
      Matrix.diagonal (fun i : Fin 6 =>
        ((if h : i.val < 3 then d₁ ⟨i.val, h⟩ else d₂ ⟨i.val - 3, by omega⟩ : ℝ) : ℂ)) := by
  ext i j
  simp only [blockDiag6, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    kraus0, kraus1, Matrix.of_apply, Matrix.diagonal_apply, apply_ite star, star_one, star_zero,
    Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp

lemma blockDiag6_trace (A B : CapelCostaRicoFixedTRenyi.Mat 3) :
    Matrix.trace (blockDiag6 A B) = Matrix.trace A + Matrix.trace B := by
  rw [← blockSumChannel_trace, blockSumChannel_blockDiag6, Matrix.trace_add]

lemma cfc_blockDiag6 {A B : CapelCostaRicoFixedTRenyi.Mat 3}
    (U V : CapelCostaRicoFixedTRenyi.Mat 3)
    (hU : U * U.conjTranspose = 1) (hU' : U.conjTranspose * U = 1)
    (hV : V * V.conjTranspose = 1) (hV' : V.conjTranspose * V = 1)
    (d₁ d₂ : Fin 3 → ℝ)
    (hA : A = U * Matrix.diagonal (fun i => (d₁ i : ℂ)) * U.conjTranspose)
    (hB : B = V * Matrix.diagonal (fun i => (d₂ i : ℂ)) * V.conjTranspose)
    (f : ℝ → ℝ) :
    cfc f (blockDiag6 A B) = blockDiag6 (cfc f A) (cfc f B) := by
  rw [hA, hB, cfc_conj_diag U hU hU' d₁ f, cfc_conj_diag V hV hV' d₂ f]
  have hUV : blockDiag6 U V * (blockDiag6 U V).conjTranspose = 1 := by
    rw [blockDiag6_conjTranspose, blockDiag6_mul, hU, hV, blockDiag6_one]
  have hUV' : (blockDiag6 U V).conjTranspose * blockDiag6 U V = 1 := by
    rw [blockDiag6_conjTranspose, blockDiag6_mul, hU', hV', blockDiag6_one]
  have hdiag : blockDiag6 (U * Matrix.diagonal (fun i => (d₁ i : ℂ)) * U.conjTranspose)
      (V * Matrix.diagonal (fun i => (d₂ i : ℂ)) * V.conjTranspose) =
      blockDiag6 U V * Matrix.diagonal (fun i : Fin 6 =>
        ((if h : i.val < 3 then d₁ ⟨i.val, h⟩ else d₂ ⟨i.val - 3, by omega⟩ : ℝ) : ℂ)) *
      (blockDiag6 U V).conjTranspose := by
    rw [← blockDiag6_diagonal d₁ d₂, blockDiag6_conjTranspose, blockDiag6_mul, blockDiag6_mul]
  rw [hdiag, cfc_conj_diag (blockDiag6 U V) hUV hUV']
  have hfd : (fun i : Fin 6 =>
      (f (if h : i.val < 3 then d₁ ⟨i.val, h⟩ else d₂ ⟨i.val - 3, by omega⟩) : ℂ)) =
      (fun i : Fin 6 =>
        ((if h : i.val < 3 then f (d₁ ⟨i.val, h⟩) else f (d₂ ⟨i.val - 3, by omega⟩) : ℝ) : ℂ)) := by
    ext i
    split_ifs <;> rfl
  rw [hfd, ← blockDiag6_diagonal (fun i => f (d₁ i)) (fun i => f (d₂ i)),
    blockDiag6_conjTranspose, blockDiag6_mul, blockDiag6_mul]

lemma posDef_blockDiag6 {A B : CapelCostaRicoFixedTRenyi.Mat 3}
    (U V : CapelCostaRicoFixedTRenyi.Mat 3)
    (hU : U * U.conjTranspose = 1) (hV : V * V.conjTranspose = 1)
    {d₁ d₂ : Fin 3 → ℝ}
    (hA : A = U * Matrix.diagonal (fun i => (d₁ i : ℂ)) * U.conjTranspose)
    (hB : B = V * Matrix.diagonal (fun i => (d₂ i : ℂ)) * V.conjTranspose)
    (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ i, 0 < d₂ i) :
    @Matrix.PosDef (Fin 6) ℂ _ Complex.partialOrder _ (blockDiag6 A B) := by
  rw [hA, hB]
  have hUV : blockDiag6 U V * (blockDiag6 U V).conjTranspose = 1 := by
    rw [blockDiag6_conjTranspose, blockDiag6_mul, hU, hV, blockDiag6_one]
  have hdiag : blockDiag6 (U * Matrix.diagonal (fun i => (d₁ i : ℂ)) * U.conjTranspose)
      (V * Matrix.diagonal (fun i => (d₂ i : ℂ)) * V.conjTranspose) =
      blockDiag6 U V * Matrix.diagonal (fun i : Fin 6 =>
        ((if h : i.val < 3 then d₁ ⟨i.val, h⟩ else d₂ ⟨i.val - 3, by omega⟩ : ℝ) : ℂ)) *
      (blockDiag6 U V).conjTranspose := by
    rw [← blockDiag6_diagonal d₁ d₂, blockDiag6_conjTranspose, blockDiag6_mul, blockDiag6_mul]
  rw [hdiag]
  exact posDef_conj_diag (blockDiag6 U V) hUV _ (fun i => by split_ifs; exact hd₁ _; exact hd₂ _)

noncomputable def Qval {d : ℕ} (α t : ℝ) (ρ σ : CapelCostaRicoFixedTRenyi.Mat d) : ℝ :=
  let sqrtSigma := cfc Real.sqrt σ
  let invSqrtSigma := cfc (fun z : ℝ => (Real.sqrt z)⁻¹) σ
  let B := invSqrtSigma * CapelCostaRicoFixedTRenyi.matrixPower t ρ * invSqrtSigma
  (Matrix.trace (sqrtSigma * CapelCostaRicoFixedTRenyi.matrixPower (α * (1 - t)) ρ *
    sqrtSigma * CapelCostaRicoFixedTRenyi.matrixPower α B)).re

lemma divergence_eq_log_Qval {d : ℕ} (α t : ℝ) (ρ σ : CapelCostaRicoFixedTRenyi.Mat d) :
    CapelCostaRicoFixedTRenyi.divergence α t ρ σ = Real.log (Qval α t ρ σ) / (α - 1) := rfl

lemma smul_conj_diag {n : ℕ} (c : ℝ) (U : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℝ) :
    (c : ℂ) • (U * Matrix.diagonal (fun i => (d i : ℂ)) * U.conjTranspose) =
      U * Matrix.diagonal (fun i => ((c * d i : ℝ) : ℂ)) * U.conjTranspose := by
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2
  ext i j
  by_cases hij : i = j <;> simp [hij]

lemma cfc_rpow_smul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U * U.conjTranspose = 1) (hU' : U.conjTranspose * U = 1)
    {d : Fin n → ℝ}
    (hA : A = U * Matrix.diagonal (fun i => (d i : ℂ)) * U.conjTranspose)
    (hd : ∀ i, 0 < d i)
    {c : ℝ} (hc : 0 < c) (p : ℝ) :
    CapelCostaRicoFixedTRenyi.matrixPower p ((c : ℂ) • A) =
      ((c ^ p : ℝ) : ℂ) • CapelCostaRicoFixedTRenyi.matrixPower p A := by
  unfold CapelCostaRicoFixedTRenyi.matrixPower
  rw [hA, smul_conj_diag, cfc_conj_diag U hU hU', cfc_conj_diag U hU hU', smul_conj_diag]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Real.mul_rpow (le_of_lt hc) (le_of_lt (hd i))]
  · simp [hij]

def embed3 (M : CapelCostaRicoFixedTRenyi.Mat 2) (c : ℝ) : CapelCostaRicoFixedTRenyi.Mat 3 :=
  Matrix.of fun i j =>
    if hi : i.val < 2 then
      if hj : j.val < 2 then M ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if j.val < 2 then 0 else (c : ℂ)

lemma embed3_mul (M₁ M₂ : CapelCostaRicoFixedTRenyi.Mat 2) (c₁ c₂ : ℝ) :
    embed3 M₁ c₁ * embed3 M₂ c₂ = embed3 (M₁ * M₂) (c₁ * c₂) := by
  ext i j
  simp only [Matrix.mul_apply, embed3, Matrix.of_apply, Fin.sum_univ_three, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp

lemma embed3_conjTranspose (M : CapelCostaRicoFixedTRenyi.Mat 2) (c : ℝ) :
    (embed3 M c).conjTranspose = embed3 M.conjTranspose c := by
  ext i j
  simp only [Matrix.conjTranspose_apply, embed3, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp

lemma embed3_one : embed3 1 1 = 1 := by
  ext i j
  simp only [embed3, Matrix.of_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp

lemma embed3_trace (M : CapelCostaRicoFixedTRenyi.Mat 2) (c : ℝ) :
    Matrix.trace (embed3 M c) = Matrix.trace M + (c : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, embed3, Matrix.of_apply, Fin.sum_univ_three,
    Fin.sum_univ_two]
  simp

lemma embed3_diagonal (d : Fin 2 → ℝ) (c : ℝ) :
    embed3 (Matrix.diagonal (fun i => (d i : ℂ))) c =
      Matrix.diagonal (fun i : Fin 3 => ((if h : i.val < 2 then d ⟨i.val, h⟩ else c : ℝ) : ℂ)) := by
  ext i j
  simp only [embed3, Matrix.of_apply, Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;> simp

lemma cfc_embed3 {M : CapelCostaRicoFixedTRenyi.Mat 2}
    (U : CapelCostaRicoFixedTRenyi.Mat 2)
    (hU : U * U.conjTranspose = 1) (hU' : U.conjTranspose * U = 1)
    {d : Fin 2 → ℝ}
    (hM : M = U * Matrix.diagonal (fun i => (d i : ℂ)) * U.conjTranspose)
    (c : ℝ) (f : ℝ → ℝ) :
    cfc f (embed3 M c) = embed3 (cfc f M) (f c) := by
  rw [hM, cfc_conj_diag U hU hU' d f]
  have hUe : embed3 U 1 * (embed3 U 1).conjTranspose = 1 := by
    rw [embed3_conjTranspose, embed3_mul, hU, mul_one, embed3_one]
  have hUe' : (embed3 U 1).conjTranspose * embed3 U 1 = 1 := by
    rw [embed3_conjTranspose, embed3_mul, hU', mul_one, embed3_one]
  have hdiag : embed3 (U * Matrix.diagonal (fun i => (d i : ℂ)) * U.conjTranspose) c =
      embed3 U 1 * Matrix.diagonal (fun i : Fin 3 =>
        ((if h : i.val < 2 then d ⟨i.val, h⟩ else c : ℝ) : ℂ)) *
      (embed3 U 1).conjTranspose := by
    rw [← embed3_diagonal d c, embed3_conjTranspose, embed3_mul, embed3_mul]
    simp
  rw [hdiag, cfc_conj_diag (embed3 U 1) hUe hUe']
  have hfd : (fun i : Fin 3 =>
      (f (if h : i.val < 2 then d ⟨i.val, h⟩ else c) : ℂ)) =
      (fun i : Fin 3 =>
        ((if h : i.val < 2 then f (d ⟨i.val, h⟩) else f c : ℝ) : ℂ)) := by
    ext i
    split_ifs <;> rfl
  rw [hfd, ← embed3_diagonal (fun i => f (d i)) (f c), embed3_conjTranspose, embed3_mul,
    embed3_mul]
  simp

lemma embed3_smul (r : ℝ) (M : CapelCostaRicoFixedTRenyi.Mat 2) (c : ℝ) :
    (r : ℂ) • embed3 M c = embed3 ((r : ℂ) • M) (r * c) := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, embed3, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp

lemma embed3_add (M₁ M₂ : CapelCostaRicoFixedTRenyi.Mat 2) (c₁ c₂ : ℝ) :
    embed3 M₁ c₁ + embed3 M₂ c₂ = embed3 (M₁ + M₂) (c₁ + c₂) := by
  ext i j
  simp only [Matrix.add_apply, embed3, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp

lemma posDef_embed3 {M : CapelCostaRicoFixedTRenyi.Mat 2}
    (U : CapelCostaRicoFixedTRenyi.Mat 2)
    (hU : U * U.conjTranspose = 1)
    {d : Fin 2 → ℝ}
    (hM : M = U * Matrix.diagonal (fun i => (d i : ℂ)) * U.conjTranspose)
    (hd : ∀ i, 0 < d i)
    {c : ℝ} (hc : 0 < c) :
    @Matrix.PosDef (Fin 3) ℂ _ Complex.partialOrder _ (embed3 M c) := by
  rw [hM]
  have hUe : embed3 U 1 * (embed3 U 1).conjTranspose = 1 := by
    rw [embed3_conjTranspose, embed3_mul, hU, mul_one, embed3_one]
  have hdiag : embed3 (U * Matrix.diagonal (fun i => (d i : ℂ)) * U.conjTranspose) c =
      embed3 U 1 * Matrix.diagonal (fun i : Fin 3 =>
        ((if h : i.val < 2 then d ⟨i.val, h⟩ else c : ℝ) : ℂ)) *
      (embed3 U 1).conjTranspose := by
    rw [← embed3_diagonal d c, embed3_conjTranspose, embed3_mul, embed3_mul]
    simp
  rw [hdiag]
  exact posDef_conj_diag (embed3 U 1) hUe _ (fun i => by split_ifs; exact hd _; exact hc)

def mat2 (a b d : ℝ) : CapelCostaRicoFixedTRenyi.Mat 2 :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => (a : ℂ)
    | 0, 1 => (b : ℂ)
    | 1, 0 => (b : ℂ)
    | 1, 1 => (d : ℂ)

def rot2 (c s : ℝ) : CapelCostaRicoFixedTRenyi.Mat 2 :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => (c : ℂ)
    | 0, 1 => ((-s : ℝ) : ℂ)
    | 1, 0 => (s : ℂ)
    | 1, 1 => (c : ℂ)

lemma rot2_mul_ct {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    rot2 c s * (rot2 c s).conjTranspose = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rot2, Matrix.of_apply,
    Matrix.one_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp <;> norm_cast <;> nlinarith

lemma rot2_ct_mul {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    (rot2 c s).conjTranspose * rot2 c s = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rot2, Matrix.of_apply,
    Matrix.one_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp <;> norm_cast <;> nlinarith

lemma rot2_conj_diag (c s l₁ l₂ : ℝ) :
    rot2 c s * Matrix.diagonal (fun i : Fin 2 => (if i = 0 then (l₁ : ℂ) else (l₂ : ℂ))) *
      (rot2 c s).conjTranspose =
    mat2 (l₁ * c ^ 2 + l₂ * s ^ 2) ((l₁ - l₂) * c * s) (l₁ * s ^ 2 + l₂ * c ^ 2) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rot2, mat2, Matrix.of_apply,
    Matrix.diagonal_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp <;> ring

lemma mat2_diag_general (a b d : ℝ) (ha : 0 < a) (hd : 0 < d) (hdet : 0 < a * d - b ^ 2)
    (hne : b ≠ 0 ∨ d < a) :
    let Δ := Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)
    let l₁ := (a + d + Δ) / 2
    let l₂ := (a + d - Δ) / 2
    let u := (a - d + Δ) / 2
    let r := Real.sqrt (u * Δ)
    let c := u / r
    let s := b / r
    rot2 c s * (rot2 c s).conjTranspose = 1 ∧
    (rot2 c s).conjTranspose * rot2 c s = 1 ∧
    0 < l₁ ∧ 0 < l₂ ∧ l₁ * l₂ = a * d - b ^ 2 ∧
    c ^ 2 = u / Δ ∧ s ^ 2 = (Δ - u) / Δ ∧
    mat2 a b d = rot2 c s *
      Matrix.diagonal (fun i : Fin 2 => ((if i = 0 then l₁ else l₂ : ℝ) : ℂ)) *
      (rot2 c s).conjTranspose := by
  dsimp only
  let Δ := Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)
  have hΔsq : Δ ^ 2 = (a - d) ^ 2 + 4 * b ^ 2 := Real.sq_sqrt (by positivity)
  have hΔpos : 0 < Δ := by
    apply Real.sqrt_pos.mpr
    rcases hne with hb | hgt
    · nlinarith [sq_pos_of_ne_zero hb]
    · nlinarith
  have hupos : 0 < (a - d + Δ) / 2 := by
    rcases hne with hb | hgt
    · have h1 : (a - d) ^ 2 < Δ ^ 2 := by rw [hΔsq]; nlinarith [sq_pos_of_ne_zero hb]
      nlinarith
    · linarith
  let l₁ := (a + d + Δ) / 2
  let l₂ := (a + d - Δ) / 2
  have hl₁pos : 0 < l₁ := by dsimp [l₁]; linarith
  have hl₁l₂ : l₁ * l₂ = a * d - b ^ 2 := by dsimp [l₁, l₂]; nlinarith [hΔsq]
  have hl₂pos : 0 < l₂ := by nlinarith [hl₁l₂]
  let u := (a - d + Δ) / 2
  have huΔ : u ^ 2 + b ^ 2 = u * Δ := by dsimp [u]; nlinarith [hΔsq]
  let r := Real.sqrt (u * Δ)
  have hrpos : 0 < r := Real.sqrt_pos.mpr (mul_pos hupos hΔpos)
  have hrsq : r ^ 2 = u * Δ := Real.sq_sqrt (le_of_lt (mul_pos hupos hΔpos))
  let c := u / r
  let s := b / r
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    field_simp
    linarith [huΔ, hrsq]
  have hc2 : c ^ 2 = u / Δ := by
    dsimp [c]
    field_simp
    nlinarith [hrsq]
  have hs2 : s ^ 2 = (Δ - u) / Δ := by
    dsimp [s]
    field_simp
    nlinarith [hrsq, huΔ]
  refine ⟨rot2_mul_ct hcs, rot2_ct_mul hcs, hl₁pos, hl₂pos, hl₁l₂, hc2, hs2, ?_⟩
  have hcast : (fun i : Fin 2 => ((if i = 0 then l₁ else l₂ : ℝ) : ℂ)) =
      (fun i : Fin 2 => (if i = 0 then (l₁ : ℂ) else (l₂ : ℂ))) := by
    ext i; split_ifs <;> rfl
  rw [hcast, rot2_conj_diag]
  have h1 : l₁ * c ^ 2 + l₂ * s ^ 2 = a := by
    rw [hc2, hs2]; field_simp; dsimp [l₁, l₂, u]; nlinarith [hΔsq]
  have h2 : (l₁ - l₂) * c * s = b := by
    have hdiff : l₁ - l₂ = Δ := by dsimp [l₁, l₂]; ring
    rw [hdiff]
    dsimp [c, s]
    have hrne : r ≠ 0 := ne_of_gt hrpos
    calc Δ * (u / r) * (b / r) = (u * Δ) / r ^ 2 * b := by ring
      _ = r ^ 2 / r ^ 2 * b := by rw [← hrsq]
      _ = b := by field_simp
  have h3 : l₁ * s ^ 2 + l₂ * c ^ 2 = d := by
    rw [hc2, hs2]; field_simp; dsimp [l₁, l₂, u]; nlinarith [hΔsq]
  rw [h1, h2, h3]

lemma mat2_diag_pos (a b d : ℝ) (ha : 0 < a) (hd : 0 < d) (hdet : 0 < a * d - b ^ 2) :
    ∃ (U : CapelCostaRicoFixedTRenyi.Mat 2) (l₁ l₂ : ℝ),
      U * U.conjTranspose = 1 ∧ U.conjTranspose * U = 1 ∧
      0 < l₁ ∧ 0 < l₂ ∧
      mat2 a b d = U * Matrix.diagonal (fun i : Fin 2 => ((if i = 0 then l₁ else l₂ : ℝ) : ℂ)) *
        U.conjTranspose := by
  by_cases hb : b = 0
  · refine ⟨1, a, d, by simp, by simp, ha, hd, ?_⟩
    ext i j
    simp only [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one, mat2,
      Matrix.of_apply, Matrix.diagonal_apply, hb]
    fin_cases i <;> fin_cases j <;> simp
  · obtain ⟨hU, hU', hl₁, hl₂, _, _, _, hM⟩ := mat2_diag_general a b d ha hd hdet (Or.inl hb)
    exact ⟨_, _, _, hU, hU', hl₁, hl₂, hM⟩

lemma Qval_scale_pos {n : ℕ} {ρ σ : CapelCostaRicoFixedTRenyi.Mat n}
    (U : CapelCostaRicoFixedTRenyi.Mat n)
    (hU : U * U.conjTranspose = 1) (hU' : U.conjTranspose * U = 1)
    {dρ : Fin n → ℝ}
    (hρ : ρ = U * Matrix.diagonal (fun i => (dρ i : ℂ)) * U.conjTranspose)
    (hdρ : ∀ i, 0 < dρ i)
    {dσ : Fin n → ℝ}
    (hσ : σ = Matrix.diagonal (fun i => (dσ i : ℂ)))
    (V : CapelCostaRicoFixedTRenyi.Mat n)
    (hV : V * V.conjTranspose = 1) (hV' : V.conjTranspose * V = 1)
    {dB : Fin n → ℝ}
    (t : ℝ)
    (hB : cfc (fun z : ℝ => (Real.sqrt z)⁻¹) σ * CapelCostaRicoFixedTRenyi.matrixPower t ρ *
      cfc (fun z : ℝ => (Real.sqrt z)⁻¹) σ =
      V * Matrix.diagonal (fun i => (dB i : ℂ)) * V.conjTranspose)
    (hdB : ∀ i, 0 < dB i)
    (α c : ℝ) (hc : 0 < c) :
    Qval α t ((c : ℂ) • ρ) ((c : ℂ) • σ) = c * Qval α t ρ σ := by
  dsimp only [Qval]
  have hσc : (c : ℂ) • σ = Matrix.diagonal (fun i => ((c * dσ i : ℝ) : ℂ)) := by
    rw [hσ]; ext i j; by_cases hij : i = j <;> simp [hij]
  have hsqrt : cfc Real.sqrt ((c : ℂ) • σ) = ((Real.sqrt c : ℝ) : ℂ) • cfc Real.sqrt σ := by
    rw [hσc, hσ, cfc_diag_real, cfc_diag_real]
    ext i j; by_cases hij : i = j
    · subst hij; simp [Real.sqrt_mul (le_of_lt hc)]
    · simp [hij]
  have hinv : cfc (fun z : ℝ => (Real.sqrt z)⁻¹) ((c : ℂ) • σ) =
      (((Real.sqrt c)⁻¹ : ℝ) : ℂ) • cfc (fun z : ℝ => (Real.sqrt z)⁻¹) σ := by
    rw [hσc, hσ, cfc_diag_real, cfc_diag_real]
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
      norm_cast
      rw [Real.sqrt_mul (le_of_lt hc), mul_inv]
    · simp [hij]
  have hrt := cfc_rpow_smul U hU hU' hρ hdρ hc t
  have hrq := cfc_rpow_smul U hU hU' hρ hdρ hc (α * (1 - t))
  rw [hsqrt, hinv, hrt, hrq]
  have hBsc : (((Real.sqrt c)⁻¹ : ℝ) : ℂ) • cfc (fun z : ℝ => (Real.sqrt z)⁻¹) σ *
      (((c ^ t : ℝ) : ℂ) • CapelCostaRicoFixedTRenyi.matrixPower t ρ) *
      (((Real.sqrt c)⁻¹ : ℝ) : ℂ) • cfc (fun z : ℝ => (Real.sqrt z)⁻¹) σ =
      ((c ^ (t - 1) : ℝ) : ℂ) • (cfc (fun z : ℝ => (Real.sqrt z)⁻¹) σ *
        CapelCostaRicoFixedTRenyi.matrixPower t ρ * cfc (fun z : ℝ => (Real.sqrt z)⁻¹) σ) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    norm_cast
    have hsq : (Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹ = c⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hc)]
    calc (Real.sqrt c)⁻¹ * (c ^ t * (Real.sqrt c)⁻¹)
        = c ^ t * ((Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹) := by ring
      _ = c ^ t * c⁻¹ := by rw [hsq]
      _ = c ^ t * c ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
      _ = c ^ (t - 1) := by rw [← Real.rpow_add hc]; ring_nf
  rw [hBsc, cfc_rpow_smul V hV hV' hB hdB (Real.rpow_pos_of_pos hc _) α]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
  have hcoeff : (((c ^ (t - 1)) ^ α : ℝ) : ℂ) * (((Real.sqrt c : ℝ) : ℂ) *
      (((c ^ (α * (1 - t)) : ℝ) : ℂ) * ((Real.sqrt c : ℝ) : ℂ))) = (c : ℂ) := by
    norm_cast
    rw [← Real.rpow_mul (le_of_lt hc)]
    calc c ^ ((t - 1) * α) * (Real.sqrt c * (c ^ (α * (1 - t)) * Real.sqrt c))
        = (Real.sqrt c * Real.sqrt c) * (c ^ (α * (1 - t)) * c ^ ((t - 1) * α)) := by ring
      _ = c * c ^ (α * (1 - t) + (t - 1) * α) := by
          rw [Real.mul_self_sqrt (le_of_lt hc), ← Real.rpow_add hc]
      _ = c * c ^ (0 : ℝ) := by ring_nf
      _ = c := by simp
  rw [hcoeff, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

lemma Qval_embed3 {M : CapelCostaRicoFixedTRenyi.Mat 2}
    (U : CapelCostaRicoFixedTRenyi.Mat 2)
    (hU : U * U.conjTranspose = 1) (hU' : U.conjTranspose * U = 1)
    {dM : Fin 2 → ℝ}
    (hM : M = U * Matrix.diagonal (fun i => (dM i : ℂ)) * U.conjTranspose)
    (c s₀ s₁ s₂ α t : ℝ) (hc : 0 < c) (hs₂ : 0 < s₂)
    (V : CapelCostaRicoFixedTRenyi.Mat 2)
    (hV : V * V.conjTranspose = 1) (hV' : V.conjTranspose * V = 1)
    {dB : Fin 2 → ℝ}
    (hB : cfc (fun z : ℝ => (Real.sqrt z)⁻¹)
        (Matrix.diagonal (fun i : Fin 2 => ((if i = 0 then s₀ else s₁ : ℝ) : ℂ))) *
      CapelCostaRicoFixedTRenyi.matrixPower t M *
      cfc (fun z : ℝ => (Real.sqrt z)⁻¹)
        (Matrix.diagonal (fun i : Fin 2 => ((if i = 0 then s₀ else s₁ : ℝ) : ℂ))) =
      V * Matrix.diagonal (fun i => (dB i : ℂ)) * V.conjTranspose) :
    Qval α t (embed3 M c)
      (embed3 (Matrix.diagonal (fun i : Fin 2 => ((if i = 0 then s₀ else s₁ : ℝ) : ℂ))) s₂) =
      Qval α t M (Matrix.diagonal (fun i : Fin 2 => ((if i = 0 then s₀ else s₁ : ℝ) : ℂ))) +
        c ^ α * s₂ ^ (1 - α) := by
  set S₂ := Matrix.diagonal (fun i : Fin 2 => ((if i = 0 then s₀ else s₁ : ℝ) : ℂ))
  dsimp only [Qval, CapelCostaRicoFixedTRenyi.matrixPower]
  have hS₂ : S₂ = 1 * Matrix.diagonal (fun i : Fin 2 => ((if i = 0 then s₀ else s₁ : ℝ) : ℂ)) *
      (1 : CapelCostaRicoFixedTRenyi.Mat 2).conjTranspose := by simp [S₂]
  have hB' : cfc (fun z : ℝ => (Real.sqrt z)⁻¹) S₂ * cfc (fun z : ℝ => z ^ t) M *
      cfc (fun z : ℝ => (Real.sqrt z)⁻¹) S₂ =
      V * Matrix.diagonal (fun i => (dB i : ℂ)) * V.conjTranspose := hB
  rw [cfc_embed3 1 (by simp) (by simp) hS₂ s₂ Real.sqrt,
    cfc_embed3 1 (by simp) (by simp) hS₂ s₂ (fun z => (Real.sqrt z)⁻¹),
    cfc_embed3 U hU hU' hM c (fun z => z ^ t),
    cfc_embed3 U hU hU' hM c (fun z => z ^ (α * (1 - t))),
    embed3_mul, embed3_mul, embed3_mul, embed3_mul,
    cfc_embed3 V hV hV' hB' _ (fun z => z ^ α),
    embed3_mul, embed3_trace]
  simp only [Complex.add_re, Complex.ofReal_re]
  congr 1
  have hsq : Real.sqrt s₂ * Real.sqrt s₂ = s₂ := Real.mul_self_sqrt (le_of_lt hs₂)
  have hinvsq : (Real.sqrt s₂)⁻¹ * c ^ t * (Real.sqrt s₂)⁻¹ = c ^ t * s₂ ^ (-1 : ℝ) := by
    have h1 : (Real.sqrt s₂)⁻¹ * (Real.sqrt s₂)⁻¹ = s₂⁻¹ := by rw [← mul_inv, hsq]
    calc (Real.sqrt s₂)⁻¹ * c ^ t * (Real.sqrt s₂)⁻¹
        = c ^ t * ((Real.sqrt s₂)⁻¹ * (Real.sqrt s₂)⁻¹) := by ring
      _ = c ^ t * s₂⁻¹ := by rw [h1]
      _ = c ^ t * s₂ ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
  rw [hinvsq, Real.mul_rpow (le_of_lt (Real.rpow_pos_of_pos hc _)) (le_of_lt (Real.rpow_pos_of_pos hs₂ _)),
    ← Real.rpow_mul (le_of_lt hc), ← Real.rpow_mul (le_of_lt hs₂)]
  calc Real.sqrt s₂ * c ^ (α * (1 - t)) * Real.sqrt s₂ * (c ^ (t * α) * s₂ ^ (-1 * α))
      = (c ^ (α * (1 - t)) * c ^ (t * α)) * ((Real.sqrt s₂ * Real.sqrt s₂) * s₂ ^ (-1 * α)) := by ring
    _ = c ^ (α * (1 - t) + t * α) * (s₂ ^ (1 : ℝ) * s₂ ^ (-1 * α)) := by
        rw [← Real.rpow_add hc, hsq, Real.rpow_one]
    _ = c ^ α * s₂ ^ (1 - α) := by
        rw [← Real.rpow_add hs₂]; ring_nf

noncomputable def Lval (α t : ℝ) (M : CapelCostaRicoFixedTRenyi.Mat 2) : ℝ :=
  ((CapelCostaRicoFixedTRenyi.matrixPower t M 0 0).re) ^ (α - 2) *
    (CapelCostaRicoFixedTRenyi.matrixPower (α - (α - 2) * t) M 0 0).re

lemma mat2_rpow_eq {a b d : ℝ} (ha : 0 < a) (hd : 0 < d) (hdet : 0 < a * d - b ^ 2) (p : ℝ) :
    ∃ (p₀₀ p₀₁ p₁₁ : ℝ), 0 < p₀₀ ∧ 0 < p₁₁ ∧ 0 < p₀₀ * p₁₁ - p₀₁ ^ 2 ∧
      CapelCostaRicoFixedTRenyi.matrixPower p (mat2 a b d) = mat2 p₀₀ p₀₁ p₁₁ := by
  by_cases hb : b = 0
  · refine ⟨a ^ p, 0, d ^ p, Real.rpow_pos_of_pos ha p, Real.rpow_pos_of_pos hd p,
      by simp [mul_pos (Real.rpow_pos_of_pos ha p) (Real.rpow_pos_of_pos hd p)], ?_⟩
    unfold CapelCostaRicoFixedTRenyi.matrixPower
    have hMd : mat2 a b d = Matrix.diagonal (fun i : Fin 2 => ((if i = 0 then a else d : ℝ) : ℂ)) := by
      ext i j; simp only [mat2, Matrix.of_apply, Matrix.diagonal_apply, hb]
      fin_cases i <;> fin_cases j <;> simp
    rw [hMd, cfc_diag_real]
    ext i j; simp only [mat2, Matrix.of_apply, Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j <;> simp
  · have hgen := mat2_diag_general a b d ha hd hdet (Or.inl hb)
    dsimp only at hgen
    obtain ⟨hU, hU', hm₁, hm₂, _, hc2, hs2, hMeq⟩ := hgen
    let Δ := Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)
    let m₁ := (a + d + Δ) / 2
    let m₂ := (a + d - Δ) / 2
    let u := (a - d + Δ) / 2
    let r := Real.sqrt (u * Δ)
    let c := u / r
    let s := b / r
    have hΔpos : 0 < Δ := Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_ne_zero hb])
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      rw [hc2, hs2]; field_simp; ring
    have hmp₁ : 0 < m₁ ^ p := Real.rpow_pos_of_pos hm₁ p
    have hmp₂ : 0 < m₂ ^ p := Real.rpow_pos_of_pos hm₂ p
    have hminpos : 0 < min (m₁ ^ p) (m₂ ^ p) := lt_min hmp₁ hmp₂
    refine ⟨m₁ ^ p * c ^ 2 + m₂ ^ p * s ^ 2, (m₁ ^ p - m₂ ^ p) * c * s,
      m₁ ^ p * s ^ 2 + m₂ ^ p * c ^ 2, ?_, ?_, ?_, ?_⟩
    · nlinarith [min_le_left (m₁ ^ p) (m₂ ^ p), min_le_right (m₁ ^ p) (m₂ ^ p),
        sq_nonneg c, sq_nonneg s, hcs]
    · nlinarith [min_le_left (m₁ ^ p) (m₂ ^ p), min_le_right (m₁ ^ p) (m₂ ^ p),
        sq_nonneg c, sq_nonneg s, hcs]
    · have hdetp : (m₁ ^ p * c ^ 2 + m₂ ^ p * s ^ 2) * (m₁ ^ p * s ^ 2 + m₂ ^ p * c ^ 2) -
          ((m₁ ^ p - m₂ ^ p) * c * s) ^ 2 = m₁ ^ p * m₂ ^ p * (c ^ 2 + s ^ 2) ^ 2 := by ring
      rw [hdetp, hcs, one_pow, mul_one]
      exact mul_pos hmp₁ hmp₂
    · unfold CapelCostaRicoFixedTRenyi.matrixPower
      rw [hMeq, cfc_conj_diag (rot2 c s) hU hU']
      have hcast3 : (fun i : Fin 2 => (((if i = 0 then m₁ else m₂) ^ p : ℝ) : ℂ)) =
          (fun i : Fin 2 => (if i = 0 then ((m₁ ^ p : ℝ) : ℂ) else ((m₂ ^ p : ℝ) : ℂ))) := by
        ext i; split_ifs <;> rfl
      rw [hcast3, rot2_conj_diag]

lemma tendsto_scaled_Qval_mat2 {a b d α t : ℝ} (ha : 0 < a) (hd : 0 < d) (hdet : 0 < a * d - b ^ 2)
    (hα : 2 < α) :
    Filter.Tendsto
      (fun s₀ : ℝ => s₀ ^ (α - 1) *
        Qval α t (mat2 a b d)
          (Matrix.diagonal (fun i : Fin 2 => ((if i = 0 then s₀ else (1 - s₀) / 2 : ℝ) : ℂ))))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Lval α t (mat2 a b d))) := by
  obtain ⟨U, l₁, l₂, hU, hU', hl₁, hl₂, hM⟩ := mat2_diag_pos a b d ha hd hdet
  obtain ⟨p₀₀, p₀₁, p₁₁, hp₀₀, hp₁₁, hpdet, hP⟩ := mat2_rpow_eq ha hd hdet t
  obtain ⟨w₀₀, w₀₁, w₁₁, hw₀₀, hw₁₁, hwdet, hW⟩ := mat2_rpow_eq ha hd hdet (α * (1 - t))
  have hPW : CapelCostaRicoFixedTRenyi.matrixPower t (mat2 a b d) *
      CapelCostaRicoFixedTRenyi.matrixPower (α * (1 - t)) (mat2 a b d) *
      CapelCostaRicoFixedTRenyi.matrixPower t (mat2 a b d) =
      CapelCostaRicoFixedTRenyi.matrixPower (α - (α - 2) * t) (mat2 a b d) := by
    unfold CapelCostaRicoFixedTRenyi.matrixPower
    rw [hM, cfc_conj_diag U hU hU', cfc_conj_diag U hU hU', cfc_conj_diag U hU hU']
    have hmul : ∀ D₁ D₂ D₃ : CapelCostaRicoFixedTRenyi.Mat 2,
        (U * D₁ * U.conjTranspose) * (U * D₂ * U.conjTranspose) * (U * D₃ * U.conjTranspose) =
        U * (D₁ * D₂ * D₃) * U.conjTranspose := by
      intro D₁ D₂ D₃
      calc (U * D₁ * U.conjTranspose) * (U * D₂ * U.conjTranspose) * (U * D₃ * U.conjTranspose)
          = U * (D₁ * (U.conjTranspose * U) * D₂ * (U.conjTranspose * U) * D₃) * U.conjTranspose := by
            simp [Matrix.mul_assoc]
        _ = U * (D₁ * D₂ * D₃) * U.conjTranspose := by rw [hU', Matrix.mul_one, Matrix.mul_one]
    rw [hmul, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq]
      norm_cast
      have hli : 0 < (if i = 0 then l₁ else l₂ : ℝ) := by split_ifs <;> assumption
      rw [← Real.rpow_add hli, ← Real.rpow_add hli]
      congr 1
      ring
    · simp [hij]
  have hLval : Lval α t (mat2 a b d) =
      p₀₀ ^ (α - 2) * (w₀₀ * p₀₀ ^ 2 + 2 * w₀₁ * p₀₀ * p₀₁ + w₁₁ * p₀₁ ^ 2) := by
    unfold Lval
    rw [← hPW, hP, hW]
    have h00 : (mat2 p₀₀ p₀₁ p₁₁ 0 0).re = p₀₀ := by simp [mat2]
    have hprod00 : ((mat2 p₀₀ p₀₁ p₁₁ * mat2 w₀₀ w₀₁ w₁₁ * mat2 p₀₀ p₀₁ p₁₁) 0 0).re =
        w₀₀ * p₀₀ ^ 2 + 2 * w₀₁ * p₀₀ * p₀₁ + w₁₁ * p₀₁ ^ 2 := by
      simp only [Matrix.mul_apply, mat2, Matrix.of_apply, Fin.sum_univ_two]
      norm_cast
      ring
    rw [h00, hprod00]
  let eps : ℝ → ℝ := fun s₀ => Real.sqrt (s₀ / ((1 - s₀) / 2))
  let Δf : ℝ → ℝ := fun s₀ => Real.sqrt ((p₀₀ - eps s₀ ^ 2 * p₁₁) ^ 2 + 4 * (eps s₀ * p₀₁) ^ 2)
  let m1f : ℝ → ℝ := fun s₀ => (p₀₀ + eps s₀ ^ 2 * p₁₁ + Δf s₀) / 2
  let m2div : ℝ → ℝ := fun s₀ => (p₀₀ * p₁₁ - p₀₁ ^ 2) / m1f s₀
  let uf : ℝ → ℝ := fun s₀ => (p₀₀ - eps s₀ ^ 2 * p₁₁ + Δf s₀) / 2
  let rf : ℝ → ℝ := fun s₀ => Real.sqrt (uf s₀ * Δf s₀)
  let cf : ℝ → ℝ := fun s₀ => uf s₀ / rf s₀
  let sdiv : ℝ → ℝ := fun s₀ => p₀₁ / rf s₀
  let g : ℝ → ℝ := fun s₀ =>
    m1f s₀ ^ α * (w₀₀ * cf s₀ ^ 2 + 2 * w₀₁ * cf s₀ * sdiv s₀ + w₁₁ * sdiv s₀ ^ 2) +
    (m2div s₀ ^ α * (eps s₀ ^ 2) ^ (α - 1)) *
      (w₀₀ * (eps s₀ ^ 2 * sdiv s₀) ^ 2 - 2 * w₀₁ * eps s₀ * cf s₀ * (eps s₀ * sdiv s₀) + w₁₁ * cf s₀ ^ 2)
  have hev : (fun s₀ : ℝ => s₀ ^ (α - 1) *
      Qval α t (mat2 a b d)
        (Matrix.diagonal (fun i : Fin 2 => ((if i = 0 then s₀ else (1 - s₀) / 2 : ℝ) : ℂ))))
      =ᶠ[nhdsWithin 0 (Set.Ioi 0)] g := by
    have hδ : 0 < min (1 / 2) (p₀₀ / (2 * p₀₀ + 4 * p₁₁)) := by positivity
    filter_upwards [Ioo_mem_nhdsGT hδ] with s₀ hs₀
    have hs₀pos : 0 < s₀ := hs₀.1
    have hs₀lt1 : s₀ < 1 / 2 := lt_of_lt_of_le hs₀.2 (min_le_left _ _)
    have hs₁pos : 0 < (1 - s₀) / 2 := by linarith
    have heps_pos : 0 < eps s₀ := Real.sqrt_pos.mpr (div_pos hs₀pos hs₁pos)
    have heps_sq : eps s₀ ^ 2 = s₀ / ((1 - s₀) / 2) := Real.sq_sqrt (le_of_lt (div_pos hs₀pos hs₁pos))
    have hgt : eps s₀ ^ 2 * p₁₁ < p₀₀ := by
      have hs₀small : s₀ < p₀₀ / (2 * p₀₀ + 4 * p₁₁) := lt_of_lt_of_le hs₀.2 (min_le_right _ _)
      rw [heps_sq, div_mul_eq_mul_div, div_lt_iff₀ hs₁pos]
      have h1 : s₀ * (2 * p₀₀ + 4 * p₁₁) < p₀₀ := (lt_div_iff₀ (by positivity)).mp hs₀small
      nlinarith
    have hB_det : 0 < p₀₀ * (eps s₀ ^ 2 * p₁₁) - (eps s₀ * p₀₁) ^ 2 := by
      have : p₀₀ * (eps s₀ ^ 2 * p₁₁) - (eps s₀ * p₀₁) ^ 2 = eps s₀ ^ 2 * (p₀₀ * p₁₁ - p₀₁ ^ 2) := by ring
      rw [this]
      exact mul_pos (sq_pos_of_pos heps_pos) hpdet
    have hdiagB := mat2_diag_general p₀₀ (eps s₀ * p₀₁) (eps s₀ ^ 2 * p₁₁) hp₀₀
      (mul_pos (sq_pos_of_pos heps_pos) hp₁₁) hB_det (Or.inr hgt)
    dsimp only at hdiagB
    obtain ⟨hUB, hUB', hm1pos, hm2pos, hm1m2, _, _, hBeq⟩ := hdiagB
    set S := Matrix.diagonal (fun i : Fin 2 => ((if i = 0 then s₀ else (1 - s₀) / 2 : ℝ) : ℂ))
    have hsqS : cfc Real.sqrt S = Matrix.diagonal (fun i : Fin 2 =>
        ((if i = 0 then Real.sqrt s₀ else Real.sqrt ((1 - s₀) / 2) : ℝ) : ℂ)) := by
      rw [cfc_diag_real]
      congr 1; ext i; split_ifs <;> rfl
    have hinvS : cfc (fun z : ℝ => (Real.sqrt z)⁻¹) S = Matrix.diagonal (fun i : Fin 2 =>
        ((if i = 0 then (Real.sqrt s₀)⁻¹ else (Real.sqrt ((1 - s₀) / 2))⁻¹ : ℝ) : ℂ)) := by
      rw [cfc_diag_real]
      congr 1; ext i; split_ifs <;> rfl
    have hBform : cfc (fun z : ℝ => (Real.sqrt z)⁻¹) S *
        CapelCostaRicoFixedTRenyi.matrixPower t (mat2 a b d) *
        cfc (fun z : ℝ => (Real.sqrt z)⁻¹) S =
        ((s₀⁻¹ : ℝ) : ℂ) • mat2 p₀₀ (eps s₀ * p₀₁) (eps s₀ ^ 2 * p₁₁) := by
      rw [hinvS, hP]
      ext i j
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul,
        mat2, Matrix.of_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;>
        simp [-Real.sqrt_div, -Real.sqrt_div', Fin.isValue] <;>
        norm_cast
      · rw [show (Real.sqrt s₀)⁻¹ * p₀₀ * (Real.sqrt s₀)⁻¹ = p₀₀ * ((Real.sqrt s₀)⁻¹ * (Real.sqrt s₀)⁻¹) by ring,
          ← mul_inv, Real.mul_self_sqrt (le_of_lt hs₀pos)]; ring
      · rw [show eps s₀ = Real.sqrt s₀ / Real.sqrt ((1 - s₀) / 2) from Real.sqrt_div (le_of_lt hs₀pos) _]
        have hsq0 : Real.sqrt s₀ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs₀pos)
        have hsq1 : Real.sqrt ((1 - s₀) / 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs₁pos)
        have hs0ne : s₀ ≠ 0 := ne_of_gt hs₀pos
        field_simp
        rw [Real.sq_sqrt (le_of_lt hs₀pos)]; ring
      · rw [show eps s₀ = Real.sqrt s₀ / Real.sqrt ((1 - s₀) / 2) from Real.sqrt_div (le_of_lt hs₀pos) _]
        have hsq0 : Real.sqrt s₀ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs₀pos)
        have hsq1 : Real.sqrt ((1 - s₀) / 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs₁pos)
        have hs0ne : s₀ ≠ 0 := ne_of_gt hs₀pos
        field_simp
        rw [Real.sq_sqrt (le_of_lt hs₀pos)]; ring
      · rw [heps_sq]
        have hsq1 : (Real.sqrt ((1 - s₀) / 2))⁻¹ * (Real.sqrt ((1 - s₀) / 2))⁻¹ = ((1 - s₀) / 2)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hs₁pos)]
        have hs0ne : s₀ ≠ 0 := ne_of_gt hs₀pos
        have hs1ne : (1 - s₀) / 2 ≠ 0 := ne_of_gt hs₁pos
        calc (Real.sqrt ((1 - s₀) / 2))⁻¹ * p₁₁ * (Real.sqrt ((1 - s₀) / 2))⁻¹
            = p₁₁ * ((Real.sqrt ((1 - s₀) / 2))⁻¹ * (Real.sqrt ((1 - s₀) / 2))⁻¹) := by ring
          _ = p₁₁ * ((1 - s₀) / 2)⁻¹ := by rw [hsq1]
          _ = s₀⁻¹ * (s₀ / ((1 - s₀) / 2) * p₁₁) := by field_simp
    dsimp only [Qval]
    rw [hBform, hW, hsqS]
    let m1 := m1f s₀
    let m2 := (p₀₀ + eps s₀ ^ 2 * p₁₁ - Δf s₀) / 2
    let cB := cf s₀
    let sB := eps s₀ * p₀₁ / rf s₀
    have hBpow : CapelCostaRicoFixedTRenyi.matrixPower α
        (((s₀⁻¹ : ℝ) : ℂ) • mat2 p₀₀ (eps s₀ * p₀₁) (eps s₀ ^ 2 * p₁₁)) =
        (((s₀⁻¹ ^ α : ℝ) : ℂ)) •
          mat2 (m1 ^ α * cB ^ 2 + m2 ^ α * sB ^ 2)
               ((m1 ^ α - m2 ^ α) * cB * sB)
               (m1 ^ α * sB ^ 2 + m2 ^ α * cB ^ 2) := by
      rw [cfc_rpow_smul (rot2 cB sB) hUB hUB' hBeq
        (fun i => by split_ifs; exact hm1pos; exact hm2pos)
        (inv_pos.mpr hs₀pos) α]
      congr 1
      unfold CapelCostaRicoFixedTRenyi.matrixPower
      rw [hBeq, cfc_conj_diag (rot2 cB sB) hUB hUB']
      have hcast : (fun i : Fin 2 => (((if i = 0 then m1 else m2) ^ α : ℝ) : ℂ)) =
          (fun i : Fin 2 => (if i = 0 then ((m1 ^ α : ℝ) : ℂ) else ((m2 ^ α : ℝ) : ℂ))) := by
        ext i; split_ifs <;> rfl
      rw [hcast, rot2_conj_diag]
    rw [hBpow, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hpow_cancel : s₀ ^ (α - 1) * (s₀⁻¹) ^ α = s₀⁻¹ := by
      rw [Real.inv_rpow (le_of_lt hs₀pos), ← Real.rpow_neg (le_of_lt hs₀pos),
        ← Real.rpow_add hs₀pos]
      have : α - 1 + -α = -1 := by ring
      rw [this, Real.rpow_neg_one]
    rw [← mul_assoc, hpow_cancel]
    have htr : (Matrix.trace
        (Matrix.diagonal (fun i : Fin 2 => ((if i = 0 then Real.sqrt s₀ else Real.sqrt ((1 - s₀) / 2) : ℝ) : ℂ)) *
          mat2 w₀₀ w₀₁ w₁₁ *
          Matrix.diagonal (fun i : Fin 2 => ((if i = 0 then Real.sqrt s₀ else Real.sqrt ((1 - s₀) / 2) : ℝ) : ℂ)) *
          mat2 (m1 ^ α * cB ^ 2 + m2 ^ α * sB ^ 2) ((m1 ^ α - m2 ^ α) * cB * sB)
            (m1 ^ α * sB ^ 2 + m2 ^ α * cB ^ 2))).re =
        s₀ * (w₀₀ * (m1 ^ α * cB ^ 2 + m2 ^ α * sB ^ 2)) +
        2 * Real.sqrt s₀ * Real.sqrt ((1 - s₀) / 2) * (w₀₁ * ((m1 ^ α - m2 ^ α) * cB * sB)) +
        ((1 - s₀) / 2) * (w₁₁ * (m1 ^ α * sB ^ 2 + m2 ^ α * cB ^ 2)) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        mat2, Matrix.of_apply, Fin.sum_univ_two]
      simp only [↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero, mul_zero, zero_mul, add_zero,
        zero_add]
      norm_cast
      have hsq0 : Real.sqrt s₀ * Real.sqrt s₀ = s₀ := Real.mul_self_sqrt (le_of_lt hs₀pos)
      have hsq1 : Real.sqrt ((1 - s₀) / 2) * Real.sqrt ((1 - s₀) / 2) = (1 - s₀) / 2 :=
        Real.mul_self_sqrt (le_of_lt hs₁pos)
      calc Real.sqrt s₀ * w₀₀ * Real.sqrt s₀ * (m1 ^ α * cB ^ 2 + m2 ^ α * sB ^ 2) +
            Real.sqrt s₀ * w₀₁ * Real.sqrt ((1 - s₀) / 2) * ((m1 ^ α - m2 ^ α) * cB * sB) +
            (Real.sqrt ((1 - s₀) / 2) * w₀₁ * Real.sqrt s₀ * ((m1 ^ α - m2 ^ α) * cB * sB) +
            Real.sqrt ((1 - s₀) / 2) * w₁₁ * Real.sqrt ((1 - s₀) / 2) * (m1 ^ α * sB ^ 2 + m2 ^ α * cB ^ 2))
          = (Real.sqrt s₀ * Real.sqrt s₀) * (w₀₀ * (m1 ^ α * cB ^ 2 + m2 ^ α * sB ^ 2)) +
            2 * Real.sqrt s₀ * Real.sqrt ((1 - s₀) / 2) * (w₀₁ * ((m1 ^ α - m2 ^ α) * cB * sB)) +
            (Real.sqrt ((1 - s₀) / 2) * Real.sqrt ((1 - s₀) / 2)) *
              (w₁₁ * (m1 ^ α * sB ^ 2 + m2 ^ α * cB ^ 2)) := by ring
        _ = _ := by rw [hsq0, hsq1]
    rw [htr]
    have hsB_eq : sB = eps s₀ * sdiv s₀ := by dsimp [sB, sdiv]; ring
    have hm2_eq : m2 = eps s₀ ^ 2 * m2div s₀ := by
      dsimp [m2div]
      have hm1ne : m1 ≠ 0 := ne_of_gt hm1pos
      rw [mul_div_assoc', eq_div_iff hm1ne]
      have hprod : m2 * m1 = p₀₀ * (eps s₀ ^ 2 * p₁₁) - (eps s₀ * p₀₁) ^ 2 := by
        rw [mul_comm]; exact hm1m2
      linarith [hprod, show p₀₀ * (eps s₀ ^ 2 * p₁₁) - (eps s₀ * p₀₁) ^ 2 =
        eps s₀ ^ 2 * (p₀₀ * p₁₁ - p₀₁ ^ 2) by ring]
    have hm2_pow : m2 ^ α / eps s₀ ^ 2 = m2div s₀ ^ α * (eps s₀ ^ 2) ^ (α - 1) := by
      rw [hm2_eq, Real.mul_rpow (le_of_lt (sq_pos_of_pos heps_pos))
        (le_of_lt (div_pos hpdet hm1pos)), mul_div_right_comm]
      have hdiv : (eps s₀ ^ 2) ^ α / eps s₀ ^ 2 = (eps s₀ ^ 2) ^ (α - 1) := by
        rw [Real.rpow_sub (sq_pos_of_pos heps_pos), Real.rpow_one]
      rw [hdiv, mul_comm]
    have hsqrt_ratio : s₀⁻¹ * (Real.sqrt s₀ * Real.sqrt ((1 - s₀) / 2)) = (eps s₀)⁻¹ := by
      rw [show eps s₀ = Real.sqrt s₀ / Real.sqrt ((1 - s₀) / 2) from Real.sqrt_div (le_of_lt hs₀pos) _]
      have hsq0 : Real.sqrt s₀ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs₀pos)
      have hsq1 : Real.sqrt ((1 - s₀) / 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs₁pos)
      have hs0ne : s₀ ≠ 0 := ne_of_gt hs₀pos
      field_simp
      rw [Real.sq_sqrt (le_of_lt hs₀pos)]
    have hs1_ratio : s₀⁻¹ * ((1 - s₀) / 2) = (eps s₀ ^ 2)⁻¹ := by
      rw [heps_sq]
      have hs0ne : s₀ ≠ 0 := ne_of_gt hs₀pos
      have hs1ne : (1 - s₀) / 2 ≠ 0 := ne_of_gt hs₁pos
      field_simp
    have heps_ne : eps s₀ ≠ 0 := ne_of_gt heps_pos
    have hs0_ne : s₀ ≠ 0 := ne_of_gt hs₀pos
    dsimp only [g]
    rw [← hm2_pow, hsB_eq]
    calc s₀⁻¹ * (s₀ * (w₀₀ * (m1 ^ α * cB ^ 2 + m2 ^ α * (eps s₀ * sdiv s₀) ^ 2)) +
          2 * Real.sqrt s₀ * Real.sqrt ((1 - s₀) / 2) *
            (w₀₁ * ((m1 ^ α - m2 ^ α) * cB * (eps s₀ * sdiv s₀))) +
          (1 - s₀) / 2 * (w₁₁ * (m1 ^ α * (eps s₀ * sdiv s₀) ^ 2 + m2 ^ α * cB ^ 2)))
        = (s₀⁻¹ * s₀) * (w₀₀ * (m1 ^ α * cB ^ 2 + m2 ^ α * (eps s₀ * sdiv s₀) ^ 2)) +
          2 * (s₀⁻¹ * (Real.sqrt s₀ * Real.sqrt ((1 - s₀) / 2))) *
            (w₀₁ * ((m1 ^ α - m2 ^ α) * cB * (eps s₀ * sdiv s₀))) +
          (s₀⁻¹ * ((1 - s₀) / 2)) *
            (w₁₁ * (m1 ^ α * (eps s₀ * sdiv s₀) ^ 2 + m2 ^ α * cB ^ 2)) := by ring
      _ = 1 * (w₀₀ * (m1 ^ α * cB ^ 2 + m2 ^ α * (eps s₀ * sdiv s₀) ^ 2)) +
          2 * (eps s₀)⁻¹ * (w₀₁ * ((m1 ^ α - m2 ^ α) * cB * (eps s₀ * sdiv s₀))) +
          (eps s₀ ^ 2)⁻¹ * (w₁₁ * (m1 ^ α * (eps s₀ * sdiv s₀) ^ 2 + m2 ^ α * cB ^ 2)) := by
            rw [inv_mul_cancel₀ hs0_ne, hsqrt_ratio, hs1_ratio]
      _ = m1 ^ α * (w₀₀ * cB ^ 2 + 2 * w₀₁ * cB * sdiv s₀ + w₁₁ * sdiv s₀ ^ 2) +
          m2 ^ α / eps s₀ ^ 2 *
            (w₀₀ * (eps s₀ ^ 2 * sdiv s₀) ^ 2 - 2 * w₀₁ * eps s₀ * cB * (eps s₀ * sdiv s₀) +
              w₁₁ * cB ^ 2) := by
            have heps_ne : eps s₀ ≠ 0 := ne_of_gt heps_pos
            field_simp [heps_ne]; ring
  rw [Filter.tendsto_congr' hev, hLval]
  have hid : Filter.Tendsto (fun s₀ : ℝ => s₀) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
  have heps0 : Filter.Tendsto eps (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hden : Filter.Tendsto (fun s₀ : ℝ => (1 - s₀) / 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 2)) := by
      have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hid).div_const 2
      rw [sub_zero] at h1
      exact h1
    have hdiv : Filter.Tendsto (fun s₀ : ℝ => s₀ / ((1 - s₀) / 2)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h1 := hid.div hden (by norm_num : (1 / 2 : ℝ) ≠ 0)
      rw [zero_div] at h1
      exact h1
    have hsq := (Real.continuous_sqrt.tendsto 0).comp hdiv
    rw [Real.sqrt_zero] at hsq
    exact hsq
  have heps2 : Filter.Tendsto (fun s₀ => eps s₀ ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h1 := heps0.pow 2
    rw [zero_pow (by norm_num)] at h1
    exact h1
  have hΔ : Filter.Tendsto Δf (nhdsWithin 0 (Set.Ioi 0)) (nhds p₀₀) := by
    have hinner : Filter.Tendsto (fun s₀ => (p₀₀ - eps s₀ ^ 2 * p₁₁) ^ 2 + 4 * (eps s₀ * p₀₁) ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (p₀₀ ^ 2)) := by
      have h1 := (((tendsto_const_nhds (x := p₀₀)).sub (heps2.mul_const p₁₁)).pow 2).add
        (((heps0.mul_const p₀₁).pow 2).const_mul 4)
      have heq : (p₀₀ - 0 * p₁₁) ^ 2 + 4 * (0 * p₀₁) ^ 2 = p₀₀ ^ 2 := by ring
      rw [heq] at h1
      exact h1
    have hsq := (Real.continuous_sqrt.tendsto (p₀₀ ^ 2)).comp hinner
    rw [Real.sqrt_sq (le_of_lt hp₀₀)] at hsq
    exact hsq
  have hm1 : Filter.Tendsto m1f (nhdsWithin 0 (Set.Ioi 0)) (nhds p₀₀) := by
    have h1 := (((tendsto_const_nhds (x := p₀₀)).add (heps2.mul_const p₁₁)).add hΔ).div_const 2
    rw [show (p₀₀ + 0 * p₁₁ + p₀₀) / 2 = p₀₀ by ring] at h1
    exact h1
  have hu : Filter.Tendsto uf (nhdsWithin 0 (Set.Ioi 0)) (nhds p₀₀) := by
    have h1 := (((tendsto_const_nhds (x := p₀₀)).sub (heps2.mul_const p₁₁)).add hΔ).div_const 2
    rw [show (p₀₀ - 0 * p₁₁ + p₀₀) / 2 = p₀₀ by ring] at h1
    exact h1
  have hr : Filter.Tendsto rf (nhdsWithin 0 (Set.Ioi 0)) (nhds p₀₀) := by
    have h1 := (Real.continuous_sqrt.tendsto (p₀₀ * p₀₀)).comp (hu.mul hΔ)
    rw [Real.sqrt_mul_self (le_of_lt hp₀₀)] at h1
    exact h1
  have hc : Filter.Tendsto cf (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have h1 := hu.div hr (ne_of_gt hp₀₀)
    rw [div_self (ne_of_gt hp₀₀)] at h1
    exact h1
  have hsdiv : Filter.Tendsto sdiv (nhdsWithin 0 (Set.Ioi 0)) (nhds (p₀₁ / p₀₀)) :=
    (tendsto_const_nhds (x := p₀₁)).div hr (ne_of_gt hp₀₀)
  have hm2div : Filter.Tendsto m2div (nhdsWithin 0 (Set.Ioi 0)) (nhds ((p₀₀ * p₁₁ - p₀₁ ^ 2) / p₀₀)) :=
    (tendsto_const_nhds (x := p₀₀ * p₁₁ - p₀₁ ^ 2)).div hm1 (ne_of_gt hp₀₀)
  have hm1α : Filter.Tendsto (fun s₀ => m1f s₀ ^ α) (nhdsWithin 0 (Set.Ioi 0)) (nhds (p₀₀ ^ α)) :=
    hm1.rpow_const (Or.inl (ne_of_gt hp₀₀))
  have hm2α : Filter.Tendsto (fun s₀ => m2div s₀ ^ α) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (((p₀₀ * p₁₁ - p₀₁ ^ 2) / p₀₀) ^ α)) :=
    hm2div.rpow_const (Or.inl (ne_of_gt (div_pos hpdet hp₀₀)))
  have hepsα : Filter.Tendsto (fun s₀ => (eps s₀ ^ 2) ^ (α - 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h1 := heps2.rpow_const (p := α - 1) (Or.inr (by linarith))
    rw [Real.zero_rpow (by linarith : α - 1 ≠ 0)] at h1
    exact h1
  have hterm1 : Filter.Tendsto
      (fun s₀ => m1f s₀ ^ α * (w₀₀ * cf s₀ ^ 2 + 2 * w₀₁ * cf s₀ * sdiv s₀ + w₁₁ * sdiv s₀ ^ 2))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (p₀₀ ^ α * (w₀₀ * 1 ^ 2 + 2 * w₀₁ * 1 * (p₀₁ / p₀₀) + w₁₁ * (p₀₁ / p₀₀) ^ 2))) :=
    hm1α.mul ((((hc.pow 2).const_mul w₀₀).add ((hc.const_mul (2 * w₀₁)).mul hsdiv)).add
      ((hsdiv.pow 2).const_mul w₁₁))
  have hterm2 : Filter.Tendsto
      (fun s₀ => (m2div s₀ ^ α * (eps s₀ ^ 2) ^ (α - 1)) *
        (w₀₀ * (eps s₀ ^ 2 * sdiv s₀) ^ 2 - 2 * w₀₁ * eps s₀ * cf s₀ * (eps s₀ * sdiv s₀) +
          w₁₁ * cf s₀ ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hmul0 : Filter.Tendsto (fun s₀ => m2div s₀ ^ α * (eps s₀ ^ 2) ^ (α - 1))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h1 := hm2α.mul hepsα
      rw [mul_zero] at h1
      exact h1
    have hfac := (((((heps2.mul hsdiv).pow 2).const_mul w₀₀).sub
      (((heps0.const_mul (2 * w₀₁)).mul hc).mul (heps0.mul hsdiv))).add
      ((hc.pow 2).const_mul w₁₁))
    have h1 := hmul0.mul hfac
    rw [zero_mul] at h1
    exact h1
  have hsum := hterm1.add hterm2
  have hlim_eq : p₀₀ ^ α * (w₀₀ * 1 ^ 2 + 2 * w₀₁ * 1 * (p₀₁ / p₀₀) + w₁₁ * (p₀₁ / p₀₀) ^ 2) + 0 =
      p₀₀ ^ (α - 2) * (w₀₀ * p₀₀ ^ 2 + 2 * w₀₁ * p₀₀ * p₀₁ + w₁₁ * p₀₁ ^ 2) := by
    rw [add_zero]
    have hp2 : p₀₀ ^ α = p₀₀ ^ (α - 2) * p₀₀ ^ 2 := by
      rw [← Real.rpow_natCast p₀₀ 2, ← Real.rpow_add hp₀₀]
      norm_num
    rw [hp2]
    have hp0ne : p₀₀ ≠ 0 := ne_of_gt hp₀₀
    field_simp
  rw [hlim_eq] at hsum
  exact hsum

lemma Lval_smul {a b d α t r : ℝ} (ha : 0 < a) (hd : 0 < d) (hdet : 0 < a * d - b ^ 2) (hr : 0 < r) :
    Lval α t ((r : ℂ) • mat2 a b d) = r ^ α * Lval α t (mat2 a b d) := by
  obtain ⟨U, l₁, l₂, hU, hU', hl₁, hl₂, hM⟩ := mat2_diag_pos a b d ha hd hdet
  unfold Lval
  rw [cfc_rpow_smul U hU hU' hM (fun i => by split_ifs; exact hl₁; exact hl₂) hr t,
    cfc_rpow_smul U hU hU' hM (fun i => by split_ifs; exact hl₁; exact hl₂) hr (α - (α - 2) * t)]
  obtain ⟨p₀₀, p₀₁, p₁₁, hp₀₀, _, _, hP⟩ := mat2_rpow_eq ha hd hdet t
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  rw [hP]
  have hp00_pos : 0 < (mat2 p₀₀ p₀₁ p₁₁ 0 0).re := by simp [mat2, hp₀₀]
  rw [Real.mul_rpow (le_of_lt (Real.rpow_pos_of_pos hr t)) (le_of_lt hp00_pos),
    ← Real.rpow_mul (le_of_lt hr)]
  calc r ^ (t * (α - 2)) * (mat2 p₀₀ p₀₁ p₁₁ 0 0).re ^ (α - 2) *
        (r ^ (α - (α - 2) * t) * (CapelCostaRicoFixedTRenyi.matrixPower (α - (α - 2) * t) (mat2 a b d) 0 0).re)
      = (r ^ (t * (α - 2)) * r ^ (α - (α - 2) * t)) *
        ((mat2 p₀₀ p₀₁ p₁₁ 0 0).re ^ (α - 2) *
          (CapelCostaRicoFixedTRenyi.matrixPower (α - (α - 2) * t) (mat2 a b d) 0 0).re) := by ring
    _ = r ^ (t * (α - 2) + (α - (α - 2) * t)) * _ := by rw [← Real.rpow_add hr]
    _ = r ^ α * _ := by congr 2; ring

lemma exists_Lval_violation_lt {α t : ℝ} (hα : 2 < α) (ht0 : 0 ≤ t) (ht : t < 1) :
    ∃ (a₀ b₀ d₀ a₁ b₁ d₁ : ℝ),
      0 < a₀ ∧ 0 < d₀ ∧ 0 < a₀ * d₀ - b₀ ^ 2 ∧
      0 < a₁ ∧ 0 < d₁ ∧ 0 < a₁ * d₁ - b₁ ^ 2 ∧
      (1 / 2 : ℝ) * (Lval α t (mat2 a₀ b₀ d₀) + Lval α t (mat2 a₁ b₁ d₁)) <
        Lval α t (mat2 ((a₀ + a₁) / 2) ((b₀ + b₁) / 2) ((d₀ + d₁) / 2)) := by
    let q := α - (α - 2) * t
    have hq : 2 < q := by dsimp [q]; nlinarith
    let C₁ := Lval α t (mat2 2 1 2)
    have hgrow : ∃ R : ℝ, 10 ≤ R ∧
        (1 / 2 : ℝ) * (1 + C₁) < (1 / 2 : ℝ) ^ (α - 2) * ((R / 2) ^ q / (2 * (R + 5) ^ 2)) := by
      have hq2 : 0 < q - 2 := by linarith
      let K := max 1 (8 * (2 : ℝ) ^ q * ((1 / 2 : ℝ) * (1 + C₁) / (1 / 2 : ℝ) ^ (α - 2) + 1))
      have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      refine ⟨max 10 (K ^ (q - 2)⁻¹ + 1), le_max_left _ _, ?_⟩
      let R := max 10 (K ^ (q - 2)⁻¹ + 1)
      have hR10 : 10 ≤ R := le_max_left _ _
      have hRpos : 0 < R := by linarith
      have hRK : K ^ (q - 2)⁻¹ < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hRpow : K < R ^ (q - 2) := by
        have h1 : (K ^ (q - 2)⁻¹) ^ (q - 2) < R ^ (q - 2) :=
          Real.rpow_lt_rpow (le_of_lt (Real.rpow_pos_of_pos hKpos _)) hRK hq2
        rw [← Real.rpow_mul (le_of_lt hKpos), inv_mul_cancel₀ (ne_of_gt hq2), Real.rpow_one] at h1
        exact h1
      have hR5 : (R + 5) ^ 2 ≤ 4 * R ^ 2 := by nlinarith
      have hfrac : R ^ (q - 2) / (8 * (2 : ℝ) ^ q) ≤ (R / 2) ^ q / (2 * (R + 5) ^ 2) := by
        rw [Real.div_rpow (le_of_lt hRpos) (by positivity)]
        have hR2 : R ^ q = R ^ (q - 2) * R ^ 2 := by
          rw [← Real.rpow_natCast R 2, ← Real.rpow_add hRpos]; norm_num
        rw [hR2, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have hfac : 2 * (R + 5) ^ 2 ≤ 8 * R ^ 2 := by linarith
        have hpos : 0 ≤ R ^ (q - 2) * (2 : ℝ) ^ q := by positivity
        have hmul := mul_le_mul_of_nonneg_left hfac hpos
        linarith
      have hKbound : (1 / 2 : ℝ) * (1 + C₁) / (1 / 2 : ℝ) ^ (α - 2) < K / (8 * (2 : ℝ) ^ q) := by
        have hle : 8 * (2 : ℝ) ^ q * ((1 / 2 : ℝ) * (1 + C₁) / (1 / 2 : ℝ) ^ (α - 2) + 1) ≤ K :=
          le_max_right _ _
        rw [lt_div_iff₀ (by positivity)]
        nlinarith [Real.rpow_pos_of_pos (show (0 : ℝ) < 2 by norm_num) q]
      have hhalfpos : 0 < (1 / 2 : ℝ) ^ (α - 2) := by positivity
      have hstep : (1 / 2 : ℝ) * (1 + C₁) / (1 / 2 : ℝ) ^ (α - 2) <
          (R / 2) ^ q / (2 * (R + 5) ^ 2) := by
        have hstep1 : K / (8 * (2 : ℝ) ^ q) < R ^ (q - 2) / (8 * (2 : ℝ) ^ q) :=
          div_lt_div_of_pos_right hRpow (by positivity)
        linarith
      have hmul := (div_lt_iff₀ hhalfpos).mp hstep
      linarith
    obtain ⟨R, hR10, hRineq⟩ := hgrow
    refine ⟨1, 0, R, 2, 1, 2, by norm_num, by linarith, by nlinarith,
      by norm_num, by norm_num, by norm_num, ?_⟩
    have hL0 : Lval α t (mat2 1 0 R) = 1 := by
      unfold Lval CapelCostaRicoFixedTRenyi.matrixPower
      have hdiag : mat2 1 0 R = Matrix.diagonal (fun i : Fin 2 => ((if i = 0 then (1 : ℝ) else R : ℝ) : ℂ)) := by
        ext i j; simp only [mat2, Matrix.of_apply, Matrix.diagonal_apply]
        fin_cases i <;> fin_cases j <;> simp
      rw [hdiag, cfc_diag_real, cfc_diag_real]
      simp
    rw [hL0]
    have hmid_eq : mat2 ((1 + 2) / 2) ((0 + 1) / 2) ((R + 2) / 2) = mat2 (3 / 2) (1 / 2) ((R + 2) / 2) := by
      norm_num
    rw [hmid_eq]
    have hgen := mat2_diag_general (3 / 2) (1 / 2) ((R + 2) / 2) (by norm_num) (by linarith)
      (by nlinarith) (Or.inl (by norm_num))
    dsimp only at hgen
    obtain ⟨hU, hU', hl₁pos, hl₂pos, _, hc2_eq, hs2_eq, hMeq⟩ := hgen
    set Δ := Real.sqrt (((3 / 2 : ℝ) - (R + 2) / 2) ^ 2 + 4 * (1 / 2 : ℝ) ^ 2)
    set l₁ := ((3 / 2 : ℝ) + (R + 2) / 2 + Δ) / 2
    set l₂ := ((3 / 2 : ℝ) + (R + 2) / 2 - Δ) / 2
    set u := ((3 / 2 : ℝ) - (R + 2) / 2 + Δ) / 2
    set r := Real.sqrt (u * Δ)
    set c := u / r
    set s := (1 / 2 : ℝ) / r
    have hΔsq : Δ ^ 2 = ((3 / 2 : ℝ) - (R + 2) / 2) ^ 2 + 4 * (1 / 2 : ℝ) ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hΔpos : 0 < Δ := Real.sqrt_pos.mpr (by positivity)
    have hΔge : (R - 1) / 2 < Δ := by
      have h1 : ((R - 1) / 2) ^ 2 < Δ ^ 2 := by rw [hΔsq]; nlinarith
      nlinarith
    have hΔle : Δ ≤ (R - 1) / 2 + 1 / 2 := by
      have h1 : Δ ^ 2 ≤ ((R - 1) / 2 + 1 / 2) ^ 2 := by rw [hΔsq]; nlinarith
      nlinarith
    have hl₁ge : R / 2 ≤ l₁ := by dsimp only [l₁]; linarith
    have hl₂ge1 : 1 ≤ l₂ := by dsimp only [l₂]; linarith
    have hpow00 : ∀ p : ℝ,
        (CapelCostaRicoFixedTRenyi.matrixPower p (mat2 (3 / 2) (1 / 2) ((R + 2) / 2)) 0 0).re =
        l₁ ^ p * c ^ 2 + l₂ ^ p * s ^ 2 := by
      intro p
      unfold CapelCostaRicoFixedTRenyi.matrixPower
      rw [hMeq, cfc_conj_diag (rot2 c s) hU hU']
      have hcast : (fun i : Fin 2 => (((if i = 0 then l₁ else l₂) ^ p : ℝ) : ℂ)) =
          (fun i : Fin 2 => (if i = 0 then ((l₁ ^ p : ℝ) : ℂ) else ((l₂ ^ p : ℝ) : ℂ))) := by
        ext i; split_ifs <;> rfl
      rw [hcast, rot2_conj_diag]
      simp only [mat2, Matrix.of_apply, Fin.isValue, Complex.ofReal_re]
    have hs2_ge : (1 / 2 : ℝ) ≤ s ^ 2 := by
      rw [hs2_eq, le_div_iff₀ hΔpos]
      dsimp only [u]; linarith
    have hc2_ge : 1 / (2 * (R + 5) ^ 2) ≤ c ^ 2 := by
      have hΔhalf : Δ ≤ (R + 5) / 2 := by linarith
      rw [hc2_eq, div_le_div_iff₀ (by positivity) hΔpos]
      have h1 : u * (Δ + (R - 1) / 2) = 1 / 2 := by
        have : u = (Δ - (R - 1) / 2) / 2 := by dsimp only [u]; ring
        rw [this]
        have hsq2 : Δ ^ 2 - ((R - 1) / 2) ^ 2 = 1 := by
          rw [hΔsq]; ring
        calc (Δ - (R - 1) / 2) / 2 * (Δ + (R - 1) / 2)
            = (Δ ^ 2 - ((R - 1) / 2) ^ 2) / 2 := by ring
          _ = 1 / 2 := by rw [hsq2]
      have hsum_pos : 0 < Δ + (R - 1) / 2 := by linarith
      have hupos : 0 < u := by
        by_contra hu
        push Not at hu
        have : u * (Δ + (R - 1) / 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hu (le_of_lt hsum_pos)
        linarith
      have h2 : Δ + (R - 1) / 2 ≤ 2 * Δ := by linarith
      have h3 : (1 / 2 : ℝ) ≤ u * (2 * Δ) := by
        rw [← h1]; exact mul_le_mul_of_nonneg_left h2 (le_of_lt hupos)
      have h4 : 4 * Δ ^ 2 ≤ (R + 5) ^ 2 := by
        have : 2 * Δ ≤ R + 5 := by linarith
        have hsq := sq_le_sq' (by linarith) this
        linarith [show (2 * Δ) ^ 2 = 4 * Δ ^ 2 by ring]
      have h5 : (R + 5) ^ 2 ≤ 2 * (R + 5) ^ 2 := by nlinarith
      calc 1 * Δ = (1 / 2) * (2 * Δ) := by ring
        _ ≤ (u * (2 * Δ)) * (2 * Δ) := mul_le_mul_of_nonneg_right h3 (by linarith)
        _ = u * (4 * Δ ^ 2) := by ring
        _ ≤ u * (2 * (R + 5) ^ 2) := mul_le_mul_of_nonneg_left (le_trans h4 h5) (le_of_lt hupos)
    have ht_ge : (1 / 2 : ℝ) ≤
        (CapelCostaRicoFixedTRenyi.matrixPower t (mat2 (3 / 2) (1 / 2) ((R + 2) / 2)) 0 0).re := by
      rw [hpow00 t]
      have hl2t : 1 ≤ l₂ ^ t := Real.one_le_rpow hl₂ge1 ht0
      nlinarith [Real.rpow_pos_of_pos hl₁pos t, sq_nonneg c]
    have hq_ge : (R / 2) ^ q / (2 * (R + 5) ^ 2) ≤
        (CapelCostaRicoFixedTRenyi.matrixPower q (mat2 (3 / 2) (1 / 2) ((R + 2) / 2)) 0 0).re := by
      rw [hpow00 q]
      have hl1q : (R / 2) ^ q ≤ l₁ ^ q := Real.rpow_le_rpow (by linarith) hl₁ge (by linarith)
      have hterm1 : (R / 2) ^ q / (2 * (R + 5) ^ 2) ≤ l₁ ^ q * c ^ 2 := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul hl1q hc2_ge (by positivity) (le_of_lt (Real.rpow_pos_of_pos hl₁pos q))
      nlinarith [Real.rpow_pos_of_pos hl₂pos q, sq_nonneg s]
    have hLmid : (1 / 2 : ℝ) ^ (α - 2) * ((R / 2) ^ q / (2 * (R + 5) ^ 2)) ≤
        Lval α t (mat2 (3 / 2) (1 / 2) ((R + 2) / 2)) := by
      unfold Lval
      have ht_pos : 0 < (CapelCostaRicoFixedTRenyi.matrixPower t (mat2 (3 / 2) (1 / 2) ((R + 2) / 2)) 0 0).re :=
        lt_of_lt_of_le (by norm_num) ht_ge
      have hα2 : 0 ≤ α - 2 := sub_nonneg.mpr (le_of_lt hα)
      exact mul_le_mul (Real.rpow_le_rpow (by norm_num) ht_ge hα2) hq_ge
        (div_nonneg (Real.rpow_nonneg (by linarith) q) (by positivity))
        (le_of_lt (Real.rpow_pos_of_pos ht_pos (α - 2)))
    exact lt_of_lt_of_le hRineq hLmid

lemma exists_Lval_violation_one {α : ℝ} (hα : 2 < α) :
    ∃ (a₀ b₀ d₀ a₁ b₁ d₁ : ℝ),
      0 < a₀ ∧ 0 < d₀ ∧ 0 < a₀ * d₀ - b₀ ^ 2 ∧
      0 < a₁ ∧ 0 < d₁ ∧ 0 < a₁ * d₁ - b₁ ^ 2 ∧
      (1 / 2 : ℝ) * (Lval α 1 (mat2 a₀ b₀ d₀) + Lval α 1 (mat2 a₁ b₁ d₁)) <
        Lval α 1 (mat2 ((a₀ + a₁) / 2) ((b₀ + b₁) / 2) ((d₀ + d₁) / 2)) := by
    have hL1 : ∀ (a b d : ℝ), 0 < a → 0 < d → 0 < a * d - b ^ 2 →
        Lval α 1 (mat2 a b d) = a ^ (α - 2) * (a ^ 2 + b ^ 2) := by
      intro a b d ha hd hdet
      obtain ⟨U, l₁, l₂, hU, hU', hl₁, hl₂, hM⟩ := mat2_diag_pos a b d ha hd hdet
      unfold Lval CapelCostaRicoFixedTRenyi.matrixPower
      have hpow1 : cfc (fun z : ℝ => z ^ (1 : ℝ)) (mat2 a b d) = mat2 a b d := by
        rw [hM, cfc_conj_diag U hU hU']
        congr 2; ext i j; by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      have hpow2 : cfc (fun z : ℝ => z ^ (α - (α - 2) * 1)) (mat2 a b d) = mat2 a b d * mat2 a b d := by
        rw [show α - (α - 2) * 1 = (2 : ℝ) by ring, hM, cfc_conj_diag U hU hU']
        calc U * Matrix.diagonal (fun i : Fin 2 => (((if i = 0 then l₁ else l₂) ^ (2 : ℝ) : ℝ) : ℂ)) * U.conjTranspose
            = U * (Matrix.diagonal (fun i : Fin 2 => ((if i = 0 then l₁ else l₂ : ℝ) : ℂ)) *
                (U.conjTranspose * U) *
                Matrix.diagonal (fun i : Fin 2 => ((if i = 0 then l₁ else l₂ : ℝ) : ℂ))) * U.conjTranspose := by
              rw [hU', Matrix.mul_one, Matrix.diagonal_mul_diagonal]
              congr 2; ext i j; by_cases hij : i = j
              · subst hij; simp only [Matrix.diagonal_apply_eq, ← Complex.ofReal_mul]
                congr 1; rw [Real.rpow_two]; ring
              · simp [hij]
          _ = (U * Matrix.diagonal (fun i : Fin 2 => ((if i = 0 then l₁ else l₂ : ℝ) : ℂ)) * U.conjTranspose) *
              (U * Matrix.diagonal (fun i : Fin 2 => ((if i = 0 then l₁ else l₂ : ℝ) : ℂ)) * U.conjTranspose) := by
              simp [Matrix.mul_assoc]
      rw [hpow1, hpow2]
      have h00 : (mat2 a b d 0 0).re = a := by simp [mat2]
      have hsq00 : ((mat2 a b d * mat2 a b d) 0 0).re = a ^ 2 + b ^ 2 := by
        simp only [Matrix.mul_apply, mat2, Matrix.of_apply, Fin.sum_univ_two]
        norm_cast; ring
      rw [h00, hsq00]
    let Y := (2 : ℝ) ^ α
    have hYpos : 0 < Y := by positivity
    let δ := min (1 / 2) ((1 / (2 * (1 + Y ^ 2))) ^ (α - 2)⁻¹)
    have hδpos : 0 < δ := by positivity
    have hδle1 : δ ≤ 1 / 2 := min_le_left _ _
    have hδpow : δ ^ (α - 2) ≤ 1 / (2 * (1 + Y ^ 2)) := by
      have hle : δ ≤ (1 / (2 * (1 + Y ^ 2))) ^ (α - 2)⁻¹ := min_le_right _ _
      have h1 := Real.rpow_le_rpow (le_of_lt hδpos) hle (by linarith : 0 ≤ α - 2)
      rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by linarith : α - 2 ≠ 0),
        Real.rpow_one] at h1
      exact h1
    refine ⟨1, 0, 1, δ, Y, Y ^ 2 / δ + 1, by norm_num, by norm_num, by norm_num,
      hδpos, by positivity, ?_, ?_⟩
    · have hδeq : δ * (Y ^ 2 / δ + 1) - Y ^ 2 = δ := by field_simp; ring
      linarith
    · have hdet1 : 0 < δ * (Y ^ 2 / δ + 1) - Y ^ 2 := by
        have hδeq : δ * (Y ^ 2 / δ + 1) - Y ^ 2 = δ := by field_simp; ring
        linarith
      have hdet_mid : 0 < (1 + δ) / 2 * ((1 + (Y ^ 2 / δ + 1)) / 2) - ((0 + Y) / 2) ^ 2 := by
        have : (1 + δ) / 2 * ((1 + (Y ^ 2 / δ + 1)) / 2) - ((0 + Y) / 2) ^ 2 =
            (2 + 2 * δ + Y ^ 2 / δ) / 4 := by field_simp; ring
        rw [this]; positivity
      rw [hL1 1 0 1 (by norm_num) (by norm_num) (by norm_num),
        hL1 δ Y (Y ^ 2 / δ + 1) hδpos (by positivity) hdet1,
        hL1 ((1 + δ) / 2) ((0 + Y) / 2) ((1 + (Y ^ 2 / δ + 1)) / 2) (by linarith) (by positivity) hdet_mid]
      have hL1_lt : δ ^ (α - 2) * (δ ^ 2 + Y ^ 2) < 1 := by
        have h1 : δ ^ 2 + Y ^ 2 ≤ 1 + Y ^ 2 := by nlinarith
        calc δ ^ (α - 2) * (δ ^ 2 + Y ^ 2)
            ≤ (1 / (2 * (1 + Y ^ 2))) * (1 + Y ^ 2) :=
              mul_le_mul hδpow h1 (by positivity) (by positivity)
          _ = 1 / 2 := by
            have hY1 : 1 + Y ^ 2 ≠ 0 := by positivity
            field_simp [hY1]
          _ < 1 := by norm_num
      have hL0_eq : (1 : ℝ) ^ (α - 2) * ((1 : ℝ) ^ 2 + 0 ^ 2) = 1 := by simp
      have hLmid_gt : 1 < ((1 + δ) / 2) ^ (α - 2) * (((1 + δ) / 2) ^ 2 + ((0 + Y) / 2) ^ 2) := by
        have h1 : (1 / 2 : ℝ) ^ (α - 2) ≤ ((1 + δ) / 2) ^ (α - 2) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
        have h2 : (Y / 2) ^ 2 < ((1 + δ) / 2) ^ 2 + ((0 + Y) / 2) ^ 2 := by nlinarith
        have h3 : 1 < (1 / 2 : ℝ) ^ (α - 2) * (Y / 2) ^ 2 := by
          have hpow : (1 / 2 : ℝ) ^ (α - 2) * (Y / 2) ^ 2 = (2 : ℝ) ^ α := by
            have hhalf : (1 / 2 : ℝ) ^ (α - 2) = (2 : ℝ) ^ (2 - α) := by
              rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; ring_nf
            rw [hhalf]
            dsimp [Y]
            have h2sq : ((2 : ℝ) ^ α / 2) ^ 2 = (2 : ℝ) ^ (2 * α - 2) := by
              rw [div_pow, ← Real.rpow_natCast ((2 : ℝ) ^ α) 2, ← Real.rpow_mul (by norm_num),
                ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_sub (by norm_num)]
              congr 1; ring
            rw [h2sq, ← Real.rpow_add (by norm_num)]
            congr 1; ring
          rw [hpow]
          rw [← Real.rpow_zero (2 : ℝ)]
          exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith)
        calc (1 : ℝ) < (1 / 2 : ℝ) ^ (α - 2) * (Y / 2) ^ 2 := h3
          _ < (1 / 2 : ℝ) ^ (α - 2) * (((1 + δ) / 2) ^ 2 + ((0 + Y) / 2) ^ 2) :=
              mul_lt_mul_of_pos_left h2 (by positivity)
          _ ≤ ((1 + δ) / 2) ^ (α - 2) * (((1 + δ) / 2) ^ 2 + ((0 + Y) / 2) ^ 2) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
      linarith

private lemma exists_Lval_violation {α t : ℝ} (hα : 2 < α) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ (a₀ b₀ d₀ a₁ b₁ d₁ : ℝ),
      0 < a₀ ∧ 0 < d₀ ∧ 0 < a₀ * d₀ - b₀ ^ 2 ∧
      0 < a₁ ∧ 0 < d₁ ∧ 0 < a₁ * d₁ - b₁ ^ 2 ∧
      (1 / 2 : ℝ) * (Lval α t (mat2 a₀ b₀ d₀) + Lval α t (mat2 a₁ b₁ d₁)) <
        Lval α t (mat2 ((a₀ + a₁) / 2) ((b₀ + b₁) / 2) ((d₀ + d₁) / 2)) := by
  by_cases ht : t < 1
  · exact exists_Lval_violation_lt hα ht0 ht
  · have ht_eq : t = 1 := le_antisymm ht1 (not_lt.mp ht)
    subst ht_eq
    exact exists_Lval_violation_one hα

theorem wishpool_solution : wishpool_target_prop := by
  intro α t hα ht0 ht1
  obtain ⟨a₀, b₀, d₀, a₁, b₁, d₁, ha₀, hd₀, hdet₀, ha₁, hd₁, hdet₁, hLviol⟩ :=
    exists_Lval_violation hα ht0 ht1
  let C := a₀ + d₀ + a₁ + d₁ + 1
  have hCpos : 0 < C := by dsimp [C]; linarith
  let r := C⁻¹
  have hrpos : 0 < r := inv_pos.mpr hCpos
  let M₀ := mat2 (r * a₀) (r * b₀) (r * d₀)
  let M₁ := mat2 (r * a₁) (r * b₁) (r * d₁)
  let Mm := mat2 ((r * a₀ + r * a₁) / 2) ((r * b₀ + r * b₁) / 2) ((r * d₀ + r * d₁) / 2)
  have hM₀_smul : M₀ = (r : ℂ) • mat2 a₀ b₀ d₀ := by
    ext i j; simp only [M₀, mat2, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp
  have hM₁_smul : M₁ = (r : ℂ) • mat2 a₁ b₁ d₁ := by
    ext i j; simp only [M₁, mat2, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp
  have hMm_smul : Mm = (r : ℂ) • mat2 ((a₀ + a₁) / 2) ((b₀ + b₁) / 2) ((d₀ + d₁) / 2) := by
    ext i j; simp only [Mm, mat2, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have hdet_m_orig : 0 < (a₀ + a₁) / 2 * ((d₀ + d₁) / 2) - ((b₀ + b₁) / 2) ^ 2 := by
    have h1 : 0 < a₀ * d₁ + a₁ * d₀ - 2 * b₀ * b₁ := by
      have hsq : 0 ≤ (Real.sqrt (a₀ * d₁) - Real.sqrt (a₁ * d₀)) ^ 2 := sq_nonneg _
      have hprod : Real.sqrt (a₀ * d₁) * Real.sqrt (a₁ * d₀) = Real.sqrt ((a₀ * d₀) * (a₁ * d₁)) := by
        rw [← Real.sqrt_mul (by positivity)]; ring_nf
      have hgt : |b₀ * b₁| < Real.sqrt ((a₀ * d₀) * (a₁ * d₁)) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
      have hle : b₀ * b₁ ≤ |b₀ * b₁| := le_abs_self _
      nlinarith [Real.sq_sqrt (show 0 ≤ a₀ * d₁ by positivity),
        Real.sq_sqrt (show 0 ≤ a₁ * d₀ by positivity)]
    nlinarith
  have hLviol_sc : (1 / 2 : ℝ) * (Lval α t M₀ + Lval α t M₁) < Lval α t Mm := by
    rw [hM₀_smul, hM₁_smul, hMm_smul,
      Lval_smul ha₀ hd₀ hdet₀ hrpos, Lval_smul ha₁ hd₁ hdet₁ hrpos,
      Lval_smul (by linarith) (by linarith) hdet_m_orig hrpos]
    have hrα : 0 < r ^ α := Real.rpow_pos_of_pos hrpos α
    nlinarith
  let c₀ := 1 - (r * a₀ + r * d₀)
  let c₁ := 1 - (r * a₁ + r * d₁)
  let cm := (c₀ + c₁) / 2
  have hc₀pos : 0 < c₀ := by
    dsimp [c₀, r, C]
    have : C⁻¹ * (a₀ + d₀) < 1 := by rw [inv_mul_lt_iff₀ hCpos]; dsimp [C]; linarith
    linarith
  have hc₁pos : 0 < c₁ := by
    dsimp [c₁, r, C]
    have : C⁻¹ * (a₁ + d₁) < 1 := by rw [inv_mul_lt_iff₀ hCpos]; dsimp [C]; linarith
    linarith
  have hcmpos : 0 < cm := by dsimp [cm]; linarith
  have hdet₀' : 0 < (r * a₀) * (r * d₀) - (r * b₀) ^ 2 := by
    have : (r * a₀) * (r * d₀) - (r * b₀) ^ 2 = r ^ 2 * (a₀ * d₀ - b₀ ^ 2) := by ring
    rw [this]; positivity
  have hdet₁' : 0 < (r * a₁) * (r * d₁) - (r * b₁) ^ 2 := by
    have : (r * a₁) * (r * d₁) - (r * b₁) ^ 2 = r ^ 2 * (a₁ * d₁ - b₁ ^ 2) := by ring
    rw [this]; positivity
  have hdetm' : 0 < ((r * a₀ + r * a₁) / 2) * ((r * d₀ + r * d₁) / 2) - ((r * b₀ + r * b₁) / 2) ^ 2 := by
    have : ((r * a₀ + r * a₁) / 2) * ((r * d₀ + r * d₁) / 2) - ((r * b₀ + r * b₁) / 2) ^ 2 =
        r ^ 2 * ((a₀ + a₁) / 2 * ((d₀ + d₁) / 2) - ((b₀ + b₁) / 2) ^ 2) := by ring
    rw [this]; positivity
  have htend0 := tendsto_scaled_Qval_mat2 (mul_pos hrpos ha₀) (mul_pos hrpos hd₀) hdet₀' hα (t := t)
  have htend1 := tendsto_scaled_Qval_mat2 (mul_pos hrpos ha₁) (mul_pos hrpos hd₁) hdet₁' hα (t := t)
  have htendm := tendsto_scaled_Qval_mat2 (by positivity) (by positivity) hdetm' hα (t := t)
  have hscalar_zero : ∀ c : ℝ, 0 < c →
      Filter.Tendsto (fun s₀ : ℝ => s₀ ^ (α - 1) * (c ^ α * ((1 - s₀) / 2) ^ (1 - α)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    intro c hc
    have hid : Filter.Tendsto (fun s₀ : ℝ => s₀) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
    have h1 : Filter.Tendsto (fun s₀ : ℝ => s₀ ^ (α - 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h := hid.rpow_const (p := α - 1) (Or.inr (by linarith))
      rw [Real.zero_rpow (by linarith : α - 1 ≠ 0)] at h
      exact h
    have h2 : Filter.Tendsto (fun s₀ : ℝ => (1 - s₀) / 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 2)) := by
      have hsub := ((tendsto_const_nhds (x := (1 : ℝ))).sub hid).div_const 2
      rw [sub_zero] at hsub
      exact hsub
    have h3 := (h2.rpow_const (p := 1 - α) (Or.inl (by norm_num : (1 / 2 : ℝ) ≠ 0))).const_mul (c ^ α)
    have h4 := h1.mul h3
    rw [zero_mul] at h4
    exact h4
  have htend_diff : Filter.Tendsto
      (fun s₀ : ℝ =>
        (s₀ ^ (α - 1) * Qval α t Mm
          (Matrix.diagonal (fun i : Fin 2 => ((if i = 0 then s₀ else (1 - s₀) / 2 : ℝ) : ℂ))) +
          s₀ ^ (α - 1) * (cm ^ α * ((1 - s₀) / 2) ^ (1 - α))) -
        (1 / 2 : ℝ) *
          ((s₀ ^ (α - 1) * Qval α t M₀
            (Matrix.diagonal (fun i : Fin 2 => ((if i = 0 then s₀ else (1 - s₀) / 2 : ℝ) : ℂ))) +
            s₀ ^ (α - 1) * (c₀ ^ α * ((1 - s₀) / 2) ^ (1 - α))) +
          (s₀ ^ (α - 1) * Qval α t M₁
            (Matrix.diagonal (fun i : Fin 2 => ((if i = 0 then s₀ else (1 - s₀) / 2 : ℝ) : ℂ))) +
            s₀ ^ (α - 1) * (c₁ ^ α * ((1 - s₀) / 2) ^ (1 - α)))))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Lval α t Mm - (1 / 2 : ℝ) * (Lval α t M₀ + Lval α t M₁))) := by
    have hm := htendm.add (hscalar_zero cm hcmpos)
    have h0 := htend0.add (hscalar_zero c₀ hc₀pos)
    have h1 := htend1.add (hscalar_zero c₁ hc₁pos)
    have hall := hm.sub ((h0.add h1).const_mul (1 / 2 : ℝ))
    rw [add_zero, add_zero, add_zero] at hall
    exact hall
  have hpos_ev := (htend_diff.eventually (Ioi_mem_nhds (sub_pos.mpr hLviol_sc))).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))
  obtain ⟨s₀, hdiff_pos, hs₀_pos, hs₀_lt⟩ := hpos_ev.exists
  have hs₁_pos : 0 < (1 - s₀) / 2 := by linarith
  let ρ₀ := embed3 M₀ c₀
  let ρ₁ := embed3 M₁ c₁
  let ρm := embed3 Mm cm
  let S₂ := Matrix.diagonal (fun i : Fin 2 => ((if i = 0 then s₀ else (1 - s₀) / 2 : ℝ) : ℂ))
  let σ₀ := embed3 S₂ ((1 - s₀) / 2)
  let ρ := blockDiag6 (((1 / 2 : ℝ) : ℂ) • ρ₀) (((1 / 2 : ℝ) : ℂ) • ρ₁)
  let σ := blockDiag6 (((1 / 2 : ℝ) : ℂ) • σ₀) (((1 / 2 : ℝ) : ℂ) • σ₀)
  obtain ⟨U₀, l₀₁, l₀₂, hU₀, hU₀', hl₀₁, hl₀₂, hM₀d⟩ :=
    mat2_diag_pos (r * a₀) (r * b₀) (r * d₀) (mul_pos hrpos ha₀) (mul_pos hrpos hd₀) hdet₀'
  obtain ⟨U₁, l₁₁, l₁₂, hU₁, hU₁', hl₁₁, hl₁₂, hM₁d⟩ :=
    mat2_diag_pos (r * a₁) (r * b₁) (r * d₁) (mul_pos hrpos ha₁) (mul_pos hrpos hd₁) hdet₁'
  obtain ⟨Um, lm₁, lm₂, hUm, hUm', hlm₁, hlm₂, hMmd⟩ :=
    mat2_diag_pos ((r * a₀ + r * a₁) / 2) ((r * b₀ + r * b₁) / 2) ((r * d₀ + r * d₁) / 2)
      (by positivity) (by positivity) hdetm'
  have hB2_diag : ∀ (a b d : ℝ), 0 < a → 0 < d → 0 < a * d - b ^ 2 →
      ∃ (V : CapelCostaRicoFixedTRenyi.Mat 2) (dB : Fin 2 → ℝ),
        V * V.conjTranspose = 1 ∧ V.conjTranspose * V = 1 ∧ (∀ i, 0 < dB i) ∧
        cfc (fun z : ℝ => (Real.sqrt z)⁻¹) S₂ * CapelCostaRicoFixedTRenyi.matrixPower t (mat2 a b d) *
          cfc (fun z : ℝ => (Real.sqrt z)⁻¹) S₂ =
          V * Matrix.diagonal (fun i => (dB i : ℂ)) * V.conjTranspose := by
    intro a b d ha hd hdet
    obtain ⟨p₀₀, p₀₁, p₁₁, hp₀₀, hp₁₁, hpdet, hP⟩ := mat2_rpow_eq ha hd hdet t
    let q₀₀ := p₀₀ / s₀
    let q₀₁ := p₀₁ / (Real.sqrt s₀ * Real.sqrt ((1 - s₀) / 2))
    let q₁₁ := p₁₁ / ((1 - s₀) / 2)
    have hqdet : 0 < q₀₀ * q₁₁ - q₀₁ ^ 2 := by
      have h1 : q₀₀ * q₁₁ - q₀₁ ^ 2 = (p₀₀ * p₁₁ - p₀₁ ^ 2) / (s₀ * ((1 - s₀) / 2)) := by
        dsimp only [q₀₀, q₀₁, q₁₁]
        have hs0ne : Real.sqrt s₀ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs₀_pos)
        have hs1ne : Real.sqrt ((1 - s₀) / 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs₁_pos)
        have hs0n : s₀ ≠ 0 := ne_of_gt hs₀_pos
        have hs1n : (1 - s₀) / 2 ≠ 0 := ne_of_gt hs₁_pos
        rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hs₀_pos), Real.sq_sqrt (le_of_lt hs₁_pos)]
        field_simp [hs0n, hs1n]
      rw [h1]; positivity
    obtain ⟨V, v₁, v₂, hV, hV', hv₁, hv₂, hQ⟩ :=
      mat2_diag_pos q₀₀ q₀₁ q₁₁ (div_pos hp₀₀ hs₀_pos) (div_pos hp₁₁ hs₁_pos) hqdet
    refine ⟨V, fun i => if i = 0 then v₁ else v₂, hV, hV',
      fun i => by dsimp only; split_ifs; exact hv₁; exact hv₂, ?_⟩
    rw [← hQ, hP, cfc_diag_real]
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mat2, Matrix.of_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [-Real.sqrt_div, -Real.sqrt_div', Fin.isValue] <;>
      norm_cast
    · dsimp only [q₀₀]
      have hsq : (Real.sqrt s₀)⁻¹ * (Real.sqrt s₀)⁻¹ = s₀⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hs₀_pos)]
      rw [show (Real.sqrt s₀)⁻¹ * p₀₀ * (Real.sqrt s₀)⁻¹ = p₀₀ * ((Real.sqrt s₀)⁻¹ * (Real.sqrt s₀)⁻¹) by ring,
        hsq, div_eq_mul_inv]
    · dsimp only [q₀₁]
      have hs0ne : Real.sqrt s₀ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs₀_pos)
      have hs1ne : Real.sqrt ((1 - s₀) / 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs₁_pos)
      field_simp
    · dsimp only [q₀₁]
      have hs0ne : Real.sqrt s₀ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs₀_pos)
      have hs1ne : Real.sqrt ((1 - s₀) / 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs₁_pos)
      field_simp
    · dsimp only [q₁₁]
      have hsq : (Real.sqrt ((1 - s₀) / 2))⁻¹ * (Real.sqrt ((1 - s₀) / 2))⁻¹ = ((1 - s₀) / 2)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hs₁_pos)]
      rw [show (Real.sqrt ((1 - s₀) / 2))⁻¹ * p₁₁ * (Real.sqrt ((1 - s₀) / 2))⁻¹ =
        p₁₁ * ((Real.sqrt ((1 - s₀) / 2))⁻¹ * (Real.sqrt ((1 - s₀) / 2))⁻¹) by ring,
        hsq, div_eq_mul_inv]
      ring
  obtain ⟨V₀, dB₀, hV₀, hV₀', hdB₀, hB₀⟩ := hB2_diag _ _ _ (mul_pos hrpos ha₀) (mul_pos hrpos hd₀) hdet₀'
  obtain ⟨V₁, dB₁, hV₁, hV₁', hdB₁, hB₁⟩ := hB2_diag _ _ _ (mul_pos hrpos ha₁) (mul_pos hrpos hd₁) hdet₁'
  obtain ⟨Vm, dBm, hVm, hVm', hdBm, hBm⟩ := hB2_diag _ _ _ (by positivity) (by positivity) hdetm'
  have hρ₀d : ρ₀ = embed3 U₀ 1 * Matrix.diagonal (fun i : Fin 3 =>
      ((if h : i.val < 2 then (if (⟨i.val, h⟩ : Fin 2) = 0 then l₀₁ else l₀₂) else c₀ : ℝ) : ℂ)) *
      (embed3 U₀ 1).conjTranspose := by
    dsimp only [ρ₀, M₀]; rw [hM₀d, ← embed3_diagonal (fun i : Fin 2 => if i = 0 then l₀₁ else l₀₂) c₀,
      embed3_conjTranspose, embed3_mul, embed3_mul]; simp
  have hρ₁d : ρ₁ = embed3 U₁ 1 * Matrix.diagonal (fun i : Fin 3 =>
      ((if h : i.val < 2 then (if (⟨i.val, h⟩ : Fin 2) = 0 then l₁₁ else l₁₂) else c₁ : ℝ) : ℂ)) *
      (embed3 U₁ 1).conjTranspose := by
    dsimp only [ρ₁, M₁]; rw [hM₁d, ← embed3_diagonal (fun i : Fin 2 => if i = 0 then l₁₁ else l₁₂) c₁,
      embed3_conjTranspose, embed3_mul, embed3_mul]; simp
  have hσ₀d : σ₀ = Matrix.diagonal (fun i : Fin 3 =>
      ((if h : i.val < 2 then (if (⟨i.val, h⟩ : Fin 2) = 0 then s₀ else (1 - s₀) / 2) else (1 - s₀) / 2 : ℝ) : ℂ)) := by
    dsimp only [σ₀, S₂]; rw [embed3_diagonal]
  have hUe₀ : embed3 U₀ 1 * (embed3 U₀ 1).conjTranspose = 1 := by
    rw [embed3_conjTranspose, embed3_mul, hU₀, mul_one, embed3_one]
  have hUe₀' : (embed3 U₀ 1).conjTranspose * embed3 U₀ 1 = 1 := by
    rw [embed3_conjTranspose, embed3_mul, hU₀', mul_one, embed3_one]
  have hUe₁ : embed3 U₁ 1 * (embed3 U₁ 1).conjTranspose = 1 := by
    rw [embed3_conjTranspose, embed3_mul, hU₁, mul_one, embed3_one]
  have hUe₁' : (embed3 U₁ 1).conjTranspose * embed3 U₁ 1 = 1 := by
    rw [embed3_conjTranspose, embed3_mul, hU₁', mul_one, embed3_one]
  have hB3_diag : ∀ (M U V : CapelCostaRicoFixedTRenyi.Mat 2)
      (hU : U * U.conjTranspose = 1) (hU' : U.conjTranspose * U = 1)
      (dM : Fin 2 → ℝ) (hM : M = U * Matrix.diagonal (fun i => (dM i : ℂ)) * U.conjTranspose)
      (dB : Fin 2 → ℝ)
      (hB : cfc (fun z : ℝ => (Real.sqrt z)⁻¹) S₂ * CapelCostaRicoFixedTRenyi.matrixPower t M *
        cfc (fun z : ℝ => (Real.sqrt z)⁻¹) S₂ =
        V * Matrix.diagonal (fun i => (dB i : ℂ)) * V.conjTranspose)
      (c : ℝ),
      cfc (fun z : ℝ => (Real.sqrt z)⁻¹) σ₀ * CapelCostaRicoFixedTRenyi.matrixPower t (embed3 M c) *
        cfc (fun z : ℝ => (Real.sqrt z)⁻¹) σ₀ =
        embed3 V 1 * Matrix.diagonal (fun i : Fin 3 =>
          ((if h : i.val < 2 then dB ⟨i.val, h⟩ else
            (Real.sqrt ((1 - s₀) / 2))⁻¹ * c ^ t * (Real.sqrt ((1 - s₀) / 2))⁻¹ : ℝ) : ℂ)) *
        (embed3 V 1).conjTranspose := by
    intro M U V hU hU' dM hM dB hB c
    have hS₂' : S₂ = 1 * Matrix.diagonal (fun i : Fin 2 => ((if i = 0 then s₀ else (1 - s₀) / 2 : ℝ) : ℂ)) *
        (1 : CapelCostaRicoFixedTRenyi.Mat 2).conjTranspose := by simp [S₂]
    unfold CapelCostaRicoFixedTRenyi.matrixPower at hB ⊢
    dsimp only [σ₀]
    rw [cfc_embed3 1 (by simp) (by simp) hS₂' ((1 - s₀) / 2) (fun z => (Real.sqrt z)⁻¹),
      cfc_embed3 U hU hU' hM c (fun z => z ^ t), embed3_mul, embed3_mul, hB,
      ← embed3_diagonal dB ((Real.sqrt ((1 - s₀) / 2))⁻¹ * c ^ t * (Real.sqrt ((1 - s₀) / 2))⁻¹),
      embed3_conjTranspose, embed3_mul, embed3_mul]
    simp
  have hB3₀ := hB3_diag M₀ U₀ V₀ hU₀ hU₀' _ hM₀d dB₀ hB₀ c₀
  have hB3₁ := hB3_diag M₁ U₁ V₁ hU₁ hU₁' _ hM₁d dB₁ hB₁ c₁
  have hVe₀ : embed3 V₀ 1 * (embed3 V₀ 1).conjTranspose = 1 := by
    rw [embed3_conjTranspose, embed3_mul, hV₀, mul_one, embed3_one]
  have hVe₀' : (embed3 V₀ 1).conjTranspose * embed3 V₀ 1 = 1 := by
    rw [embed3_conjTranspose, embed3_mul, hV₀', mul_one, embed3_one]
  have hVe₁ : embed3 V₁ 1 * (embed3 V₁ 1).conjTranspose = 1 := by
    rw [embed3_conjTranspose, embed3_mul, hV₁, mul_one, embed3_one]
  have hVe₁' : (embed3 V₁ 1).conjTranspose * embed3 V₁ 1 = 1 := by
    rw [embed3_conjTranspose, embed3_mul, hV₁', mul_one, embed3_one]
  have hΦρ : blockSumChannel ρ = ρm := by
    dsimp only [ρ]
    rw [blockSumChannel_blockDiag6]
    dsimp only [ρ₀, ρ₁, ρm]
    rw [embed3_smul, embed3_smul, embed3_add]
    congr 1
    · ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, M₀, M₁, Mm, mat2, Matrix.of_apply]
      fin_cases i <;> fin_cases j <;> simp <;> ring
    · dsimp only [cm]; ring
  have hΦσ : blockSumChannel σ = σ₀ := by
    dsimp only [σ]
    rw [blockSumChannel_blockDiag6, ← add_smul]
    norm_num
  have hQ6 : Qval α t ρ σ = (1 / 2 : ℝ) * Qval α t ρ₀ σ₀ + (1 / 2 : ℝ) * Qval α t ρ₁ σ₀ := by
    dsimp only [Qval, CapelCostaRicoFixedTRenyi.matrixPower, ρ, σ]
    have hρ₀s : (((1 / 2 : ℝ) : ℂ) • ρ₀) = embed3 U₀ 1 * Matrix.diagonal (fun i : Fin 3 =>
        (((1 / 2 : ℝ) * (if h : i.val < 2 then (if (⟨i.val, h⟩ : Fin 2) = 0 then l₀₁ else l₀₂) else c₀) : ℝ) : ℂ)) *
        (embed3 U₀ 1).conjTranspose := by
      rw [hρ₀d, smul_conj_diag]
    have hρ₁s : (((1 / 2 : ℝ) : ℂ) • ρ₁) = embed3 U₁ 1 * Matrix.diagonal (fun i : Fin 3 =>
        (((1 / 2 : ℝ) * (if h : i.val < 2 then (if (⟨i.val, h⟩ : Fin 2) = 0 then l₁₁ else l₁₂) else c₁) : ℝ) : ℂ)) *
        (embed3 U₁ 1).conjTranspose := by
      rw [hρ₁d, smul_conj_diag]
    have hσ₀s : (((1 / 2 : ℝ) : ℂ) • σ₀) = 1 * Matrix.diagonal (fun i : Fin 3 =>
        (((1 / 2 : ℝ) * (if h : i.val < 2 then (if (⟨i.val, h⟩ : Fin 2) = 0 then s₀ else (1 - s₀) / 2) else (1 - s₀) / 2) : ℝ) : ℂ)) *
        (1 : CapelCostaRicoFixedTRenyi.Mat 3).conjTranspose := by
      rw [hσ₀d]; ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.diagonal_apply_eq]; norm_cast
      · simp [Matrix.diagonal, hij]
    have hinv_half : cfc (fun z : ℝ => (Real.sqrt z)⁻¹) (((1 / 2 : ℝ) : ℂ) • σ₀) =
        (((Real.sqrt (1 / 2))⁻¹ : ℝ) : ℂ) • cfc (fun z : ℝ => (Real.sqrt z)⁻¹) σ₀ := by
      rw [hσ₀s, hσ₀d, cfc_conj_diag 1 (by simp) (by simp), cfc_diag_real]
      ext i j; by_cases hij : i = j
      · subst hij
        simp only [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one,
          Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
        norm_cast
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_inv]
      · simp [hij]
    have hB0_half : cfc (fun z : ℝ => (Real.sqrt z)⁻¹) (((1 / 2 : ℝ) : ℂ) • σ₀) *
        cfc (fun z : ℝ => z ^ t) (((1 / 2 : ℝ) : ℂ) • ρ₀) *
        cfc (fun z : ℝ => (Real.sqrt z)⁻¹) (((1 / 2 : ℝ) : ℂ) • σ₀) =
        embed3 V₀ 1 * Matrix.diagonal (fun i : Fin 3 =>
          (((1 / 2 : ℝ) ^ (t - 1) * (if h : i.val < 2 then dB₀ ⟨i.val, h⟩ else
            (Real.sqrt ((1 - s₀) / 2))⁻¹ * c₀ ^ t * (Real.sqrt ((1 - s₀) / 2))⁻¹) : ℝ) : ℂ)) *
        (embed3 V₀ 1).conjTranspose := by
      have hpow := cfc_rpow_smul (embed3 U₀ 1) hUe₀ hUe₀' hρ₀d
        (fun i => by split_ifs; exact hl₀₁; exact hl₀₂; exact hc₀pos) (by norm_num : (0 : ℝ) < 1 / 2) t
      unfold CapelCostaRicoFixedTRenyi.matrixPower at hpow
      rw [hinv_half, hpow]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [show cfc (fun z : ℝ => (Real.sqrt z)⁻¹) σ₀ * cfc (fun z : ℝ => z ^ t) ρ₀ *
          cfc (fun z : ℝ => (Real.sqrt z)⁻¹) σ₀ = _ from hB3₀, ← smul_conj_diag]
      congr 1
      norm_cast
      have hsq : (Real.sqrt (1 / 2 : ℝ))⁻¹ * (Real.sqrt (1 / 2 : ℝ))⁻¹ = (1 / 2 : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
      calc (Real.sqrt (1 / 2 : ℝ))⁻¹ * ((1 / 2 : ℝ) ^ t * (Real.sqrt (1 / 2 : ℝ))⁻¹)
          = (1 / 2 : ℝ) ^ t * ((Real.sqrt (1 / 2 : ℝ))⁻¹ * (Real.sqrt (1 / 2 : ℝ))⁻¹) := by ring
        _ = (1 / 2 : ℝ) ^ t * (1 / 2 : ℝ) ^ (-1 : ℝ) := by rw [hsq, Real.rpow_neg_one]
        _ = (1 / 2 : ℝ) ^ (t - 1) := by rw [← Real.rpow_add (by norm_num)]; ring_nf
    have hB1_half : cfc (fun z : ℝ => (Real.sqrt z)⁻¹) (((1 / 2 : ℝ) : ℂ) • σ₀) *
        cfc (fun z : ℝ => z ^ t) (((1 / 2 : ℝ) : ℂ) • ρ₁) *
        cfc (fun z : ℝ => (Real.sqrt z)⁻¹) (((1 / 2 : ℝ) : ℂ) • σ₀) =
        embed3 V₁ 1 * Matrix.diagonal (fun i : Fin 3 =>
          (((1 / 2 : ℝ) ^ (t - 1) * (if h : i.val < 2 then dB₁ ⟨i.val, h⟩ else
            (Real.sqrt ((1 - s₀) / 2))⁻¹ * c₁ ^ t * (Real.sqrt ((1 - s₀) / 2))⁻¹) : ℝ) : ℂ)) *
        (embed3 V₁ 1).conjTranspose := by
      have hpow := cfc_rpow_smul (embed3 U₁ 1) hUe₁ hUe₁' hρ₁d
        (fun i => by split_ifs; exact hl₁₁; exact hl₁₂; exact hc₁pos) (by norm_num : (0 : ℝ) < 1 / 2) t
      unfold CapelCostaRicoFixedTRenyi.matrixPower at hpow
      rw [hinv_half, hpow]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [show cfc (fun z : ℝ => (Real.sqrt z)⁻¹) σ₀ * cfc (fun z : ℝ => z ^ t) ρ₁ *
          cfc (fun z : ℝ => (Real.sqrt z)⁻¹) σ₀ = _ from hB3₁, ← smul_conj_diag]
      congr 1
      norm_cast
      have hsq : (Real.sqrt (1 / 2 : ℝ))⁻¹ * (Real.sqrt (1 / 2 : ℝ))⁻¹ = (1 / 2 : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
      calc (Real.sqrt (1 / 2 : ℝ))⁻¹ * ((1 / 2 : ℝ) ^ t * (Real.sqrt (1 / 2 : ℝ))⁻¹)
          = (1 / 2 : ℝ) ^ t * ((Real.sqrt (1 / 2 : ℝ))⁻¹ * (Real.sqrt (1 / 2 : ℝ))⁻¹) := by ring
        _ = (1 / 2 : ℝ) ^ t * (1 / 2 : ℝ) ^ (-1 : ℝ) := by rw [hsq, Real.rpow_neg_one]
        _ = (1 / 2 : ℝ) ^ (t - 1) := by rw [← Real.rpow_add (by norm_num)]; ring_nf
    rw [cfc_blockDiag6 1 1 (by simp) (by simp) (by simp) (by simp) _ _ hσ₀s hσ₀s Real.sqrt,
      cfc_blockDiag6 1 1 (by simp) (by simp) (by simp) (by simp) _ _ hσ₀s hσ₀s (fun z => (Real.sqrt z)⁻¹),
      cfc_blockDiag6 (embed3 U₀ 1) (embed3 U₁ 1) hUe₀ hUe₀' hUe₁ hUe₁' _ _ hρ₀s hρ₁s (fun z => z ^ t),
      cfc_blockDiag6 (embed3 U₀ 1) (embed3 U₁ 1) hUe₀ hUe₀' hUe₁ hUe₁' _ _ hρ₀s hρ₁s (fun z => z ^ (α * (1 - t))),
      blockDiag6_mul, blockDiag6_mul, blockDiag6_mul, blockDiag6_mul,
      cfc_blockDiag6 (embed3 V₀ 1) (embed3 V₁ 1) hVe₀ hVe₀' hVe₁ hVe₁' _ _ hB0_half hB1_half (fun z => z ^ α),
      blockDiag6_mul, blockDiag6_trace, Complex.add_re]
    have hq0 := Qval_scale_pos (embed3 U₀ 1) hUe₀ hUe₀' hρ₀d
      (fun i => by split_ifs; exact hl₀₁; exact hl₀₂; exact hc₀pos) hσ₀d
      (embed3 V₀ 1) hVe₀ hVe₀' t hB3₀
      (fun i => by split_ifs; exact hdB₀ _; positivity) α (1 / 2) (by norm_num)
    have hq1 := Qval_scale_pos (embed3 U₁ 1) hUe₁ hUe₁' hρ₁d
      (fun i => by split_ifs; exact hl₁₁; exact hl₁₂; exact hc₁pos) hσ₀d
      (embed3 V₁ 1) hVe₁ hVe₁' t hB3₁
      (fun i => by split_ifs; exact hdB₁ _; positivity) α (1 / 2) (by norm_num)
    dsimp only [Qval, CapelCostaRicoFixedTRenyi.matrixPower] at hq0 hq1
    rw [hq0, hq1]
  have hQ2_nonneg : ∀ (M U V : CapelCostaRicoFixedTRenyi.Mat 2)
      (hU : U * U.conjTranspose = 1) (hU' : U.conjTranspose * U = 1)
      (dM : Fin 2 → ℝ) (hdM : ∀ i, 0 < dM i)
      (hM : M = U * Matrix.diagonal (fun i => (dM i : ℂ)) * U.conjTranspose)
      (hV : V * V.conjTranspose = 1) (hV' : V.conjTranspose * V = 1)
      (dB : Fin 2 → ℝ) (hdB : ∀ i, 0 < dB i)
      (hB : cfc (fun z : ℝ => (Real.sqrt z)⁻¹) S₂ * CapelCostaRicoFixedTRenyi.matrixPower t M *
        cfc (fun z : ℝ => (Real.sqrt z)⁻¹) S₂ =
        V * Matrix.diagonal (fun i => (dB i : ℂ)) * V.conjTranspose),
      0 ≤ Qval α t M S₂ := by
    intro M U V hU hU' dM hdM hM hV hV' dB hdB hB
    dsimp only [Qval, CapelCostaRicoFixedTRenyi.matrixPower]
    have hB' : cfc (fun z : ℝ => (Real.sqrt z)⁻¹) S₂ * cfc (fun z : ℝ => z ^ t) M *
        cfc (fun z : ℝ => (Real.sqrt z)⁻¹) S₂ =
        V * Matrix.diagonal (fun i => (dB i : ℂ)) * V.conjTranspose := hB
    rw [hB', hM, cfc_conj_diag U hU hU', cfc_conj_diag V hV hV', cfc_diag_real]
    set Ssq := Matrix.diagonal (fun i : Fin 2 => (Real.sqrt (if i = 0 then s₀ else (1 - s₀) / 2) : ℂ))
    set D₁ := Matrix.diagonal (fun i : Fin 2 => ((dM i ^ (α * (1 - t)) : ℝ) : ℂ))
    set D₂ := Matrix.diagonal (fun i : Fin 2 => ((dB i ^ α : ℝ) : ℂ))
    have htr_eq : Matrix.trace (Ssq * (U * D₁ * U.conjTranspose) * Ssq * (V * D₂ * V.conjTranspose)) =
        ∑ i : Fin 2, ∑ j : Fin 2,
          (((dM i ^ (α * (1 - t)) * dB j ^ α *
            Complex.normSq ((U.conjTranspose * Ssq * V) i j) : ℝ) : ℂ)) := by
      have hcyc : Matrix.trace (Ssq * (U * D₁ * U.conjTranspose) * Ssq * (V * D₂ * V.conjTranspose)) =
          Matrix.trace (D₁ * (U.conjTranspose * Ssq * V) * D₂ * (U.conjTranspose * Ssq * V).conjTranspose) := by
        have hSsqH : Ssq.conjTranspose = Ssq := by
          ext i j; by_cases hij : i = j
          · subst hij; simp [Ssq, Matrix.conjTranspose_apply]
          · simp [Ssq, Matrix.conjTranspose_apply, hij, Ne.symm hij]
        have hct : (U.conjTranspose * Ssq * V).conjTranspose = V.conjTranspose * Ssq * U := by
          simp [Matrix.conjTranspose_mul, hSsqH, Matrix.mul_assoc]
        rw [hct]
        calc Matrix.trace (Ssq * (U * D₁ * U.conjTranspose) * Ssq * (V * D₂ * V.conjTranspose))
            = Matrix.trace ((Ssq * U) * (D₁ * (U.conjTranspose * Ssq * V) * D₂ * V.conjTranspose)) := by
              simp [Matrix.mul_assoc]
          _ = Matrix.trace ((D₁ * (U.conjTranspose * Ssq * V) * D₂ * V.conjTranspose) * (Ssq * U)) :=
              Matrix.trace_mul_comm _ _
          _ = Matrix.trace (D₁ * (U.conjTranspose * Ssq * V) * D₂ * (V.conjTranspose * Ssq * U)) := by
              simp [Matrix.mul_assoc]
      rw [hcyc]
      set W := U.conjTranspose * Ssq * V
      have hterm : ∀ i j : Fin 2,
          ((dM i ^ (α * (1 - t)) : ℝ) : ℂ) * W i j * ((dB j ^ α : ℝ) : ℂ) * star (W i j) =
          (((dM i ^ (α * (1 - t)) * dB j ^ α * Complex.normSq (W i j) : ℝ) : ℂ)) := by
        intro i j
        have hnorm : W i j * star (W i j) = (Complex.normSq (W i j) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj', Complex.normSq_eq_norm_sq]; norm_cast
        calc ((dM i ^ (α * (1 - t)) : ℝ) : ℂ) * W i j * ((dB j ^ α : ℝ) : ℂ) * star (W i j)
            = ((dM i ^ (α * (1 - t)) : ℝ) : ℂ) * ((dB j ^ α : ℝ) : ℂ) * (W i j * star (W i j)) := by ring
          _ = ((dM i ^ (α * (1 - t)) : ℝ) : ℂ) * ((dB j ^ α : ℝ) : ℂ) * (Complex.normSq (W i j) : ℂ) := by rw [hnorm]
          _ = _ := by push_cast; ring
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, D₁, D₂, Matrix.diagonal_apply,
        Matrix.conjTranspose_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, zero_ne_one,
        one_ne_zero, mul_zero, zero_mul, add_zero, zero_add]
      rw [← hterm 0 0, ← hterm 0 1, ← hterm 1 0, ← hterm 1 1]
    rw [htr_eq]
    simp only [Complex.re_sum, Complex.ofReal_re]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (le_of_lt (Real.rpow_pos_of_pos (hdM i) _))
        (le_of_lt (Real.rpow_pos_of_pos (hdB j) _))) (Complex.normSq_nonneg _)
  have hQ3₀ := Qval_embed3 U₀ hU₀ hU₀' hM₀d c₀ s₀ ((1 - s₀) / 2) ((1 - s₀) / 2) α t
    hc₀pos hs₁_pos V₀ hV₀ hV₀' hB₀
  have hQ3₁ := Qval_embed3 U₁ hU₁ hU₁' hM₁d c₁ s₀ ((1 - s₀) / 2) ((1 - s₀) / 2) α t
    hc₁pos hs₁_pos V₁ hV₁ hV₁' hB₁
  have hQ3m := Qval_embed3 Um hUm hUm' hMmd cm s₀ ((1 - s₀) / 2) ((1 - s₀) / 2) α t
    hcmpos hs₁_pos Vm hVm hVm' hBm
  have hQρ_pos : 0 < Qval α t ρ σ := by
    rw [hQ6, hQ3₀, hQ3₁]
    have h0 := hQ2_nonneg M₀ U₀ V₀ hU₀ hU₀' _ (fun i => by split_ifs; exact hl₀₁; exact hl₀₂) hM₀d hV₀ hV₀' dB₀ hdB₀ hB₀
    have h1 := hQ2_nonneg M₁ U₁ V₁ hU₁ hU₁' _ (fun i => by split_ifs; exact hl₁₁; exact hl₁₂) hM₁d hV₁ hV₁' dB₁ hdB₁ hB₁
    have hp0 : 0 < c₀ ^ α * ((1 - s₀) / 2) ^ (1 - α) := by positivity
    have hp1 : 0 < c₁ ^ α * ((1 - s₀) / 2) ^ (1 - α) := by positivity
    linarith
  have hQ_lt : Qval α t ρ σ < Qval α t (blockSumChannel ρ) (blockSumChannel σ) := by
    rw [hQ6, hΦρ, hΦσ, hQ3₀, hQ3₁, hQ3m]
    have hs0α : 0 < s₀ ^ (α - 1) := Real.rpow_pos_of_pos hs₀_pos (α - 1)
    have hmul : s₀ ^ (α - 1) * ((1 / 2 : ℝ) * (Qval α t M₀ S₂ + c₀ ^ α * ((1 - s₀) / 2) ^ (1 - α)) +
        (1 / 2 : ℝ) * (Qval α t M₁ S₂ + c₁ ^ α * ((1 - s₀) / 2) ^ (1 - α))) <
        s₀ ^ (α - 1) * (Qval α t Mm S₂ + cm ^ α * ((1 - s₀) / 2) ^ (1 - α)) := by
      linarith
    exact lt_of_mul_lt_mul_left hmul (le_of_lt hs0α)
  refine ⟨6, 3, ρ, σ, blockSumChannel, ?_, ?_, blockSumChannel_isCPTP, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · exact posDef_blockDiag6 (embed3 U₀ 1) (embed3 U₁ 1) hUe₀ hUe₁
        (by rw [hρ₀d, smul_conj_diag]) (by rw [hρ₁d, smul_conj_diag])
        (fun i => by split_ifs; linarith; linarith; linarith)
        (fun i => by split_ifs; linarith; linarith; linarith)
    · rw [blockDiag6_trace, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
      have htr0 : Matrix.trace ρ₀ = 1 := by
        dsimp only [ρ₀]; rw [embed3_trace]
        simp only [Matrix.trace, Matrix.diag_apply, M₀, mat2, Matrix.of_apply, Fin.sum_univ_two]
        dsimp only [c₀]; push_cast; ring
      have htr1 : Matrix.trace ρ₁ = 1 := by
        dsimp only [ρ₁]; rw [embed3_trace]
        simp only [Matrix.trace, Matrix.diag_apply, M₁, mat2, Matrix.of_apply, Fin.sum_univ_two]
        dsimp only [c₁]; push_cast; ring
      rw [htr0, htr1]; norm_num
  · refine ⟨?_, ?_⟩
    · have hσ₀s : (((1 / 2 : ℝ) : ℂ) • σ₀) = 1 * Matrix.diagonal (fun i : Fin 3 =>
          (((1 / 2 : ℝ) * (if h : i.val < 2 then (if (⟨i.val, h⟩ : Fin 2) = 0 then s₀ else (1 - s₀) / 2) else (1 - s₀) / 2) : ℝ) : ℂ)) *
          (1 : CapelCostaRicoFixedTRenyi.Mat 3).conjTranspose := by
        rw [hσ₀d]; ext i j; by_cases hij : i = j
        · subst hij; simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.diagonal_apply_eq]; norm_cast
        · simp [Matrix.diagonal, hij]
      exact posDef_blockDiag6 1 1 (by simp) (by simp) hσ₀s hσ₀s
        (fun i => by split_ifs; linarith; linarith; linarith)
        (fun i => by split_ifs; linarith; linarith; linarith)
    · rw [blockDiag6_trace, Matrix.trace_smul, smul_eq_mul]
      have htrs : Matrix.trace σ₀ = 1 := by
        dsimp only [σ₀]; rw [embed3_trace]
        simp only [Matrix.trace, Matrix.diag_apply, S₂, Matrix.diagonal_apply, Fin.sum_univ_two]
        simp; ring
      rw [htrs]; norm_num
  · rw [hΦρ]
    refine ⟨posDef_embed3 Um hUm hMmd (fun i => by split_ifs; exact hlm₁; exact hlm₂) hcmpos, ?_⟩
    dsimp only [ρm]; rw [embed3_trace]
    simp only [Matrix.trace, Matrix.diag_apply, Mm, mat2, Matrix.of_apply, Fin.sum_univ_two]
    dsimp only [cm, c₀, c₁]; push_cast; ring
  · rw [hΦσ]
    have hS₂' : S₂ = 1 * Matrix.diagonal (fun i : Fin 2 => ((if i = 0 then s₀ else (1 - s₀) / 2 : ℝ) : ℂ)) *
        (1 : CapelCostaRicoFixedTRenyi.Mat 2).conjTranspose := by simp [S₂]
    refine ⟨posDef_embed3 1 (by simp) hS₂' (fun i => by split_ifs; exact hs₀_pos; exact hs₁_pos) hs₁_pos, ?_⟩
    dsimp only [σ₀]; rw [embed3_trace]
    simp only [Matrix.trace, Matrix.diag_apply, S₂, Matrix.diagonal_apply, Fin.sum_univ_two]
    simp; ring
  · rw [divergence_eq_log_Qval, divergence_eq_log_Qval]
    exact div_lt_div_of_pos_right (Real.log_lt_log hQρ_pos hQ_lt) (by linarith)
