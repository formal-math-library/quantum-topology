/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Lie.CompactStrata.WeightVectors
import Canon.Lemmas.WittenVolume.Differential

/-!
# The matrix coefficient of a highest weight vector

A highest weight vector `v` and a covector `ξ` of the same weight with `ξ v = 1` have a matrix
coefficient `ξ (exp x) v` that depends on the weight alone.  Hence it is multiplicative in the
weight: the tensor product of two highest weight vectors is one of the sum of the weights.

## Main results

* `FurtherProofs.CoherentStates.dotProduct_exp_mulVec_eq`: it depends on the weight alone;
* `FurtherProofs.CoherentStates.dotProduct_exp_mulVec_add`: it is multiplicative.
-/

open Module LieAlgebra LieStrata Matrix NormedSpace
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

namespace FurtherProofs.CoherentStates

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}
  {b : LieAlgebra.Basis ι H}

variable (b) in
/-- A highest weight vector with a covector of the same weight. -/
structure IsHighestPair {m : Type*} [Fintype m] (ρ : L →ₗ[ℂ] Matrix m m ℂ) (c : ι → ℂ)
    (v ξ : m → ℂ) : Prop where
  /-- The map is a representation. -/
  map_lie : ∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x
  /-- The vector has the weight. -/
  weight : IsWeightVector b ρ c v
  /-- The positive root vectors kill it. -/
  highest : ∀ β : ι → ℤ, 0 ≤ β → β ≠ 0 → ∀ x ∈ b.weightSpace β, ρ x *ᵥ v = 0
  /-- The covector has the weight. -/
  coweight : ∀ j, ξ ᵥ* ρ (b.h j) = c j • ξ
  /-- Their product is one. -/
  dotProduct_eq_one : ξ ⬝ᵥ v = 1

variable {m m' : Type*} [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m']
  {ρ : L →ₗ[ℂ] Matrix m m ℂ} {ρ' : L →ₗ[ℂ] Matrix m' m' ℂ} {c c' : ι → ℂ} {v ξ : m → ℂ}
  {v' ξ' : m' → ℂ}

/-- The direct sum of two representations. -/
def sumRep (ρ : L →ₗ[ℂ] Matrix m m ℂ) (ρ' : L →ₗ[ℂ] Matrix m' m' ℂ) :
    L →ₗ[ℂ] Matrix (m ⊕ m') (m ⊕ m') ℂ where
  toFun x := fromBlocks (ρ x) 0 0 (ρ' x)
  map_add' x y := by simp [fromBlocks_add]
  map_smul' a x := by simp [fromBlocks_smul]

omit [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m'] in
/-- The values of the direct sum. -/
theorem sumRep_apply (x : L) : sumRep ρ ρ' x = fromBlocks (ρ x) 0 0 (ρ' x) := rfl

omit [DecidableEq m] [DecidableEq m'] in
/-- The direct sum acts on both parts. -/
theorem sumRep_mulVec_elim (x : L) (u : m → ℂ) (u' : m' → ℂ) :
    sumRep ρ ρ' x *ᵥ Sum.elim u u' = Sum.elim (ρ x *ᵥ u) (ρ' x *ᵥ u') := by
  rw [sumRep_apply, fromBlocks_mulVec]
  simp

/-- The coefficients of the powers depend on the weight alone. -/
theorem dotProduct_pow_mulVec_eq (h : IsHighestPair b ρ c v ξ) (h' : IsHighestPair b ρ' c v' ξ')
    (x : L) (k : ℕ) : ξ ⬝ᵥ ρ x ^ k *ᵥ v = ξ' ⬝ᵥ ρ' x ^ k *ᵥ v' := by
  classical
  let R : Set (ι → ℤ) := {β | β ≠ 0 ∧ b.weightSpace β ≠ ⊥}
  let f : (ι → ℤ) →+ ℝ :=
    { toFun := fun β => ∑ i, (β i : ℝ)
      map_zero' := by simp
      map_add' := fun β γ => by simp [Finset.sum_add_distrib] }
  have hf0 : ∀ β ∈ R, 0 < f β ∧ 0 ≤ β ∨ f β < 0 := fun β hβ => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hβ.1
    rcases b.nonneg_or_nonpos_of_weightSpace_ne_bot hβ.2 with hb | hb
    · exact Or.inl ⟨Finset.sum_pos' (fun j _ => by exact_mod_cast hb j)
        ⟨i, Finset.mem_univ i, by exact_mod_cast lt_of_le_of_ne (hb i) (Ne.symm hi)⟩, hb⟩
    · exact Or.inr (Finset.sum_neg' (fun j _ => by exact_mod_cast hb j)
        ⟨i, Finset.mem_univ i, by exact_mod_cast lt_of_le_of_ne (hb i) hi⟩)
  have hmap : ∀ x y, sumRep ρ ρ' ⁅x, y⁆ =
      sumRep ρ ρ' x * sumRep ρ ρ' y - sumRep ρ ρ' y * sumRep ρ ρ' x := fun x y => by
    simp only [sumRep_apply, fromBlocks_multiply, h.map_lie, h'.map_lie]
    ext (i | i) (j | j) <;> simp
  have hw : IsWeightVector b (sumRep ρ ρ') c (Sum.elim v v') := fun j => by
    rw [sumRep_mulVec_elim, h.weight, h'.weight]
    ext (i | i) <;> simp
  obtain ⟨T, hwT, hT, hst⟩ := exists_cyclic_submodule hmap f
    (fun β hβ => (hf0 β hβ).elim (fun h => h.1.ne') fun h => h.ne)
    (fun β hβ γ hγ => by
      by_cases h0 : β + γ = 0
      · exact Or.inl h0
      · by_cases hb : b.weightSpace (β + γ) = ⊥
        · exact Or.inr (Or.inr hb)
        · exact Or.inr (Or.inl ⟨h0, hb⟩)) hw
    (fun β hβ hpos y hy => by
      have hβ0 := ((hf0 β hβ).resolve_right hpos.not_gt).2
      rw [sumRep_mulVec_elim, h.highest β hβ0 hβ.1 y hy, h'.highest β hβ0 hβ.1 y hy]
      ext (i | i) <;> simp)
  have hη : ∀ u ∈ Submodule.span ℂ T, Sum.elim ξ (-ξ') ⬝ᵥ u = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      rcases hT u hu with rfl | ⟨δ, -, hδ, hu⟩
      · rw [sumElim_dotProduct_sumElim, neg_dotProduct, h.dotProduct_eq_one,
          h'.dotProduct_eq_one, add_neg_cancel]
      · by_contra hne
        refine absurd (b.eq_of_forall_sum_mul_eq (β := δ) (γ := 0) fun j => ?_) fun h0 => by
          simp [h0] at hδ
        have h1 : Sum.elim ξ (-ξ') ⬝ᵥ sumRep ρ ρ' (b.h j) *ᵥ u =
            c j * (Sum.elim ξ (-ξ') ⬝ᵥ u) := by
          obtain ⟨u₁, u₂, rfl⟩ : ∃ u₁ u₂, u = Sum.elim u₁ u₂ :=
            ⟨u ∘ Sum.inl, u ∘ Sum.inr, (Sum.elim_comp_inl_inr u).symm⟩
          rw [sumRep_mulVec_elim, sumElim_dotProduct_sumElim, sumElim_dotProduct_sumElim,
            neg_dotProduct, neg_dotProduct, dotProduct_mulVec, dotProduct_mulVec, h.coweight,
            h'.coweight, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
          ring
        rw [hu j, dotProduct_smul, smul_eq_mul] at h1
        have h2 := mul_right_cancel₀ hne h1
        rw [shiftWeight, add_eq_left] at h2
        simpa using (by exact_mod_cast h2 : ∑ i, δ i * b.A i j = 0)
    | zero => rw [dotProduct_zero]
    | add u u' _ _ h h' => rw [dotProduct_add, h, h', add_zero]
    | smul a u _ h => rw [dotProduct_smul, h, smul_zero]
  have hstable : ∀ u ∈ Submodule.span ℂ T, sumRep ρ ρ' x *ᵥ u ∈ Submodule.span ℂ T := by
    have hx : x ∈ ⨆ β, b.weightSpace β := by rw [b.iSup_weightSpace]; exact Submodule.mem_top
    induction hx using Submodule.iSup_induction' with
    | mem β y hy =>
      intro u hu
      by_cases h0 : β = 0
      · exact hst β (Or.inl h0) y hy u hu
      by_cases hb : b.weightSpace β = ⊥
      · rw [(Submodule.eq_bot_iff _).1 hb y hy, map_zero, Matrix.zero_mulVec]
        exact zero_mem _
      · exact hst β (Or.inr ⟨h0, hb⟩) y hy u hu
    | zero => intro u _; rw [map_zero, Matrix.zero_mulVec]; exact zero_mem _
    | add y z _ _ hy hz =>
      intro u hu
      rw [map_add, Matrix.add_mulVec]
      exact add_mem (hy u hu) (hz u hu)
  have hpow : ∀ k : ℕ, sumRep ρ ρ' x ^ k *ᵥ Sum.elim v v' ∈ Submodule.span ℂ T := fun k => by
    induction k with
    | zero => rw [pow_zero, one_mulVec]; exact Submodule.subset_span hwT
    | succ k ih => rw [pow_succ', ← mulVec_mulVec]; exact hstable _ ih
  have key := hη _ (hpow k)
  rw [sumRep_apply, fromBlocks_diagonal_pow, fromBlocks_mulVec, sumElim_dotProduct_sumElim,
    neg_dotProduct] at key
  simpa [add_neg_eq_zero] using key

/-- **The matrix coefficient of a highest weight vector depends on the weight alone.** -/
theorem dotProduct_exp_mulVec_eq (h : IsHighestPair b ρ c v ξ) (h' : IsHighestPair b ρ' c v' ξ')
    (x : L) : ξ ⬝ᵥ exp (ρ x) *ᵥ v = ξ' ⬝ᵥ exp (ρ' x) *ᵥ v' := by
  let T : Matrix m m ℂ →ₗ[ℂ] ℂ :=
    (dotProductBilin ℂ ℂ ξ).comp ((Matrix.mulVecBilin ℂ ℂ).flip v)
  let T' : Matrix m' m' ℂ →ₗ[ℂ] ℂ :=
    (dotProductBilin ℂ ℂ ξ').comp ((Matrix.mulVecBilin ℂ ℂ).flip v')
  have h1 := (exp_series_hasSum_exp' (𝕂 := ℂ) (ρ x)).map T T.continuous_of_finiteDimensional
  have h2 := (exp_series_hasSum_exp' (𝕂 := ℂ) (ρ' x)).map T' T'.continuous_of_finiteDimensional
  refine h1.unique (h2.congr_fun fun k => ?_)
  simp only [Function.comp_apply, map_smul]
  exact congrArg _ (dotProduct_pow_mulVec_eq h h' x k)

/-! ### Tensor products -/

/-- The tensor product of two representations. -/
def tensorLie (ρ : L →ₗ[ℂ] Matrix m m ℂ) (ρ' : L →ₗ[ℂ] Matrix m' m' ℂ) :
    L →ₗ[ℂ] Matrix (m × m') (m × m') ℂ where
  toFun x := ρ x ⊗ₖ 1 + 1 ⊗ₖ ρ' x
  map_add' x y := by
    rw [map_add, map_add, add_kronecker, kronecker_add]
    abel
  map_smul' a x := by
    rw [map_smul, map_smul, smul_kronecker, kronecker_smul, smul_add, RingHom.id_apply]

omit [DecidableEq m] [DecidableEq m'] in
/-- A product of matrices applied to a product of vectors. -/
theorem kronecker_mulVec_mul (A : Matrix m m ℂ) (B : Matrix m' m' ℂ) (u : m → ℂ) (u' : m' → ℂ) :
    (A ⊗ₖ B) *ᵥ (fun p => u p.1 * u' p.2) = fun p => (A *ᵥ u) p.1 * (B *ᵥ u') p.2 := by
  ext ⟨i, j⟩
  simp only [mulVec, dotProduct, kronecker_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq m] [DecidableEq m'] in
/-- A product of covectors applied to a product of matrices. -/
theorem vecMul_kronecker_mul (A : Matrix m m ℂ) (B : Matrix m' m' ℂ) (u : m → ℂ) (u' : m' → ℂ) :
    (fun p : m × m' => u p.1 * u' p.2) ᵥ* (A ⊗ₖ B) = fun p => (u ᵥ* A) p.1 * (u' ᵥ* B) p.2 := by
  ext ⟨i, j⟩
  simp only [vecMul, dotProduct, kronecker_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq m] [DecidableEq m'] in
/-- The product of products of vectors. -/
theorem dotProduct_mul_mul (u w : m → ℂ) (u' w' : m' → ℂ) :
    (fun p : m × m' => u p.1 * u' p.2) ⬝ᵥ (fun p => w p.1 * w' p.2) = (u ⬝ᵥ w) * (u' ⬝ᵥ w') := by
  simp only [dotProduct, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The exponential in a tensor product. -/
theorem exp_tensorLie (x : L) : exp (tensorLie ρ ρ' x) = exp (ρ x) ⊗ₖ exp (ρ' x) := by
  let +nondep : NormedAlgebra ℚ (Matrix (m × m') (m × m') ℂ) := .restrictScalars ℚ ℝ _
  let +nondep : NormedAlgebra ℚ (Matrix m m ℂ) := .restrictScalars ℚ ℝ _
  let +nondep : NormedAlgebra ℚ (Matrix m' m' ℂ) := .restrictScalars ℚ ℝ _
  let F : Matrix m m ℂ →+* Matrix (m × m') (m × m') ℂ :=
    { toFun := fun A => A ⊗ₖ 1
      map_one' := one_kronecker_one
      map_mul' := fun A B => by rw [← mul_kronecker_mul, mul_one]
      map_zero' := zero_kronecker _
      map_add' := fun A B => add_kronecker _ _ _ }
  let F' : Matrix m' m' ℂ →+* Matrix (m × m') (m × m') ℂ :=
    { toFun := fun A => 1 ⊗ₖ A
      map_one' := one_kronecker_one
      map_mul' := fun A B => by rw [← mul_kronecker_mul, mul_one]
      map_zero' := kronecker_zero _
      map_add' := fun A B => kronecker_add _ _ _ }
  have hF : Continuous F := continuous_matrix fun p q =>
    (continuous_id.matrix_elem p.1 q.1).mul continuous_const
  have hF' : Continuous F' := continuous_matrix fun p q =>
    continuous_const.mul (continuous_id.matrix_elem p.2 q.2)
  have h1 : exp (ρ x ⊗ₖ (1 : Matrix m' m' ℂ)) = exp (ρ x) ⊗ₖ 1 := (map_exp F hF (ρ x)).symm
  have h2 : exp ((1 : Matrix m m ℂ) ⊗ₖ ρ' x) = 1 ⊗ₖ exp (ρ' x) := (map_exp F' hF' (ρ' x)).symm
  have hcomm : Commute (ρ x ⊗ₖ (1 : Matrix m' m' ℂ)) ((1 : Matrix m m ℂ) ⊗ₖ ρ' x) := by
    show _ * _ = _ * _
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, one_mul, mul_one, one_mul]
  show exp (ρ x ⊗ₖ 1 + 1 ⊗ₖ ρ' x) = _
  rw [Matrix.exp_add_of_commute _ _ hcomm, h1, h2, ← mul_kronecker_mul, mul_one, one_mul]

/-- The tensor product of highest weight vectors. -/
theorem IsHighestPair.tensor (h : IsHighestPair b ρ c v ξ) (h' : IsHighestPair b ρ' c' v' ξ') :
    IsHighestPair b (tensorLie ρ ρ') (c + c') (fun p => v p.1 * v' p.2)
      fun p => ξ p.1 * ξ' p.2 where
  map_lie x y := by
    show ρ ⁅x, y⁆ ⊗ₖ 1 + 1 ⊗ₖ ρ' ⁅x, y⁆ = (ρ x ⊗ₖ 1 + 1 ⊗ₖ ρ' x) * (ρ y ⊗ₖ 1 + 1 ⊗ₖ ρ' y) -
      (ρ y ⊗ₖ 1 + 1 ⊗ₖ ρ' y) * (ρ x ⊗ₖ 1 + 1 ⊗ₖ ρ' x)
    have h1 : ∀ A B : Matrix m m ℂ, (A - B) ⊗ₖ (1 : Matrix m' m' ℂ) = A ⊗ₖ 1 - B ⊗ₖ 1 :=
      fun A B => by ext; simp [sub_mul]
    have h2 : ∀ A B : Matrix m' m' ℂ, (1 : Matrix m m ℂ) ⊗ₖ (A - B) = 1 ⊗ₖ A - 1 ⊗ₖ B :=
      fun A B => by ext; simp [mul_sub]
    rw [h.map_lie, h'.map_lie, h1, h2]
    simp only [mul_add, add_mul, ← mul_kronecker_mul, mul_one, one_mul]
    abel
  weight j := by
    show (ρ (b.h j) ⊗ₖ 1 + 1 ⊗ₖ ρ' (b.h j)) *ᵥ _ = _
    rw [add_mulVec, kronecker_mulVec_mul, kronecker_mulVec_mul, h.weight, h'.weight, one_mulVec,
      one_mulVec]
    ext p
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  highest β hβ hβ0 x hx := by
    show (ρ x ⊗ₖ 1 + 1 ⊗ₖ ρ' x) *ᵥ _ = _
    rw [add_mulVec, kronecker_mulVec_mul, kronecker_mulVec_mul, h.highest β hβ hβ0 x hx,
      h'.highest β hβ hβ0 x hx]
    ext p
    simp
  coweight j := by
    show _ ᵥ* (ρ (b.h j) ⊗ₖ 1 + 1 ⊗ₖ ρ' (b.h j)) = _
    rw [vecMul_add, vecMul_kronecker_mul, vecMul_kronecker_mul, h.coweight, h'.coweight, vecMul_one,
      vecMul_one]
    ext p
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  dotProduct_eq_one := by
    rw [dotProduct_mul_mul, h.dotProduct_eq_one, h'.dotProduct_eq_one, one_mul]

/-- **The coefficient is multiplicative in the weight.** -/
theorem dotProduct_exp_mulVec_add {m'' : Type*} [Fintype m''] [DecidableEq m'']
    {ρ'' : L →ₗ[ℂ] Matrix m'' m'' ℂ} {v'' ξ'' : m'' → ℂ} (h : IsHighestPair b ρ c v ξ)
    (h' : IsHighestPair b ρ' c' v' ξ') (h'' : IsHighestPair b ρ'' (c + c') v'' ξ'') (x : L) :
    ξ'' ⬝ᵥ exp (ρ'' x) *ᵥ v'' = (ξ ⬝ᵥ exp (ρ x) *ᵥ v) * (ξ' ⬝ᵥ exp (ρ' x) *ᵥ v') := by
  rw [dotProduct_exp_mulVec_eq h'' (h.tensor h') x, exp_tensorLie, kronecker_mulVec_mul,
    dotProduct_mul_mul]

end FurtherProofs.CoherentStates
