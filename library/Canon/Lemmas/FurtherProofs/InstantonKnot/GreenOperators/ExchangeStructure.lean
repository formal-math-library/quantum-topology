/-
Complex structures on two copies which exchange parts of them.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Commutators

/-!
# Complex structures which exchange two copies

Let `K` and `K'` be complex structures on parts of two Hilbert spaces, and let `A` identify the
other parts. Then there is a complex structure on the sum of the two spaces.

## Main definitions

* `FurtherProofs.InstantonKnot.exchange K K' A`: the operator `(a, b) ↦ (K a - A† b, A a + K' b)`.
* `FurtherProofs.InstantonKnot.IsExchange K K' A`: this is a complex structure.

## Main results

* `FurtherProofs.InstantonKnot.IsExchange.comp_self`: complex structures.
* `FurtherProofs.InstantonKnot.IsExchange.sum`: sums.
* `FurtherProofs.InstantonKnot.HasCommutator.exchange`: the commutator.
-/

open ContinuousLinearMap (adjoint)
open WithLp
open scoped RealInnerProductSpace

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H₁ H₂ H₃ H₄ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] [NormedAddCommGroup H₃]
  [InnerProductSpace ℝ H₃] [CompleteSpace H₃] [NormedAddCommGroup H₄] [InnerProductSpace ℝ H₄]
  [CompleteSpace H₄] {K : H₁ →L[ℝ] H₁} {K' : H₂ →L[ℝ] H₂} {A : H₁ →L[ℝ] H₂} {L : H₃ →L[ℝ] H₃}
  {L' : H₄ →L[ℝ] H₄} {B : H₃ →L[ℝ] H₄}

/-- The adjoint of an operator on pairs. -/
theorem adjoint_blockTerm (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃) (C : H₁ →L[ℝ] H₄) (D : H₂ →L[ℝ] H₄) :
    adjoint (blockTerm A B C D) = blockTerm (adjoint A) (adjoint C) (adjoint B) (adjoint D) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun p q => ?_).symm
  simp only [WithLp.prod_inner_apply]
  change ⟪adjoint A p.fst + adjoint C p.snd, q.fst⟫ + ⟪adjoint B p.fst + adjoint D p.snd, q.snd⟫ =
    ⟪p.fst, A q.fst + B q.snd⟫ + ⟪p.snd, C q.fst + D q.snd⟫
  simp only [inner_add_left, inner_add_right, ContinuousLinearMap.adjoint_inner_left]
  ring

omit [CompleteSpace H₁] [CompleteSpace H₂] [CompleteSpace H₃] [CompleteSpace H₄] in
private theorem blockTerm_neg (A : H₁ →L[ℝ] H₂) (B : H₃ →L[ℝ] H₄) :
    blockTerm (-A) 0 0 (-B) = -blockTerm A 0 0 B := by
  refine ContinuousLinearMap.ext fun p => ofLp_injective 2 (Prod.ext ?_ ?_)
  · change -A p.fst + 0 = -(A p.fst + 0)
    abel
  · change 0 + -B p.snd = -(0 + B p.snd)
    abel

omit [CompleteSpace H₁] [CompleteSpace H₂] in
private theorem blockTerm_sub_id (A : H₁ →L[ℝ] H₁) (B : H₂ →L[ℝ] H₂) :
    blockTerm (A - .id ℝ H₁) 0 0 (B - .id ℝ H₂) = blockTerm A 0 0 B - .id ℝ _ := by
  refine ContinuousLinearMap.ext fun p => ofLp_injective 2 (Prod.ext ?_ ?_)
  · change A p.fst - p.fst + 0 = A p.fst + 0 - p.fst
    abel
  · change 0 + (B p.snd - p.snd) = 0 + B p.snd - p.snd
    abel

/-- The operator `(a, b) ↦ (K a - A† b, A a + K' b)`. -/
def exchange (K : H₁ →L[ℝ] H₁) (K' : H₂ →L[ℝ] H₂) (A : H₁ →L[ℝ] H₂) :
    WithLp 2 (H₁ × H₂) →L[ℝ] WithLp 2 (H₁ × H₂) := blockTerm K (-adjoint A) A K'

/-- Where `A` is an isometry it exchanges the two copies, and elsewhere `K` and `K'` are complex
structures. -/
structure IsExchange (K : H₁ →L[ℝ] H₁) (K' : H₂ →L[ℝ] H₂) (A : H₁ →L[ℝ] H₂) : Prop where
  left_comp_self : K ∘L K = adjoint A ∘L A - .id ℝ H₁
  right_comp_self : K' ∘L K' = A ∘L adjoint A - .id ℝ H₂
  comp_left : A ∘L K = -(K' ∘L A)
  adjoint_left : adjoint K = -K
  adjoint_right : adjoint K' = -K'

namespace IsExchange

/-- **Complex structures.** -/
theorem comp_self (h : IsExchange K K' A) :
    exchange K K' A ∘L exchange K K' A = -.id ℝ (WithLp 2 (H₁ × H₂)) := by
  have h1 : K ∘L adjoint A = -(adjoint A ∘L K') := by
    have h2 := congrArg adjoint h.comp_left
    rw [ContinuousLinearMap.adjoint_comp, map_neg, ContinuousLinearMap.adjoint_comp, h.adjoint_left,
      h.adjoint_right] at h2
    rw [← neg_eq_iff_eq_neg]
    simpa using h2
  rw [exchange, blockTerm_comp, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg,
    ContinuousLinearMap.comp_neg, ContinuousLinearMap.neg_comp, h.left_comp_self, h.right_comp_self,
    h.comp_left, h1]
  refine ContinuousLinearMap.ext fun p => ofLp_injective 2 (Prod.ext ?_ ?_)
  · change (adjoint A (A p.fst) - p.fst + -adjoint A (A p.fst)) +
      (- -adjoint A (K' p.snd) + -adjoint A (K' p.snd)) = -p.fst
    abel
  · change (-K' (A p.fst) + K' (A p.fst)) + (-A (adjoint A p.snd) +
      (A (adjoint A p.snd) - p.snd)) = -p.snd
    abel

theorem adjoint_exchange (h : IsExchange K K' A) :
    adjoint (exchange K K' A) = -exchange K K' A := by
  rw [exchange, adjoint_blockTerm, h.adjoint_left, h.adjoint_right, map_neg,
    ContinuousLinearMap.adjoint_adjoint]
  refine ContinuousLinearMap.ext fun p => ofLp_injective 2 (Prod.ext ?_ ?_)
  · change -K p.fst + adjoint A p.snd = -(K p.fst + -adjoint A p.snd)
    abel
  · change -A p.fst + -K' p.snd = -(A p.fst + K' p.snd)
    abel

/-- **Sums.** -/
theorem sum (h : IsExchange K K' A) (h' : IsExchange L L' B) :
    IsExchange (blockTerm K 0 0 L) (blockTerm K' 0 0 L') (blockTerm A 0 0 B) := by
  constructor
  · rw [adjoint_blockTerm, blockTerm_comp, blockTerm_comp]
    simp only [map_zero, ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp, add_zero,
      zero_add, h.left_comp_self, h'.left_comp_self]
    exact blockTerm_sub_id _ _
  · rw [adjoint_blockTerm, blockTerm_comp, blockTerm_comp]
    simp only [map_zero, ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp, add_zero,
      zero_add, h.right_comp_self, h'.right_comp_self]
    exact blockTerm_sub_id _ _
  · rw [blockTerm_comp, blockTerm_comp]
    simp only [ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp, add_zero, zero_add,
      h.comp_left, h'.comp_left]
    exact blockTerm_neg (K' ∘L A) (L' ∘L B)
  · rw [adjoint_blockTerm, map_zero, map_zero, h.adjoint_left, h'.adjoint_left]
    exact blockTerm_neg K L
  · rw [adjoint_blockTerm, map_zero, map_zero, h.adjoint_right, h'.adjoint_right]
    exact blockTerm_neg K' L'

end IsExchange

/-- **The commutator.** -/
theorem HasCommutator.exchange {R₁ : PathOperator H₁} {R₂ : PathOperator H₂} {K₀ : H₁ →L[ℝ] H₁}
    {K₀' : H₂ →L[ℝ] H₂} {A₀ : H₁ →L[ℝ] H₂} {A₀' : H₂ →L[ℝ] H₁} (hK : HasCommutator R₁ R₁ K K₀)
    (hK' : HasCommutator R₂ R₂ K' K₀') (hA : HasCommutator R₁ R₂ A A₀)
    (hA' : HasCommutator R₂ R₁ (ContinuousLinearMap.adjoint A) A₀') :
    HasCommutator (greenSum R₁ R₂) (greenSum R₁ R₂) (InstantonKnot.exchange K K' A)
      (InstantonKnot.blockTerm K₀ (-A₀') A₀ K₀') :=
  hK.blockTerm hA'.neg hA hK'

end FurtherProofs.InstantonKnot
