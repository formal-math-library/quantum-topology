/-
The summands of Khovanov's arc algebra as summands of the arc algebras of a Frobenius algebra.
-/
import Canon.Lemmas.Links2.ArcAlgebra.Khovanov
import Canon.Lemmas.Links2.ArcAlgebra.Trace
import Canon.Lemmas.Links3.Khovanov.SummandProduct

/-!
# The summands of Khovanov's arc algebra, for his Frobenius algebra

For a commutative Frobenius algebra `A` the module `F_A(W(b)a)` is the tensor power of `A` over the
circles of `W(b)a`.  For Khovanov's Frobenius algebra and two crossingless matchings it is the
summand `_b(Hⁿ)_a` of his arc algebra, and the identification of that summand with a tensor power is
the renaming of the circles.
-/

open KhovanovArc Published3.ArcAlgebra
open Published2.ArcAlgebra (circleEquiv coordinates khovanovEquiv ofMatching single single_of_ne
  single_same)
open scoped DualNumber TensorProduct

noncomputable section

namespace Published3.ArcSummandTensor

attribute [local instance] KhovanovB.coalgebra KhovanovB.frobeniusAlgebra_coalgebra

variable {n : ℕ} (b a : Matching n)

open scoped Classical in
/-- An element of `F_A(W(b)a)` lies in the summand `_b(Hⁿ)_a` of Khovanov's arc algebra. -/
theorem khovanovEquiv_single_mem (y : Published2.ArcAlgebra.Summand ℤ ℤ[ε] (ofMatching b)
    (ofMatching a)) : khovanovEquiv n (single ℤ ℤ[ε] ofMatching b a y) ∈ summand b a := by
  rintro ⟨⟨a', b'⟩, ℓ⟩ h
  by_contra h'
  refine h ?_
  have h₀ : b' ≠ b ∨ a' ≠ a := by
    by_contra h''
    simp only [not_or, not_not] at h''
    exact h' (Prod.ext h''.2 h''.1)
  exact (congrArg _ (single_of_ne ℤ ℤ[ε] ofMatching y h₀)).trans (map_zero _)

open scoped Classical in
/-- **The summand** `_b(Hⁿ)_a` of Khovanov's arc algebra is `F_A(W(b)a)` for his Frobenius algebra
`A`. -/
theorem mem_summand_iff (x : KhovanovArc.ArcAlgebra n) : x ∈ summand b a ↔
    ∃ y : Published2.ArcAlgebra.Summand ℤ ℤ[ε] (ofMatching b) (ofMatching a),
      khovanovEquiv n (single ℤ ℤ[ε] ofMatching b a y) = x := by
  refine ⟨fun hx => ⟨(khovanovEquiv n).symm x b a, ?_⟩, fun ⟨y, hy⟩ =>
    hy ▸ khovanovEquiv_single_mem b a y⟩
  refine (RingEquiv.eq_symm_apply _).1 (funext fun b' => funext fun a' => ?_)
  by_cases h : b' = b ∧ a' = a
  · obtain ⟨rfl, rfl⟩ := h
    exact single_same ℤ ℤ[ε] ofMatching b' a' _
  · rw [single_of_ne ℤ ℤ[ε] ofMatching _ (not_and_or.1 h)]
    refine (Finset.sum_eq_zero fun ℓ _ => ?_).symm
    have h₀ : (x : CoordinateVector n) ⟨(a', b'), fun C => ℓ (circleEquiv a' b' C)⟩ = 0 := by
      by_contra h'
      have h'' := hx _ h'
      exact h ⟨congrArg Prod.snd h'', congrArg Prod.fst h''⟩
    rw [h₀, zero_smul]

open scoped Classical in
/-- **The tensor powers.** The tensor with one factor for every circle of `W(b)a` is the same for the
two notions, up to the names of the circles. -/
theorem summandEquiv_single (y : Published2.ArcAlgebra.Summand ℤ ℤ[ε] (ofMatching b)
    (ofMatching a)) : summandEquiv b a ⟨_, khovanovEquiv_single_mem b a y⟩ =
      PiTensorProduct.reindex ℤ (fun _ => ℤ[ε]) (circleEquiv a b).symm y := by
  refine LabelTensor.ext_evalAt fun ℓ => ?_
  refine (evalAt_summandEquiv _ ℓ).trans ?_
  change LabelTensor.evalAt (fun C => ℓ ((circleEquiv a b).symm C))
    (single ℤ ℤ[ε] ofMatching b a y b a) = _
  rw [single_same, ← LabelTensor.sum_evalAt_smul_pure y]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun ℓ' _ => congrArg _ ?_
  have h : PiTensorProduct.reindex ℤ (fun _ => ℤ[ε]) (circleEquiv a b).symm
      (LabelTensor.pure ℓ') = LabelTensor.pure (fun C => ℓ' (circleEquiv a b C)) :=
    PiTensorProduct.reindex_tprod ..
  refine (LabelTensor.evalAt_pure _ _).trans (Eq.trans ?_
    ((congrArg _ h).trans (LabelTensor.evalAt_pure _ _)).symm)
  exact if_congr ((circleEquiv a b).comp_symm_eq ..) rfl rfl

end Published3.ArcSummandTensor
