/-
Algebra augmentations of an endomorphism of a simple object.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Components
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Retraction
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Characters of a monad on a simple object

On an object with simple identity in a linear bicategory with finite semisimple categories of
endomorphisms, distinct algebra augmentations of a monad are linearly independent, as characters
are, so there are finitely many.

* `HigherFusion.Reduction.linearIndependent_isAlgebra`: linear independence.
* `HigherFusion.Reduction.finite_isAlgebra`: finiteness.
-/

universe w w' v u

open CategoryTheory Bicategory Limits

namespace HigherFusion.Reduction

variable (k : Type w) [Field k] [IsAlgClosed k] {D : Type u} [Bicategory.{w', v} D]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)]
  {X : D} {t : X ⟶ X} (μ : t ≫ t ⟶ t) (η : 𝟙 X ⟶ t)

omit [IsAlgClosed k] in
/-- An element of the monad acting on an augmentation multiplies it by its value. -/
theorem translate_comp {ε : t ⟶ 𝟙 X} (h : IsAlgebra μ η ε) (x : 𝟙 X ⟶ t) {a : k}
    (ha : x ≫ ε = a • 𝟙 (𝟙 X)) : ((λ_ t).inv ≫ x ▷ t ≫ μ) ≫ ε = a • ε := by
  calc _ = 𝟙 t ⊗≫ (x ▷ t ≫ t ◁ ε) ⊗≫ ε := by rw [Category.assoc, Category.assoc, h.mul]; bicategory
    _ = 𝟙 t ⊗≫ ε ⊗≫ (x ≫ ε) ⊗≫ 𝟙 (𝟙 X) := by rw [← whisker_exchange]; bicategory
    _ = _ := by rw [ha]; simp [bicategoricalComp]

variable (hX : Linear.IsFiniteSemisimple k (X ⟶ X)) [Simple (𝟙 X)]

include hX in
/-- Distinct algebra augmentations are linearly independent. -/
theorem linearIndependent_isAlgebra :
    LinearIndependent k (fun ε : {ε : t ⟶ 𝟙 X // IsAlgebra μ η ε} => ε.1) := by
  classical
  have := hX.1
  have hsc : ∀ f : 𝟙 X ⟶ 𝟙 X, ∃ a : k, f = a • 𝟙 (𝟙 X) :=
    SemisimpleAbelian.exists_smul_id_of_division k
      (fun f => (eq_or_ne f 0).imp_right hX.isIso_of_ne_zero) (hX.2.1 _ _)
  choose val hval using hsc
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction with
  | empty => simp
  | @insert ε₀ s hε₀ ih =>
    intro c hc
    have key : ∀ x : 𝟙 X ⟶ t, ∀ ε ∈ s, c ε * (val (x ≫ ε.1) - val (x ≫ ε₀.1)) = 0 := by
      intro x
      refine ih _ ?_
      have h₁ : ∑ ε ∈ insert ε₀ s, (c ε * (val (x ≫ ε.1) - val (x ≫ ε₀.1))) • ε.1 = 0 := by
        simp only [mul_sub, sub_smul, Finset.sum_sub_distrib]
        have e : ∀ ε : {ε : t ⟶ 𝟙 X // IsAlgebra μ η ε}, (c ε * val (x ≫ ε.1)) • ε.1 =
            ((λ_ t).inv ≫ x ▷ t ≫ μ) ≫ (c ε • ε.1) := fun ε => by
          rw [Linear.comp_smul, translate_comp k μ η ε.2 x (hval _), smul_smul]
        simp only [e, mul_comm _ (val (x ≫ ε₀.1)), mul_smul]
        rw [← Preadditive.comp_sum, hc, ← Finset.smul_sum, hc, comp_zero, smul_zero, sub_zero]
      rwa [Finset.sum_insert hε₀, sub_self, mul_zero, zero_smul, zero_add] at h₁
    have hs : ∀ ε ∈ s, c ε = 0 := by
      intro ε hε
      by_contra hne
      have hd : ε.1 - ε₀.1 ≠ 0 := sub_ne_zero.2 fun h => hε₀ (Subtype.ext h ▸ hε)
      obtain ⟨x, hx⟩ := exists_section_of_simple hd
      have := key x ε hε
      rw [mul_eq_zero, or_iff_right hne, sub_eq_zero] at this
      rw [Preadditive.comp_sub, hval (x ≫ ε.1), hval (x ≫ ε₀.1), this, sub_self] at hx
      exact id_nonzero (𝟙 X) hx.symm
    have h0 : c ε₀ = 0 := by
      rw [Finset.sum_insert hε₀, Finset.sum_eq_zero (fun ε hε => by rw [hs ε hε, zero_smul]),
        add_zero] at hc
      by_contra hne
      have : (η ≫ ε₀.1) = 0 := by
        rw [← one_smul k ε₀.1, ← inv_mul_cancel₀ hne, mul_smul, hc, smul_zero, comp_zero]
      rw [ε₀.2.one] at this
      exact id_nonzero (𝟙 X) this
    intro ε hε
    rcases Finset.mem_insert.1 hε with rfl | h
    exacts [h0, hs ε h]

include hX in
/-- A monad on an object with simple identity has finitely many algebra augmentations. -/
theorem finite_isAlgebra : Finite {ε : t ⟶ 𝟙 X // IsAlgebra μ η ε} :=
  haveI := hX.2.1 t (𝟙 X)
  (linearIndependent_isAlgebra k μ η hX).finite

end HigherFusion.Reduction
