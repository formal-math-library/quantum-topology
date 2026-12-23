import Canon.Lemmas.FurtherTheory.SphereLinkValue.ClosedTangles
import Canon.Lemmas.FurtherTheory.SphereLinkValue.NestedArcs

/-!
# The number of a framed link does not depend on the cuts

Tangles that are cut out of framed links of space which are isotopic up to the order of their
components have the same number at every point of the coend.

## Main results

* `FurtherTheory.cutCups_comp_eq`: the tangles have the same closure.
* `FurtherTheory.linkNumber_eq_of_equivalent`: they have the same number.
-/

universe v u

open TangleB CategoryTheory MonoidalCategory Lyubashenko

namespace FurtherTheory

/-- Tangles of equivalent framed links are closed by the little arcs to the same class. -/
theorem cutCups_comp_eq {m : ℕ} {f f' : FT.of (cutWord m) ⟶ FT.of []}
    {L L' : Knot.FramedLink (ℝ × ℝ × ℝ) m} (h : IsCutTangle f L) (h' : IsCutTangle f' L')
    (e : L.Equivalent L') : cutCups m ≫ f = cutCups m ≫ f' := by
  obtain ⟨-, -, _, _, _, _, S, T, P, hS, hT, hP, -, hL⟩ := h
  obtain ⟨-, -, _, _, _, _, S', T', P', hS', hT', hP', -, hL'⟩ := h'
  exact (FT.isClassOf_comp_of_isProduct hS hT hP).eq
    ((FT.isClassOf_comp_of_isProduct hS' hT' hP').of_freeEndIsotopic
      (freeEndIsotopic_of_equivalent
        (hL'.equivalent.trans (e.symm.trans hL.symm.equivalent))))

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  [Preadditive C] [MonoidalPreadditive C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} (hF : TensorCat.IsDualCoend (𝟭 C) F i)

/-- **The number of a framed link** is the same for all cuts of all links that are isotopic to it up
to the order of the components. -/
theorem linkNumber_eq_of_equivalent {m : ℕ} {f f' : FT.of (cutWord m) ⟶ FT.of []}
    {L L' : Knot.FramedLink (ℝ × ℝ × ℝ) m} (h : IsCutTangle f L) (h' : IsCutTangle f' L')
    (e : L.Equivalent L') {Φ Φ' : BraidRep.tensorPow F m ⟶ 𝟙_ C}
    (hΦ : IsInducedMorphism hθ (𝟭 C) hF h Φ) (hΦ' : IsInducedMorphism hθ (𝟭 C) hF h' Φ')
    (Λ : 𝟙_ C ⟶ F) : linkNumber hθ (𝟭 C) hΦ Λ = linkNumber hθ (𝟭 C) hΦ' Λ := by
  rw [linkNumber_eq_cutNumber hθ hF h hΦ, linkNumber_eq_cutNumber hθ hF h' hΦ']
  exact eq_of_cutCups_comp_eq (isExchangeable_cutNumber hθ hF Λ) ⟨h.1, h.2.1⟩ ⟨h'.1, h'.2.1⟩
    (cutCups_comp_eq h h' e)

end FurtherTheory
