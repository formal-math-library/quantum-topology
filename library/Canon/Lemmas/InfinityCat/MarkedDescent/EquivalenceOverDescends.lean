import Canon.InfinityCat.EquivalenceOver
import Canon.Lemmas.InfinityCat.MarkedDescent.Homotopy

/-!
# Descent along an equivalence over the base

CoCartesian sections over a map to the base descend along an equivalence over the base.

## Main results

* `InfinityCat.MarkedPair.descends_of_isEquivalenceOver`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.MarkedPair

variable {X S C K : SSet.{u}} [Quasicategory S] {q : X ⟶ S}

/-- Restriction along a map that is equivalent over the base to the identity is equivalent to the
identity. -/
theorem areNaturallyEquivalent_restriction_of_over (hq : InnerFibration q) {v : K ⟶ S}
    {a b : K ⟶ K} (h : AreNaturallyEquivalentOver v a b) (ha : a ≫ v = v) (hb : b ≫ v = v) :
    AreNaturallyEquivalent (restriction q a ha) (restriction q b hb) := by
  obtain ⟨-, H, h₀, h₁, hH, -⟩ := h
  exact areNaturallyEquivalent_restriction hq H (by rw [hH, ha]) h₀ h₁ ha hb

/-- **Sections descend along an equivalence over the base.** -/
theorem descends_of_isEquivalenceOver (hq : InnerFibration q) {u : C ⟶ S} {v : K ⟶ S}
    {r : C ⟶ K} (h : IsEquivalenceOver u v r) : Descends q v r := by
  obtain ⟨hr, g, hg, h₁, h₂⟩ := h
  have := quasicategory_sectionsOver hq v
  have := quasicategory_sectionsOver hq u
  rw [descends_iff_isEquivalence hr]
  refine ⟨inferInstance, inferInstance, restriction q g hg, ?_, ?_⟩
  · rw [restriction_comp hr hg]
    have := areNaturallyEquivalent_restriction_of_over hq h₂
      (by rw [Category.assoc, hr, hg]) (Category.id_comp v)
    rw [restriction_id] at this
    exact this.symm
  · rw [restriction_comp hg hr]
    have := areNaturallyEquivalent_restriction_of_over hq h₁ (Category.id_comp u)
      (by rw [Category.assoc, hg, hr])
    rw [restriction_id] at this
    exact this.symm

end InfinityCat.MarkedPair
