import Canon.AlgebraicTopology.Quasicategory.ExactFunctor
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# The objects of `Cat_∞^⋆` under equivalence

Equivalent quasicategories have colimits of the same shapes, so they are idempotent complete, and
have finite colimits, together.

## Main results

* `FoundationalLemmas.exists_isColimitCocone_iff_of_isEquivalence`: colimits of one shape.
* `FoundationalLemmas.isIdempotentComplete_and_hasFiniteColimits_iff_of_isEquivalence`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

namespace FoundationalLemmas

variable {X Y : SSet.{u}}

/-- Quasicategories joined by a trivial fibration have colimits of each shape together. -/
theorem exists_isColimitCocone_iff_of_trivialFibration [Quasicategory X] [Quasicategory Y]
    {π : X ⟶ Y} (hπ : trivialFibrations π) (K : SSet.{u}) :
    (∀ p : K ⟶ X, ∃ c : (coconeSpace p) _⦋0⦌, IsColimitCocone c) ↔
      ∀ q : K ⟶ Y, ∃ c : (coconeSpace q) _⦋0⦌, IsColimitCocone c := by
  obtain ⟨s, hs⟩ := SSet.exists_section_of_trivialFibrations hπ
  constructor
  · intro h q
    obtain ⟨c, hc⟩ := h (q ≫ s)
    obtain ⟨c', hc', hx⟩ := InfinityCat.exists_cocone_map π c
    have hc'' := (InfinityCat.isColimitCocone_sset_iff_of_trivialFibration hπ hc' hx).2 hc
    have e : (q ≫ s) ≫ π = q := by rw [Category.assoc, hs, Category.comp_id]
    exact e ▸ ⟨c', hc''⟩
  · intro h p
    obtain ⟨c', hc'⟩ := h (p ≫ π)
    have hx : π.app _ (s.app _ (coconeApex c')) = coconeApex c' :=
      congrArg (fun φ : Y ⟶ Y ↦ φ.app _ (coconeApex c')) hs
    obtain ⟨c, hc, ha⟩ := InfinityCat.exists_cocone_lift hπ rfl c' _ hx
    exact ⟨c, (InfinityCat.isColimitCocone_sset_iff_of_trivialFibration hπ hc (ha ▸ hx)).1 hc'⟩

/-- Equivalent quasicategories have colimits of each shape together. -/
theorem exists_isColimitCocone_iff_of_isEquivalence {F : X ⟶ Y}
    (hF : InfinityCat.IsEquivalence F) (K : SSet.{u}) :
    (∀ p : K ⟶ X, ∃ c : (coconeSpace p) _⦋0⦌, IsColimitCocone c) ↔
      ∀ q : K ⟶ Y, ∃ c : (coconeSpace q) _⦋0⦌, IsColimitCocone c := by
  have := hF.1
  have := hF.2.1
  obtain ⟨Z, a, b, i, ha, hb, -, -⟩ := hF.exists_trivialFibrations
  have : Quasicategory Z := quasicategory_of_trivialFibrations hb
  exact (exists_isColimitCocone_iff_of_trivialFibration ha K).symm.trans
    (exists_isColimitCocone_iff_of_trivialFibration hb K)

/-- Equivalent quasicategories are idempotent complete with finite colimits together. -/
theorem isIdempotentComplete_and_hasFiniteColimits_iff_of_isEquivalence {F : X ⟶ Y}
    (hF : InfinityCat.IsEquivalence F) :
    (IsIdempotentComplete X ∧ SSet.HasFiniteColimits X) ↔
      IsIdempotentComplete Y ∧ SSet.HasFiniteColimits Y :=
  and_congr (exists_isColimitCocone_iff_of_isEquivalence hF _)
    ⟨fun h K _ ↦ (exists_isColimitCocone_iff_of_isEquivalence hF K).1 (h K),
      fun h K _ ↦ (exists_isColimitCocone_iff_of_isEquivalence hF K).2 (h K)⟩

end FoundationalLemmas
