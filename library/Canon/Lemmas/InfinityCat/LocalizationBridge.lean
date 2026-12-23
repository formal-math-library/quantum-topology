import Canon.InfinityCat.Localization
import Canon.Lemmas.InfinityCat.LocalizationRestriction

/-!
# The two forms of the universal property of a localisation

`InfinityCat.IsLocalization` asks restriction to be an equivalence onto the functors that invert
the edges; `SSet.IsLocalizationAt` asks the same of the homotopy categories of the functor
categories.  For maps between quasicategories they agree.

## Main results

* `InfinityCat.invertingFunctors_eq`, `InfinityCat.isLocalization_of_isLocalizationAt_mem`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet

namespace InfinityCat

variable {C D E : SSet.{u}}

/-- In a quasicategory the two notions of an inverted edge agree. -/
theorem invertsEdge_iff [Quasicategory E] (G : C ⟶ E) (e : C _⦋1⦌) :
    InvertsEdge G e ↔ E.IsInvertibleEdge (G.app _ e) := by
  refine ⟨?_, CobordismGeneral.Localisation.isInvertibleEdge_mk'⟩
  rintro ⟨g, l, ⟨cg⟩, ⟨cl⟩⟩
  exact isInvertibleEdge_of_left_right _ cg cl

/-- The functors that invert a set of edges, in the two descriptions. -/
theorem invertingFunctors_eq [Quasicategory E] (W : Set (C _⦋1⦌)) :
    invertingFunctors W E =
      {G | LocalizationExistence.InvertsEdges (· ∈ W) (homOfVertex G)} :=
  Set.ext fun G =>
    ⟨fun h e he => (invertsEdge_iff (homOfVertex G) e).1 (h e he),
      fun h e he => (invertsEdge_iff (homOfVertex G) e).2 (h e he)⟩

/-- A localisation of quasicategories in the sense of homotopy categories of functors is one in
the sense of functor categories. -/
theorem isLocalization_of_isLocalizationAt_mem [Quasicategory D]
    {W : Set (C _⦋1⦌)} {f : C ⟶ D} (hf : IsLocalizationAt (· ∈ W) f) : IsLocalization f W := by
  refine ⟨‹Quasicategory D›, fun E hE => ?_⟩
  have : Quasicategory E := hE
  rw [invertingFunctors_eq W]
  exact exists_isEquivalence_restriction hf

end InfinityCat
