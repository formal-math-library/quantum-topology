import Canon.Lemmas.InfinityCat.PresentableTensor.InitialPullback

/-!
# Universal arrows between initial vertices

## Main results

* `InfinityCat.isUniversalArrow_of_isStronglyInitial_ends`: an edge between strongly initial
  vertices is a universal arrow.
* `InfinityCat.isStronglyInitial_of_isStronglyInitial_ofEdge`: the end of a strongly initial
  object under a strongly initial vertex is strongly initial.
-/

universe u

open CategoryTheory Simplicial SSet

noncomputable section

namespace InfinityCat

open underObjects

variable {C D : SSet.{u}} {G : D ⟶ C} {c : C _⦋0⦌} {d : D _⦋0⦌}

/-- An edge between strongly initial vertices is a universal arrow. -/
theorem isUniversalArrow_of_isStronglyInitial_ends [Quasicategory C] [Quasicategory D]
    (hc : IsStronglyInitial c) (hd : IsStronglyInitial d) (e : Edge c (G.app _ d)) :
    IsUniversalArrow G e :=
  underObjects.isUniversalArrow_of_isStronglyInitial
    ((isStronglyInitial_app_iff_of_trivialFibration (trivialFibrations_base_along G hc) _).1
      (by rwa [base_ofEdge]))

/-- The end of a strongly initial object under a strongly initial vertex is strongly initial. -/
theorem isStronglyInitial_of_isStronglyInitial_ofEdge (hc : IsStronglyInitial c)
    {e : Edge c (G.app _ d)} (he : IsStronglyInitial (ofEdge e)) : IsStronglyInitial d :=
  base_ofEdge e ▸
    (isStronglyInitial_app_iff_of_trivialFibration (trivialFibrations_base_along G hc) _).2 he

end InfinityCat
