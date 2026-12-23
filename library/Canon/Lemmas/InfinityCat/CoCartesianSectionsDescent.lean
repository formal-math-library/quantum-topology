import Canon.Lemmas.InfinityCat.CoCartesianSectionsFullyFaithful
import Canon.Lemmas.InfinityCat.LocalFibrewise
import Canon.Lemmas.SSet.ComponentSubcomplex

/-!
# Restriction of sections as a case of locality

Restriction of the sections of a left fibration along a diagram in its base is a homotopy
equivalence when the left fibration is local along the diagram.

## Main results

* `InfinityCat.isHomotopyEquivalence_restrict_of_isLocalAlong`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

/-- Restriction to a map over the identity is a homotopy equivalence when the left fibration is
local along it. -/
theorem isHomotopyEquivalence_restrict_of_isLocalAlong {K L X : SSet.{u}} {j : K ⟶ L} {p : X ⟶ L}
    (hp : SSet.leftFibrations p)
    (h : IsLocalAlong (Over.homMk j : Over.mk j ⟶ Over.mk (𝟙 L)) (Over.mk p)) :
    IsHomotopyEquivalence (mapOver.restrict j p) := by
  have : KanComplex (mapOver (𝟙 L) p) := hp.kanComplex_mapOver _
  have : KanComplex (mapOver j p) := hp.kanComplex_mapOver _
  have h' : IsEquivalence (mapOver.restrict j p) :=
    (isLocalAlong_iff_isEquivalence_precomp _ _).1 h
  exact isHomotopyEquivalence_of_isWeakEquivalence ((isEquivalence_iff_isWeakEquivalence _).1 h')

end InfinityCat
