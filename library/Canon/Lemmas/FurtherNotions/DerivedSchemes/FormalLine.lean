import Canon.Lemmas.FurtherNotions.DerivedSchemes.ElementsParts
import Canon.Lemmas.FurtherNotions.DerivedSchemes.FormalLineOpens

/-!
# The origin of the formal line

The origins form an affine part of the formal line that contains all its points with values in
fields, though no affine opens cover it.

## Main results

* `FurtherNotions.isAffineSubprestack_origin`, `FurtherNotions.mem_origin`
-/

universe u

open CategoryTheory Simplicial DerivedGeometry

noncomputable section

namespace FurtherNotions

variable {k : Type u} [CommRing k]

/-- The origin of the formal line. -/
def origin (R : CommAlgCat.{u} k) : (nilpotents k).obj R := ⟨⟨0, IsNilpotent.zero⟩⟩

theorem map_origin ⦃R S : CommAlgCat.{u} k⦄ (f : R ⟶ S) :
    (nilpotents k).map f (origin R) = origin S :=
  nilpotents_ext (map_zero f.hom)

/-- **The origin of the formal line is an affine part.** -/
theorem isAffineSubprestack_origin :
    IsAffineSubprestack (elementsIn fun R ↦ {origin (k := k) R}) :=
  isAffineSubprestack_elementsIn map_origin

/-- **All points of the formal line with values in fields are at the origin.** -/
theorem mem_origin (x : (formalLine k).points _⦋0⦌)
    (hx : IsField (pointRing (animatedAlgebras.piZero k) (formalLine k).proj x)) :
    x ∈ elementsIn fun R ↦ {origin (k := k) R} := by
  let := hx.toField
  exact nilpotents_ext (elementAt x).down.2.eq_zero

end FurtherNotions

end
