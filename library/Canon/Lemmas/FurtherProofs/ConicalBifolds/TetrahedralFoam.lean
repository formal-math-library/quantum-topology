/-
Foams whose tetrahedral points are cones on regular tetrahedra.
-/
import Canon.InstantonFloer.Webs.Cobordism

/-!
# Foams with regular tetrahedral points

## Main definitions

* `InstantonWeb.Foam.IsTetrahedral`: the points between the ends of the foam lie on facets and on
  seams, or are cones on the edges of a regular tetrahedron.

## Main results

* `InstantonWeb.Foam.isTetrahedral_of_subset`: it is enough that the tetrahedral points are regular.
-/

open Set
open FoamBifolds (tetrahedralCone)

namespace InstantonWeb

variable {K₀ K₁ : Web} {F : Foam K₀ K₁}

/-- Every point of the foam between its two ends has a neighbourhood modelled, in smooth
coordinates, on a plane, on three half-planes meeting in a line, or on the cone on the edges of a
regular tetrahedron. -/
def Foam.IsTetrahedral (F : Foam K₀ K₁) : Prop :=
  ∀ q ∈ F.carrier, q.1 ∈ Ioo 0 1 → HasLocalModel F.carrier q facetModel ∨
    (∃ d : Fin 3 → Space, (∀ i, d i ≠ 0) ∧ (∀ i j, i ≠ j → ¬ SameRay ℝ (d i) (d j)) ∧
      HasLocalModel F.carrier q (seamModel d)) ∨ HasLocalModel F.carrier q tetrahedralCone

/-- A foam has these models if all its tetrahedral points are regular. -/
theorem Foam.isTetrahedral_of_subset (h : F.tetrahedralPoints ⊆ F.regularTetrahedralPoints) :
    F.IsTetrahedral := fun q hq hq1 =>
  (F.model q hq hq1.1 hq1.2).imp_right (Or.imp_right fun h1 => (h ⟨hq, hq1, h1⟩).2.2)

end InstantonWeb
