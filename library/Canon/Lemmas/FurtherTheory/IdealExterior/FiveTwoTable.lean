/-
The truncated tetrahedra of the ideal triangulation of the complement of 5₂.
-/
import Canon.FurtherTheory.KnotTriangulations
import Canon.Lemmas.FurtherTheory.KnotTriangulations.Gluing
import Canon.Lemmas.ThreeDIndex.Examples

/-!
# The ideal triangulation of the complement of `5₂` by truncated tetrahedra

The ordered triangulation `FurtherTheory.fiveTwoTriangulation` read as three truncated tetrahedra
with six faces.  There is one cusp, a torus: its twelve triangles have six vertices.

## Main definitions

* `FurtherTheory.IdealExterior.fiveTwoIdeal`: the truncated tetrahedra.

## Main results

* `FurtherTheory.IdealExterior.isTorusCusped_fiveTwoIdeal`
* `FurtherTheory.IdealExterior.hasGluing_fiveTwoIdeal`
-/

noncomputable section

open Finset TuraevViro TuraevViro.GluedTetrahedra TuraevViro.GluedTetrahedra.IndexExamples
open FigureEightCusp (ofValues)

namespace FurtherTheory.IdealExterior

/-- The gluing maps of the six faces. -/
@[reducible] def fiveTwoPerm : Fin 6 → Equiv.Perm (Fin 4) :=
  ![ofValues ![3, 0, 1, 2] ![1, 2, 3, 0] (by decide) (by decide),
    ofValues ![0, 2, 1, 3] ![0, 2, 1, 3] (by decide) (by decide),
    ofValues ![0, 1, 3, 2] ![0, 1, 3, 2] (by decide) (by decide),
    ofValues ![1, 2, 3, 0] ![3, 0, 1, 2] (by decide) (by decide),
    ofValues ![1, 0, 2, 3] ![1, 0, 2, 3] (by decide) (by decide),
    ofValues ![0, 2, 1, 3] ![0, 2, 1, 3] (by decide) (by decide)]

/-- The sides of the six faces. -/
@[reducible] def fiveTwoSide : Fin 6 × Bool ≃ Fin 3 × Fin 4 where
  toFun p := if p.2 then ![(2, 3), (2, 2), (1, 3), (1, 0), (2, 0), (2, 1)] p.1
    else ![(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2)] p.1
  invFun q := (![![(0, false), (1, false), (2, false), (3, false)],
    ![(3, true), (4, false), (5, false), (2, true)],
    ![(4, true), (5, true), (1, true), (0, true)]] : Fin 3 → Fin 4 → Fin 6 × Bool) q.1 q.2
  left_inv := by decide
  right_inv := by decide

/-- The three truncated tetrahedra of the complement of `5₂`. -/
abbrev fiveTwoIdeal : GluedTetrahedra (GluedSpace fiveTwoSide fiveTwoPerm fun _ _ => True) where
  Tet := Fin 3
  Face := Fin 6
  side := fiveTwoSide
  perm := fiveTwoPerm
  perm_apex := by decide
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- There is one cusp. -/
def fiveTwoCuspEquiv : fiveTwoIdeal.Cusp ≃ Fin 1 :=
  quotEquiv (fun _ => 0) (fun _ _ _ => rfl) (fun _ => (0, 0))
    (fun x => (![![0, 2, 3, 3], ![1, 1, 3, 4], ![1, 2, 2, 4]] : Fin 3 → Fin 4 → ℕ) x.1 x.2)
    (by unfold VertexStep; decide +kernel) (by decide)

/-- The number of a vertex of the cusp triangulation at a corner. -/
@[reducible] def fiveTwoVertexNumber (x : Fin 3 × Fin 4 × Fin 4) : Fin 6 :=
  (![![![0, 0, 1, 2], ![3, 0, 1, 0], ![4, 4, 0, 2], ![5, 3, 5, 0]],
    ![![0, 0, 2, 2], ![3, 0, 0, 1], ![5, 3, 0, 1], ![5, 4, 4, 0]],
    ![![0, 1, 0, 2], ![4, 0, 2, 2], ![3, 5, 0, 1], ![5, 5, 4, 0]]] :
      Fin 3 → Fin 4 → Fin 4 → Fin 6) x.1 x.2.1 x.2.2

/-- The cusp triangulation has six vertices. -/
def fiveTwoVertexEquiv : fiveTwoIdeal.CuspVertex ≃ Fin 6 :=
  quotEquiv (fun x => fiveTwoVertexNumber x.1) (by unfold CornerStep; decide +kernel)
    (fun v => ⟨![(0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 0), (0, 2, 0), (0, 3, 0)] v, by
      revert v; decide⟩)
    (fun x => (![![![0, 0, 0, 0], ![0, 0, 2, 2], ![0, 2, 0, 3], ![0, 2, 3, 0]],
      ![![0, 1, 1, 2], ![1, 0, 1, 1], ![1, 1, 0, 3], ![2, 1, 3, 0]],
      ![![0, 1, 2, 1], ![1, 0, 2, 3], ![2, 2, 0, 2], ![1, 3, 2, 0]]] :
        Fin 3 → Fin 4 → Fin 4 → ℕ) x.1.1 x.1.2.1 x.1.2.2)
    (by unfold CornerStep; decide +kernel) (by decide +kernel)

/-- The cusp is a torus. -/
theorem isTorusCusped_fiveTwoIdeal : fiveTwoIdeal.IsTorusCusped :=
  ⟨⟨fun _ _ => trivial, by decide⟩, (forall_two_mul_card_iff fiveTwoVertexEquiv
    fiveTwoCuspEquiv (fun _ => 0) (by decide +kernel)).2 (by decide +kernel)⟩

/-- The gluing is that of the ordered triangulation. -/
theorem hasGluing_fiveTwoIdeal :
    TriangulationSigns.HasGluing fiveTwoTriangulation fiveTwoIdeal (Equiv.refl (Fin 3)) := by
  unfold TriangulationSigns.HasGluing fiveTwoTriangulation
  decide

end FurtherTheory.IdealExterior

end
