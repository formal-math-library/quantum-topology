/-
The cusps of the one-block octahedral splitting.
-/
import Canon.Lemmas.KnotResurgence.OctahedralExample
import Canon.Lemmas.ThreeDIndex.Examples

/-!
# The three cusps of one block cut into eight tetrahedra

The complement of the fundamental shadow link of one block has three cusps, with four, eight and
four vertices in their triangulations by eight, sixteen and eight triangles: all are tori.

* `FundamentalShadowLink.OneBlock.cuspEquiv`: the cusps.
* `FundamentalShadowLink.OneBlock.isTorusCusped`: they are tori.
* `FundamentalShadowLink.OneBlock.cuspCurve`: a normal loop on each of them.
-/

noncomputable section

open Finset

namespace FundamentalShadowLink.OneBlock

open TuraevViro GluedTetrahedra IndexExamples

/-- The number of the cusp at a vertex. -/
@[reducible] def cuspNumber (t : Bool × Fin 4) (a : Fin 4) : Fin 3 :=
  ((if t.1 then
      ![![0, 1, 1, 2], ![0, 1, 1, 2], ![0, 1, 1, 2], ![0, 1, 1, 2]]
    else
      ![![0, 1, 1, 2], ![0, 1, 1, 2], ![0, 1, 1, 2], ![0, 1, 1, 2]]) :
    Fin 4 → Fin 4 → Fin 3) t.2 a

/-- A height on the vertices that decreases towards the chosen vertex of their cusp. -/
@[reducible] def cuspRank (t : Bool × Fin 4) (a : Fin 4) : ℕ :=
  ((if t.1 then
      ![![3, 4, 1, 1], ![2, 2, 3, 2], ![3, 2, 5, 3], ![2, 4, 3, 2]]
    else
      ![![0, 0, 3, 0], ![1, 2, 1, 1], ![1, 4, 1, 2], ![1, 2, 3, 1]]) :
    Fin 4 → Fin 4 → ℕ) t.2 a

/-- The number of the vertex of the cusp triangulation at a corner. -/
@[reducible] def vertexNumber (t : Bool × Fin 4) (a c : Fin 4) : Fin 16 :=
  ((if t.1 then
      ![![![0, 1, 0, 14], ![6, 0, 7, 5], ![3, 4, 0, 5], ![15, 9, 9, 0]],
        ![![0, 0, 0, 14], ![3, 0, 12, 5], ![3, 10, 0, 11], ![15, 9, 13, 0]],
        ![![0, 0, 1, 14], ![3, 0, 4, 11], ![6, 7, 0, 11], ![15, 13, 13, 0]],
        ![![0, 1, 1, 14], ![6, 0, 10, 11], ![6, 12, 0, 5], ![15, 13, 9, 0]]]
    else
      ![![![0, 0, 1, 2], ![3, 0, 4, 5], ![6, 7, 0, 5], ![8, 9, 9, 0]],
        ![![0, 0, 0, 2], ![3, 0, 10, 11], ![3, 12, 0, 5], ![8, 13, 9, 0]],
        ![![0, 1, 0, 2], ![6, 0, 7, 11], ![3, 4, 0, 11], ![8, 13, 13, 0]],
        ![![0, 1, 1, 2], ![6, 0, 12, 5], ![6, 10, 0, 11], ![8, 9, 13, 0]]]) :
    Fin 4 → Fin 4 → Fin 4 → Fin 16) t.2 a c

/-- A height on the corners that decreases towards the chosen corner of their vertex. -/
@[reducible] def vertexRank (t : Bool × Fin 4) (a c : Fin 4) : ℕ :=
  ((if t.1 then
      ![![![0, 3, 3, 0], ![3, 0, 1, 4], ![3, 1, 0, 1], ![0, 4, 1, 0]],
        ![![0, 2, 3, 1], ![2, 0, 1, 2], ![3, 1, 0, 3], ![1, 2, 3, 0]],
        ![![0, 4, 4, 2], ![4, 0, 2, 2], ![4, 2, 0, 3], ![2, 2, 3, 0]],
        ![![0, 3, 2, 1], ![3, 0, 2, 4], ![2, 2, 0, 3], ![1, 4, 3, 0]]]
    else
      ![![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 3], ![0, 0, 3, 0]],
        ![![0, 2, 1, 1], ![2, 0, 0, 0], ![1, 0, 0, 1], ![1, 0, 1, 0]],
        ![![0, 1, 1, 2], ![1, 0, 1, 2], ![1, 1, 0, 1], ![2, 2, 1, 0]],
        ![![0, 1, 2, 1], ![1, 0, 1, 2], ![2, 1, 0, 1], ![1, 2, 1, 0]]]) :
    Fin 4 → Fin 4 → Fin 4 → ℕ) t.2 a c

set_option synthInstance.maxSize 1024 in
/-- The triangulation has three cusps. -/
def cuspEquiv : triangulation.Cusp ≃ Fin 3 :=
  quotEquiv (fun x => cuspNumber x.1 x.2) (by unfold GluedTetrahedra.VertexStep; decide +kernel)
    ![((false, 0), 0), ((false, 0), 1), ((false, 0), 3)]
    (fun x => cuspRank x.1 x.2)
    (by unfold GluedTetrahedra.VertexStep; decide +kernel) (by decide +kernel)

set_option synthInstance.maxSize 1024 in
/-- Its cusp triangulations have sixteen vertices. -/
def vertexEquiv : triangulation.CuspVertex ≃ Fin 16 :=
  quotEquiv (fun x => vertexNumber x.1.1 x.1.2.1 x.1.2.2)
    (by unfold GluedTetrahedra.CornerStep; decide +kernel)
    (fun v => ⟨![
      ((false, 0), 0, 1), ((false, 0), 0, 2), ((false, 0), 0, 3), ((false, 0), 1, 0),
      ((false, 0), 1, 2), ((false, 0), 1, 3), ((false, 0), 2, 0), ((false, 0), 2, 1),
      ((false, 0), 3, 0), ((false, 0), 3, 1), ((false, 1), 1, 2), ((false, 1), 1, 3),
      ((false, 1), 2, 1), ((false, 1), 3, 1), ((true, 0), 0, 3), ((true, 0), 3, 0)] v,
      by revert v; decide⟩)
    (fun x => vertexRank x.1.1 x.1.2.1 x.1.2.2)
    (by unfold GluedTetrahedra.CornerStep; decide +kernel) (by decide +kernel)

set_option synthInstance.maxSize 1024 in
/-- All three cusps are tori. -/
theorem isTorusCusped : triangulation.IsTorusCusped :=
  ⟨isOrientedIdeal, (forall_two_mul_card_iff vertexEquiv cuspEquiv
    ![0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 2, 0, 2] (by decide +kernel)).2 (by decide +kernel)⟩

/-- A loop on the cusp of the strand `0` of the diagonal. -/
@[reducible] def firstCurve : triangulation.CuspLoop where
  n := 5
  step := ![((false, 0), ⟨![0, 3, 1, 2], ![0, 2, 3, 1], by decide, by decide⟩),
      ((false, 1), ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩),
      ((true, 1), ⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩),
      ((true, 2), ⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩),
      ((true, 3), ⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩),
      ((false, 3), ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩)]
  ideal_step _ := trivial
  tet_step_succ := by decide +kernel
  vertex_step_succ := by decide +kernel

/-- A loop on the cusp of the strands of the equator. -/
@[reducible] def middleCurve : triangulation.CuspLoop where
  n := 3
  step := ![((false, 0), ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩),
      ((false, 1), ⟨![2, 0, 1, 3], ![1, 2, 0, 3], by decide, by decide⟩),
      ((true, 1), ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩),
      ((true, 0), ⟨![2, 3, 1, 0], ![3, 2, 0, 1], by decide, by decide⟩)]
  ideal_step _ := trivial
  tet_step_succ := by decide +kernel
  vertex_step_succ := by decide +kernel

/-- A loop on the cusp of the strand `3` of the diagonal. -/
@[reducible] def lastCurve : triangulation.CuspLoop where
  n := 5
  step := ![((false, 0), ⟨![3, 1, 0, 2], ![2, 1, 3, 0], by decide, by decide⟩),
      ((false, 1), ⟨![3, 0, 1, 2], ![1, 2, 3, 0], by decide, by decide⟩),
      ((false, 2), ⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩),
      ((true, 2), ⟨![3, 2, 0, 1], ![2, 3, 1, 0], by decide, by decide⟩),
      ((true, 3), ⟨![3, 0, 2, 1], ![1, 3, 2, 0], by decide, by decide⟩),
      ((true, 0), ⟨![3, 1, 2, 0], ![3, 1, 2, 0], by decide, by decide⟩)]
  ideal_step _ := trivial
  tet_step_succ := by decide +kernel
  vertex_step_succ := by decide +kernel

/-- A loop on each of the cusps. -/
def cuspCurve : Fin 3 → triangulation.CuspLoop :=
  ![firstCurve, middleCurve, lastCurve]

/-- Each loop lies on its cusp. -/
theorem cuspEquiv_cuspCurve (i : Fin 3) :
    cuspEquiv (triangulation.cuspAt ((cuspCurve i).step 0).1 (((cuspCurve i).step 0).2 0)) = i := by
  fin_cases i <;> rfl

end FundamentalShadowLink.OneBlock

end
