/-
Two combinatorial Heegaard diagrams.
-/
import Canon.Lemmas.CombinatorialMap.EdgeWord
import Canon.Published2.CurveMap
import Mathlib.Data.Fin.VecNotation
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Two combinatorial Heegaard diagrams

* `Published2.CurveMap.Examples.sphere`: the real line and the unit circle in the sphere `ℂ ∪ {∞}`,
  which cross at `1` and `-1`; the four regions are bigons.
* `Published2.CurveMap.Examples.lShape`: two circles of each family on a closed surface of genus two
  with three crossings and a single region, which has twelve corners.

In both the darts at a crossing are numbered `0`, `1`, `2`, `3` for east, north, west and south.
-/

namespace Published2.CurveMap.Examples

/-- The turn by a right angle at every crossing. -/
def quarterTurn (n : ℕ) : Equiv.Perm (Fin n × Fin 4) := Equiv.prodCongrRight fun _ => Equiv.addRight 1

/-- The other ends of the four arcs between the crossings `1` and `-1`. -/
def sphereFlip : Equiv.Perm (Fin 2 × Fin 4) :=
  Function.Involutive.toPerm (fun d => (d.1 + 1, ![2, 1, 0, 3] d.2)) (by
    unfold Function.Involutive
    decide)

/-- The real line, as the circle of the first family, and the unit circle in the sphere. The faces
`0`, `1`, `2`, `3` are the upper outer, the upper inner, the lower inner and the lower outer
half. -/
def sphere : CurveMap (Fin 2 × Fin 4) (Fin 2) (Fin 4) (Fin 4) where
  __ := CombinatorialMapB.ofTables (quarterTurn 2) sphereFlip Prod.fst
    (fun d => if d.1 = 0 then d.2 else ![2, 1, 0, 3] d.2)
    (fun d => if d.1 = 0 then d.2 else ![1, 0, 3, 2] d.2) 4 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  first := {0, 2}
  rot_four := by decide
  rot_two_ne := by decide
  edge_rot_mem_iff := by decide

/-- The regions of this diagram are bigons. -/
theorem card_face_sphere (d : Fin 2 × Fin 4) :
    Nat.card {d' // sphere.face d' = sphere.face d} = 2 := by
  have h : ∀ d, sphere.face d = if d.1 = 0 then d.2 else ![1, 0, 3, 2] d.2 := fun _ => rfl
  simp only [h, Nat.card_eq_fintype_card]
  revert d
  decide

/-- The upper half of the unit disc: it has the corner at `1` between north and west and that at
`-1` between east and north. -/
def halfDisc (d : Fin 2 × Fin 4) : ℤ := if d = (0, 1) ∨ d = (1, 0) then 1 else 0

/-- Going east or west exchanges the crossings `0` and `1`, going north or south `0` and `2`. -/
def lShapeFlip : Equiv.Perm (Fin 3 × Fin 4) :=
  Function.Involutive.toPerm
    (fun d => (if d.2 = 0 ∨ d.2 = 2 then ![1, 0, 2] d.1 else ![2, 1, 0] d.1, d.2 + 2)) (by
    unfold Function.Involutive
    decide)

/-- The edge of a dart: `0`, `1`, `2` are the horizontal edges that leave a crossing to the east,
`3`, `4`, `5` the vertical edges that leave it to the north. -/
def lShapeEdge (d : Fin 3 × Fin 4) : Fin 6 :=
  ![![0, 1, 2] d.1, ![3, 4, 5] d.1, ![1, 0, 2] d.1, ![5, 4, 3] d.1] d.2

/-- A diagram of genus two with a single region. -/
def lShape : CurveMap (Fin 3 × Fin 4) (Fin 3) (Fin 6) (Fin 1) where
  __ := CombinatorialMapB.ofTables (quarterTurn 3) lShapeFlip Prod.fst lShapeEdge (fun _ => 0) 12
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  first := {0, 1, 2}
  rot_four := by decide
  rot_two_ne := by decide
  edge_rot_mem_iff := by decide

/-- The only region of this diagram has twelve corners. -/
theorem card_face_lShape (p : Fin 1) : Nat.card {d // lShape.face d = p} = 12 := by
  have h : ∀ d, lShape.face d = p := fun d => Subsingleton.elim _ _
  simp [h]

end Published2.CurveMap.Examples
