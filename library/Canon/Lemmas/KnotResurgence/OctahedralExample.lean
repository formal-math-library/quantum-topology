/-
An ideal triangulation of the complement of a fundamental shadow link with one block.
-/
import Canon.KnotResurgence.CuspLoop
import Canon.Topology.Knot.FundamentalShadowLink

/-!
# One block cut into eight tetrahedra

The fundamental shadow link of one block, its sphere at the corner `0` glued to that at `1` and
the one at `2` to that at `3`, and the triangulation of its complement that cuts both octahedra
around the diagonal of the strands `0` and `3`.  The vertices of every tetrahedron are numbered positively, with the diagonal
at `0` and `3`, so every gluing exchanges the vertices `1` and `2`.
-/

noncomputable section

namespace FundamentalShadowLink.OneBlock

open TuraevViro

/-- The link of one block with the ends `0, 1` and `2, 3` joined. -/
def link₁ : FundamentalShadowLink 1 where
  partner e := (e.1, ![1, 0, 3, 2] e.2)
  gluing e := ![Equiv.swap 0 1, Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 2 3] e.2
  partner_partner := by decide
  partner_ne := by decide
  gluing_apply := by decide
  gluing_partner := by decide
  connected v w := Subsingleton.elim v w ▸ Relation.ReflTransGen.refl
  pos := Nat.one_pos

/-- The first sides of the sixteen faces; `(l, k)` is the `k`-th tetrahedron of the layer `l`. -/
def firstSide : Fin 16 → (Bool × Fin 4) × Fin 4 :=
  ![((false, 0), 0), ((false, 0), 1), ((false, 0), 2), ((false, 0), 3),
    ((false, 1), 0), ((false, 1), 1), ((false, 1), 3), ((false, 2), 0),
    ((false, 2), 3), ((false, 3), 1), ((true, 0), 1), ((true, 0), 2),
    ((true, 0), 3), ((true, 1), 0), ((true, 1), 2), ((true, 2), 2)]

/-- The second sides of the faces. -/
def secondSide : Fin 16 → (Bool × Fin 4) × Fin 4 :=
  ![((true, 0), 0), ((false, 2), 1), ((false, 3), 3), ((false, 1), 2),
    ((false, 3), 0), ((true, 1), 1), ((false, 2), 2), ((true, 2), 0),
    ((false, 3), 2), ((true, 3), 1), ((true, 2), 1), ((true, 1), 3),
    ((true, 3), 2), ((true, 3), 0), ((true, 2), 3), ((true, 3), 3)]

/-- The face and the position of a side. -/
def faceOf (x : (Bool × Fin 4) × Fin 4) : Fin 16 × Bool :=
  if x.1.1 then
    ![![(0, true), (10, false), (11, false), (12, false)],
      ![(13, false), (5, true), (14, false), (11, true)],
      ![(7, true), (10, true), (15, false), (14, true)],
      ![(13, true), (9, true), (12, true), (15, true)]] x.1.2 x.2
  else
    ![![(0, false), (1, false), (2, false), (3, false)],
      ![(4, false), (5, false), (3, true), (6, false)],
      ![(7, false), (1, true), (6, true), (8, false)],
      ![(4, true), (9, false), (8, true), (2, true)]] x.1.2 x.2

/-- The pairing of the sides, in the numbering with the diagonal at the vertices `0` and `1`. -/
def basicPairing : Fin 16 × Bool ≃ (Bool × Fin 4) × Fin 4 where
  toFun x := if x.2 then secondSide x.1 else firstSide x.1
  invFun := faceOf
  left_inv := by decide
  right_inv := by decide

/-- The renumbering of the vertices that moves the diagonal from `{0, 1}` to `{0, 3}`. -/
def renumber : Equiv.Perm (Fin 4) :=
  Equiv.swap 2 3 * Equiv.swap 1 2

/-- The pairing of the sides. -/
def pairing : Fin 16 × Bool ≃ (Bool × Fin 4) × Fin 4 :=
  basicPairing.trans ((Equiv.refl _).prodCongr renumber)

/-- The triangulation of the glued space by the eight tetrahedra. -/
abbrev triangulation :
    GluedTetrahedra (GluedSpace pairing (fun _ => Equiv.swap 1 2) fun _ _ => True) where
  Tet := Bool × Fin 4
  Face := Fin 16
  side := pairing
  perm _ := Equiv.swap 1 2
  perm_apex := by decide
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- The strands at the vertices: the diagonal at `0` and `3`, and two neighbours on the equator,
in the order that is positive in each layer. -/
def strands (t : Bool × Fin 4) : Fin 4 → Fin 6 :=
  if t.1 then ![0, ![1, 2, 4, 5] t.2, ![1, 2, 4, 5] (t.2 + 1), 3]
  else ![0, ![1, 2, 4, 5] (t.2 + 1), ![1, 2, 4, 5] t.2, 3]

/-- The eight tetrahedra form an oriented ideal triangulation. -/
theorem isOrientedIdeal : triangulation.IsOrientedIdeal :=
  ⟨fun _ _ => trivial, by decide⟩

end FundamentalShadowLink.OneBlock
