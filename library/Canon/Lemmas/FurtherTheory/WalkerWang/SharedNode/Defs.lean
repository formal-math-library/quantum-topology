/-
Two loops of plaquettes at one node of the lattice.
-/
import Canon.Lemmas.HigherFusion.WalkerWang.Plaquette.PatchVertices

/-!
# Two loops at one node

The three ends at a node are numbered counterclockwise, starting from the odd one. A visit of a
loop gives chords between the middles and the corners of the six sides of a hexagon. Two loops
on one side lie in an order; on the middle of an edge the one is fixed by the vectors into the
two plaquettes, so that it is reversed at the other end of the edge.

## Main definitions

* `FurtherTheory.WalkerWang.ccwEnd`: the ends of a node, numbered counterclockwise.
* `FurtherTheory.WalkerWang.NodeLoop`: a passage of a loop through a node.
* `FurtherTheory.WalkerWang.NodeLoop.Disjoint`: two passages that do not cross.
* `FurtherTheory.WalkerWang.visitLoop`: the passage of a visit.
* `FurtherTheory.WalkerWang.edgeFirst`: the order of two loops on the middle of an edge.
-/

namespace FurtherTheory.WalkerWang

open HigherFusion.WalkerWang

variable (S : HalfSpaceLattice)

/-- The ends at a node, counterclockwise from the odd one. -/
noncomputable def ccwEnd (x : Node) : Fin 3 → End :=
  let t := (S.existsUnique_odd_end x).choose
  ![t.1, t.2.1, t.2.2]

/-- The number of an end at its node. -/
noncomputable def slotOf (x : Node) (e : End) : Fin 3 :=
  if e = ccwEnd S x 0 then 0 else if e = ccwEnd S x 1 then 1 else 2

/-- A passage of a loop through a node: the slot by which it comes, that by which it goes, and the
slots after which it goes down and comes up, if it dips. -/
abbrev NodeLoop : Type := Fin 3 × Fin 3 × Option (Fin 3 × Fin 3)

/-- A side of a hexagon at a node: a slot and whether it is the corner after it. -/
abbrev NodeSide : Type := Fin 3 × Bool

/-- The chords of a passage in one sheet. -/
def NodeLoop.chords : NodeLoop → Bool → List (NodeSide × NodeSide)
  | (a, b, none), true => [((a, false), (b, false))]
  | (_, _, none), false => []
  | (a, b, some (x, y)), true => [((a, false), (x, true)), ((y, true), (b, false))]
  | (_, _, some (x, y)), false => [((x, true), (y, true))]

/-- The place on the boundary of a hexagon of the point of a loop on a side, counted
counterclockwise, with two places to a side; `first` says whether it is the first of the two. -/
def sidePlace (p : NodeSide) (first : Bool) : ℕ :=
  4 * p.1 + 2 * p.2.toNat + (!first).toNat

/-- Whether the chord from `a` to `b` has the place `x` strictly between its ends. -/
def separates (a b x : ℕ) : Bool := decide (min a b < x ∧ x < max a b)

/-- Two passages are disjoint when no chord of one separates the ends of a chord of the other in
the same sheet, with the first loop first on the sides where `first` says. -/
def NodeLoop.Disjoint (first : NodeSide → Bool) (L L' : NodeLoop) : Prop :=
  ∀ top, ∀ a ∈ L.chords top, ∀ b ∈ L'.chords top,
    separates (sidePlace a.1 (first a.1)) (sidePlace a.2 (first a.2))
        (sidePlace b.1 (!first b.1)) =
      separates (sidePlace a.1 (first a.1)) (sidePlace a.2 (first a.2))
        (sidePlace b.2 (!first b.2))

/-- Disjointness of two passages can be decided. -/
instance instDecidableDisjoint (first : NodeSide → Bool) (L L' : NodeLoop) :
    Decidable (NodeLoop.Disjoint first L L') := by
  unfold NodeLoop.Disjoint
  infer_instance

/-- The number at its node of the end in a slot of a visit. -/
noncomputable def visitSlot (P : Plaquette) (i : Fin (loopLength S P)) (k : Fin 3) : Fin 3 :=
  slotOf S (visit S P i).node (slotEnd S P i k)

/-- The passage of a visit through its node. -/
noncomputable def visitLoop (P : Plaquette) (i : Fin (loopLength S P)) : NodeLoop :=
  (visitSlot S P i 0, visitSlot S P i 1,
    (Patch.dips (visitOri S P i) (S.route (visit S P i))).map
      (Prod.map (visitSlot S P i) (visitSlot S P i)))

open scoped Classical in
/-- Whether the first of two loops comes first, counterclockwise, on the middle of an edge that
leaves the node along `d`, for vectors `m` and `m'` into the two plaquettes: by the sides on
which these lie as the viewer sees them, and on one side by the turn about the edge. -/
noncomputable def edgeFirst (d m m' : Fin 3 → ℝ) : Bool :=
  if decide (0 < det3 d m (-S.n)) = decide (0 < det3 d m' (-S.n)) then
    decide (¬0 < det3 d m m')
  else decide (¬0 < det3 d m (-S.n))

/-- The order of two loops on the sides at a node: as `edgeFirst` says on the middles and as given
on the corners. -/
noncomputable def nodeFirst (x : Node) (m m' : Fin 3 → ℝ) (corner : Fin 3 → Bool) :
    NodeSide → Bool :=
  fun p => bif p.2 then corner p.1 else edgeFirst S (S.endVec (ccwEnd S x p.1)) m m'

end FurtherTheory.WalkerWang
