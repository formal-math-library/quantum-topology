/-
Small combinatorial pointed Heegaard diagrams, verified by finite computation.
-/
import Canon.Topology.ThreeManifold.HeegaardFloer.PointedDiagram
import Canon.Lemmas.HeegaardFloer.FiniteClosure

/-!
# Small pointed Heegaard diagrams

The structure `PointedHeegaardDiagram` records a pointed Heegaard diagram by finite data with
laws about closures of relations (one cycle of arcs on every circle, connectedness, the count of
the boundary cycles of the regions in the Euler characteristic).  With the finite computations
of `Canon.Lemmas.HeegaardFloer.FiniteClosure` this file gives the diagrams used as examples: the
lens space `L(2,1)`, three diagrams of `S¹ × S²`, the sphere with two basepoints, and the grid
diagram of the unknot with two rows and two columns on the torus, with two circles in each
family.
-/

namespace PointedHeegaardDiagram.Examples

open Relation

/-- The genus-one diagram of the lens space L(2,1): α and β meet in two positive points; two
regions `U` (the basepoint) and `V`, each a square. -/
@[reducible] def lensSpace : PointedHeegaardDiagram where
  g := 1
  k := 1
  one_le_k := le_rfl
  Point := Pt
  alphaOf := fun _ => ⟨0, by decide⟩
  betaOf := fun _ => ⟨0, by decide⟩
  AlphaArc := Arc2
  BetaArc := Arc2
  alphaCircle := fun _ => ⟨0, by decide⟩
  betaCircle := fun _ => ⟨0, by decide⟩
  alphaEnds := twoArcEnds
  betaEnds := twoArcEnds
  Region := LensRegion
  alphaLeft := fun | .one => .U | .two => .V
  alphaRight := fun | .one => .V | .two => .U
  betaLeft := fun | .one => .V | .two => .U
  betaRight := fun | .one => .U | .two => .V
  positive := fun _ => true
  corner := fun
    | .p, s, t => if s == t then .V else .U
    | .q, s, t => if s == t then .U else .V
  alphaEnds_circle := by decide
  betaEnds_circle := by decide
  alpha_tail := forall_existsUnique _ (by decide)
  alpha_head := forall_existsUnique _ (by decide)
  beta_tail := forall_existsUnique _ (by decide)
  beta_head := forall_existsUnique _ (by decide)
  alphaCircle_surjective := by decide
  betaCircle_surjective := by decide
  alpha_pointFree := by decide
  beta_pointFree := by decide
  alpha_oneCycle := forall_reflTransGen _ _ 3 (by decide +kernel)
  beta_oneCycle := forall_reflTransGen _ _ 3 (by decide +kernel)
  alpha_corner := by decide
  beta_corner := by decide
  connected := forall_eqvGen _ 3 (by decide +kernel)
  euler_eq := euler_intro 3 (by decide +kernel) (by decide +kernel)
  basepoint := fun _ => .U
  existsUnique_alpha := forall_existsUnique_eqvGen _ _ 3 (by decide +kernel) (by decide +kernel)
  existsUnique_beta := forall_existsUnique_eqvGen _ _ 3 (by decide +kernel) (by decide +kernel)

/-- The two-point diagram of S¹ × S², signs `+` at `p` and `−` at `q`: bigons `B`, `B'` and an
annulus `A` holding the basepoint. -/
@[reducible] def twoPointS1S2 : PointedHeegaardDiagram where
  g := 1
  k := 1
  one_le_k := le_rfl
  Point := Pt
  alphaOf := fun _ => ⟨0, by decide⟩
  betaOf := fun _ => ⟨0, by decide⟩
  AlphaArc := Arc2
  BetaArc := Arc2
  alphaCircle := fun _ => ⟨0, by decide⟩
  betaCircle := fun _ => ⟨0, by decide⟩
  alphaEnds := twoArcEnds
  betaEnds := twoArcEnds
  Region := ABRegion
  alphaLeft := fun | .one => .B | .two => .A
  alphaRight := fun | .one => .A | .two => .B'
  betaLeft := fun | .one => .A | .two => .B'
  betaRight := fun | .one => .B | .two => .A
  positive := fun | .p => true | .q => false
  corner := fun
    | _, true, true => .A
    | _, true, false => .B
    | _, false, true => .B'
    | _, false, false => .A
  alphaEnds_circle := by decide
  betaEnds_circle := by decide
  alpha_tail := forall_existsUnique _ (by decide)
  alpha_head := forall_existsUnique _ (by decide)
  beta_tail := forall_existsUnique _ (by decide)
  beta_head := forall_existsUnique _ (by decide)
  alphaCircle_surjective := by decide
  betaCircle_surjective := by decide
  alpha_pointFree := by decide
  beta_pointFree := by decide
  alpha_oneCycle := forall_reflTransGen _ _ 3 (by decide +kernel)
  beta_oneCycle := forall_reflTransGen _ _ 3 (by decide +kernel)
  alpha_corner := by decide
  beta_corner := by decide
  connected := forall_eqvGen _ 3 (by decide +kernel)
  euler_eq := euler_intro 3 (by decide +kernel) (by decide +kernel)
  basepoint := fun _ => .A
  existsUnique_alpha := forall_existsUnique_eqvGen _ _ 3 (by decide +kernel) (by decide +kernel)
  existsUnique_beta := forall_existsUnique_eqvGen _ _ 3 (by decide +kernel) (by decide +kernel)

/-- The same two-point diagram of S¹ × S², with the basepoint in the bigon `B` instead of the
annulus. -/
@[reducible] def twoPointS1S2InBigon : PointedHeegaardDiagram where
  g := 1
  k := 1
  one_le_k := le_rfl
  Point := Pt
  alphaOf := fun _ => ⟨0, by decide⟩
  betaOf := fun _ => ⟨0, by decide⟩
  AlphaArc := Arc2
  BetaArc := Arc2
  alphaCircle := fun _ => ⟨0, by decide⟩
  betaCircle := fun _ => ⟨0, by decide⟩
  alphaEnds := twoArcEnds
  betaEnds := twoArcEnds
  Region := ABRegion
  alphaLeft := fun | .one => .B | .two => .A
  alphaRight := fun | .one => .A | .two => .B'
  betaLeft := fun | .one => .A | .two => .B'
  betaRight := fun | .one => .B | .two => .A
  positive := fun | .p => true | .q => false
  corner := fun
    | _, true, true => .A
    | _, true, false => .B
    | _, false, true => .B'
    | _, false, false => .A
  alphaEnds_circle := by decide
  betaEnds_circle := by decide
  alpha_tail := forall_existsUnique _ (by decide)
  alpha_head := forall_existsUnique _ (by decide)
  beta_tail := forall_existsUnique _ (by decide)
  beta_head := forall_existsUnique _ (by decide)
  alphaCircle_surjective := by decide
  betaCircle_surjective := by decide
  alpha_pointFree := by decide
  beta_pointFree := by decide
  alpha_oneCycle := forall_reflTransGen _ _ 3 (by decide +kernel)
  beta_oneCycle := forall_reflTransGen _ _ 3 (by decide +kernel)
  alpha_corner := by decide
  beta_corner := by decide
  connected := forall_eqvGen _ 3 (by decide +kernel)
  euler_eq := euler_intro 3 (by decide +kernel) (by decide +kernel)
  basepoint := fun _ => .B
  existsUnique_alpha := forall_existsUnique_eqvGen _ _ 3 (by decide +kernel) (by decide +kernel)
  existsUnique_beta := forall_existsUnique_eqvGen _ _ 3 (by decide +kernel) (by decide +kernel)

/-- The sphere with one α and one β circle meeting in two points and two basepoints (k = 2);
the regions are the four bigons (side of α, side of β). -/
@[reducible] def genusZeroTwoPoints : PointedHeegaardDiagram where
  g := 0
  k := 2
  one_le_k := by decide
  Point := Pt
  alphaOf := fun _ => ⟨0, by decide⟩
  betaOf := fun _ => ⟨0, by decide⟩
  AlphaArc := Arc2
  BetaArc := Arc2
  alphaCircle := fun _ => ⟨0, by decide⟩
  betaCircle := fun _ => ⟨0, by decide⟩
  alphaEnds := twoArcEnds
  betaEnds := twoArcEnds
  Region := Bool × Bool
  alphaLeft := fun | .one => (true, true) | .two => (true, false)
  alphaRight := fun | .one => (false, true) | .two => (false, false)
  betaLeft := fun | .one => (false, true) | .two => (true, true)
  betaRight := fun | .one => (false, false) | .two => (true, false)
  positive := fun | .p => false | .q => true
  corner := fun _ s t => (s, t)
  alphaEnds_circle := by decide
  betaEnds_circle := by decide
  alpha_tail := forall_existsUnique _ (by decide)
  alpha_head := forall_existsUnique _ (by decide)
  beta_tail := forall_existsUnique _ (by decide)
  beta_head := forall_existsUnique _ (by decide)
  alphaCircle_surjective := by decide
  betaCircle_surjective := by decide
  alpha_pointFree := by decide
  beta_pointFree := by decide
  alpha_oneCycle := forall_reflTransGen _ _ 3 (by decide +kernel)
  beta_oneCycle := forall_reflTransGen _ _ 3 (by decide +kernel)
  alpha_corner := by decide
  beta_corner := by decide
  connected := forall_eqvGen _ 3 (by decide +kernel)
  euler_eq := euler_intro 3 (by decide +kernel) (by decide +kernel)
  basepoint := fun i => if i = 0 then (true, true) else (false, false)
  existsUnique_alpha := forall_existsUnique_eqvGen _ _ 3 (by decide +kernel) (by decide +kernel)
  existsUnique_beta := forall_existsUnique_eqvGen _ _ 3 (by decide +kernel) (by decide +kernel)

/-- The genus-one diagram of S¹ × S² with α and β disjoint: both circles point-free, two
annular regions `R1` (the basepoint) and `R2`. -/
@[reducible] def zeroPointS1S2 : PointedHeegaardDiagram where
  g := 1
  k := 1
  one_le_k := le_rfl
  Point := Empty
  alphaOf := Empty.elim
  betaOf := Empty.elim
  AlphaArc := Unit
  BetaArc := Unit
  alphaCircle := fun _ => ⟨0, by decide⟩
  betaCircle := fun _ => ⟨0, by decide⟩
  alphaEnds := fun _ => none
  betaEnds := fun _ => none
  Region := TwoRegion
  alphaLeft := fun _ => .R1
  alphaRight := fun _ => .R2
  betaLeft := fun _ => .R2
  betaRight := fun _ => .R1
  positive := Empty.elim
  corner := Empty.elim
  alphaEnds_circle := by decide
  betaEnds_circle := by decide
  alpha_tail := forall_existsUnique _ (by decide)
  alpha_head := forall_existsUnique _ (by decide)
  beta_tail := forall_existsUnique _ (by decide)
  beta_head := forall_existsUnique _ (by decide)
  alphaCircle_surjective := by decide
  betaCircle_surjective := by decide
  alpha_pointFree := by decide
  beta_pointFree := by decide
  alpha_oneCycle := forall_reflTransGen _ _ 3 (by decide +kernel)
  beta_oneCycle := forall_reflTransGen _ _ 3 (by decide +kernel)
  alpha_corner := by decide
  beta_corner := by decide
  connected := forall_eqvGen _ 3 (by decide +kernel)
  euler_eq := euler_intro 3 (by decide +kernel) (by decide +kernel)
  basepoint := fun _ => .R1
  existsUnique_alpha := forall_existsUnique_eqvGen _ _ 3 (by decide +kernel) (by decide +kernel)
  existsUnique_beta := forall_existsUnique_eqvGen _ _ 3 (by decide +kernel) (by decide +kernel)

/-- An index pair `(i, j)` of the grid diagram `torusGrid`, naming its crossings, its arcs and
its regions. -/
structure Cell where
  /-- The first index. -/
  i : Fin 2
  /-- The second index. -/
  j : Fin 2
  deriving DecidableEq

/-- The four index pairs form a finite type. -/
instance instFintypeCell : Fintype Cell :=
  ⟨{⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩}, fun c => by rcases c with ⟨i, j⟩; revert i j; decide⟩

/-- A sum over the four cells is the sum of its four terms. -/
theorem sum_cell (f : Cell → ℤ) :
    ∑ c, f c = f ⟨0, 0⟩ + f ⟨0, 1⟩ + f ⟨1, 0⟩ + f ⟨1, 1⟩ := by
  rw [show (Finset.univ : Finset Cell) = {⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩} from rfl,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    add_assoc, add_assoc]

/-- The grid diagram of the unknot with two rows and two columns, as a pointed Heegaard diagram
of genus one with two basepoints: on the torus there are two horizontal α circles `α_0`, `α_1`
and two vertical β circles `β_0`, `β_1`.  The crossing `c_{ij}` is the point of `α_i` on `β_j`,
and all four crossings are positive.  The region `R_{ij}` is the square between `α_i`,
`α_{i+1}` and `β_j`, `β_{j+1}`, the indices read modulo two.  The α arc `(i, j)` runs from
`c_{ij}` to `c_{i,j+1}`, with `R_{ij}` on its left; the β arc `(j, i)` runs from `c_{ij}` to
`c_{i+1,j}`, with `R_{ij}` on its right.  The basepoints lie in `R_{00}` and `R_{11}`. -/
@[reducible] def torusGrid : PointedHeegaardDiagram where
  g := 1
  k := 2
  one_le_k := by decide
  Point := Cell
  alphaOf := fun p => p.i
  betaOf := fun p => p.j
  AlphaArc := Cell
  BetaArc := Cell
  alphaCircle := fun a => a.i
  betaCircle := fun b => b.i
  alphaEnds := fun a => some (⟨a.i, a.j⟩, ⟨a.i, a.j + 1⟩)
  betaEnds := fun b => some (⟨b.j, b.i⟩, ⟨b.j + 1, b.i⟩)
  Region := Cell
  alphaLeft := fun a => ⟨a.i, a.j⟩
  alphaRight := fun a => ⟨a.i + 1, a.j⟩
  betaLeft := fun b => ⟨b.j, b.i + 1⟩
  betaRight := fun b => ⟨b.j, b.i⟩
  positive := fun _ => true
  corner := fun
    | p, true, true => ⟨p.i, p.j + 1⟩
    | p, true, false => ⟨p.i, p.j⟩
    | p, false, true => ⟨p.i + 1, p.j + 1⟩
    | p, false, false => ⟨p.i + 1, p.j⟩
  alphaEnds_circle := by decide
  betaEnds_circle := by decide
  alpha_tail := forall_existsUnique _ (by decide)
  alpha_head := forall_existsUnique _ (by decide)
  beta_tail := forall_existsUnique _ (by decide)
  beta_head := forall_existsUnique _ (by decide)
  alphaCircle_surjective := by decide
  betaCircle_surjective := by decide
  alpha_pointFree := by decide
  beta_pointFree := by decide
  alpha_oneCycle := forall_reflTransGen _ _ 4 (by decide +kernel)
  beta_oneCycle := forall_reflTransGen _ _ 4 (by decide +kernel)
  alpha_corner := by decide
  beta_corner := by decide
  connected := forall_eqvGen _ 4 (by decide +kernel)
  euler_eq := euler_intro 4 (by decide +kernel) (by decide +kernel)
  basepoint := fun i => if i = 0 then ⟨0, 0⟩ else ⟨1, 1⟩
  existsUnique_alpha := forall_existsUnique_eqvGen _ _ 4 (by decide +kernel) (by decide +kernel)
  existsUnique_beta := forall_existsUnique_eqvGen _ _ 4 (by decide +kernel) (by decide +kernel)

end PointedHeegaardDiagram.Examples
