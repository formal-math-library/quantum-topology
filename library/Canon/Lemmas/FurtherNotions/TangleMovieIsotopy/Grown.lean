/-
Records of link diagrams with one more circle.
-/
import Canon.BarNatan.PlaneRecord
import Canon.Lemmas.BarNatan.Assembly.Record
import Canon.Lemmas.Knot.Beside.Frame

/-!
# One more circle

The record of a link diagram gets one more circle, small and without crossings, in one of its
regions.

## Main definitions

* `FurtherNotions.ShowsRegions`: the sets of points that the regions of a record are in a frame.
* `FurtherNotions.Grown`: a record with one more circle.
* `FurtherNotions.Grown.dart`, `FurtherNotions.Grown.strand`: the darts and the curves that were there.
* `FurtherNotions.Grown.codeUnion`: its code is the union of the code of a circle and the code before.
-/

open BarNatan Diagram Knot Set Filter
open scoped Topology

namespace FurtherNotions

open BarNatan.TangleDiagram (relabel)

/-- The sets `C` are the regions of the record `X` in the frame `F`. -/
def ShowsRegions (X : OrientedTangleDiagram []) (F : Frame X.toCode)
    (C : Fin X.regions → Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
    Function.Injective C ∧
    (∀ r, ∃ q ∉ ⋃ i, range (F.diagram i),
      C r = connectedComponentIn (⋃ i, range (F.diagram i))ᶜ q) ∧
    (⋃ i, range (F.diagram i))ᶜ ⊆ ⋃ r, C r ∧
    ¬ Bornology.IsBounded (C (X.base none)) ∧
    (∀ (c : Fin X.numCrossings) (p : Fin 4),
      ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        let s : ℝ := if X.toCode.2.out (c, p) = true then 1 else -1
        let t : ℝ := F.par (c, p) + s * θ
        F.diagram (F.comp (c, p)) t -
          ε • Knot.Frame.leftOf (s • deriv (F.diagram (F.comp (c, p))) t) ∈
          C (X.region (Sum.inr ⟨c, p⟩))) ∧
    ∀ (l : Fin X.arcs.loops) (t : ℝ),
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), F.diagram (F.loop l).1 t +
        ε • Knot.Frame.leftOf (deriv (F.diagram (F.loop l).1) t) ∈ C (X.left l)) ∧
      ∃ r ≠ X.left l, X.sides l = s(X.left l, r) ∧ F.diagram (F.loop l).1 t ∈ closure (C r)

theorem isPlaneRecord_iff_showsRegions (X : OrientedTangleDiagram []) (F : Frame X.toCode) :
    X.IsPlaneRecord F ↔ ∃ C, ShowsRegions X F C := Iff.rfl

/-- The record `Y` is the record `X` with one more circle in the region `r`, which runs
counterclockwise if `b` is true. -/
structure Grown {s : List Bool} (b : Bool) (X Y : OrientedTangleDiagram s) (r : Fin X.regions) where
  /-- The crossings. -/
  cross : Fin X.numCrossings ≃ Fin Y.numCrossings
  /-- The closed curves: the new circle, and those that were there. -/
  loop : Fin 1 ⊕ Fin X.arcs.loops ≃ Fin Y.arcs.loops
  /-- The regions that were there. -/
  region : Fin X.regions → Fin Y.regions
  /-- The inside of the new circle. -/
  inside : Fin Y.regions
  pair : ∀ x, Y.arcs.pair (relabel cross (fun _ => 0) x) =
    relabel cross (fun _ => 0) (X.arcs.pair x)
  oddOver : ∀ c, Y.oddOver (cross c) = X.oddOver c
  start : ∀ x, Y.start (relabel cross (fun _ => 0) x) = X.start x
  region_relabel : ∀ x, Y.region (relabel cross (fun _ => 0) x) = region (X.region x)
  base : Y.base none = region (X.base none)
  sides : ∀ l, Y.sides (loop (.inr l)) = (X.sides l).map region
  left : ∀ l, Y.left (loop (.inr l)) = region (X.left l)
  sides_new : ∀ z, Y.sides (loop (.inl z)) = s(region r, inside)
  left_new : ∀ z, Y.left (loop (.inl z)) = if b then inside else region r
  injective : Function.Injective region
  ne_inside : ∀ a, region a ≠ inside
  cover : ∀ a, a = inside ∨ a ∈ range region

namespace Grown

variable {b : Bool}

/-- The curves that were there before the new circle. -/
noncomputable def strand {s : List Bool} {X Y : OrientedTangleDiagram s} {r : Fin X.regions}
    (G : Grown b X Y r) : X.Strand → Y.Strand :=
  Curves.lift (fun x => Curves.thru (relabel G.cross (fun _ => 0) x))
    (fun l => Curves.closed (G.loop (.inr l))) fun x =>
      (congrArg Curves.thru (G.pair x).symm).trans (Curves.thru_apply _)

variable {X Y : OrientedTangleDiagram []} {r : Fin X.regions} (G : Grown b X Y r)

/-- The darts that were there before the new circle. -/
def dart (x : X.toCode.1.Dart) : Y.toCode.1.Dart := (G.cross x.1, x.2)

theorem relabel_inr (c : Fin X.numCrossings) (p : Fin 4) :
    relabel (k := ([] : List Bool).length) G.cross (fun _ => 0) (Sum.inr ⟨c, p⟩) =
      Sum.inr ⟨G.cross c, p⟩ :=
  congrArg (fun p : Fin 4 => (Sum.inr ⟨G.cross c, p⟩ :
    ArcEnd (Fin Y.numCrossings) (fun _ => 4) ([] : List Bool).length)) (add_zero p)

/-- The code of the record with the new circle is the union of the code of a circle and the code of
the record without it. -/
def codeUnion :
    CodeUnion (OrientedTangleDiagram.circles 1 fun _ => b).toCode X.toCode Y.toCode where
  crossing := (Equiv.emptySum (Fin 0) (Fin X.numCrossings)).trans G.cross
  loop := G.loop
  edge_inl c := c.elim0
  edge_inr c i := by
    have h := (congrArg Y.arcs.pair (G.relabel_inr c i)).symm.trans (G.pair (Sum.inr ⟨c, i⟩))
    show OrientedTangleDiagram.dartOf (Y.arcs.pair (Sum.inr ⟨G.cross c, i⟩)) = _
    rw [h]
    show _ = (G.cross (OrientedTangleDiagram.dartOf (X.arcs.pair (Sum.inr ⟨c, i⟩))).1,
      (OrientedTangleDiagram.dartOf (X.arcs.pair (Sum.inr ⟨c, i⟩))).2)
    rcases X.arcs.pair (Sum.inr ⟨c, i⟩) with q | ⟨c', i'⟩
    · exact q.elim0
    · exact congrArg OrientedTangleDiagram.dartOf (G.relabel_inr c' i')
  isOver_inl c := c.elim0
  isOver_inr c i := by
    show PD.overOfOdd Y.oddOver (G.cross c, i) = PD.overOfOdd X.oddOver (c, i)
    exact congrArg (decide (i = 1 ∨ i = 3) == ·) (G.oddOver c)
  out_inl c := c.elim0
  out_inr c i := (congrArg Y.start (G.relabel_inr c i)).symm.trans (G.start (Sum.inr ⟨c, i⟩))

end Grown

end FurtherNotions
