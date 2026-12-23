/-
The points of the diagram of Piccirillo's knot.
-/
import Canon.Knot.PiccirilloKnot
import Canon.Lemmas.Diagram.ComponentsNat
import Canon.Lemmas.Diagram.MoveSigns
import Canon.Lemmas.Khovanov.ColourCycle.Points

/-!
# Points of the diagram of Piccirillo's knot

The points `2 c` and `2 c + 1` are two opposite darts of the crossing `c`.

* `Knot.piccirilloPoints`: the points.
* `Knot.three_le_sMax_piccirilloKnotDiagram`: values at their colourings with the three properties
  of `KhovanovB.ColourCycle.le_sMax` for `N = 3` show `3 ≤ s_max`.
-/

namespace Knot

open Diagram KhovanovB

/-- The position of the first point at each crossing. -/
def piccirilloPointSlot : Fin 55 → ZMod 4 :=
  ![0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1,
    1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1]

/-- The dart of a point. -/
def piccirilloPointDart (k : Fin 110) : piccirilloKnotDiagram.Dart :=
  (⟨k.val / 2, by have := k.isLt; show k.val / 2 < 55; omega⟩,
    piccirilloPointSlot ⟨k.val / 2, by have := k.isLt; omega⟩ + 2 * (k.val % 2 : ℕ))

/-- The point at or beside a dart. -/
def piccirilloDartPoint (d : piccirilloKnotDiagram.Dart) : Fin 110 :=
  ⟨2 * d.1.val + d.2.val / 2, by
    have h1 : d.1.val < 55 := d.1.isLt
    have h2 : d.2.val < 4 := ZMod.val_lt d.2
    omega⟩

/-- The first point at a crossing. -/
def piccirilloPointFst (c : piccirilloKnotDiagram.Crossing) : Fin 110 :=
  ⟨2 * c.val, by have h : c.val < 55 := c.isLt; omega⟩

/-- The second point at a crossing. -/
def piccirilloPointSnd (c : piccirilloKnotDiagram.Crossing) : Fin 110 :=
  ⟨2 * c.val + 1, by have h : c.val < 55 := c.isLt; omega⟩

/-- The points of the diagram of Piccirillo's knot. -/
noncomputable def piccirilloPoints : ColourCycle.Points piccirilloKnotDiagram (Fin 110) :=
  ColourCycle.Points.ofInverse piccirilloPointDart piccirilloDartPoint (by decide +kernel)
    (by decide +kernel) (by decide +kernel) piccirilloPointFst piccirilloPointSnd
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A direction of the diagram of Piccirillo's knot. -/
def piccirilloDirection : piccirilloKnotDiagram.Orientation where
  out d := decide (d.2 = 2 ∨ d.2 = (![
      1, 1, 1, 3, 3, 3, 1, 1, 1, 1, 1, 3, 1, 3, 1, 3, 1, 1, 3, 1, 1, 1, 1, 3, 1, 3, 3, 1, 1,
      3, 1, 1, 3, 3, 1, 1, 3, 1, 1, 1, 3, 1, 3, 3, 3, 1, 3, 1, 1, 1, 1, 3, 3, 3, 3] :
      Fin 55 → ZMod 4) d.1)
  out_edge := by decide +kernel
  out_opp := by decide +kernel
  loopDir k := k.elim0

set_option maxRecDepth 100000 in
/-- The diagram of Piccirillo's knot has one component. -/
theorem numComponentsB_piccirilloKnotDiagram : piccirilloKnotDiagram.numComponentsB = 1 :=
  PD.numComponentsB_eq_of_natTable _ ((List.finRange 55).flatMap fun c =>
    (List.finRange 4).map fun i =>
      ((piccirilloKnotArcs c i).1.val, ZMod.val (piccirilloKnotArcs c i).2)) 1 (by decide +kernel)

set_option maxRecDepth 100000 in
/-- The diagram of Piccirillo's knot has 32 positive and 23 negative crossings. -/
theorem card_sign_piccirilloKnotDiagram (o : piccirilloKnotDiagram.Orientation) :
    (Finset.univ.filter fun c => piccirilloKnotDiagram.sign o c = 1).card = 32 ∧
      (Finset.univ.filter fun c => piccirilloKnotDiagram.sign o c = -1).card = 23 := by
  have h1 := numComponentsB_piccirilloKnotDiagram
  rw [piccirilloKnotDiagram.card_filter_sign_eq_of_numComponents_eq_one h1 o piccirilloDirection,
    piccirilloKnotDiagram.card_filter_sign_eq_of_numComponents_eq_one h1 o piccirilloDirection]
  decide +kernel

/-- Values at the colourings of the points that satisfy the local equations, have degree at least
`3` after the shifts and do not vanish at an alternating colouring show `3 ≤ s_max`. -/
theorem three_le_sMax_piccirilloKnotDiagram (o : piccirilloKnotDiagram.Orientation)
    (u : piccirilloKnotDiagram.State → (Fin 110 → Bool) → ℂ)
    (heq : ∀ s κ, ColourCycle.Invariant (piccirilloPoints.perm s) κ →
      ∑ c : piccirilloKnotDiagram.Crossing,
        (if s c = true then (edgeSign (Function.update s c false) c : ℂ) *
          ColourCycle.flip (piccirilloPoints.a c) (piccirilloPoints.b c) κ *
            u (Function.update s c false) κ else 0) = 0)
    (hdeg : ∀ s, u s ∈ ColourCycle.Fil (piccirilloPoints.perm s)
      (17 - ((Finset.univ.filter fun c => s c = true).card : ℤ)))
    (hne : ∃ s κ, ColourCycle.Invariant (piccirilloPoints.perm s) κ ∧
      (∀ c, κ (piccirilloPoints.a c) ≠ κ (piccirilloPoints.b c)) ∧ u s κ ≠ 0) :
    3 ≤ sMax piccirilloKnotDiagram o := by
  refine ColourCycle.le_sMax piccirilloPoints o piccirilloKnotDiagram.isPlanar rfl u heq
    (fun s => ?_) hne
  obtain ⟨h1, h2⟩ := card_sign_piccirilloKnotDiagram o
  refine ColourCycle.fil_antitone _ (le_of_eq ?_) (hdeg s)
  rw [h1, h2]
  ring

end Knot
