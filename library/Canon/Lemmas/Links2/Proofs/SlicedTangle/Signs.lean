import Canon.FoamCategories.LinkDiagram
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Other.Proofs.Lemmas.Knot.Tangle.WordWrithe

/-!
# Signs of crossings of sliced diagrams

A crossing of a sliced diagram holds a strand from the lower left to the upper right and one from
the lower right to the upper left, each directed up or down. The proofs say with
`Canon.SlicedTangle.crossingIsPositive` whether it is positive and with
`Canon.SlicedTangle.Slice.crossingSign` which sign a slice has. These are the official signs:

* of the crossings of coloured ladder diagrams, `FoamCat.strandCrossingSign`. Those diagrams are
  read from right to left and list their strands from the top to the bottom, so a quarter turn makes
  the first strand of a crossing there the second one here;
* of the double points of plane diagrams, `Diagram.PlaneDiagram.localWrithe`.

## Main results

* `Published2.Links.SlicedTangle.strandCrossingSign_eq`
* `Published2.Links.SlicedTangle.localWrithe_eq_crossingSign`
-/

namespace Published2.Links.SlicedTangle

open Canon (TangleEnd)
open Canon.SlicedTangle (Generator Slice NoCoupon crossingIsPositive)
open Diagram (PlaneDiagram SameParam planeDet)

universe u

variable {κ : Type u} {n : ℕ}

/-- **The sign of a crossing of a ladder diagram.** After a quarter turn the crossing of the upper
strand `x` with the lower strand `y` is the crossing of the left strand `a` with the right strand
`b`, where `a` is `y` and `b` is `x`: its sign is `1` exactly when the crossing of `a` and `b` is
positive, and `-1` otherwise. -/
theorem strandCrossingSign_eq {x y : FoamCat.Strand n} {a b : TangleEnd κ}
    (ha : a.2 = y.forward) (hb : b.2 = x.forward) (over : Bool) :
    FoamCat.strandCrossingSign x y over = if crossingIsPositive a b (!over) then 1 else -1 := by
  rw [crossingIsPositive, ha, hb, FoamCat.strandCrossingSign]
  cases x.forward <;> cases y.forward <;> cases over <;> simp

/-- A direction in the plane points up when `up` holds and down otherwise; it is not level. -/
def Points (v : EuclideanSpace ℝ (Fin 2)) (up : Bool) : Prop :=
  v 1 ≠ 0 ∧ (up = true ↔ 0 < v 1)

/-- The plane diagram `D` looks at the point `p` like an elementary tangle. For a crossing of `a`
and `b` two branches meet at `p`. They are directed up or down as `a` and `b` are, the branch of `a`
leads further to the right on its way up than that of `b`, and it is on top when the flag is `true`.
For a minimum or a maximum `p` is no crossing. -/
def LooksLike (D : PlaneDiagram n) (p : EuclideanSpace ℝ (Fin 2)) :
    Generator κ (NoCoupon κ) → Prop
  | .crossing a b o => ∃ i j s t, D i s = p ∧ D j t = p ∧ ¬ SameParam i j s t ∧
      (o = true ↔ D.IsOver i s) ∧ Points (deriv (D i) s) a.2 ∧ Points (deriv (D j) t) b.2 ∧
      deriv (D j) t 0 / deriv (D j) t 1 < deriv (D i) s 0 / deriv (D i) s 1
  | _ => p ∉ D.crossings

/-- Of two directions that are not level, the second is on the left of the first exactly when both
point up or both down, if the first leads further to the right on its way up. -/
private theorem planeDet_pos_iff {v w : EuclideanSpace ℝ (Fin 2)} {a b : Bool} (hv : Points v a)
    (hw : Points w b) (h : w 0 / w 1 < v 0 / v 1) : 0 < planeDet v w ↔ a = b := by
  have e : planeDet v w = v 1 * w 1 * (v 0 / v 1 - w 0 / w 1) := by
    rw [planeDet]
    field_simp [hv.1, hw.1]
  rw [e, mul_pos_iff_of_pos_right (sub_pos.2 h), mul_pos_iff]
  obtain ⟨hv, ha⟩ := hv
  obtain ⟨hw, hb⟩ := hw
  rcases lt_or_gt_of_ne hv with h₁ | h₁ <;> rcases lt_or_gt_of_ne hw with h₂ | h₂ <;>
    simp only [h₁, h₂, h₁.not_gt, h₂.not_gt, iff_true, iff_false, Bool.not_eq_true] at ha hb <;>
    simp [ha, hb, h₁, h₂, h₁.not_gt, h₂.not_gt]

/-- **The sign of a slice is the local writhe of the plane diagram** at a point where the diagram
looks like the slice. -/
theorem localWrithe_eq_crossingSign {D : PlaneDiagram n} {p : EuclideanSpace ℝ (Fin 2)}
    {x : Slice κ (NoCoupon κ)} (h : LooksLike D p x.gen) : D.localWrithe p = x.crossingSign := by
  obtain ⟨l, g, r⟩ := x
  cases g with
  | coupon box => exact nomatch box
  | cup a | cap a => exact D.localWrithe_eq_zero h
  | crossing a b o =>
    obtain ⟨i, j, s, t, rfl, ht, hne, ho, ha, hb, hab⟩ := h
    have hd := planeDet_pos_iff ha hb hab
    have hd' := D.planeDet_deriv_ne_zero ht.symm hne
    show _ = if crossingIsPositive a b o then (1 : ℤ) else -1
    by_cases hi : D.IsOver i s
    · rw [D.localWrithe_of_over ht.symm hne hi, if_congr hd rfl rfl, crossingIsPositive, ho.2 hi]
      cases a.2 <;> cases b.2 <;> simp
    · have hj : D.IsOver j t := not_not.1 fun hj => hi ((D.isOver_xor ht.symm hne).2 hj)
      have e : 0 < planeDet (deriv (D j) t) (deriv (D i) s) ↔ ¬ a.2 = b.2 := by
        rw [Diagram.planeDet_swap, neg_pos, ← hd, not_lt]
        exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hd'⟩
      rw [← ht, D.localWrithe_of_over ht (fun hs => hne hs.symm) hj, if_congr e rfl rfl,
        crossingIsPositive, Bool.eq_false_iff.2 fun h => hi (ho.1 h)]
      cases a.2 <;> cases b.2 <;> simp

end Published2.Links.SlicedTangle
