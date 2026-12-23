/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.RibbonGraph

/-!
# Upright graphs with cut arcs

An upright graph has coupons with as many inputs as outputs and an arc from every input to some
output.  Here some of the arcs are cut at their middle: the half at the start of such an arc ends
on the boundary of the manifold, and so does the half at its end.  As many halves run to the
boundary as come from it, so graphs with ends on the boundary all of whose arcs meet a coupon are
of this form.

## Main definitions

* `FurtherTheorems.GraphHQFT.CutGraph`: upright graphs with cut arcs.
* `FurtherTheorems.GraphHQFT.CutGraph.body`: the union of the thickened pieces.
* `FurtherTheorems.GraphHQFT.CutGraph.tile`: the place of an end on the boundary.
* `FurtherTheorems.GraphHQFT.CutGraph.half`: the halves of the arcs, up to their middles.
-/

open Set RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT

open FurtherTheory.GraphHQFT (IsThick within)
open FieldTheoryResults.SurgeryHQFT (box portPlace)

/-- An **upright graph with cut arcs** in the compact oriented 3-manifold `W`: coupons with as many
inputs as outputs and for every input an arc, from this input to the output given by `perm`.  The
box `arc a false` starts at the input `a` and the box `arc a true` ends at the output `perm a`.
They are one box unless the arc is cut; then the first ends on the boundary, in the level `t = 0`,
and the second starts there, in the level `t = 1`. -/
structure CutGraph (W : HQFT.Cobordism.{0} 2) where
  /-- The number of coupons. -/
  coupons : ℕ
  /-- The number of inputs, and of outputs, of a coupon. -/
  size : Fin coupons → ℕ
  size_pos : ∀ c, 0 < size c
  /-- The output at which the arc that starts at an input ends. -/
  perm : Equiv.Perm ((c : Fin coupons) × Fin (size c))
  /-- The arcs that are cut. -/
  cut : Set ((c : Fin coupons) × Fin (size c))
  /-- The thickened coupon. -/
  coupon : Fin coupons → ℝ × ℝ × ℝ → W.W
  /-- The thickened arc, with its start (`false`) or with its end (`true`). -/
  arc : (c : Fin coupons) × Fin (size c) → Bool → ℝ × ℝ × ℝ → W.W
  isThick_coupon : ∀ c, IsThick W ∅ (coupon c)
  /-- The boxes of a cut arc have one level on the boundary. -/
  isThick_arc : ∀ a e, IsThick W {i | a ∈ cut ∧ i = e} (arc a e)
  arc_eq : ∀ a ∉ cut, arc a false = arc a true
  /-- An arc leaves its input as the straight continuation of the coupon. -/
  arc_start : ∀ a, ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ∀ t : ℝ, |t| < δ →
    arc a false (s, 1 + t, z) = coupon a.1 (portPlace (size a.1) a.2 s, 3 * t, z)
  /-- An arc enters its output as the straight continuation of the coupon. -/
  arc_end : ∀ a, ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ∀ t : ℝ, |t| < δ →
    arc a true (s, t, z) =
      coupon (perm a).1 (portPlace (size (perm a).1) (perm a).2 s, 1 + 3 * t, z)
  coupon_disjoint : ∀ c c', c ≠ c' → Disjoint (coupon c '' box) (coupon c' '' box)
  arc_disjoint : ∀ a a' e e', a ≠ a' → Disjoint (arc a e '' box) (arc a' e' '' box)
  cut_disjoint : ∀ a ∈ cut, Disjoint (arc a false '' box) (arc a true '' box)
  /-- An arc meets a coupon only where it starts or ends. -/
  arc_coupon : ∀ a e c, ∀ p ∈ box, ∀ q ∈ box, arc a e p = coupon c q →
    (p.2.1 = 1 ∧ c = a.1 ∧ (a ∈ cut → e = false)) ∨
      (p.2.1 = 0 ∧ c = (perm a).1 ∧ (a ∈ cut → e = true))

namespace CutGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : CutGraph W)

/-- An arc, named by the input at which it starts. -/
abbrev Arc : Type :=
  (c : Fin Γ.coupons) × Fin (Γ.size c)

/-- The union of the thickened coupons and arcs. -/
def body : Set W.W :=
  (⋃ c, Γ.coupon c '' box) ∪ ⋃ a, ⋃ e, Γ.arc a e '' box

/-- The point of the boundary at a place of the tile in which the half `e` of a cut arc ends. -/
def tile (a : Γ.Arc) (e : Bool) (p : ℝ × ℝ) : W.W :=
  Γ.arc a e (p.1, level e, p.2)

open scoped Classical in
/-- The half of an arc next to its start, `t ≥ 1 / 2`, or next to its end, `t ≤ 1 / 2`. -/
def half (a : Γ.Arc) (e : Bool) (p : ℝ × ℝ × ℝ) : W.W :=
  if a ∈ Γ.cut then Γ.arc a e (p.1, cond e (2 * p.2.1) (2 * p.2.1 - 1), p.2.2) else Γ.arc a e p

theorem half_of_mem {a : Γ.Arc} (h : a ∈ Γ.cut) (e : Bool) (p : ℝ × ℝ × ℝ) :
    Γ.half a e p = Γ.arc a e (p.1, cond e (2 * p.2.1) (2 * p.2.1 - 1), p.2.2) :=
  if_pos h

theorem half_of_notMem {a : Γ.Arc} (h : a ∉ Γ.cut) (e : Bool) (p : ℝ × ℝ × ℝ) :
    Γ.half a e p = Γ.arc a e p :=
  if_neg h

/-- The middle of a cut arc is on the boundary, in its tiles. -/
theorem half_middle {a : Γ.Arc} (h : a ∈ Γ.cut) (e : Bool) (s z : ℝ) :
    Γ.half a e (s, 1 / 2, z) = Γ.tile a e (s, z) := by
  rw [Γ.half_of_mem h]
  cases e <;> norm_num [tile, level]

end CutGraph

end FurtherTheorems.GraphHQFT

end
