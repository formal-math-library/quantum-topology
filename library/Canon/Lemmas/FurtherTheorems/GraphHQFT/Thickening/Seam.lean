/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.CouponStep
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.CutArc

/-!
# Ribbon graphs cut along the boundary of a piece

A ribbon graph in a manifold has a part in a piece of it.  Some arcs of the part end on the boundary
of the piece, where those of the whole graph go on through a coupon.  The part has boxes that are
cut off straight from those of the whole graph.

## Main definitions

* `FurtherTheorems.GraphHQFT.Thickening.IsSeam`: the ribbon graph of a piece in a larger one.
-/

open Set Function RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening

open FurtherTheory.GraphHQFT (RibbonGraph)
open FieldTheoryResults.SurgeryHQFT (box)

variable {V W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph V} {Δ : RibbonGraph W} {j : V.W → W.W}
  {arc : Fin Γ.arcs → Fin Δ.arcs} {coupon : Fin Γ.coupons → Fin Δ.coupons} {ι : Type}
  {tip : ι → Fin Γ.arcs × Bool} {joint : ι → Fin Δ.coupons × Bool} {tail : ι → ℝ × ℝ × ℝ → W.W}

/-- The part of space beyond the end `e` of the box, up to a sixth of its length. -/
def beyond (e : Bool) : Set (ℝ × ℝ × ℝ) :=
  {p | p ∈ FurtherTheorems.GraphHQFT.column ∧ inward e p.2.1 ∈ Ico (-(1 / 6)) 0}

/-- **The ribbon graph `Γ` of a piece in the ribbon graph `Δ`**: the map `j` carries it there.  Its
ends `tip i` are on the boundary of the piece.  The arcs of `Δ` are shorter there and go on, in the
boxes `tail i`, along the middle lines of the coupons at `joint i`. -/
structure IsSeam (j : V.W → W.W) (arc : Fin Γ.arcs → Fin Δ.arcs)
    (coupon : Fin Γ.coupons → Fin Δ.coupons) {ι : Type} (tip : ι → Fin Γ.arcs × Bool)
    (joint : ι → Fin Δ.coupons × Bool) (tail : ι → ℝ × ℝ × ℝ → W.W) : Prop where
  isPiece : IsPiece j
  injective_arc : Injective arc
  injective_tip : Injective tip
  legs_eq : ∀ c top, Δ.legs (coupon c) top = (Γ.legs c top).map (Prod.map arc id)
  coupon_eq : ∀ c, EqOn (Δ.coupon (coupon c)) (j ∘ Γ.coupon c) box
  free_iff : ∀ a, (∀ c top, a ∉ Γ.legs c top) ↔
    (∀ c top, (arc a.1, a.2) ∉ Δ.legs c top) ∨ a ∈ range tip
  legs_joint : ∀ i, Δ.legs (joint i).1 (joint i).2 = [(arc (tip i).1, (tip i).2)]
  tail_strip : ∀ i u t, inward (tip i).2 u ∈ Icc (-(1 / 6)) 0 →
    inward (joint i).2 t = -3 * inward (tip i).2 u → ∀ z ∈ Icc (-1 : ℝ) 1,
      tail i (1 / 2, u, z) = Δ.coupon (joint i).1 (1 / 2, t, z)
  cutArc : ∀ r, ∃ T : Bool → ℝ × ℝ × ℝ → W.W, (∀ i, (tip i).1 = r → T (tip i).2 = tail i) ∧
    CutArc j {e | ∀ c top, (arc r, e) ∉ Δ.legs c top} {e | (r, e) ∈ range tip} (Γ.arc r)
      (Δ.arc (arc r)) T
  tail_arc : ∀ i, ∀ r ≠ (tip i).1,
    Disjoint (tail i '' beyond (tip i).2) (Δ.arc (arc r) '' box)
  tail_coupon : ∀ i c, Disjoint (tail i '' beyond (tip i).2) (Δ.coupon (coupon c) '' box)
  tail_disjoint : Pairwise fun i i' =>
    Disjoint (tail i '' beyond (tip i).2) (tail i' '' beyond (tip i').2)

end FurtherTheorems.GraphHQFT.Thickening

end
