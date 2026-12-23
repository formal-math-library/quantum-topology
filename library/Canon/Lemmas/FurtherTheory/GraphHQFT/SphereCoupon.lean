/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ConstantPresentation
import Canon.Lemmas.FurtherTheory.GraphHQFT.PageBox
import Canon.Lemmas.FurtherTheory.GraphHQFT.SphereCouponGraph

/-!
# The surgery presentation of a coupon without arcs

One coupon without arcs in the sphere is a graph that is not upright.  It is presented by the empty
link, and drawn beside the closure of the empty braid.

## Main definitions

* `FurtherTheory.GraphHQFT.sphereCouponPresentation`: the surgery presentation.
* `FurtherTheory.GraphHQFT.sphereCouponDrawing`: its drawing.
-/

open DefectTQFT Supplements Set FieldTheoryResults.SurgeryHQFT
open scoped Manifold ContDiff

universe w' v'

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] (x : X)

/-- **A coupon without arcs** in the sphere is presented by the empty link. -/
def sphereCouponPresentation : SurgeryPresentation (sphereCouponGraph x) :=
  constantPresentation ..

/-- The box of a coupon without arcs that is alone on a page. -/
theorem drawnBox_singleton {κ : Type*} [DecidableEq κ] {w : Bool → κ → ℕ} {c : κ}
    (h : ∀ top, w top c = 0) (q : ℝ × ℝ × ℝ) : drawnBox [some c] c 0 w q = besidePage q := by
  have h' (top : Bool) (s : ℝ) : boxEdge (w top) [some c] c s = -(5 / 8) + s * (1 / 8) := by
    simp [boxEdge, slotsBefore, leftBoxes, h]
    ring
  rw [drawnBox, h', h', AffineMap.lineMap_same, AffineMap.const_apply]
  rfl

variable {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

/-- The coupon. -/
def theSphereCoupon : Fin (sphereCouponGraph x).graph.coupons :=
  (0 : Fin 1)

theorem eq_theSphereCoupon (c : Fin (sphereCouponGraph x).graph.coupons) : c = theSphereCoupon x :=
  Subsingleton.elim (α := Fin 1) _ _

/-- The straight tracks from above. -/
def sphereCouponTracks : (sphereCouponGraph x).TrackSystem :=
  Sum.rec (fun r => r.elim0) fun c => ⟨⟨⟨_, sphereCoupon_above
    (sphereCouponViewer_apply_two ▸ one_pos)⟩, .inr rfl⟩, .mk (sphereCouponTrack c)⟩

theorem width_sphereCoupon (l : ℕ) (c : Fin (sphereCouponGraph x).graph.coupons) (top : Bool) :
    boxWidth (sphereCouponGraph x) (l := l) top (.inl (.inl c)) = 0 :=
  rfl

theorem drawnBox_sphereCoupon (l : ℕ) (c : Fin (sphereCouponGraph x).graph.coupons)
    (q : ℝ × ℝ × ℝ) : drawnBox [some (.inl (.inl c))] (.inl (.inl c)) 0
      (boxWidth (sphereCouponGraph x) (l := l)) q = besidePage q :=
  drawnBox_singleton (width_sphereCoupon x l c) q

/-- **The drawing**: the coupon stands beside the empty closed braid. -/
def sphereCouponDrawing : (sphereCouponPresentation x).Drawing φ where
  slots := 0
  word := []
  tracks := sphereCouponTracks x
  linkTrack i := i.elim0
  turn a := a.1.1.elim0
  page := [.inl (.inl (.inl (theSphereCoupon x)))]
  boxes := [some (.inl (.inl (theSphereCoupon x)))]
  page_eq := rfl
  existsUnique_boxes := by
    rintro ((c | a) | i)
    · rw [eq_theSphereCoupon x c]
      exact ⟨0, rfl, fun j hj => by simpa using (List.getElem?_eq_some_iff.1 hj).1⟩
    · exact a.1.1.elim0
    · exact i.elim0
  sum_width _ := rfl
  coupon_eq := by
    rintro (c | i) q -
    · rw [eq_theSphereCoupon x c, Sum.map_inl, drawnBox_sphereCoupon]
      rfl
    · exact i.elim0
  exists_standsIn := Sum.rec (fun r => r.elim0) fun i => i.elim0
  arc_eq := Sum.rec (fun r => r.elim0) fun i => i.elim0
  arc_eq_up := Sum.rec (fun r => r.elim0) fun i => i.elim0
  turn_eq a := a.1.1.elim0
  strand_mem i := i.elim0
  link_eq c := c.elim0
  label i := i.elim0
  row_eq := rfl
  wordRow_eq := rfl
  meridian i := i.elim0
  linkTrack_eq i := i.elim0
  track_eq c := by
    rw [eq_theSphereCoupon x c]
    simp only [drawnBox_sphereCoupon]
    refine ⟨(.refl x : Path x x), fun s => ⟨sphereCoupon_above ?_, rfl⟩,
      congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s => ?_))⟩
    · rw [flatBox_apply_two]
      linarith [s.2.2]
    · refine Eq.trans ?_ (Path.trans_apply _ _ s).symm
      split_ifs <;> rfl

end FurtherTheory.GraphHQFT

end
