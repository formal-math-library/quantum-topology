/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.LinkPage
import Canon.Lemmas.FurtherTheory.GraphHQFT.Upright

/-!
# Labels in the drawing of an upright graph

All strands of an upright graph run down, so their labels need no signs.  Its boxes are drawn over
their slots.

## Main definitions

* `FurtherTheory.GraphHQFT.GGraph.plainLabels`: the labels without signs.

## Main results

* `FurtherTheory.GraphHQFT.labels_of_isUpright`: the labels are those without signs, run down.
* `FurtherTheory.GraphHQFT.pageBox_eq_drawnCoupon`: boxes with as many slots below as above.
-/

universe w' v'

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (drawnCoupon)

section Page

variable {α β κ κ' : Type*} {l : κ → List α} {l' : κ' → List β} {g : κ → κ'} {f : α → β}

/-- The labels on a page with other names. -/
theorem pageLabels_map (h : ∀ c, l' (g c) = (l c).map f) : ∀ page : List (κ ⊕ α),
    pageLabels l' (page.map (Sum.map g f)) = (pageLabels l page).map f
  | [] => rfl
  | .inl c :: r => (congrArg₂ (· ++ ·) (h c) (pageLabels_map h r)).trans List.map_append.symm
  | .inr a :: r => congrArg (f a :: ·) (pageLabels_map h r)

variable [DecidableEq κ] [DecidableEq κ']

/-- The slots of the boxes on a page with other names. -/
theorem firstSlot_map (hg : Function.Injective g) (h : ∀ c, (l' (g c)).length = (l c).length)
    (c : κ) : ∀ page : List (κ ⊕ α),
      firstSlot l' (page.map (Sum.map g f)) (g c) = firstSlot l page c
  | [] => rfl
  | b :: r => by
    by_cases hb : b = .inl c
    · subst hb
      exact (firstSlot_cons_self _).trans (firstSlot_cons_self _).symm
    · rw [List.map_cons, firstSlot_cons hb, firstSlot_cons, firstSlot_map hg h c r]
      · rcases b with b | b <;> simp [h]
      · rcases b with b | b <;> simp_all [hg.eq_iff]

/-- The first slots of boxes depend on the numbers of slots of the boxes alone. -/
theorem firstSlot_congr {l l' : κ → List α} (h : ∀ c, (l c).length = (l' c).length)
    (page : List (κ ⊕ α)) (c : κ) : firstSlot l page c = firstSlot l' page c := by
  simpa using firstSlot_map (f := id) Function.injective_id h c page

theorem length_pageLabels_congr {l l' : κ → List α} (h : ∀ c, (l c).length = (l' c).length) :
    ∀ page : List (κ ⊕ α), (pageLabels l page).length = (pageLabels l' page).length
  | [] => rfl
  | .inl c :: r => List.length_append.trans ((congrArg₂ (· + ·) (h c)
    (length_pageLabels_congr h r)).trans List.length_append.symm)
  | .inr _ :: r => congrArg (· + 1) (length_pageLabels_congr h r)

/-- A box with as many slots below as above is a drawn coupon. -/
theorem pageBox_eq_drawnCoupon {l : Bool → κ → List α} {page : List (κ ⊕ α)} {c : κ} {p r : ℕ}
    (hp : ∀ top, firstSlot (l top) page c = p) (hr : ∀ top, (l top c).length = r) (h : 0 < r)
    (n : ℕ) (q : ℝ × ℝ × ℝ) : pageBox page c n l q = drawnCoupon n p r q := by
  have key (top : Bool) (s : ℝ) :
      labelEdge (l top) page c s = (p : ℝ) - 3 / 8 + s * (r - 1 / 4) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h.ne'
    rw [labelEdge, hp, hr]
    push_cast
    ring
  rw [pageBox, key, key, AffineMap.lineMap_same_apply, drawnCoupon]

end Page

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G) {P : GGraph X x} (t : P.TrackSystem)

namespace GGraph

/-- The labels of the slots of a coupon of an upright graph or of a link, without signs. -/
def plainLabels {l : ℕ} (top : Bool) :
    Fin P.graph.coupons ⊕ Fin l → List (G × (Fin P.graph.arcs ⊕ Fin l))
  | .inl c => List.ofFn fun i : Fin (P.graph.legs c top).length =>
    (elem φ ((leg (t (.inr c)).2 top i).trans (t (.inl ((P.graph.legs c top).get i).1)).2.symm),
      .inl ((P.graph.legs c top).get i).1)
  | .inr i => [(1, .inr i)]

/-- No arc of an upright graph turns. -/
theorem _root_.FurtherTheory.GraphHQFT.RibbonGraph.IsUpright.isEmpty_turn (hP : P.graph.IsUpright) :
    IsEmpty P.graph.Turn :=
  ⟨fun a => by
    obtain ⟨c, hc⟩ := a.2 a.1.2
    simpa using hP.end_eq hc⟩

/-- The strands of an upright graph run down. -/
theorem labels_of_isUpright (hP : P.graph.IsUpright) (turn : P.graph.Turn → G × Bool) {l : ℕ}
    (top : Bool) (c : Fin P.graph.coupons ⊕ Fin l) :
    labels φ t turn top (c.map .inl id) =
      (plainLabels φ t top c).map (Prod.map id fun a => (a, true)) := by
  rcases c with c | i
  · refine (congrArg List.ofFn (funext fun i => ?_)).trans List.map_ofFn.symm
    have h := hP.end_eq (List.get_mem (P.graph.legs c top) i)
    exact Prod.ext rfl (Prod.ext rfl (by rw [h]; cases top <;> rfl))
  · rfl

/-- The boxes of an upright graph have as many slots below as above. -/
theorem length_labels (hP : P.graph.IsUpright) (turn : P.graph.Turn → G × Bool) {l : ℕ} :
    ∀ c : P.Box l, (labels φ t turn false c).length = (labels φ t turn true c).length
  | .inl (.inl c) => by
    simp only [labels, List.length_ofFn]
    exact (hP.2 c).1.symm
  | .inl (.inr a) => (hP.isEmpty_turn.false a).elim
  | .inr _ => rfl

end GGraph

end FurtherTheory.GraphHQFT
