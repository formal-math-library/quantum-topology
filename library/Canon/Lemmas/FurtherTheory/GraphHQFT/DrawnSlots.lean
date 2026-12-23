/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Drawn.Box
import Canon.Lemmas.FurtherTheory.GraphHQFT.Upright

/-!
# The slots of drawn arcs

A drawn arc that starts at an input of a drawn coupon starts from the slot of this input, and one
that ends at an output is in the slot of this output after its turns.  In between it meets every
coupon whose slots it passes.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.IsDrawn`: an upright graph is drawn with a closed braid.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.IsDrawn.slot_eq`, `slot_end`: the slots at the ends.
* `FurtherTheory.GraphHQFT.RibbonGraph.IsDrawn.slot_ne`: no coupon in between.
* `FurtherTheory.GraphHQFT.RibbonGraph.IsDrawn.exists_slot`: the slots that arcs pass.
-/

open Set RibbonGraphB Braid Braid.ClosedBraid ShortProofs.SurgeryHQFT FieldTheoryResults.SurgeryHQFT
open FieldTheoryResults.SurgeryHQFT.Exact

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Fin n} {r p m : ℕ} {i : Fin m}

/-- The middle line of a drawn arc is on the strand. -/
theorem drawnArc_middle (t : ℝ) : drawnArc w k r (1 / 2, t, 0) =
    spacePoint n (drawnPoint w k (drawnAngle r (1 - t))) (drawnAngle r (1 - t)) := by
  simp [drawnArc]

/-- The middle line of a drawn coupon under an input or output. -/
theorem drawnCoupon_middle (t : ℝ) : drawnCoupon n p m (portPlace m i (1 / 2), t, 0) =
    spacePoint n ((p + i : ℕ) : ℂ) (Real.pi / 4 * (1 - 2 * t)) := by
  rw [drawnCoupon_port]
  simp

/-- A drawn arc that starts at an input starts from its slot. -/
theorem eq_of_drawnArc_start (hp : p + m ≤ n)
    (h : drawnArc w k r (1 / 2, 1, 0) = drawnCoupon n p m (portPlace m i (1 / 2), 0, 0)) :
    (k : ℕ) = p + i := by
  have hpi := Real.pi_pos
  rw [drawnArc_middle, drawnCoupon_middle, (drawnAngle_near_ends r).1 _ (by norm_num),
    drawnPoint_of_abs_le w k (by rw [abs_of_nonneg] <;> linarith)] at h
  have := i.isLt
  obtain ⟨h, -⟩ := eq_of_spacePoint_eq (by simp)
    (by rw [Complex.natCast_re]; exact_mod_cast (show p + i < n by omega)) h
  exact_mod_cast h

/-- A drawn arc that ends at an output ends in its slot. -/
theorem eq_of_drawnArc_end (hp : p + m ≤ n)
    (h : drawnArc w k r (1 / 2, 0, 0) = drawnCoupon n p m (portPlace m i (1 / 2), 1, 0)) :
    ((strandPerm w ^ r) k : ℕ) = p + i := by
  have hpi := Real.pi_pos
  have e : drawnAngle r (1 - 0) = -(Real.pi / 4) + (r : ℤ) * (2 * Real.pi) := by
    rw [(drawnAngle_near_ends r).2 _ (by norm_num)]
    push_cast
    ring
  rw [drawnArc_middle, drawnCoupon_middle, e, drawnPoint_add_int_mul,
    drawnPoint_of_abs_le w _ (by rw [abs_neg, abs_of_nonneg] <;> linarith)] at h
  have := i.isLt
  obtain ⟨h, -⟩ := eq_of_spacePoint_eq (by simp)
    (by rw [Complex.natCast_re]; exact_mod_cast (show p + i < n by omega)) h
  exact_mod_cast h

/-- Between its ends a drawn arc meets the coupons whose slots it passes. -/
theorem exists_drawnArc_eq_drawnCoupon {j : ℕ} (h₀ : 0 < j) (h₁ : j < r)
    (h : ((strandPerm w ^ j) k : ℕ) = p + i) : ∃ t ∈ Ioo (0 : ℝ) 1,
    drawnArc w k r (1 / 2, t, 0) = drawnCoupon n p m (portPlace m i (1 / 2), 1 / 2, 0) := by
  have hpi := Real.pi_pos
  have hj : (1 : ℝ) ≤ j := by exact_mod_cast h₀
  have hr : (j : ℝ) + 1 ≤ r := by exact_mod_cast h₁
  obtain ⟨s, hs, e⟩ := intermediate_value_Ioo (zero_le_one (α := ℝ))
    (contDiff_drawnAngle r).continuous.continuousOn (show (j : ℝ) * (2 * Real.pi) ∈ _ by
      rw [(drawnAngle_near_ends r).1 _ (by norm_num), (drawnAngle_near_ends r).2 _ (by norm_num)]
      constructor <;> nlinarith)
  refine ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
  have e' : drawnAngle r (1 - (1 - s)) = 0 + (j : ℤ) * (2 * Real.pi) := by
    rw [sub_sub_cancel, e]
    push_cast
    ring
  rw [drawnArc_middle, drawnCoupon_middle, e', drawnPoint_add_int_mul, spacePoint_add_int_mul,
    drawnPoint_of_abs_le w _ (by rw [abs_zero]; positivity), zpow_natCast, h]
  norm_num

/-- A drawn arc that does not go back along itself makes at least one turn. -/
theorem pos_of_injOn_drawnArc (h : InjOn (drawnArc w k r) box) : 0 < r := by
  by_contra h₀
  obtain rfl : r = 0 := by omega
  have hpi := Real.pi_pos
  -- the arc turns back through the angle `π / 2`
  have h₁ : drawnAngle 0 (1 / 6) = Real.pi / 2 := by
    rw [(drawnAngle_near_ends 0).1 _ (by norm_num)]
    ring
  have h₂ : drawnAngle 0 (1 / 3) = 3 * Real.pi / 4 := by
    rw [(drawnAngle_near_ends 0).1 _ (by norm_num)]
    ring
  have h₃ : drawnAngle 0 (2 / 3) = -(3 * Real.pi / 4) := by
    rw [(drawnAngle_near_ends 0).2 _ (by norm_num)]
    push_cast
    ring
  obtain ⟨s, hs, e⟩ := intermediate_value_Icc' (show (1 / 3 : ℝ) ≤ 2 / 3 by norm_num)
    (contDiff_drawnAngle 0).continuous.continuousOn (show Real.pi / 2 ∈ _ by
      rw [h₂, h₃]
      constructor <;> linarith)
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, ((1 / 2, t, 0) : ℝ × ℝ × ℝ) ∈ box := fun t ht =>
    ⟨by norm_num, ht, by norm_num⟩
  have he := h (hb (1 - 1 / 6) (by norm_num)) (hb (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    (by rw [drawnArc_middle, drawnArc_middle, sub_sub_cancel, sub_sub_cancel, h₁, e])
  have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) he
  linarith [hs.1]

/-- The upright graph is drawn: its coupons on the page of the closure of the braid word `w`, with
the first slots `f`, and its arcs from the slots `slot` in `turns` turns. -/
structure RibbonGraph.IsDrawn {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)
    (e : EuclideanSpace ℝ (Fin 3) → W.W) (w : List (Fin (n - 1) × Bool)) (f : Fin Γ.coupons → ℕ)
    (slot : Fin Γ.arcs → Fin n) (turns : Fin Γ.arcs → ℕ) : Prop where
  isUpright : Γ.IsUpright
  injective : Function.Injective e
  first_add_le : ∀ c, f c + (Γ.legs c false).length ≤ n
  coupon_eq : ∀ c, ∀ q ∈ box, Γ.coupon c q = e (drawnCoupon n (f c) (Γ.legs c false).length q)
  arc_eq : ∀ a, ∀ q ∈ box, Γ.arc a q = e (drawnArc w (slot a) (turns a) q)

namespace RibbonGraph.IsDrawn

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} {e : EuclideanSpace ℝ (Fin 3) → W.W}
  {f : Fin Γ.coupons → ℕ} {slot : Fin Γ.arcs → Fin n} {turns : Fin Γ.arcs → ℕ}
  (h : Γ.IsDrawn e w f slot turns)
include h

theorem turns_pos (a : Fin Γ.arcs) : 0 < turns a :=
  pos_of_injOn_drawnArc (w := w) (k := slot a) fun p hp q hq he =>
    Γ.injOn_thick (.inl a) hp hq
      ((h.arc_eq a p hp).trans ((congrArg e he).trans (h.arc_eq a q hq).symm))

/-- The end of an arc on a coupon. -/
theorem drawnArc_eq (c : Fin Γ.coupons) (top : Bool) (i : Fin (Γ.legs c top).length) :
    ∃ j : Fin (Γ.legs c false).length, (j : ℕ) = i ∧
      drawnArc w (slot ((Γ.legs c top).get i).1) (turns ((Γ.legs c top).get i).1)
          (1 / 2, level !top, 0) =
        drawnCoupon n (f c) (Γ.legs c false).length
          (portPlace (Γ.legs c false).length j (1 / 2), level top, 0) := by
  have hl : (Γ.legs c top).length = (Γ.legs c false).length := by
    cases top
    exacts [rfl, (h.isUpright.2 c).1]
  have hs : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have H := Γ.arc_level c top i hs hz
  rw [h.isUpright.end_eq (List.get_mem _ i)] at H
  have hj := RibbonGraph.joint_mem i (!top) top hs hz
  have e' (k : ℕ) : joint (Γ.legs c top).length k (!top) top (1 / 2) 0 0 =
      (portPlace (Γ.legs c false).length k (1 / 2), level top, 0) := by
    rw [joint, if_neg (by cases top <;> simp), hl]
    simp
  refine ⟨i.cast hl, rfl, h.injective ?_⟩
  rw [← h.arc_eq _ _ ⟨hs, RibbonGraph.level_mem _, hz⟩, ← h.coupon_eq c _ (e' i ▸ hj)]
  exact H.trans (congrArg _ (e' i))

/-- An arc starts from the slot of its input. -/
theorem slot_eq (c : Fin Γ.coupons) (i : Fin (Γ.legs c false).length) :
    (slot ((Γ.legs c false).get i).1 : ℕ) = f c + i := by
  obtain ⟨j, hj, h'⟩ := h.drawnArc_eq c false i
  exact hj ▸ eq_of_drawnArc_start (h.first_add_le c) h'

/-- An arc arrives in the slot of its output. -/
theorem slot_end (c : Fin Γ.coupons) (i : Fin (Γ.legs c true).length) :
    ((strandPerm w ^ turns ((Γ.legs c true).get i).1) (slot ((Γ.legs c true).get i).1) : ℕ) =
      f c + i := by
  obtain ⟨j, hj, h'⟩ := h.drawnArc_eq c true i
  exact hj ▸ eq_of_drawnArc_end (h.first_add_le c) h'

/-- In between an arc passes no slot of a coupon. -/
theorem slot_ne {a b : Fin Γ.arcs} {j : ℕ} (h₀ : 0 < j) (h₁ : j < turns a) :
    (strandPerm w ^ j) (slot a) ≠ slot b := fun hb => by
  obtain ⟨⟨c, i⟩, rfl⟩ := (h.isUpright.legEquiv false).surjective b
  obtain ⟨t, ht, he⟩ := exists_drawnArc_eq_drawnCoupon h₀ h₁
    ((congrArg Fin.val hb).trans (h.slot_eq c i))
  have hp : ((1 / 2, t, 0) : ℝ × ℝ × ℝ) ∈ box := ⟨by norm_num, ⟨ht.1.le, ht.2.le⟩, by norm_num⟩
  have hq : ((portPlace (Γ.legs c false).length i (1 / 2), 1 / 2, 0) : ℝ × ℝ × ℝ) ∈ box :=
    ⟨RibbonGraph.portPlace_mem i (by norm_num), by norm_num, by norm_num⟩
  obtain ⟨b, -, -, he⟩ := Γ.arc_coupon a c _ hp _ hq
    ((h.arc_eq _ _ hp).trans ((congrArg e he).trans (h.coupon_eq c _ hq).symm))
  cases b
  exacts [ht.1.ne' he, ht.2.ne he]

/-- A slot whose strand belongs to the graph is passed by an arc. -/
theorem exists_slot {i : Fin n} (hi : e (spacePoint n i (Real.pi / 2)) ∈ Γ.support) :
    ∃ a, ∃ j < turns a, (strandPerm w ^ j) (slot a) = i := by
  have hpi := Real.pi_pos
  have hn : ((i : ℕ) : ℂ).re < n := by
    rw [Complex.natCast_re]
    exact_mod_cast i.isLt
  rcases hi with hi | hi <;> simp only [mem_iUnion, mem_image] at hi <;>
    obtain ⟨b, ⟨s, t, z⟩, ⟨hs, ht, rfl : z = 0⟩, hb⟩ := hi
  · -- the coupons lie over smaller angles
    have hm : (1 : ℝ) ≤ (Γ.legs b false).length := by exact_mod_cast (h.isUpright.2 b).2
    have hl : (f b : ℝ) + (Γ.legs b false).length ≤ n := by exact_mod_cast h.first_add_le b
    rw [h.coupon_eq b _ ⟨hs, ht, by norm_num⟩] at hb
    obtain ⟨-, j, hj⟩ := eq_of_spacePoint_eq (by simp; nlinarith [hs.2]) hn (h.injective hb)
    have hj : Real.pi * (1 - 2 * t) = Real.pi * (2 + 8 * j) := by linear_combination 4 * hj
    have hj := mul_left_cancel₀ hpi.ne' hj
    have h₀ : (-1 : ℝ) < j := by linarith [ht.2]
    have h₁ : (j : ℝ) < 0 := by linarith [ht.1]
    have h₀ : -1 < j := by exact_mod_cast h₀
    have h₁ : j < 0 := by exact_mod_cast h₁
    omega
  · -- a slot on the way of an arc
    obtain rfl : s = 1 / 2 := hs
    rw [h.arc_eq b _ ⟨by norm_num, ht, by norm_num⟩, drawnArc_middle] at hb
    obtain ⟨hp, j, hj⟩ := eq_of_spacePoint_eq
      ((drawnPoint_re_mem w _ _).2.trans (by linarith)) hn (h.injective hb)
    have hm := drawnAngle_mem (h.turns_pos b) (q := (1 / 2, t, 0))
      ⟨by norm_num, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by norm_num⟩
    rw [hj] at hm
    have h₀ : (-1 : ℝ) < j := by nlinarith [hm.1]
    have h₁ : (j : ℝ) < turns b := by nlinarith [hm.2]
    have h₀ : 0 ≤ j := Int.lt_iff_add_one_le.1 (by exact_mod_cast h₀)
    rw [hj, drawnPoint_add_int_mul, drawnPoint_of_abs_le w _ (by rw [abs_of_pos (by positivity)])]
      at hp
    lift j to ℕ using h₀
    exact ⟨b, j, by exact_mod_cast h₁, Fin.ext (by exact_mod_cast hp)⟩

end RibbonGraph.IsDrawn

end FurtherTheory.GraphHQFT

end
