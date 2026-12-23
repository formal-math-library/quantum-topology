/-
Homeomorphisms of a ball that move the points along parallel lines.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue

/-!
# Shifts along a direction

Let the points of the unit ball be moved along a direction `e` by amounts which are zero on the
sphere and do not change the order of the points on any line.  Then this is a homeomorphism of the
ball.

## Main results

* `FurtherProofs.HaydenSundberg.exists_shift`.
-/

open Set Metric Function Topology

namespace FurtherProofs.HaydenSundberg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- From a point of the ball every direction leads to the sphere. -/
private theorem exists_norm_eq_one {e x : E} (he : ‖e‖ = 1) (hx : ‖x‖ ≤ 1) :
    ∃ s ≥ (0 : ℝ), ‖x + s • e‖ = 1 := by
  have h2 : 1 ≤ ‖x + (2 : ℝ) • e‖ := by
    have h := norm_sub_norm_le ((2 : ℝ) • e) (-x)
    rw [norm_smul, he, norm_neg, sub_neg_eq_add, add_comm] at h
    norm_num at h
    linarith
  obtain ⟨s, hs, h⟩ := intermediate_value_Icc (f := fun s : ℝ => ‖x + s • e‖) zero_le_two
    (by fun_prop) (⟨by simpa using hx, h2⟩ : (1 : ℝ) ∈ Icc _ _)
  exact ⟨s, hs.1, h⟩

/-- A line meets the ball in an interval. -/
private theorem ordConnected_line (x e : E) : {s : ℝ | ‖x + s • e‖ ≤ 1}.OrdConnected := by
  refine Convex.ordConnected fun s hs t ht a b ha hb hab => ?_
  have h := convex_closedBall (0 : E) 1 (mem_closedBall_zero_iff.2 hs)
    (mem_closedBall_zero_iff.2 ht) ha hb hab
  have h1 : a • (x + s • e) + b • (x + t • e) = x + (a • s + b • t) • e := by
    linear_combination (norm := module) hab • x
  exact mem_closedBall_zero_iff.1 (h1 ▸ h)

/-- **Shifts.** -/
theorem exists_shift [FiniteDimensional ℝ E] {e : E} (he : ‖e‖ = 1) {m : E → ℝ} (hm : Continuous m)
    (h0 : ∀ x, ‖x‖ = 1 → m x = 0)
    (h : ∀ x, ∀ s > 0, ‖x‖ ≤ 1 → ‖x + s • e‖ ≤ 1 → m x < m (x + s • e) + s) :
    ∃ G : closedBall (0 : E) 1 ≃ₜ closedBall (0 : E) 1, ∀ x, (G x : E) = x + m x • e := by
  have hball : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ ≤ 1 := fun x => mem_closedBall_zero_iff.1 x.2
  -- the ends of the line through a point
  have hends : ∀ x : closedBall (0 : E) 1, ∃ a ≤ (0 : ℝ), ∃ b ≥ (0 : ℝ), ‖(x : E) + a • e‖ = 1 ∧
      ‖(x : E) + b • e‖ = 1 := fun x => by
    obtain ⟨b, hb0, hb⟩ := exists_norm_eq_one he (hball x)
    obtain ⟨a, ha0, ha⟩ := exists_norm_eq_one ((norm_neg e).trans he) (hball x)
    exact ⟨-a, neg_nonpos.2 ha0, b, hb0, by rw [neg_smul, ← smul_neg, ha], hb⟩
  have hmem : ∀ x : closedBall (0 : E) 1, (x : E) + m x • e ∈ closedBall (0 : E) 1 := fun x => by
    obtain ⟨a, ha0, b, hb0, ha, hb⟩ := hends x
    refine mem_closedBall_zero_iff.2 ((ordConnected_line (x : E) e).out ha.le hb.le ⟨?_, ?_⟩)
    · rcases ha0.eq_or_lt with rfl | ha0
      · rw [zero_smul, add_zero] at ha
        exact (h0 x ha).ge
      · have hx : (x : E) + a • e + (-a) • e = x := by module
        have := h _ (-a) (neg_pos.2 ha0) ha.le (by rw [hx]; exact hball x)
        rw [hx, h0 _ ha] at this
        linarith
    · rcases hb0.eq_or_lt with rfl | hb0
      · rw [zero_smul, add_zero] at hb
        exact (h0 x hb).le
      · have := h x b hb0 (hball x) hb.le
        rw [h0 _ hb] at this
        linarith
  have hinj : Injective fun x : closedBall (0 : E) 1 =>
      (⟨(x : E) + m x • e, hmem x⟩ : closedBall (0 : E) 1) := by
    have key : ∀ x y : closedBall (0 : E) 1, (x : E) + m x • e = y + m y • e → ¬ m y < m x :=
      fun x y hxy hlt => by
        have h1 : (y : E) = x + (m x - m y) • e := by
          rw [sub_smul, add_sub, hxy]
          abel
        have h2 := h x (m x - m y) (by linarith) (hball x) (h1 ▸ hball y)
        rw [← h1] at h2
        linarith
    intro x y hxy
    have hxy' : (x : E) + m x • e = y + m y • e := congrArg Subtype.val hxy
    have h1 : m x = m y := le_antisymm (not_lt.1 (key x y hxy')) (not_lt.1 (key y x hxy'.symm))
    rw [h1] at hxy'
    exact Subtype.ext (add_right_cancel hxy')
  have hsurj : Surjective fun x : closedBall (0 : E) 1 =>
      (⟨(x : E) + m x • e, hmem x⟩ : closedBall (0 : E) 1) := by
    intro y
    obtain ⟨a, ha0, b, hb0, ha, hb⟩ := hends y
    obtain ⟨s, hs, hs0 : s + m ((y : E) + s • e) = 0⟩ := intermediate_value_Icc
      (f := fun s : ℝ => s + m ((y : E) + s • e)) (ha0.trans hb0) (by fun_prop)
      (⟨by simpa only [h0 _ ha, add_zero], by simpa only [h0 _ hb, add_zero]⟩ :
        (0 : ℝ) ∈ Icc _ _)
    refine ⟨⟨(y : E) + s • e, mem_closedBall_zero_iff.2
      ((ordConnected_line (y : E) e).out ha.le hb.le hs)⟩, Subtype.ext ?_⟩
    show (y : E) + s • e + m ((y : E) + s • e) • e = y
    rw [add_assoc, ← add_smul, hs0, zero_smul, add_zero]
  have : CompactSpace (closedBall (0 : E) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hc : Continuous (Equiv.ofBijective _ ⟨hinj, hsurj⟩) :=
    Continuous.subtype_mk (by fun_prop) hmem
  exact ⟨hc.homeoOfEquivCompactToT2, fun _ => rfl⟩

end FurtherProofs.HaydenSundberg
