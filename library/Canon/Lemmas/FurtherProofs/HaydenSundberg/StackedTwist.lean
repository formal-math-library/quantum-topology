/-
Turns in stacked cylinders add up.
-/
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Twist
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Twists in stacked cylinders

Two sites have one axis, one above the other, and a link runs near the axis through both cylinders
and between them.  Then turns may be moved from one cylinder to the other: up to isotopy the twisted
link depends only on the sum of the numbers of turns.

## Main results

* `FurtherProofs.HaydenSundberg.isotopicB_twistedLink_stacked`
-/

noncomputable section

open Set Metric Topology Function
open scoped Manifold ContDiff

namespace FurtherProofs.HaydenSundberg

/-- The turn about the axis whose angle grows to `b` near height zero and goes back to zero above
height `h`. -/
def shiftTurn (h b : ℝ) (p : ℂ × ℝ) : ℂ × ℝ :=
  (Circle.exp (b * (twistHeight p.1 *
    (Real.smoothTransition p.2 - Real.smoothTransition (p.2 - h)))) * p.1, p.2)

theorem shiftTurn_shiftTurn (h a b : ℝ) (p : ℂ × ℝ) :
    shiftTurn h a (shiftTurn h b p) = shiftTurn h (a + b) p := by
  have hw : twistHeight (shiftTurn h b p).1 = twistHeight p.1 := by
    rw [twistHeight, shiftTurn, norm_mul, Circle.norm_coe, one_mul, twistHeight]
  refine Prod.ext ?_ rfl
  rw [shiftTurn, hw]
  simp only [shiftTurn]
  rw [← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, ← add_mul]

theorem shiftTurn_zero (h : ℝ) (p : ℂ × ℝ) : shiftTurn h 0 p = p := by
  simp [shiftTurn]

theorem contDiff_shiftTurn (h : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => shiftTurn h q.1 q.2 := by
  have hw : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => q.2.1 := contDiff_fst.comp contDiff_snd
  have ht : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => q.2.2 := contDiff_snd.comp contDiff_snd
  have ha : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => q.1 * (twistHeight q.2.1 *
      (Real.smoothTransition q.2.2 - Real.smoothTransition (q.2.2 - h))) :=
    contDiff_fst.mul ((contDiff_twistHeight.comp hw).mul
      ((Real.smoothTransition.contDiff.comp ht).sub
        (Real.smoothTransition.contDiff.comp (ht.sub contDiff_const))))
  refine ContDiff.prodMk (ContDiff.mul ?_ hw) ht
  simp only [Circle.coe_exp]
  exact ((Complex.ofRealCLM.contDiff.comp ha).mul contDiff_const).cexp

/-- The turn as a diffeomorphism. -/
def shiftTurnDiffeomorph (h b : ℝ) :
    Diffeomorph 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) (ℂ × ℝ) ∞ where
  toFun := shiftTurn h b
  invFun := shiftTurn h (-b)
  left_inv p := by simp [shiftTurn_shiftTurn, shiftTurn_zero]
  right_inv p := by simp [shiftTurn_shiftTurn, shiftTurn_zero]
  contMDiff_toFun := ((contDiff_shiftTurn h).comp (contDiff_const.prodMk contDiff_id)).contMDiff
  contMDiff_invFun := ((contDiff_shiftTurn h).comp (contDiff_const.prodMk contDiff_id)).contMDiff

/-- Points off the tall cylinder do not move. -/
theorem shiftTurn_of_notMem {h : ℝ} (hh : 0 ≤ h) (b : ℝ) {p : ℂ × ℝ}
    (hp : p ∉ closedBall (0 : ℂ) 1 ×ˢ Icc 0 (h + 1)) : shiftTurn h b p = p := by
  have h0 : twistHeight p.1 *
      (Real.smoothTransition p.2 - Real.smoothTransition (p.2 - h)) = 0 := by
    by_cases hw : ‖p.1‖ ≤ 1
    · rcases lt_or_ge p.2 0 with ht | ht
      · rw [Real.smoothTransition.zero_of_nonpos ht.le,
          Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, mul_zero]
      · have ht' : h + 1 < p.2 := not_le.1 fun h' => hp ⟨mem_closedBall_zero_iff.2 hw, ht, h'⟩
        rw [Real.smoothTransition.one_of_one_le (by linarith),
          Real.smoothTransition.one_of_one_le (by linarith), sub_self, mul_zero]
    · rw [twistHeight_eq_zero (not_le.1 hw).le, zero_mul]
  simp [shiftTurn, h0]

/-- Near the axis the angle depends on the height alone. -/
theorem shiftTurn_eq (h b : ℝ) {p : ℂ × ℝ} (hp : ‖p.1‖ ^ 2 ≤ 1 / 2) :
    shiftTurn h b p = (Circle.exp (b *
      (Real.smoothTransition p.2 - Real.smoothTransition (p.2 - h))) * p.1, p.2) := by
  rw [shiftTurn, twistHeight_eq_one hp, one_mul]

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {ι : Type*}
  {κ : ι → ℂ × ℝ → N} (hκ : IsTwistSites (𝓡 3) κ) {i j : ι}
  {e : Diffeomorph 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (ℂ × ℝ) N ∞} (hi : ∀ p, κ i p = e p) {h : ℝ} (hh : 1 ≤ h)
  (hj : ∀ p, κ j p = e (p.1, p.2 + h))
  (hd : ∀ k, k ≠ i → k ≠ j →
    Disjoint (κ k '' twistCylinder) (e '' closedBall 0 1 ×ˢ Icc 0 (h + 1)))
include hκ hi hh hj hd

/-- The twist near the common axis of stacked cylinders. -/
theorem twist_stacked (n : ι → ℤ) {p : ℂ × ℝ} (hp : p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc 0 (h + 1))
    (hw : ‖p.1‖ ^ 2 ≤ 1 / 2) :
    twist κ n (e p) = e (Circle.exp (n i * (2 * Real.pi * Real.smoothTransition p.2) +
      n j * (2 * Real.pi * Real.smoothTransition (p.2 - h))) * p.1, p.2) := by
  obtain ⟨w, t⟩ := p
  obtain ⟨hw1, ht0, ht1⟩ := hp
  simp only at hw hw1 ht0 ht1 ⊢
  by_cases h1 : t ≤ 1
  · rw [← hi, hκ.twist_apply n i ⟨hw1, ht0, h1⟩, hi, discTwist, twistAngle_eq hw,
      Real.smoothTransition.zero_of_nonpos (x := t - h) (by linarith), mul_zero, mul_zero, add_zero]
  rw [not_le] at h1
  rw [Real.smoothTransition.one_of_one_le h1.le, mul_one, Circle.exp_add, Circle.exp_int_mul_two_pi,
    one_mul]
  by_cases h2 : h ≤ t
  · have he : e (w, t) = κ j (w, t - h) := by rw [hj, sub_add_cancel]
    rw [he, hκ.twist_apply n j ⟨hw1, by simpa using h2, by simpa [add_comm] using ht1⟩, hj,
      discTwist, twistAngle_eq hw, sub_add_cancel]
  · rw [not_le] at h2
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, mul_zero, Circle.exp_zero,
      Circle.coe_one, one_mul]
    refine twist_of_notMem n fun k hk => ?_
    by_cases hki : k = i
    · obtain ⟨p, hp, he⟩ := hk
      rw [hki, hi] at he
      rw [e.injective he] at hp
      exact h1.not_ge hp.2.2
    by_cases hkj : k = j
    · obtain ⟨p, hp, he⟩ := hk
      rw [hkj, hj] at he
      have := congrArg Prod.snd (e.injective he)
      simp only at this
      linarith [hp.2.1]
    · exact disjoint_left.1 (hd k hki hkj) hk ⟨_, ⟨hw1, ht0, ht1⟩, rfl⟩

/-- The twist off the tall cylinder. -/
theorem twist_notMem_stacked (n : ι → ℤ) {x : N}
    (hx : x ∉ e '' closedBall 0 1 ×ˢ Icc 0 (h + 1)) :
    twist κ n x ∉ e '' closedBall 0 1 ×ˢ Icc 0 (h + 1) := by
  rcases exists_mem_twistCylinder_or κ x with ⟨k, p, hp, rfl⟩ | h'
  · by_cases hki : k = i
    · exact absurd ⟨p, ⟨hp.1, hp.2.1, hp.2.2.trans (by linarith)⟩, by rw [hki, hi]⟩ hx
    by_cases hkj : k = j
    · exact absurd ⟨(p.1, p.2 + h), ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩,
        by rw [hkj, hj]⟩ hx
    · rw [hκ.twist_apply n k hp]
      exact disjoint_left.1 (hd k hki hkj) ⟨_, (discTwist_mem_twistCylinder_iff _).2 hp, rfl⟩
  · rwa [twist_of_notMem n h']

variable [Finite ι] {m : ℕ} {L : Knot.Link (𝓡 3) N m} (hL : Disjoint L.carrier (twistCircles κ))

/-- **Turns in stacked cylinders add up.**  A link runs near the common axis of two stacked
cylinders.  Then turns may be moved from one cylinder to the other; at other sites the numbers of
turns do not matter if the link runs in the axis there. -/
theorem isotopicB_twistedLink_stacked
    (hax : ∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc 0 (h + 1), e p ∈ L.carrier → ‖p.1‖ ^ 2 ≤ 1 / 2)
    {n n' : ι → ℤ} (hn : n i + n j = n' i + n' j) (hnk : ∀ k, k ≠ i → k ≠ j →
      n k = n' k ∨ ∀ p ∈ twistCylinder, κ k p ∈ L.carrier → p.1 = 0) :
    (twistedLink hκ hL n).IsotopicB (twistedLink hκ hL n') := by
  have := L.isManifold
  have := L.t2Space
  let b : ℝ := 2 * Real.pi * (n' i - n i)
  let Φ : ℝ → Diffeomorph (𝓡 3) (𝓡 3) N N ∞ := fun u =>
    (e.symm.trans (shiftTurnDiffeomorph h (u * b))).trans e
  have h1 : (twistedLink hκ hL n).mapDiffeo (Φ 1) = twistedLink hκ hL n' := by
    refine Knot.Link.ext fun a t => ?_
    show e (shiftTurn h (1 * b) (e.symm (twist κ n (L a t)))) = twist κ n' (L a t)
    have hx : L a t ∈ L.carrier := mem_iUnion.2 ⟨a, t, rfl⟩
    generalize L a t = x at hx ⊢
    by_cases hC : x ∈ e '' closedBall 0 1 ×ˢ Icc 0 (h + 1)
    · obtain ⟨p, hp, rfl⟩ := hC
      have hw := hax p hp hx
      rw [twist_stacked hκ hi hh hj hd n hp hw, twist_stacked hκ hi hh hj hd n' hp hw,
        e.symm_apply_apply, shiftTurn_eq]
      · simp only
        rw [← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add]
        congr 5
        have hn' : (n i : ℝ) + n j = n' i + n' j := by exact_mod_cast hn
        rw [show (n' j : ℝ) = n i + n j - n' i by linarith]
        ring
      · simpa only [norm_mul, Circle.norm_coe, one_mul] using hw
    · have hC' := twist_notMem_stacked hκ hi hh hj hd n hC
      rw [shiftTurn_of_notMem (by linarith) _ fun h' => hC' ⟨_, h', e.apply_symm_apply _⟩,
        e.apply_symm_apply]
      rcases exists_mem_twistCylinder_or κ x with ⟨k, p, hp, rfl⟩ | h'
      · have hki : k ≠ i := fun hki =>
          hC ⟨p, ⟨hp.1, hp.2.1, hp.2.2.trans (by linarith)⟩, by rw [hki, hi]⟩
        have hkj : k ≠ j := fun hkj =>
          hC ⟨(p.1, p.2 + h), ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩, by rw [hkj, hj]⟩
        rw [hκ.twist_apply n k hp, hκ.twist_apply n' k hp]
        rcases hnk k hki hkj with h0 | h0
        · rw [h0]
        · rw [discTwist_of_fst_eq_zero _ (h0 p hp hx), discTwist_of_fst_eq_zero _ (h0 p hp hx)]
      · rw [twist_of_notMem n h', twist_of_notMem n' h']
  have h0 : (twistedLink hκ hL n).mapDiffeo (Φ 0) = twistedLink hκ hL n := by
    refine Knot.Link.ext fun a t => ?_
    show e (shiftTurn h (0 * b) (e.symm _)) = _
    rw [zero_mul, shiftTurn_zero, e.apply_symm_apply]
  refine ⟨fun u => (twistedLink hκ hL n).mapDiffeo (Φ u), fun a => ?_, h0, h1⟩
  exact e.contMDiff.comp ((contDiff_shiftTurn h).contMDiff.comp
    (((contDiff_id.mul contDiff_const).contMDiff.comp contMDiff_fst).prodMk_space
      (e.symm.contMDiff.comp (((twistedLink hκ hL n).contMDiff a).comp contMDiff_snd))))

end FurtherProofs.HaydenSundberg

end
