/-
Twists that keep the outlines.
-/
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.Outline

/-!
# Full twists and outlines

A full twist turns the disc inside its annulus by whole turns, so it is the identity there. Hence
it fixes the discs about the feet, and a full twist about the feet `x = 1` keeps every outline: near
the plane an outline lies over `x = -1` and `x = 1`, off the annulus.
-/

open scoped Manifold ContDiff Topology
open Set Function Real

noncomputable section

namespace Canon.PlatModel

open Canon.Skein

variable {f g : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)}

/-- Within distance `√(5 / 4)` of its centre an even power of a half twist is the identity. -/
theorem planeTwist_of_even {c p : ℝ × ℝ} {k : ℤ} (hk : Even k)
    (h : (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 ≤ 5 / 4) : planeTwist c k p = p := by
  obtain ⟨m, rfl⟩ := hk
  have h1 : twistCutoff ((p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2) = 1 :=
    smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)
  have h2 : ((m + m : ℤ) : ℝ) * π = m * (2 * π) := by push_cast; ring
  have h3 : sin (m * (2 * π)) = 0 := by
    rw [← mul_assoc]
    exact_mod_cast sin_int_mul_pi (m * 2)
  ext <;> simp only [planeTwist_apply, twistFun, h1, mul_one, h2, h3, cos_int_mul_two_pi] <;> ring

/-- Full twists fix the feet. -/
theorem isFootFixing_planeTwist (h : Bool) {k : ℤ} (hk : Even k) :
    IsFootFixing (planeTwist (bandCentre h) k) where
  eq_self p e he hp := by
    obtain ⟨h1, h2⟩ := abs_le_of_sq_le_sq' (show (p.1 - e.1) ^ 2 ≤ (1 / 10) ^ 2 by nlinarith)
      (by norm_num)
    obtain ⟨h3, h4⟩ := abs_le_of_sq_le_sq' (show (p.2 - e.2) ^ 2 ≤ (1 / 10) ^ 2 by nlinarith)
      (by norm_num)
    rcases sq_eq_one_iff.1 he.1 with e1 | e1 <;> rcases sq_eq_one_iff.1 he.2 with e2 | e2 <;>
      rw [e1] at h1 h2 hp <;> rw [e2] at h3 h4 hp <;> cases h <;>
      first
      | exact planeTwist_of_even hk (by simp only [bandCentre]; norm_num; nlinarith)
      | exact planeTwist_of_two_le _ (by simp only [bandCentre]; norm_num; nlinarith)
  det_pos := det_fderiv_planeTwist_pos _ _

/-- Below the height `1 / 4` the straightened sheet is vertical, over `x = -1` and `x = 1`. -/
theorem straighten_axialPoint_zero_sq {φ : ℝ} (h : |sin φ| ≤ 1 / 4) (y : ℝ) :
    straighten (axialPoint φ 1 y) 0 ^ 2 = 1 := by
  have e : straighten (axialPoint φ 1 y) 0 = verticalStretch (sin φ) * cos φ := by
    simp [straighten_apply, axialPoint]
  rw [e, mul_pow, cos_sq', verticalStretch_sq h]

/-- The moved framed points depend on the plane diffeomorphism near the points alone. -/
theorem tangentMap_liftBelow_eq {g' : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)}
    {v : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (h : v.proj 2 ∈ Icc (0 : ℝ) (1 / 4) →
      g' =ᶠ[𝓝 (straighten v.proj 0, straighten v.proj 1)] g) :
    tangentMap (𝓡 3) (𝓡 3) (fun q => liftBelow f g' (straighten q)) v =
      tangentMap (𝓡 3) (𝓡 3) (fun q => liftBelow f g (straighten q)) v := by
  have hz : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 2 := by fun_prop
  refine Canon.tangentMap_eq_of_eventuallyEq ?_
  rcases lt_or_ge (v.proj 2) 0 with h0 | h0
  · filter_upwards [hz.continuousAt.eventually_lt continuousAt_const h0] with q hq
    simp only [liftBelow, straighten_apply_two, hq, if_true]
  rcases lt_or_ge (1 / 16) (v.proj 2) with h1 | h1
  · filter_upwards [continuousAt_const.eventually_lt hz.continuousAt h1] with q hq
    have : (0 : ℝ) < q 2 := hq.trans' (by norm_num)
    simp only [liftBelow, straighten_apply_two, this.not_gt, hq.not_gt, if_false]
  have hc : Continuous fun q : EuclideanSpace ℝ (Fin 3) => (straighten q 0, straighten q 1) := by
    have := contDiff_verticalStretch.continuous
    fun_prop
  filter_upwards [hc.continuousAt.eventually (h ⟨h0, by linarith⟩)] with q hq
  simp only [liftBelow, planeLift_apply, hq]

/-- A full twist is the identity near the points whose squared distance from its centre is less than
`5 / 4` or greater than `2`. -/
theorem planeTwist_trans_eventuallyEq {c p : ℝ × ℝ} (k : ℤ)
    (h : (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 < 5 / 4 ∨ 2 < (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2) :
    (planeTwist c (2 * k)).trans g =ᶠ[𝓝 p] g := by
  have hd : Continuous fun p : ℝ × ℝ => (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 := by fun_prop
  rcases h with h | h
  · filter_upwards [hd.continuousAt.eventually_lt continuousAt_const h] with q hq
    exact congrArg g (planeTwist_of_even (even_two_mul k) hq.le)
  · filter_upwards [continuousAt_const.eventually_lt hd.continuousAt h] with q hq
    exact congrArg g (planeTwist_of_two_le _ hq.le)

/-- Full twists about the feet `x = 1` keep the outlines. -/
theorem outline_trans_planeTwist (k : ℤ) (c : Bool) :
    outline f ((planeTwist (1, 0) (2 * k)).trans g) (topAngle c) = outline f g (topAngle c) := by
  refine congrArg range (funext fun t => tangentMap_liftBelow_eq fun h =>
    planeTwist_trans_eventuallyEq k ?_)
  obtain ⟨φ, y, hy, hx⟩ : ∃ φ y, y ^ 2 ≤ 1 ∧
      (rectanglePoint (topAngle c) t).proj = axialPoint φ 1 y := by
    refine ⟨_, _, ?_, rfl⟩
    have h1 := smoothTransition.nonneg ((5 / 4 * sin (2 * π * t) + 1) / 2)
    have h2 := smoothTransition.le_one ((5 / 4 * sin (2 * π * t) + 1) / 2)
    rw [roundedSign]
    nlinarith
  rw [hx] at h ⊢
  have hy' : straighten (axialPoint φ 1 y) 1 ^ 2 ≤ 1 := hy
  replace h : 1 * sin φ ∈ Icc (0 : ℝ) (1 / 4) := h
  rw [one_mul] at h
  rcases sq_eq_one_iff.1 (straighten_axialPoint_zero_sq
    (abs_le.2 ⟨by linarith [h.1], h.2⟩) y) with e | e
  · exact .inl (by rw [e]; linarith)
  · exact .inr (by rw [e]; nlinarith)

end Canon.PlatModel

end
