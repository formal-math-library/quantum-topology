/-
The degree of the dual map of an annulus along a curve that crosses its core once.
-/
import Canon.Lemmas.Topology.Bruschlinsky
import Canon.Lemmas.Topology.CircleMissesPoint
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.RingTheory.LocalRing.Defs

/-!
# The dual map along crossing and disjoint curves

The dual map of an embedded annulus takes the value `-1` exactly on the core.  So its degree is
zero along a closed curve off the core, and odd along a closed curve that crosses the core once:
a map of the circle which passes once through `-1`, from one side to the other, has odd degree.

## Main results

* `Circle.odd_degree_of_unique_crossing`: the lemma on the circle.
-/

open Set Topology
open scoped ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.Circle

open _root_.Circle
open Real

/-- The exponential is `-1` exactly at the odd multiples of `π`. -/
theorem exp_eq_neg_one_iff {t : ℝ} : Circle.exp t = -1 ↔ ∃ m : ℤ, t = π + m * (2 * π) := by
  have h : Circle.exp π = -1 := by ext; simp
  rw [← h, Circle.exp_eq_exp]

/-- A self-map of the circle which omits `-1` has degree zero. -/
theorem degree_eq_zero_of_ne_neg_one {φ : C(Circle, Circle)} (h : ∀ z, φ z ≠ -1) :
    degree φ = 0 := by
  obtain ⟨θ, hθ⟩ := exists_continuous_lift_of_forall_ne φ (-1) h
  refine Bruschlinsky.isNull_iff_degree_eq_zero.1 ⟨θ + ContinuousMap.const _ π, fun z => ?_⟩
  rw [hθ, ← (exp_eq_neg_one_iff (t := π)).2 ⟨0, by simp⟩, ← Circle.exp_add]
  simp [add_comm]

/-- A self-map of the circle which takes the value `-1` at one point only, near which its
imaginary part takes both signs, has odd degree. -/
theorem odd_degree_of_unique_crossing {φ : C(Circle, Circle)} {z₀ : Circle} (h0 : φ z₀ = -1)
    (huniq : ∀ z, φ z = -1 → z = z₀)
    (hpos : ∀ U ∈ 𝓝 z₀, ∃ z ∈ U, 0 < (φ z : ℂ).im)
    (hneg : ∀ U ∈ 𝓝 z₀, ∃ z ∈ U, (φ z : ℂ).im < 0) : Odd (degree φ) := by
  obtain ⟨a, rfl⟩ := Circle.exp_surjective z₀
  obtain ⟨F, hF⟩ := exists_lift φ
  have hπ := two_pi_pos
  have hend := lift_add_two_pi F.continuous hF a
  obtain ⟨k, hk⟩ := exp_eq_neg_one_iff.1 ((hF a).trans h0)
  -- inside one period the lift avoids the odd multiples of `π`
  have hin : ∀ t ∈ Ioo a (a + 2 * π), ∀ m : ℤ, F t ≠ F a + m * (2 * π) := by
    intro t ht m he
    have h1 := huniq (Circle.exp t) ((hF t).symm.trans
      (exp_eq_neg_one_iff.2 ⟨k + m, by push_cast; rw [he, hk]; ring⟩))
    obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 h1
    have hj0 : (0 : ℤ) < j := by
      have : (0 : ℝ) < j := by nlinarith [ht.1]
      exact_mod_cast this
    have hj1 : j < (1 : ℤ) := by
      have : (j : ℝ) < 1 := by nlinarith [ht.2]
      exact_mod_cast this
    omega
  set d := degree φ
  have hivt : ∀ m : ℤ, (0 < m ∧ m < d) ∨ (d < m ∧ m < 0) → False := by
    intro m hm
    obtain ⟨t, ht, hte⟩ : ∃ t ∈ Ioo a (a + 2 * π), F t = F a + m * (2 * π) := by
      rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1' : (0 : ℝ) < m := by exact_mod_cast h1
        have h2' : (m : ℝ) < d := by exact_mod_cast h2
        exact intermediate_value_Ioo (by linarith) F.continuous.continuousOn
          ⟨by nlinarith, by rw [hend]; nlinarith⟩
      · have h1' : (d : ℝ) < m := by exact_mod_cast h1
        have h2' : (m : ℝ) < 0 := by exact_mod_cast h2
        exact intermediate_value_Ioo' (by linarith) F.continuous.continuousOn
          ⟨by rw [hend]; nlinarith, by nlinarith⟩
    exact hin t ht m hte
  rcases lt_trichotomy d 0 with hd | hd | hd
  · rcases eq_or_ne d (-1) with h | h
    · rw [h]; decide
    · exact (hivt (-1) (Or.inr ⟨by omega, by omega⟩)).elim
  · exfalso
    rw [hd, Int.cast_zero, zero_mul, add_zero] at hend
    -- the lift stays on one side of its value at the ends
    have hside : (∀ t ∈ Ioo a (a + 2 * π), F a < F t) ∨
        ∀ t ∈ Ioo a (a + 2 * π), F t < F a := by
      by_contra hc
      push Not at hc
      obtain ⟨⟨s, hs, hs'⟩, t, ht, ht'⟩ := hc
      obtain ⟨r, hr, hre⟩ := isPreconnected_Ioo.intermediate_value hs ht F.continuous.continuousOn
        (show F a ∈ Icc (F s) (F t) from ⟨hs', ht'⟩)
      exact hin r hr 0 (by simp [hre])
    have him : ∀ t, (φ (Circle.exp t) : ℂ).im = -Real.sin (F t - F a) := fun t => by
      rw [← hF t, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, hk,
        show F t - (π + k * (2 * π)) = F t - π - (k : ℝ) * (2 * π) by ring,
        Real.sin_sub_int_mul_two_pi, Real.sin_sub_pi, neg_neg]
    -- a neighbourhood of the point in which the sign is constant
    obtain ⟨δ, hδ, hδπ, hclose⟩ : ∃ δ > 0, δ < 2 * π ∧
        ∀ t, |t - a| < δ → |F t - F a| < π ∧ |F (t + 2 * π) - F a| < π := by
      have h1 : ∀ᶠ t in 𝓝 a, |F t - F a| < π ∧ |F (t + 2 * π) - F a| < π := by
        refine (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ?_).and
          (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ?_)
        · simp [pi_pos]
        · rw [hend]; simp [pi_pos]
      obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 h1
      exact ⟨min δ π, lt_min hδ pi_pos, by linarith [min_le_right δ π, pi_pos],
        fun t ht => hδ' (by rw [Real.dist_eq]; exact ht.trans_le (min_le_left _ _))⟩
    have hU : Circle.exp '' Metric.ball a δ ∈ 𝓝 (Circle.exp a) :=
      (Circle.isCoveringMap_exp.isOpenMap _ Metric.isOpen_ball).mem_nhds
        ⟨a, Metric.mem_ball_self hδ, rfl⟩
    -- every point there is `a` or comes from the inside of the period, close to `F a`
    have hrep : ∀ z ∈ Circle.exp '' Metric.ball a δ, z = Circle.exp a ∨
        ∃ s ∈ Ioo a (a + 2 * π), Circle.exp s = z ∧ |F s - F a| < π := by
      rintro _ ⟨t, ht, rfl⟩
      rw [Metric.mem_ball, Real.dist_eq] at ht
      obtain ⟨hta, htb⟩ := abs_lt.1 ht
      rcases lt_trichotomy t a with h | rfl | h
      · exact Or.inr ⟨t + 2 * π, ⟨by linarith, by linarith⟩, by simp [Circle.exp_add],
          (hclose t ht).2⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨t, ⟨h, by linarith⟩, rfl, (hclose t ht).1⟩
    rcases hside with hs | hs
    · obtain ⟨z, hz, hzim⟩ := hpos _ hU
      rcases hrep z hz with rfl | ⟨s, hs', rfl, hsπ⟩
      · simp [h0] at hzim
      · rw [him] at hzim
        have := Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 (hs s hs')) (abs_lt.1 hsπ).2
        linarith
    · obtain ⟨z, hz, hzim⟩ := hneg _ hU
      rcases hrep z hz with rfl | ⟨s, hs', rfl, hsπ⟩
      · simp [h0] at hzim
      · rw [him] at hzim
        have := Real.sin_neg_of_neg_of_neg_pi_lt (sub_neg.2 (hs s hs')) (abs_lt.1 hsπ).1
        linarith
  · rcases eq_or_ne d 1 with h | h
    · rw [h]; decide
    · exact (hivt 1 (Or.inl ⟨by omega, by omega⟩)).elim

end FurtherProofs.RationalSurgery.Circle
