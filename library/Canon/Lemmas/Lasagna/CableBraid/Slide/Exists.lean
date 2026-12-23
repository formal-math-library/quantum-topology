/-
Sweeps for the exchanges of neighbours in narrow model tubes.
-/
import Canon.Lemmas.Lasagna.CableBraid.Slide.Sweep
import Canon.Lemmas.Lasagna.CableBraid.Slide.Twist

/-!
# Sweeps in narrow model tubes

A winding link in general position has windows, and on each component a point twice their width
from a crossing is free of them, as is the arc about it.  A profile born there keeps the fixed end
free, and as its turn has a bounded slope, independent of the width of the tube, the sweeps of the
full half width satisfy the hypotheses of a sweep in every narrow model tube.

## Main results

* `Lasagna.CableBraid.Profile.exists_still`: a turn rests near both ends.
* `Lasagna.CableBraid.Winding.eventually_exists_sweep`: the sweeps.
-/

open scoped ContDiff Topology
open Diagram Set Filter

noncomputable section

namespace Lasagna.CableBraid

/-- A number further than `d` from all whole turns has a cosine at most `cos d`. -/
theorem cos_le_cos_of_forall_le {x d : ℝ} (hd : 0 ≤ d)
    (h : ∀ k : ℤ, d ≤ |x - k * (2 * Real.pi)|) : Real.cos x ≤ Real.cos d := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, |x - k * (2 * Real.pi)| ≤ Real.pi := by
    refine ⟨round (x / (2 * Real.pi)), ?_⟩
    have := abs_sub_round (x / (2 * Real.pi))
    rw [show x - round (x / (2 * Real.pi)) * (2 * Real.pi) =
      (x / (2 * Real.pi) - round (x / (2 * Real.pi))) * (2 * Real.pi) by field_simp,
      abs_mul, abs_of_pos Real.two_pi_pos]
    nlinarith [Real.pi_pos]
  rw [← Real.cos_sub_int_mul_two_pi x k, ← Real.cos_abs (x - _)]
  exact Real.cos_le_cos_of_nonneg_of_le_pi hd hk (h k)

namespace Profile

variable (P : Profile)

/-- The turn has a bounded slope. -/
theorem abs_deriv_turn_le (u τ : ℝ) : |deriv (P.turn u) τ| ≤ 30 / P.ramp := by
  have h0 := Real.deriv_smoothTransition_nonneg
    ((Real.cos (τ - P.middle u) - P.level u) / P.ramp + 1 / 2)
  have h1 := Real.deriv_smoothTransition_le
    ((Real.cos (τ - P.middle u) - P.level u) / P.ramp + 1 / 2)
  rw [(P.hasDerivAt_turn u τ).deriv, abs_mul, abs_mul, abs_div, abs_neg, abs_of_pos P.ramp_pos,
    abs_of_nonneg h0, abs_of_pos (two_pos : (0 : ℝ) < 2), ← mul_div_assoc, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ P.ramp_pos.le
  nlinarith [Real.abs_sin_le_one (τ - P.middle u), abs_nonneg (Real.sin (τ - P.middle u))]

/-- Near both ends the turn rests. -/
theorem exists_still : ∃ δ > 0, (∀ u < δ, ∀ τ, P.turn u τ = -1) ∧
    ∀ u > 1 - δ, ∀ τ, P.turn u τ = 1 := by
  have hr := P.ramp_pos
  have hc := P.contDiff_level.continuous
  obtain ⟨a, ha, ha'⟩ : ∃ a > 0, ∀ u ∈ Metric.ball (0 : ℝ) a, 1 + P.ramp / 2 < P.level u :=
    Metric.eventually_nhds_iff_ball.1 (hc.continuousAt.eventually (eventually_gt_nhds
      (show 1 + P.ramp / 2 < P.level 0 by simp [level]; linarith)))
  obtain ⟨b, hb, hb'⟩ : ∃ b > 0, ∀ u ∈ Metric.ball (1 : ℝ) b, P.level u < -(1 + P.ramp / 2) :=
    Metric.eventually_nhds_iff_ball.1 (hc.continuousAt.eventually (eventually_lt_nhds
      (show P.level 1 < -(1 + P.ramp / 2) by simp [level]; linarith)))
  refine ⟨min a b, lt_min ha hb, fun u hu τ => ?_, fun u hu τ => ?_⟩
  · rcases le_or_gt u 0 with h | h
    · exact P.turn_of_nonpos h τ
    refine (P.turn_eq_of_le u τ).1 ?_
    have := ha' u (by rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos h];
                      exact hu.trans_le (min_le_left _ _))
    linarith [Real.cos_le_one (τ - P.middle u)]
  · rcases le_or_gt 1 u with h | h
    · exact P.turn_of_one_le h τ
    refine (P.turn_eq_of_le u τ).2 ?_
    have := hb' u (by rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)];
                      linarith [min_le_right a b])
    linarith [Real.neg_one_le_cos (τ - P.middle u)]

end Profile

variable {m : ℕ}

namespace Winding

variable {W : Winding m} {η σ γ : ℝ}

/-- The two branches of a crossing of a component with itself are apart along the component. -/
theorem IsWindows.lt_abs_sub_of_meets (h : W.IsWindows η σ γ) {i : Fin m} {s₀ t₀ : ℝ}
    (hm : W.Meets i i s₀ t₀) (k : ℤ) : 4 * η < |s₀ - t₀ - k * (2 * Real.pi)| := by
  by_contra! hle
  have hm' : W.Meets i i (t₀ + k * (2 * Real.pi)) s₀ := by simpa using hm.symm.add_turns k 0
  obtain ⟨e, -⟩ := h.unique i i i _ _ _ _ hm hm' (by rwa [← sub_sub])
  exact hm.2.2 ⟨rfl, k, by linarith⟩

/-- On every component a point is twice the width of the windows from all crossings. -/
theorem IsWindows.exists_free (h : W.IsWindows η σ γ) (i : Fin m) :
    ∃ b, ∀ j s₀ t₀, W.Meets i j s₀ t₀ → 2 * η ≤ |b - s₀| := by
  have hη := h.width_pos
  by_cases hne : ∃ j s₀ t₀, W.Meets i j s₀ t₀
  · obtain ⟨j', s', t', hm'⟩ := hne
    refine ⟨s' + 2 * η, fun j s₀ t₀ hm => ?_⟩
    by_contra! hlt
    obtain ⟨e, -⟩ := h.unique i j j' _ _ _ _ hm hm' (by
      rw [abs_le]
      constructor <;> linarith [(abs_lt.1 hlt).1, (abs_lt.1 hlt).2])
    rw [e, add_sub_cancel_left, abs_of_pos (by linarith)] at hlt
    exact lt_irrefl _ hlt
  · exact ⟨0, fun j s₀ t₀ hm => absurd ⟨j, s₀, t₀, hm⟩ hne⟩

theorem IsWindows.width_lt (h : W.IsWindows η σ γ) (i : Fin m) : η < Real.pi / 4 :=
  (le_mul_of_one_le_left h.width_pos.le (by
    exact_mod_cast Int.one_le_abs (W.turns_ne i))).trans_lt (h.turns_mul_lt i)

/-- A profile with the fixed end free of windows on a component. -/
theorem IsWindows.exists_profile (h : W.IsWindows η σ γ) (i : Fin m) :
    ∃ P : Profile, P.ramp < 2 * (1 - Real.cos (η / 4)) ∧
      ∀ u, |P.level u| ≤ 1 → ∀ j s₀ t₀, W.Meets i j s₀ t₀ → ∀ τ, |τ - s₀| ≤ η →
        Real.cos (τ - P.fixedEnd u) ≤ Real.cos (η / 4) := by
  have hη := h.width_pos
  have hπ := h.width_lt i
  have hcos : Real.cos (η / 4) < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [Real.pi_pos]) (by linarith)
  obtain ⟨b, hb⟩ := h.exists_free i
  obtain ⟨P, -, hr, hP⟩ := Profile.exists_profile b (ε := η / 4) (W := 1 - Real.cos (η / 4))
    (by linarith) (by linarith)
  refine ⟨P, by linarith, fun u hu j s₀ t₀ hm τ hτ =>
    cos_le_cos_of_forall_le (by linarith) fun k => ?_⟩
  have h1 := hb j _ _ (hm.add_turns (-k) 0)
  push_cast at h1
  have h2 := abs_lt.1 (hP u hu)
  have h3 := abs_le.1 hτ
  rcases le_abs.1 h1 with h4 | h4
  · exact le_abs.2 (Or.inr (by linarith [h2.1, h3.2]))
  · exact le_abs.2 (Or.inl (by linarith [h2.2, h3.1]))

/-- **The sweeps.**  There are windows and, for all narrow tubes, sweeps of the full half width
for every exchange of neighbours that satisfy the hypotheses with respect to them. -/
theorem eventually_exists_sweep (hW : W.IsGeneric) (hemb : W.IsEmbedded)
    (k : (Fin m → ℕ) × (Fin m → ℕ)) :
    ∃ η σ γ, W.IsWindows η σ γ ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∀ b : Strand k, b.point.re ^ 2 + ε ^ 2 < 1) ∧
      (∀ b : Strand k, |ε * Real.arctan b.point.re| < γ / 2 ∧
        |ε * Real.arctan b.point.re| < σ / 2) ∧
      ∀ (hε : 0 < ε) (hpos : ∀ i τ, |ε| * (Real.pi / 2) < W.radius i τ) (b₁ b₂ : Strand k)
        (hb : Neighbours b₁ b₂) (l : ℤˣ),
        ∃ S : (W.cableExchange hε hpos hb l).Sweep,
          S.width = (W.cableExchange hε hpos hb l).half ∧ S.IsFine η σ γ (η / 4) := by
  obtain ⟨η, σ, γ, -, hwin⟩ := exists_isWindows hW hemb one_pos
  choose P hramp hfree using hwin.exists_profile
  refine ⟨η, σ, γ, hwin, ?_⟩
  have hη := hwin.width_pos
  have hlim : ∀ (c r : ℝ), 0 < r → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * c < r := fun c r hr =>
    eventually_nhdsWithin_of_eventually_nhds ((continuous_id.mul continuous_const).tendsto' (0 : ℝ)
      0 (zero_mul c) |>.eventually (eventually_lt_nhds hr))
  have h1 : ∀ b : Strand k, ∀ᶠ ε in 𝓝[>] (0 : ℝ), b.point.re ^ 2 + ε ^ 2 < 1 := fun b =>
    eventually_nhdsWithin_of_eventually_nhds ((continuous_const.add (continuous_id.pow 2)).tendsto'
      (0 : ℝ) (b.point.re ^ 2) (by simp) |>.eventually (eventually_lt_nhds
        ((sq_lt_one_iff_abs_lt_one _).2 (abs_re_point_lt b))))
  filter_upwards [eventually_all.2 h1, hlim (Real.pi / 2) _ (half_pos hwin.gap_pos),
    hlim (Real.pi / 2) _ (half_pos hwin.bound_pos),
    eventually_all.2 fun q : Fin m × Fin m => hlim
      (Real.pi / 2 * (30 / (P q.1).ramp) * |(W.turns q.2 : ℝ)|) _ (half_pos hwin.bound_pos),
    self_mem_nhdsWithin] with ε e1 e2 e3 e4 (hε' : (0 : ℝ) < ε)
  have habs : ∀ b : Strand k, |ε * Real.arctan b.point.re| ≤ ε * (Real.pi / 2) := fun b => by
    rw [abs_mul, abs_of_pos hε']
    exact mul_le_mul_of_nonneg_left ((abs_arctan_re_point_lt b).le.trans
      (by linarith [Real.pi_pos])) hε'.le
  refine ⟨e1, fun b => ⟨(habs b).trans_lt e2, (habs b).trans_lt e3⟩,
    fun hε hpos b₁ b₂ hb l => ?_⟩
  set X := W.cableExchange hε hpos hb l
  let i := X.comp X.fst
  let S : X.Sweep := ⟨P i, X.half, X.half_pos, le_rfl⟩
  have hhalf : X.half ≤ ε * (Real.pi / 2) := by
    have h1' := abs_lt.1 (abs_arctan_re_point_lt b₁)
    have h2' := abs_lt.1 (abs_arctan_re_point_lt b₂)
    rw [show X.half = _ from half_cableExchange hε hpos hb l]
    nlinarith [h1'.1, h2'.2, Real.pi_pos]
  refine ⟨S, rfl, hwin, fun u => ⟨Exchange.State.isClose _ fun a => ?_,
    fun a j s₀ t₀ _ τ _ q => ?_⟩, hramp i, fun u hu => hfree i u hu,
    fun s₀ t₀ hm τ υ hτ hυ => cos_le_cos_of_forall_le (by linarith) fun p => ?_⟩
  · exact ⟨(habs _).trans_lt e2, (habs _).trans_lt e3⟩
  · show |deriv (fun v => ((S.state u).offset a v).re) τ| * |(W.turns q : ℝ)| < σ / 2
    have hd : |deriv (fun v => ((S.state u).offset a v).re) τ| ≤
        X.half * (30 / (P i).ramp) := by
      have ht := ((S.state u).contDiff_turn.differentiable (by simp) τ).hasDerivAt
      have hb' : |X.half * deriv (S.state u).turn τ| ≤ X.half * (30 / (P i).ramp) := by
        rw [abs_mul, abs_of_pos X.half_pos]
        exact mul_le_mul_of_nonneg_left ((P i).abs_deriv_turn_le u τ) X.half_pos.le
      by_cases h1 : a = X.fst
      · subst h1
        simp only [Exchange.State.re_offset_fst]
        rw [show deriv (fun v => X.centre + (S.state u).width v * (S.state u).turn v) τ =
          X.half * deriv (S.state u).turn τ from ((ht.const_mul X.half).const_add X.centre).deriv]
        exact hb'
      by_cases h2 : a = X.snd
      · subst h2
        simp only [Exchange.State.re_offset_snd]
        rw [show deriv (fun v => X.centre - (S.state u).width v * (S.state u).turn v) τ =
          -(X.half * deriv (S.state u).turn τ) from
            ((ht.const_mul X.half).const_sub X.centre).deriv, abs_neg]
        exact hb'
      simp only [Exchange.State.offset_of_ne _ h1 h2, deriv_const, abs_zero]
      exact mul_nonneg X.half_pos.le (div_nonneg (by norm_num) (P i).ramp_pos.le)
    refine lt_of_le_of_lt ((mul_le_mul_of_nonneg_right (hd.trans (mul_le_mul_of_nonneg_right
      hhalf (div_nonneg (by norm_num) (P i).ramp_pos.le))) (abs_nonneg _))) ?_
    linarith [e4 (i, q)]
  · have h1' := hwin.lt_abs_sub_of_meets hm (-p)
    push_cast at h1'
    have h3 := abs_le.1 hτ
    have h4 := abs_le.1 hυ
    rcases lt_abs.1 h1' with h5 | h5
    · exact le_abs.2 (Or.inr (by linarith))
    · exact le_abs.2 (Or.inl (by linarith))

end Winding

end Lasagna.CableBraid

end
