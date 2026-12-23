/-
A tangency resolved inside a window, and the crossings of the graphs on the side without births.
-/
import Canon.Lemmas.FloerApplications.Signs.Finger.Crossings
import Canon.Lemmas.FloerApplications.Signs.Finger.Profile
import Canon.Lemmas.FloerTheory.SuturedRefined.Finger.GraphPush

/-!
# A resolved tangency

A small multiple of a bump on the side without births moves the core off the curves near a
tangency.  The new graphs are transverse to the curves, they agree with the cores at every other
crossing, and every crossing of small waves on that side is near one of these crossings.

## Main results

* `FarFloer.Sutured.exists_resolved`: the resolved cores.
* `FarFloer.Sutured.eventually_near_crossing`: the crossings on the side without births.
-/

open Set Function Filter Topology
open FloerAnalysis FloerAnalysis.Isotopy
open FarFloer.Signs (IsTangencyAt)
open scoped Manifold ContDiff Real

noncomputable section

namespace FarFloer.Sutured

/-- An angle whose cosine is at least that of `r` is within `r` of a given one up to turns. -/
theorem exists_int_abs_sub_le {u u₀ r : ℝ} (hr : 0 ≤ r) (hrπ : r ≤ π)
    (h : Real.cos r ≤ Real.cos (u - u₀)) : ∃ k : ℤ, |u - k * (2 * π) - u₀| ≤ r := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, |u - u₀ - k * (2 * π)| ≤ π := by
    refine ⟨round ((u - u₀) / (2 * π)), ?_⟩
    have h1 := abs_sub_round ((u - u₀) / (2 * π))
    have h2 : u - u₀ - round ((u - u₀) / (2 * π)) * (2 * π) =
        ((u - u₀) / (2 * π) - round ((u - u₀) / (2 * π))) * (2 * π) := by
      field_simp [Real.pi_ne_zero]
    rw [h2, abs_mul, abs_of_pos Real.two_pi_pos]
    nlinarith [Real.pi_pos]
  refine ⟨k, ?_⟩
  rw [show u - k * (2 * π) - u₀ = u - u₀ - k * (2 * π) by ring]
  by_contra hlt
  have := Real.strictAntiOn_cos ⟨hr, hrπ⟩ ⟨abs_nonneg _, hk⟩ (not_le.1 hlt)
  rw [Real.cos_abs, Real.cos_sub_int_mul_two_pi] at this
  linarith

/-- A periodic bump about an angle. -/
theorem exists_periodic_bump (u₀ : ℝ) {r : ℝ} (hr : 0 < r) (hrπ : r ≤ π) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ Periodic χ (2 * π) ∧ χ u₀ = 1 ∧
      (∀ u, 0 ≤ χ u ∧ χ u ≤ 1) ∧ ∀ u, Real.cos (u - u₀) ≤ Real.cos r → χ u = 0 := by
  have h1 : Real.cos r < 1 := by
    simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hr.le, hrπ⟩ hr
  refine ⟨fun u => Real.smoothTransition ((Real.cos (u - u₀) - Real.cos r) / (1 - Real.cos r)),
    Real.smoothTransition.contDiff.comp
      (((Real.contDiff_cos.comp (contDiff_id.sub contDiff_const)).sub contDiff_const).div_const _),
    fun u => ?_, ?_, fun u => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun u hu => Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hu) (sub_pos.2 h1).le)⟩
  · show Real.smoothTransition _ = Real.smoothTransition _
    rw [show u + 2 * π - u₀ = u - u₀ + 2 * π by ring, Real.cos_add_two_pi]
  · show Real.smoothTransition _ = 1
    rw [sub_self, Real.cos_zero, div_self (sub_pos.2 h1).ne', Real.smoothTransition.one]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n m : ℕ}
  {G : Fin n → ℝ × ℝ → S} {K L : Set S} {α : Fin m → ℝ → S} {s : ℝ} {i₀ : Fin n} {u₀ ρ : ℝ}
  {q : ℝ → ℝ}

omit [RiemannSurface S] in
/-- **The resolved cores.**  A small family of functions whose graphs are transverse to the curves
and which vanishes at every common point of the graphs and the curves and at every crossing of
the cores but the tangency. -/
theorem exists_resolved (W : IsTangencyAt G (fun _ u => s * Real.sin u) α i₀ u₀ q ρ)
    (hG : IsBandFamily K G) :
    ∃ b : Fin n → ℝ → ℝ, IsSmallFamily b ∧ IsTransverse α (fun i v => G i (v, b i v)) ∧
      ∀ i u j, G i (u, 0) ∈ range (α j) → G i (u, 0) ≠ G i₀ (u₀, 0) → b i u = 0 := by
  have hρ := W.radius_pos
  have hρπ : ρ ≤ π := by linarith [W.radius_lt, Real.two_le_pi]
  set H := s * Real.sin u₀ with hH
  -- small values on the side without births are not taken near the tangency
  obtain ⟨r, hr, hrρ, hne, hev⟩ := Signs.exists_zeros_of_double_zero hρ W.contDiffOn
    W.apply_eq_zero W.deriv_eq_zero (contDiff_const (c := H)) W.birth hρ
  obtain ⟨χ, hχ, hχp, hχ₀, hχI, hχ0⟩ := exists_periodic_bump u₀ hr.1 (hr.2.trans hρπ)
  obtain ⟨ε, hε, hεq⟩ := Metric.eventually_nhds_iff.1 hev
  have hχ' : Continuous (deriv χ) := hχ.continuous_deriv (by simp)
  have hχp' : Periodic (deriv χ) (2 * π) := fun u => by
    rw [← deriv_comp_add_const, show (fun x => χ (x + 2 * π)) = χ from funext hχp]
  obtain ⟨c, hc0, hcε, hc1, hc2⟩ : ∃ c < (0 : ℝ), -ε < c ∧
      (∀ u, |c * (H * χ u)| < min 1 ρ) ∧ ∀ u, |c * (H * deriv χ u)| < 1 := by
    have h1 := Signs.eventually_abs_mul_lt (f := fun u => H * χ u) (by fun_prop)
      (fun u => by simp only [hχp u]) (τ := min 1 ρ) (lt_min one_pos hρ)
    have h2 := Signs.eventually_abs_mul_lt (f := fun u => H * deriv χ u) (by fun_prop)
      (fun u => by simp only [hχp' u]) (τ := 1) one_pos
    obtain ⟨c, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩ := ((((h1.and h2).and
      (eventually_gt_nhds (show -ε < 0 by linarith))).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Iio (0 : ℝ)) (a := 0))).exists
    exact ⟨c, h4, h3, h1, h2⟩
  set b : Fin n → ℝ → ℝ := fun i u => if i = i₀ then c * (H * χ u) else 0 with hb
  have hwindow : ∀ u (y : ℝ) (j : Fin m), Real.cos r ≤ Real.cos (u - u₀) →
      G i₀ (u, y) ∈ range (α j) → |y| ≤ ρ → ∃ k : ℤ, |u - k * (2 * π) - u₀| ≤ r ∧
        y = q (u - k * (2 * π)) := by
    intro u y j hu hmem hy
    obtain ⟨k, hk⟩ := exists_int_abs_sub_le hr.1.le (hr.2.trans hρπ) hu
    obtain ⟨σ, hσ⟩ := hmem
    refine ⟨k, hk, (W.square _ _ (hk.trans hr.2) hy).1 ⟨j, σ, hσ.trans ?_⟩⟩
    rw [← (hG.isBand i₀).periodic_int k (u - k * (2 * π)) y, sub_add_cancel]
  -- a common point of the new graphs keeps out of the window
  have hout : ∀ u j, G i₀ (u, c * (H * χ u)) ∈ range (α j) →
      Real.cos (u - u₀) < Real.cos r := by
    intro u j hmem
    by_contra hle
    obtain ⟨k, hk, hy⟩ := hwindow u _ j (not_lt.1 hle) hmem
      ((hc1 u).le.trans (min_le_right _ _))
    set w := u - k * (2 * π)
    have hwI : w ∈ Icc (u₀ - r) (u₀ + r) := by
      have := abs_le.1 hk
      exact ⟨by linarith, by linarith⟩
    have hχw : χ w = χ u := hχp.sub_int_mul_eq k
    rcases (hχI u).1.eq_or_lt' with h0 | hpos
    · rw [h0, mul_zero, mul_zero] at hy
      rcases eq_or_ne w u₀ with hw | hw
      · rw [hw, hχ₀, h0] at hχw
        exact one_ne_zero hχw
      · exact hne w hwI hw hy.symm
    · have hcu : c * χ u < 0 := mul_neg_of_neg_of_pos hc0 hpos
      refine (hεq (y := c * χ u) ?_).1 hcu w hwI (hy.symm.trans (by ring))
      rw [Real.dist_0_eq_abs, abs_of_neg hcu]
      nlinarith [(hχI u).2]
  refine ⟨b, fun i => ?_, ?_, fun i u j hmem hne0 => ?_⟩
  · by_cases hi : i = i₀
    · simp only [hb, hi, if_true]
      refine ⟨by fun_prop, fun u => by simp only [hχp u],
        fun u => (hc1 u).trans_le (min_le_left _ _), fun u => ?_⟩
      rw [deriv_const_mul _ (((hχ.differentiable (by simp)) u).const_mul H),
        deriv_const_mul _ ((hχ.differentiable (by simp)) u)]
      exact hc2 u
    · simp only [hb, hi, if_false]
      exact ⟨contDiff_const, fun u => rfl, fun u => by simp, fun u => by simp⟩
  · intro j i σ u hσu
    have hzero : ∀ᶠ v in 𝓝 u, b i v = 0 := by
      by_cases hi : i = i₀
      · subst hi
        have hlt : Real.cos (u - u₀) < Real.cos r := hout u j ⟨σ, by simpa [hb] using hσu⟩
        filter_upwards [(show Continuous fun v => Real.cos (v - u₀) by fun_prop).continuousAt
          |>.eventually (eventually_lt_nhds hlt)] with v hv
        simp [hb, hχ0 v hv.le]
      · exact Eventually.of_forall fun v => by simp [hb, hi]
    have hu0 : b i u = 0 := hzero.self_of_nhds
    have hne' : G i (u, 0) ≠ G i₀ (u₀, 0) := fun he => by
      obtain rfl := hG.eq_of_apply_eq i i₀ (u, 0) (u₀, 0) (by simp) (by simp) he
      obtain ⟨-, k, hk⟩ := (hG.isBand i).injective (u, 0) (u₀, 0) (by simp) (by simp) he
      have hu : u = u₀ + k * (2 * π) := by simp only at hk; linarith
      have h := hb ▸ hu0
      simp only [if_true, hu, hχp.int_mul k u₀, hχ₀, mul_one, mul_eq_zero] at h
      rcases h with h | h
      · exact hc0.ne h
      · exact absurd W.birth (by simp [← hH, h])
    have hσ : α j σ = G i (u, 0) := by
      rw [hσu]
      show G i (u, b i u) = _
      rw [hu0]
    have hev : (fun v => G i (v, b i v)) =ᶠ[𝓝 u] fun v => G i (v, 0) :=
      hzero.mono fun v hv => by simp only [hv]
    have ht := W.transverse i j σ u hσ hne'
    have hvel : curveVelocity (fun v => G i (v, b i v)) u =
        curveVelocity (fun v => G i (v, 0)) u := by
      unfold curveVelocity
      rw [hev.mfderiv_eq]
      rfl
    rwa [hvel]
  · by_cases hi : i = i₀
    · subst hi
      simp only [hb, if_true]
      rw [hχ0 u (le_of_lt ?_), mul_zero, mul_zero]
      by_contra hle
      obtain ⟨k, hk, hy⟩ := hwindow u 0 j (not_lt.1 hle) hmem (by simp [hρ.le])
      set w := u - k * (2 * π)
      have hw : w = u₀ := by
        by_contra hw
        have := abs_le.1 hk
        exact hne w ⟨by linarith, by linarith⟩ hw hy.symm
      refine hne0 ?_
      rw [show u = w + k * (2 * π) by simp [w], (hG.isBand i).periodic_int, hw]
    · simp [hb, hi]

omit [RiemannSurface S] in
/-- **The side without births.**  The common points of the small waves of that side and the
curves are near crossings of the cores other than the tangency. -/
theorem eventually_near_crossing (W : IsTangencyAt G (fun _ u => s * Real.sin u) α i₀ u₀ q ρ)
    (hG : IsBandFamily K G) (hα : ∀ j, IsClosed (range (α j))) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ i v j, G i (v, -(c * (s * Real.sin v))) ∈ range (α j) →
      ∃ u, |v - u| < η ∧ G i (u, 0) ∈ range (α j) ∧ G i (u, 0) ≠ G i₀ (u₀, 0) := by
  have hρ := W.radius_pos
  obtain ⟨r, hr, -, -, hev⟩ := Signs.exists_zeros_of_double_zero hρ W.contDiffOn W.apply_eq_zero
    W.deriv_eq_zero (h := fun u => s * Real.sin u) (by fun_prop) W.birth hρ
  have hsmall := Signs.eventually_abs_mul_lt (f := fun u => s * Real.sin u) (by fun_prop)
    (fun u => by simp only [Real.sin_add_two_pi]) hρ
  have key : ∀ i j, ∀ᶠ c in 𝓝 (0 : ℝ), ∀ v ∈ Icc (0 : ℝ) (2 * π), 0 < c →
      G i (v, -(c * (s * Real.sin v))) ∈ range (α j) →
      ∃ u, |v - u| < η ∧ G i (u, 0) ∈ range (α j) ∧ G i (u, 0) ≠ G i₀ (u₀, 0) := by
    intro i j
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun w _ => ?_
    have hcont : Continuous fun p : ℝ × ℝ => G i (p.2, -(p.1 * (s * Real.sin p.2))) :=
      (hG.isBand i).contMDiff.continuous.comp (f := fun p : ℝ × ℝ =>
        (p.2, -(p.1 * (s * Real.sin p.2)))) (by fun_prop)
    by_cases hmem : G i (w, 0) ∈ range (α j)
    swap
    · refine ((hcont.tendsto ((0 : ℝ), w)).eventually ((hα j).isOpen_compl.eventually_mem
        (show G i (w, -((0 : ℝ) * (s * Real.sin w))) ∈ (range (α j))ᶜ by simpa using hmem))).mono
        fun p hp _ h => absurd h hp
    by_cases hp : G i (w, 0) = G i₀ (u₀, 0)
    swap
    · have : ∀ᶠ p : ℝ × ℝ in 𝓝 ((0 : ℝ), w), |p.2 - w| < η :=
        (show Continuous fun p : ℝ × ℝ => |p.2 - w| by fun_prop).continuousAt.eventually_lt
          continuousAt_const (by simpa using hη)
      exact this.mono fun p hp' _ _ => ⟨w, hp', hmem, hp⟩
    obtain rfl := hG.eq_of_apply_eq i i₀ (w, 0) (u₀, 0) (by simp) (by simp) hp
    obtain ⟨-, k, hk⟩ := (hG.isBand i).injective (w, 0) (u₀, 0) (by simp) (by simp) hp
    simp only at hk
    have hnear : ∀ᶠ p : ℝ × ℝ in 𝓝 ((0 : ℝ), w), |p.2 - w| < r :=
      (show Continuous fun p : ℝ × ℝ => |p.2 - w| by fun_prop).continuousAt.eventually_lt
        continuousAt_const (by simpa using hr.1)
    filter_upwards [hnear, (continuous_fst.tendsto ((0 : ℝ), w)).eventually hsmall,
      ((continuous_fst.neg).tendsto' ((0 : ℝ), w) 0 (by simp)).eventually hev]
      with p hpw hpy hpc hc hhit
    set v := p.2 - k * (2 * π)
    have hv : |v - u₀| < r := by
      rw [show v - u₀ = p.2 - w by simp only [v]; linarith]
      exact hpw
    have hvI : v ∈ Icc (u₀ - r) (u₀ + r) := by
      have := abs_lt.1 hv
      exact ⟨by linarith, by linarith⟩
    obtain ⟨σ, hσ⟩ := hhit
    have hq := (W.square v (-(p.1 * (s * Real.sin p.2))) (hv.le.trans hr.2)
      (by rw [abs_neg]; exact (hpy p.2).le)).1 ⟨j, σ, hσ.trans (by
        rw [← (hG.isBand i).periodic_int k v, sub_add_cancel])⟩
    refine absurd ?_ (hpc.1 (neg_lt_zero.2 hc) v hvI)
    rw [← hq, show Real.sin p.2 = Real.sin v by simp [v], Pi.neg_apply]
    ring
  filter_upwards [(eventually_all.2 fun i => eventually_all.2 fun j => key i j).filter_mono
    nhdsWithin_le_nhds, self_mem_nhdsWithin] with c hc (hc0 : 0 < c) i v j hhit
  set k := ⌊v / (2 * π)⌋
  have hv : v - k * (2 * π) ∈ Icc (0 : ℝ) (2 * π) := by
    have h1 := (le_div_iff₀ Real.two_pi_pos).1 (Int.floor_le (v / (2 * π)))
    have h2 := (div_lt_iff₀ Real.two_pi_pos).1 (Int.lt_floor_add_one (v / (2 * π)))
    exact ⟨by linarith, by linarith⟩
  obtain ⟨u, hu, hmem, hne⟩ := hc i j _ hv hc0 (by
    rw [Real.sin_sub_int_mul_two_pi, ← (hG.isBand i).periodic_int k (v - k * (2 * π)),
      sub_add_cancel]
    exact hhit)
  refine ⟨u + k * (2 * π), ?_, by rwa [(hG.isBand i).periodic_int], by
    rwa [(hG.isBand i).periodic_int]⟩
  rwa [show v - (u + k * (2 * π)) = v - k * (2 * π) - u by ring]

end FarFloer.Sutured

end
