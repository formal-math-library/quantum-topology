/-
Radial flows for Lefschetz functions.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.Lefschetz
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Radial flows for Lefschetz functions

Along a radial flow for a Lefschetz function `F` on the domain `{ρ ≤ c}` the values of `F` move
outward on rays.  An orbit that stays in the domain, forwards or backwards, ends at a critical
point or at a zero of `F`.

## Main definition

* `FurtherProofs.ContactClass.IsRadialFlow`: the flow is radial.

## Main results

* `FurtherProofs.ContactClass.IsRadialFlow.apply_le`: the domain is invariant backwards.
* `FurtherProofs.ContactClass.IsRadialFlow.exists_mul`: the values of `F` along an orbit.
* `FurtherProofs.ContactClass.IsRadialFlow.exists_apply_eq`: an orbit above a critical value that
  does not come from the critical point comes from the critical fibre.
* `FurtherProofs.ContactClass.IsRadialFlow.exists_apply_eq_level`: the orbits of the critical
  fibre leave the domain.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace FurtherProofs.ContactClass

section

variable {V : Type*} [TopologicalSpace V] {F : V → ℂ} {Θ : ℝ → V → V} {g : V → ℝ} {U : Set V}

/-- Where the derivative of `F` along a flow is the multiple of `F` by `g`, the values of `F` on an
orbit differ by the exponential of the integral of `g`. -/
theorem apply_flow_eq_exp (hΘ : Continuous fun p : ℝ × V => Θ p.1 p.2) (hΘ0 : ∀ x, Θ 0 x = x)
    (hΘadd : ∀ s t x, Θ (s + t) x = Θ s (Θ t x)) (hg : Continuous g)
    (hF : ∀ x ∈ U, HasDerivAt (fun t => F (Θ t x)) (g x * F x) 0) {x : V} {t : ℝ} (ht : t ≤ 0)
    (hx : ∀ s ∈ Icc t 0, Θ s x ∈ U) :
    F x = Real.exp (∫ s in t..0, g (Θ s x)) * F (Θ t x) := by
  have hgc : Continuous fun s => g (Θ s x) :=
    hg.comp (hΘ.comp (by fun_prop : Continuous fun s : ℝ => (s, x)))
  have hd : ∀ s ∈ Icc t 0, HasDerivAt (fun r => F (Θ r x)) (g (Θ s x) * F (Θ s x)) s := by
    intro s hs
    have h := hF _ (hx s hs)
    simp only [← hΘadd] at h
    have h2 : HasDerivAt (fun r => F (Θ (r - s + s) x)) (g (Θ s x) * F (Θ s x)) s := by
      have := HasDerivAt.comp_sub_const s s (by simpa using h)
      simpa using this
    simpa using h2
  have hE : ∀ s, HasDerivAt (fun r => (Real.exp (-∫ u in t..r, g (Θ u x)) : ℂ))
      (-(g (Θ s x)) * Real.exp (-∫ u in t..s, g (Θ u x)) : ℂ) s := by
    intro s
    have h1 : HasDerivAt (fun r => Real.exp (-∫ u in t..r, g (Θ u x)))
        (Real.exp (-∫ u in t..s, g (Θ u x)) * -g (Θ s x)) s :=
      (hgc.integral_hasStrictDerivAt t s).hasDerivAt.neg.exp
    refine h1.ofReal_comp.congr_deriv ?_
    push_cast
    ring
  have key := constant_of_has_deriv_right_zero
    (f := fun r => (Real.exp (-∫ u in t..r, g (Θ u x)) : ℂ) * F (Θ r x)) (a := t) (b := 0)
    (fun s hs => ((hE s).mul (hd s hs)).continuousAt.continuousWithinAt)
    (fun s hs => by
      refine (((hE s).mul (hd s ⟨hs.1, hs.2.le⟩)).hasDerivWithinAt).congr_deriv ?_
      ring) 0 ⟨ht, le_rfl⟩
  simp only [hΘ0, intervalIntegral.integral_same, neg_zero, Real.exp_zero, Complex.ofReal_one,
    one_mul] at key
  rw [← key, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  simp

end

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V]

/-- The smooth flow `Θ` is *radial* for the function `F` on the domain `{ρ ≤ c}` with the critical
points `C`: the critical points and the zeros of `F` are fixed, near the domain the derivative of
`F` along the flow is a positive multiple of `F` at the other points, and off the zeros of `F` the
flow leaves the domain through its boundary. -/
structure IsRadialFlow (ρ : V → ℝ) (c : ℝ) (F : V → ℂ) (C : Set V) (Θ : ℝ → V → V) : Prop where
  /-- The flow is smooth. -/
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ × ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞ fun p : ℝ × V => Θ p.1 p.2
  /-- At the time zero the flow is the identity. -/
  map_zero : ∀ x, Θ 0 x = x
  /-- The flow is a one-parameter group. -/
  map_add : ∀ s t x, Θ (s + t) x = Θ s (Θ t x)
  /-- The critical points and the zeros of `F` are fixed. -/
  fixed : ∀ x, ρ x ≤ c → x ∈ C ∨ F x = 0 → ∀ t, Θ t x = x
  /-- Off the zeros of `F` the flow points outward at the boundary. -/
  deriv_pos : ∀ y, ρ y = c → F y ≠ 0 → 0 < deriv (fun t => ρ (Θ t y)) 0
  /-- Near the domain the derivative of `F` along the flow is a multiple of `F`. -/
  exists_rate : ∃ g : V → ℝ, Continuous g ∧ ∀ᶠ x in 𝓝ˢ {x | ρ x ≤ c},
    HasDerivAt (fun t => F (Θ t x)) (g x * F x) 0 ∧ 0 ≤ g x ∧ (g x = 0 → x ∈ C ∨ F x = 0)

namespace IsRadialFlow

variable {ρ : V → ℝ} {c : ℝ} {F : V → ℂ} {C : Set V} {Θ : ℝ → V → V}

/-- Near the domain the values of `F` along an orbit are real multiples of each other. -/
theorem exists_isOpen (h : IsRadialFlow ρ c F C Θ) : ∃ U, IsOpen U ∧ {x | ρ x ≤ c} ⊆ U ∧
    ∀ x t, t ≤ 0 → (∀ s ∈ Icc t 0, Θ s x ∈ U) → ∃ a : ℝ, 1 ≤ a ∧ F x = a * F (Θ t x) ∧
      (t < 0 → x ∉ C → F x ≠ 0 → 1 < a) := by
  obtain ⟨g, hg, hgU⟩ := h.exists_rate
  obtain ⟨U, hU, hWU, hUg⟩ := mem_nhdsSet_iff_exists.1 hgU
  have hΘ := h.contMDiff.continuous
  refine ⟨U, hU, hWU, fun x t ht hx => ⟨Real.exp (∫ s in t..0, g (Θ s x)), ?_,
    apply_flow_eq_exp hΘ h.map_zero h.map_add hg (fun y hy => (hUg hy).1) ht hx,
    fun ht' hxC hFx => ?_⟩⟩
  · exact Real.one_le_exp (intervalIntegral.integral_nonneg ht fun s hs => (hUg (hx s hs)).2.1)
  · refine Real.one_lt_exp_iff.2 (intervalIntegral.integral_pos ht'
      (hg.comp (hΘ.comp (by fun_prop : Continuous fun s : ℝ => (s, x)))).continuousOn
      (fun s hs => (hUg (hx s ⟨hs.1.le, hs.2⟩)).2.1) ⟨0, ⟨ht, le_rfl⟩, ?_⟩)
    have h0 := hUg (hx 0 ⟨ht, le_rfl⟩)
    rw [h.map_zero] at h0 ⊢
    exact h0.2.1.lt_of_ne fun h1 => (h0.2.2 h1.symm).elim hxC hFx

/-- Just before an orbit reaches the boundary it is inside, just after it is outside. -/
theorem eventually_sign (h : IsRadialFlow ρ c F C Θ) {x : V} {s : ℝ} (hs : ρ (Θ s x) = c)
    (hF : F (Θ s x) ≠ 0) :
    ∀ᶠ t in 𝓝 s, SignType.sign (ρ (Θ t x) - c) = SignType.sign (t - s) := by
  refine eventually_nhdsWithin_sign_eq_of_deriv_pos (f := fun r => ρ (Θ r x) - c) ?_ (by simp [hs])
  have := h.deriv_pos _ hs hF
  simp only [← h.map_add] at this
  rw [deriv_sub_const]
  rwa [deriv_comp_add_const (fun r => ρ (Θ r x)), zero_add] at this

/-- The domain is invariant backwards. -/
theorem apply_le (h : IsRadialFlow ρ c F C Θ) (hρ : Continuous ρ) {x : V} (hx : ρ x ≤ c) {t : ℝ}
    (ht : t ≤ 0) : ρ (Θ t x) ≤ c := by
  by_contra! hlt
  have hcont : Continuous fun s => ρ (Θ s x) :=
    hρ.comp (h.contMDiff.continuous.comp (by fun_prop : Continuous fun s : ℝ => (s, x)))
  obtain ⟨s, ⟨hs, hsc⟩, hmin⟩ := (isCompact_Icc.inter_right (isClosed_le hcont continuous_const)
    : IsCompact (Icc t 0 ∩ {s | ρ (Θ s x) ≤ c})).exists_isLeast
      ⟨0, ⟨ht, le_rfl⟩, by simpa [h.map_zero] using hx⟩
  have hts : t < s := hs.1.lt_of_ne fun h' => hlt.not_ge (h' ▸ hsc)
  have hbefore : ∀ r ∈ Ico t s, c < ρ (Θ r x) := fun r hr => lt_of_not_ge fun h' =>
    hr.2.not_ge (hmin ⟨⟨hr.1, hr.2.le.trans hs.2⟩, h'⟩)
  have hsc' : ρ (Θ s x) = c := hsc.antisymm <| by
    refine ge_of_tendsto ((hcont.tendsto s).mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[<] s) _) ?_
    filter_upwards [Ico_mem_nhdsLT hts] with r hr using (hbefore r hr).le
  have hF : F (Θ s x) ≠ 0 := fun h0 => hlt.not_ge <| by
    have := h.fixed _ hsc (Or.inr h0) (t - s)
    rw [← h.map_add, sub_add_cancel] at this
    rwa [this]
  obtain ⟨r, hr, hr'⟩ := (((h.eventually_sign hsc' hF).filter_mono
    (nhdsWithin_le_nhds : 𝓝[<] s ≤ 𝓝 s)).and (Ico_mem_nhdsLT hts)).exists
  rw [sign_pos (sub_pos.2 (hbefore r hr')), sign_neg (sub_neg.2 hr'.2)] at hr
  exact absurd hr (by decide)

/-- An orbit meets the boundary at most once off the zeros of `F`. -/
theorem eq_of_apply_eq (h : IsRadialFlow ρ c F C Θ) (hρ : Continuous ρ) {x : V} {s t : ℝ}
    (hs : ρ (Θ s x) = c) (ht : ρ (Θ t x) = c) (hF : F (Θ s x) ≠ 0) : s = t := by
  have hF' : F (Θ t x) ≠ 0 := fun h0 => hF <| by
    have := h.fixed _ ht.le (Or.inr h0) (s - t)
    rw [← h.map_add, sub_add_cancel] at this
    rwa [this]
  wlog hst : s < t generalizing s t
  · rcases (not_lt.1 hst).eq_or_lt with h1 | h1
    · exact h1.symm
    · exact (this ht hs hF' hF h1).symm
  exfalso
  obtain ⟨r, hr, hr'⟩ := (((h.eventually_sign hs hF).filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] s ≤ 𝓝 s)).and (Ioc_mem_nhdsGT hst)).exists
  rw [sign_pos (sub_pos.2 hr'.1), sign_eq_one_iff, sub_pos] at hr
  have := h.apply_le hρ ht.le (sub_nonpos.2 hr'.2)
  rw [← h.map_add, sub_add_cancel] at this
  exact hr.not_ge this

/-- Near a point of the boundary which is no zero of `F` all orbits meet the boundary soon. -/
theorem eventually_exists_apply_eq (h : IsRadialFlow ρ c F C Θ) (hρ : Continuous ρ) {y : V}
    (hy : ρ y = c) (hFy : F y ≠ 0) {N : Set V} (hN : N ∈ 𝓝 y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 y, ∃ t, |t| < ε ∧ ρ (Θ t x) = c ∧ Θ t x ∈ N := by
  have hΘ := h.contMDiff.continuous
  have h1 : ∀ᶠ q : ℝ × V in 𝓝 0 ×ˢ 𝓝 y, Θ q.1 q.2 ∈ N := by
    rw [← nhds_prod_eq]
    exact hΘ.continuousAt (by simpa [h.map_zero] using hN)
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 h1
  have h2 := h.eventually_sign (x := y) (s := 0) (by rwa [h.map_zero]) (by rwa [h.map_zero])
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hpa.and h2)
  set s := min (δ / 2) (ε / 2) with hs
  have hs0 : 0 < s := lt_min (half_pos hδ) (half_pos hε)
  have hsδ : s < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hsε : s < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  have hup : c < ρ (Θ s y) := by
    have := (hball s (by rwa [mem_ball_zero_iff, Real.norm_of_nonneg hs0.le])).2
    rwa [sub_zero, sign_pos hs0, sign_eq_one_iff, sub_pos] at this
  have hdown : ρ (Θ (-s) y) < c := by
    have := (hball (-s) (by rwa [mem_ball_zero_iff, norm_neg, Real.norm_of_nonneg hs0.le])).2
    rwa [sub_zero, sign_neg (neg_lt_zero.2 hs0), sign_eq_neg_one_iff, sub_neg] at this
  have hcont : ∀ t, Continuous fun x => ρ (Θ t x) := fun t =>
    hρ.comp (hΘ.comp (by fun_prop : Continuous fun x : V => (t, x)))
  filter_upwards [hpb, (hcont s).continuousAt.eventually (lt_mem_nhds hup),
    (hcont (-s)).continuousAt.eventually (gt_mem_nhds hdown)] with x hx hx1 hx2
  obtain ⟨t, ht, htc⟩ := intermediate_value_Icc (show -s ≤ s by linarith)
    (hρ.comp (hΘ.comp (by fun_prop : Continuous fun t : ℝ => (t, x)))).continuousOn ⟨hx2.le, hx1.le⟩
  have hts : |t| ≤ s := abs_le.2 ht
  exact ⟨t, hts.trans_lt hsε, htc, hab (hball t (by
    rw [mem_ball_zero_iff]; exact hts.trans_lt hsδ)).1 hx⟩

/-- On the domain the values of `F` on an orbit fall backwards. -/
theorem exists_mul (h : IsRadialFlow ρ c F C Θ) (hρ : Continuous ρ) {x : V} (hx : ρ x ≤ c) {t : ℝ}
    (ht : t ≤ 0) : ∃ a : ℝ, 1 ≤ a ∧ F x = a * F (Θ t x) ∧ (t < 0 → x ∉ C → F x ≠ 0 → 1 < a) := by
  obtain ⟨U, -, hWU, hU⟩ := h.exists_isOpen
  exact hU x t ht fun s hs => hWU (h.apply_le hρ hx hs.2)

/-- On the domain the norm of `F` falls backwards. -/
theorem norm_apply_le (h : IsRadialFlow ρ c F C Θ) (hρ : Continuous ρ) {x : V} (hx : ρ x ≤ c)
    {t : ℝ} (ht : t ≤ 0) : ‖F (Θ t x)‖ ≤ ‖F x‖ := by
  obtain ⟨a, ha, hF, -⟩ := h.exists_mul hρ hx ht
  rw [hF, norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans ha)]
  exact le_mul_of_one_le_left (norm_nonneg _) ha

/-- Off the critical points and the zeros of `F` the norm falls strictly. -/
theorem norm_apply_lt (h : IsRadialFlow ρ c F C Θ) (hρ : Continuous ρ) {x : V} (hx : ρ x ≤ c)
    (hxC : x ∉ C) (hFx : F x ≠ 0) {t : ℝ} (ht : t < 0) : ‖F (Θ t x)‖ < ‖F x‖ := by
  obtain ⟨a, ha, hF, hlt⟩ := h.exists_mul hρ hx ht.le
  have h0 : F (Θ t x) ≠ 0 := fun h0 => hFx (by rw [hF, h0, mul_zero])
  rw [hF, norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans ha)]
  exact lt_mul_of_one_lt_left (norm_pos_iff.2 h0) (hlt ht hxC hFx)

/-- The values of `F` on an orbit in the domain lie on one ray. -/
theorem apply_mul_norm (h : IsRadialFlow ρ c F C Θ) (hρ : Continuous ρ) {x : V} (hx : ρ x ≤ c)
    {t : ℝ} (ht : t ≤ 0) : F (Θ t x) * ‖F x‖ = ‖F (Θ t x)‖ * F x := by
  obtain ⟨a, ha, hF, -⟩ := h.exists_mul hρ hx ht
  rw [hF, norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans ha)]
  push_cast
  ring

/-- If the norm of `F` tends to a positive number along an orbit, its limit points are critical. -/
theorem mem_of_mapClusterPt (h : IsRadialFlow ρ c F C Θ) (hρ : Continuous ρ) (hF : Continuous F)
    {l : Filter ℝ} (hl : Tendsto (fun t => -1 + t) l l) {x z : V} {m : ℝ} (hm : 0 < m)
    (hlim : Tendsto (fun t => ‖F (Θ t x)‖) l (𝓝 m)) (hz : MapClusterPt z l fun t => Θ t x)
    (hzc : ρ z ≤ c) : z ∈ C ∧ ‖F z‖ = m := by
  have hval : ∀ y, MapClusterPt y l (fun t => Θ t x) → ‖F y‖ = m := fun y hy =>
    eq_of_nhds_neBot (ClusterPt.mono
      (hy.continuousAt_comp (f := fun y => ‖F y‖) hF.norm.continuousAt) hlim).neBot
  have h1 := hval z hz
  refine ⟨by_contra fun hzC => ?_, h1⟩
  have hc : Continuous fun y => Θ (-1) y :=
    h.contMDiff.continuous.comp (by fun_prop : Continuous fun y : V => ((-1 : ℝ), y))
  have h2 : MapClusterPt (Θ (-1) z) l fun t => Θ t x := by
    refine MapClusterPt.of_comp hl ?_
    have := hz.continuousAt_comp hc.continuousAt
    convert this using 1
    ext t
    simp [h.map_add]
  have h3 := h.norm_apply_lt hρ hzc hzC (fun h0 => hm.ne' (by rw [← h1, h0, norm_zero]))
    (show (-1 : ℝ) < 0 by norm_num)
  rw [h1, hval _ h2] at h3
  exact h3.false

/-- An orbit which stays in the domain has a critical limit point. -/
theorem exists_mapClusterPt (h : IsRadialFlow ρ c F C Θ) (hc : IsCompact {x | ρ x ≤ c})
    (hρ : Continuous ρ) (hF : Continuous F) {l : Filter ℝ} [l.NeBot]
    (hl : Tendsto (fun t => -1 + t) l l) {x : V} {m : ℝ} (hm : 0 < m)
    (hlim : Tendsto (fun t => ‖F (Θ t x)‖) l (𝓝 m)) (hx : ∀ᶠ t in l, ρ (Θ t x) ≤ c) :
    ∃ z ∈ C, ‖F z‖ = m ∧ MapClusterPt z l fun t => Θ t x := by
  obtain ⟨z, hz, hz'⟩ := hc.exists_mapClusterPt (f := l) (u := fun t => Θ t x)
    (tendsto_principal.2 hx)
  obtain ⟨h1, h2⟩ := h.mem_of_mapClusterPt hρ hF hl hm hlim hz' hz
  exact ⟨z, h1, h2, hz'⟩

variable {C : Finset V}

/-- Critical points whose values lie on one ray are equal. -/
theorem _root_.FurtherProofs.ContactClass.IsLefschetzFunction.eq_of_mul_norm_eq
    (hF : IsLefschetzFunction ρ c F C) {p z : V} (hp : p ∈ C) (hz : z ∈ C)
    (h : F z * ‖F p‖ = ‖F z‖ * F p) : z = p := by
  have hp0 := norm_pos_iff.2 (Complex.slitPlane_ne_zero (hF.mem_slitPlane p hp))
  have hz0 := norm_pos_iff.2 (Complex.slitPlane_ne_zero (hF.mem_slitPlane z hz))
  refine hF.injOn_arg hz hp ?_
  have : F z = ((‖F z‖ / ‖F p‖ : ℝ) : ℂ) * F p := by
    have : (‖F p‖ : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
    push_cast
    field_simp
    exact h
  change (F z).arg = (F p).arg
  conv_lhs => rw [this]
  exact Complex.arg_real_mul _ (by positivity)

omit [ChartedSpace (ℂ × ℂ) V] in
/-- The values of `F` at the limit points of an orbit lie on the ray of its values. -/
theorem mul_norm_eq_of_mapClusterPt (hF : Continuous F) {l : Filter ℝ} {p x z : V}
    (hx : ∀ᶠ t in l, F (Θ t x) * ‖F p‖ = ‖F (Θ t x)‖ * F p)
    (hz : MapClusterPt z l fun t => Θ t x) : F z * ‖F p‖ = ‖F z‖ * F p := by
  have hc : IsClosed {y | F y * ‖F p‖ = ‖F y‖ * F p} := isClosed_eq (by fun_prop) (by fun_prop)
  exact isClosed_iff_clusterPt.1 hc z (ClusterPt.mono hz (tendsto_principal.2 hx))

/-- A point whose orbit does not come from values close to zero comes from a critical point on its
ray. -/
theorem exists_tendsto_atBot (h : IsRadialFlow ρ c F C Θ) (hc : IsCompact {x | ρ x ≤ c})
    (hρ : Continuous ρ) (hF : IsLefschetzFunction ρ c F C) {x : V} (hx : ρ x ≤ c) {m : ℝ}
    (hm : 0 < m) (hle : ∀ t ≤ 0, m ≤ ‖F (Θ t x)‖) :
    ∃ p ∈ C, Tendsto (fun t => Θ t x) atBot (𝓝 p) ∧ F p * ‖F x‖ = ‖F p‖ * F x := by
  have hFc := hF.contMDiff.continuous
  have hFx : 0 < ‖F x‖ := hm.trans_le (by simpa [h.map_zero] using hle 0 le_rfl)
  have hmono : Monotone fun t => ‖F (Θ (min t 0) x)‖ := fun s t hst => by
    have := h.norm_apply_le hρ (h.apply_le hρ hx (min_le_right t 0))
      (sub_nonpos.2 (min_le_min_right 0 hst))
    rwa [← h.map_add, sub_add_cancel] at this
  have hlim := tendsto_atBot_ciInf hmono ⟨0, by rintro _ ⟨t, rfl⟩; exact norm_nonneg _⟩
  have hm' : m ≤ ⨅ t : ℝ, ‖F (Θ (min t 0) x)‖ := le_ciInf fun t => hle _ (min_le_right _ _)
  have hlim' : Tendsto (fun t => ‖F (Θ t x)‖) atBot (𝓝 (⨅ t : ℝ, ‖F (Θ (min t 0) x)‖)) := by
    refine hlim.congr' ?_
    filter_upwards [eventually_le_atBot 0] with t ht
    rw [min_eq_left ht]
  have hin : ∀ᶠ t in atBot, ρ (Θ t x) ≤ c :=
    (eventually_le_atBot 0).mono fun t ht => h.apply_le hρ hx ht
  have hray : ∀ z, MapClusterPt z atBot (fun t => Θ t x) → F z * ‖F x‖ = ‖F z‖ * F x := fun z hz =>
    mul_norm_eq_of_mapClusterPt hFc
      ((eventually_le_atBot 0).mono fun t ht => h.apply_mul_norm hρ hx ht) hz
  obtain ⟨p, hp, -, hpx⟩ := h.exists_mapClusterPt hc hρ hFc
    (tendsto_atBot_add_const_left _ _ tendsto_id) (hm.trans_le hm') hlim' hin
  refine ⟨p, hp, hc.le_nhds_of_unique_clusterPt (l := map (fun t => Θ t x) atBot)
    (mem_map.2 hin) fun z hz hz' => ?_, hray p hpx⟩
  obtain ⟨h1, -⟩ := h.mem_of_mapClusterPt hρ hFc (tendsto_atBot_add_const_left _ _ tendsto_id)
    (hm.trans_le hm') hlim' hz' hz
  refine hF.eq_of_mul_norm_eq hp h1 (mul_right_cancel₀ (b := (‖F x‖ : ℂ))
    (by exact_mod_cast hFx.ne') ?_)
  linear_combination (‖F p‖ : ℂ) * hray z hz' - (‖F z‖ : ℂ) * hray p hpx

/-- A point above the critical value that does not come from the critical point comes from the
critical fibre. -/
theorem exists_apply_eq (h : IsRadialFlow ρ c F C Θ) (hc : IsCompact {x | ρ x ≤ c})
    (hρ : Continuous ρ) (hF : IsLefschetzFunction ρ c F C) {p q : V} (hp : p ∈ C) (hq : ρ q ≤ c)
    (hray : F q * ‖F p‖ = ‖F q‖ * F p) (hlt : ‖F p‖ < ‖F q‖)
    (hS : ¬Tendsto (fun t => Θ t q) atBot (𝓝 p)) : ∃ t ≤ 0, F (Θ t q) = F p := by
  by_contra! hne
  have hp0 := norm_pos_iff.2 (Complex.slitPlane_ne_zero (hF.mem_slitPlane p hp))
  have hq0 : (‖F q‖ : ℂ) ≠ 0 := by exact_mod_cast (hp0.trans hlt).ne'
  have hφ : Continuous fun t => ‖F (Θ t q)‖ := (hF.contMDiff.continuous.comp
    (h.contMDiff.continuous.comp (by fun_prop : Continuous fun s : ℝ => (s, q)))).norm
  obtain ⟨z, hz, hlim, hzq⟩ := h.exists_tendsto_atBot hc hρ hF hq hp0 fun t ht => by
    by_contra! hle
    obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc ht hφ.continuousOn
      ⟨hle.le, by simpa [h.map_zero] using hlt.le⟩
    refine hne s hs.2 ?_
    have h1 := h.apply_mul_norm hρ hq hs.2
    change ‖F (Θ s q)‖ = ‖F p‖ at hs'
    rw [hs'] at h1
    refine mul_right_cancel₀ hq0 ?_
    linear_combination h1 + hray
  refine hS ?_
  rwa [hF.eq_of_mul_norm_eq hp hz (mul_right_cancel₀ hq0 (by
    linear_combination (‖F p‖ : ℂ) * hzq + (‖F z‖ : ℂ) * hray))] at hlim

/-- A point that is neither critical nor a zero of `F` leaves the domain unless there is a critical
point with a larger value on its ray. -/
theorem exists_leaves (h : IsRadialFlow ρ c F C Θ) (hc : IsCompact {x | ρ x ≤ c})
    (hρ : Continuous ρ) (hF : Continuous F) {x : V} (hx : ρ x ≤ c) (hxC : x ∉ C) (hFx : F x ≠ 0)
    (hC : ∀ p ∈ C, F p * ‖F x‖ = ‖F p‖ * F x → ‖F p‖ ≤ ‖F x‖) :
    ∃ t, 0 ≤ t ∧ ρ (Θ t x) = c := by
  by_contra! hne
  have hx0 := norm_pos_iff.2 hFx
  have hΘx : Continuous fun t => Θ t x :=
    h.contMDiff.continuous.comp (by fun_prop : Continuous fun s : ℝ => (s, x))
  have hin : ∀ t, ρ (Θ t x) ≤ c := fun t => by
    rcases le_total t 0 with ht | ht
    · exact h.apply_le hρ hx ht
    · by_contra! hlt
      obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc ht (hρ.comp hΘx).continuousOn
        ⟨by simpa [h.map_zero] using hx, hlt.le⟩
      exact hne s hs.1 hs'
  have hmono : Monotone fun t => ‖F (Θ t x)‖ := fun s t hst => by
    have := h.norm_apply_le hρ (hin t) (sub_nonpos.2 hst)
    rwa [← h.map_add, sub_add_cancel] at this
  have hbdd : BddAbove (range fun t => ‖F (Θ t x)‖) :=
    (hc.bddAbove_image hF.norm.continuousOn).mono (by
      rintro _ ⟨t, rfl⟩
      exact ⟨_, hin t, rfl⟩)
  have hlim := tendsto_atTop_ciSup hmono hbdd
  have h1 : ‖F x‖ < ‖F (Θ 1 x)‖ := by
    have h0 : ‖F x‖ ≤ ‖F (Θ 1 x)‖ := by simpa [h.map_zero] using hmono (zero_le_one (α := ℝ))
    have h2 := h.norm_apply_lt hρ (hin 1) (t := -1) (fun h3 => hxC (by
      have h4 := h.fixed _ (hin 1) (Or.inl h3) (-1)
      rw [← h.map_add, neg_add_cancel, h.map_zero] at h4
      rwa [h4])) (fun h3 => hx0.not_ge (by rwa [h3, norm_zero] at h0)) (by norm_num)
    rwa [← h.map_add, neg_add_cancel, h.map_zero] at h2
  have hm : ‖F x‖ < ⨆ t, ‖F (Θ t x)‖ := h1.trans_le (le_ciSup hbdd 1)
  obtain ⟨z, hz, hzm, hz'⟩ := h.exists_mapClusterPt hc hρ hF
    (tendsto_atTop_add_const_left _ _ tendsto_id) (hx0.trans hm) hlim (Eventually.of_forall hin)
  refine (hm.trans_eq hzm.symm).not_ge (hC z hz (mul_norm_eq_of_mapClusterPt hF
    ((eventually_ge_atTop 0).mono fun t ht => ?_) hz'))
  have h2 := h.apply_mul_norm hρ (hin t) (neg_nonpos.2 ht)
  rw [← h.map_add, neg_add_cancel, h.map_zero] at h2
  rw [mul_comm, ← h2, mul_comm]

/-- A point of the critical fibre leaves the domain. -/
theorem exists_apply_eq_level (h : IsRadialFlow ρ c F C Θ) (hc : IsCompact {x | ρ x ≤ c})
    (hρ : Continuous ρ) (hF : IsLefschetzFunction ρ c F C) {p x : V} (hp : p ∈ C) (hx : ρ x ≤ c)
    (hFx : F x = F p) (hxp : x ≠ p) : ∃ t, 0 ≤ t ∧ ρ (Θ t x) = c :=
  h.exists_leaves hc hρ hF.contMDiff.continuous hx
    (fun hxC => hxp (hF.eq_of_mul_norm_eq hp hxC (by rw [hFx, mul_comm])))
    (by rw [hFx]; exact Complex.slitPlane_ne_zero (hF.mem_slitPlane p hp)) fun z hz hray => by
      rw [hF.eq_of_mul_norm_eq hp hz (by rwa [← hFx]), hFx]

/-- A point of the domain that comes from a critical point has a larger value. -/
theorem norm_lt_of_tendsto (h : IsRadialFlow ρ c F C Θ) (hρ : Continuous ρ) (hF : Continuous F)
    {p x : V} (hx : ρ x ≤ c) (hxC : x ∉ C) (hFx : F x ≠ 0)
    (hlim : Tendsto (fun t => Θ t x) atBot (𝓝 p)) : ‖F p‖ < ‖F x‖ := by
  refine lt_of_le_of_lt (le_of_tendsto ((hF.norm.tendsto p).comp hlim) ?_)
    (h.norm_apply_lt hρ hx hxC hFx (show (-1 : ℝ) < 0 by norm_num))
  filter_upwards [eventually_le_atBot (-1)] with t ht
  have := h.norm_apply_le hρ (h.apply_le hρ hx (show (-1 : ℝ) ≤ 0 by norm_num))
    (show t - -1 ≤ 0 by linarith)
  rwa [← h.map_add, sub_add_cancel] at this

end IsRadialFlow

end FurtherProofs.ContactClass
