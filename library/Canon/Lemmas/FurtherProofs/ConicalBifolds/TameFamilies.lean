/-
Families of maps which are Lipschitz along a line.
-/
import Canon.InstantonFloer.Webs.Foam

/-!
# Tame families of maps

A family of maps of space-time is tame at a point of the line `0` if its maps are Lipschitz near the
point and are displaced, and move with the parameter, at most in proportion to the distance from the
line.  Smooth families which fix the line are tame, and so are families of maps of space which
commute with dilations and are smooth off the origin.

## Main definition

* `FoamBifolds.IsTameAt`

## Main results

* `FoamBifolds.IsTameAt.comp`
* `FoamBifolds.isTameAt_of_contDiffAt`, `FoamBifolds.isTameAt_of_smul`
-/

open scoped ContDiff Topology
open Set Filter InstantonWeb

noncomputable section

namespace FoamBifolds

/-- Near the point `(s, 0)` the maps `f t` with `0 ≤ t ≤ 1` are Lipschitz, and they displace points,
and move them with `t`, at most in proportion to their distance from the line `0`. -/
def IsTameAt (f : ℝ → SpaceTime → SpaceTime) (s : ℝ) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ q : SpaceTime × SpaceTime in 𝓝 ((s, 0), (s, 0)),
    ∀ t ∈ Icc (0 : ℝ) 1, ‖f t q.1 - q.1‖ ≤ c * ‖q.1.2‖ ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ‖f t q.1 - f u q.2‖ ≤ c * (‖q.1 - q.2‖ + |t - u| * ‖q.2.2‖)

variable {f g : ℝ → SpaceTime → SpaceTime} {s : ℝ}

namespace IsTameAt

/-- The maps keep the neighbourhoods of the point. -/
theorem eventually (hf : IsTameAt f s) {p : ℝ → SpaceTime → Prop}
    (hp : ∀ᶠ x in 𝓝 (s, 0), ∀ t ∈ Icc (0 : ℝ) 1, p t x) :
    ∀ᶠ x in 𝓝 (s, 0), ∀ t ∈ Icc (0 : ℝ) 1, p t (f t x) := by
  obtain ⟨c, hc, h⟩ := hf
  obtain ⟨ε, hε, hp⟩ := Metric.eventually_nhds_iff.1 hp
  have h1 : Tendsto (fun x : SpaceTime => c * ‖x.2‖ + dist x (s, 0)) (𝓝 (s, 0)) (𝓝 0) := by
    have : Continuous fun x : SpaceTime => c * ‖x.2‖ + dist x (s, 0) := by fun_prop
    simpa using this.tendsto (s, 0)
  filter_upwards [(tendsto_id.prodMk_nhds tendsto_id).eventually h, h1.eventually_lt_const hε]
    with x hx hxε t ht
  refine hp ?_ t ht
  calc dist (f t x) (s, 0) ≤ dist (f t x) x + dist x (s, 0) := dist_triangle _ _ _
    _ ≤ c * ‖x.2‖ + dist x (s, 0) := by
      rw [dist_eq_norm]
      gcongr
      exact (hx t ht).1
    _ < ε := hxε

/-- Points of the line are fixed. -/
theorem eventually_eq (hf : IsTameAt f s) :
    ∀ᶠ σ in 𝓝 s, ∀ t ∈ Icc (0 : ℝ) 1, f t (σ, 0) = (σ, 0) := by
  obtain ⟨c, -, h⟩ := hf
  have h1 : Tendsto (fun σ : ℝ => (((σ, 0), (σ, 0)) : SpaceTime × SpaceTime)) (𝓝 s)
      (𝓝 ((s, 0), (s, 0))) := by
    have : Continuous fun σ : ℝ => (((σ, 0), (σ, 0)) : SpaceTime × SpaceTime) := by fun_prop
    exact this.tendsto s
  filter_upwards [h1.eventually h] with σ hσ t ht
  simpa [sub_eq_zero] using (hσ t ht).1

/-- A single map of the family. -/
theorem const (hf : IsTameAt f s) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsTameAt (fun _ => f t) s := by
  obtain ⟨c, hc, h⟩ := hf
  refine ⟨c, hc, h.mono fun q hq _ _ => ⟨(hq t ht).1, fun _ _ => ((hq t ht).2 t ht).trans ?_⟩⟩
  simp only [sub_self, abs_zero, zero_mul, add_zero]
  gcongr
  exact le_add_of_nonneg_right (by positivity)

/-- Composites of tame families are tame. -/
theorem comp (hf : IsTameAt f s) (hg : IsTameAt g s) : IsTameAt (fun t => f t ∘ g t) s := by
  obtain ⟨c, hc, h⟩ := hf
  rw [nhds_prod_eq] at h
  obtain ⟨U, hU, hUh⟩ := mem_prod_self_iff.1 h
  have h1 : ∀ᶠ x in 𝓝 (s, 0), ∀ t ∈ Icc (0 : ℝ) 1, g t x ∈ U :=
    hg.eventually (p := fun _ x => x ∈ U) (eventually_of_mem hU fun x hx _ _ => hx)
  obtain ⟨d, hd, h2⟩ := hg
  have h3 : ∀ᶠ q : SpaceTime × SpaceTime in 𝓝 ((s, 0), (s, 0)),
      (∀ t ∈ Icc (0 : ℝ) 1, g t q.1 ∈ U) ∧ ∀ t ∈ Icc (0 : ℝ) 1, g t q.2 ∈ U :=
    (h1.prod_inl_nhds (s, 0)).and (h1.prod_inr_nhds (s, 0))
  have h4 : Tendsto Prod.swap (𝓝 (((s, 0), (s, 0)) : SpaceTime × SpaceTime))
      (𝓝 ((s, 0), (s, 0))) := continuous_swap.tendsto _
  refine ⟨c * (1 + d) + d + c * (1 + 2 * d), by positivity, ?_⟩
  filter_upwards [h2, h4.eventually h2, h3] with ⟨x, y⟩ hx hy ⟨hxU, hyU⟩ t ht
  have h5 (u) (hu : u ∈ Icc (0 : ℝ) 1) (x : SpaceTime) (hx : ‖g u x - x‖ ≤ d * ‖x.2‖) :
      ‖(g u x).2‖ ≤ (1 + d) * ‖x.2‖ := by
    calc ‖(g u x).2‖ = ‖x.2 + (g u x - x).2‖ := by simp
      _ ≤ ‖x.2‖ + ‖(g u x - x).2‖ := norm_add_le _ _
      _ ≤ ‖x.2‖ + d * ‖x.2‖ := by gcongr; exact (norm_snd_le _).trans hx
      _ = (1 + d) * ‖x.2‖ := by ring
  refine ⟨?_, fun u hu => ?_⟩
  · calc ‖f t (g t x) - x‖ ≤ ‖f t (g t x) - g t x‖ + ‖g t x - x‖ :=
          norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ c * ((1 + d) * ‖x.2‖) + d * ‖x.2‖ := by
        gcongr
        · exact (hUh (mk_mem_prod (hxU t ht) (hxU t ht)) t ht).1.trans
            (by gcongr; exact h5 t ht x (hx t ht).1)
        · exact (hx t ht).1
      _ ≤ (c * (1 + d) + d + c * (1 + 2 * d)) * ‖x.2‖ := by
        nlinarith [mul_nonneg (mul_nonneg hc (by positivity : 0 ≤ 1 + 2 * d)) (norm_nonneg x.2)]
  · have h6 := (hx t ht).2 u hu
    have h7 := h5 u hu y (hy u hu).1
    calc ‖f t (g t x) - f u (g u y)‖ ≤ c * (‖g t x - g u y‖ + |t - u| * ‖(g u y).2‖) :=
          (hUh (mk_mem_prod (hxU t ht) (hyU u hu)) t ht).2 u hu
      _ ≤ c * (d * (‖x - y‖ + |t - u| * ‖y.2‖) + |t - u| * ((1 + d) * ‖y.2‖)) := by gcongr
      _ ≤ _ := by
        have h8 : 0 ≤ |t - u| * ‖y.2‖ := by positivity
        have h9 : 0 ≤ ‖x - y‖ := norm_nonneg _
        have h10 : 0 ≤ c * d := by positivity
        nlinarith [mul_nonneg hc h8, mul_nonneg hc h9, mul_nonneg h10 h8, mul_nonneg h10 h9,
          mul_nonneg hd h8, mul_nonneg hd h9]

end IsTameAt

/-- Smooth families which fix the line are tame. -/
theorem isTameAt_of_contDiffAt (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ q : ℝ × SpaceTime in 𝓝 (t, (s, 0)),
      ContDiffAt ℝ ∞ (fun q : ℝ × SpaceTime => f q.1 q.2) q ∧ f q.1 (q.2.1, 0) = (q.2.1, 0)) :
    IsTameAt f s := by
  have h1 : ∀ᶠ x : SpaceTime in 𝓝 (s, 0), ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ ∞ (fun q : ℝ × SpaceTime => f q.1 q.2) (t, x) ∧ f t (x.1, 0) = (x.1, 0) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
      (continuous_swap.tendsto ((s, 0), t)).eventually (h t ht)
  obtain ⟨ε, hε, h2⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h1
  set B := Metric.closedBall ((s, 0) : SpaceTime) ε with hB
  have hB0 (x : SpaceTime) (hx : x ∈ B) : ((x.1, 0) : SpaceTime) ∈ B := by
    rw [hB, mem_closedBall_iff_norm] at hx ⊢
    exact (by simp [Prod.norm_def] : ‖((x.1, 0) : SpaceTime) - (s, 0)‖ ≤ ‖x - (s, 0)‖).trans hx
  have hc : Convex ℝ (Icc (0 : ℝ) 1 ×ˢ B) := (convex_Icc 0 1).prod (convex_closedBall _ _)
  have hk : IsCompact (Icc (0 : ℝ) 1 ×ˢ B) := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨c, h3⟩ := ContDiffOn.exists_lipschitzOnWith (n := ∞)
    (fun q hq => (h2 hq.2 q.1 hq.1).1.contDiffWithinAt) (by simp) hc hk
  obtain ⟨d, h4⟩ := ContDiffOn.exists_lipschitzOnWith (n := ∞)
    (fun q hq => ((h2 hq.2 q.1 hq.1).1.fderiv_right (m := ∞) (by simp)).contDiffWithinAt)
    (by simp) hc hk
  have h5 (t) (ht : t ∈ Icc (0 : ℝ) 1) (x) (hx : x ∈ B) (y) (hy : y ∈ B) :
      ‖f t x - f t y‖ ≤ c * ‖x - y‖ := by
    simpa [dist_eq_norm, Prod.norm_def] using h3.dist_le_mul (t, x) ⟨ht, hx⟩ (t, y) ⟨ht, hy⟩
  have h6 (t) (ht : t ∈ Icc (0 : ℝ) 1) (u) (hu : u ∈ Icc (0 : ℝ) 1) (x) (hx : x ∈ B) :
      ‖f t x - f u x‖ ≤ d * |t - u| * ‖x.2‖ := by
    have h7 (t) (ht : t ∈ Icc (0 : ℝ) 1) (x) (hx : x ∈ B) : HasFDerivWithinAt (f t)
        ((fderiv ℝ (fun q : ℝ × SpaceTime => f q.1 q.2) (t, x)).comp (.inr ℝ ℝ SpaceTime)) B x :=
      (((h2 hx t ht).1.differentiableAt (by simp)).hasFDerivAt.comp x
        (hasFDerivAt_prodMk_right t x)).hasFDerivWithinAt
    have h8 := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (C := d * |t - u|)
      (fun x hx => (h7 t ht x hx).sub (h7 u hu x hx)) (fun x hx => ?_)
      (convex_closedBall ((s, 0) : SpaceTime) ε) (hB0 x hx) hx
    · simpa [(h2 hx t ht).2, (h2 hx u hu).2, Prod.norm_def] using h8
    · rw [← ContinuousLinearMap.sub_comp]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
        (ContinuousLinearMap.norm_inr_le_one ℝ ℝ SpaceTime)).trans ?_)
      simpa [dist_eq_norm, Prod.norm_def] using h4.dist_le_mul (t, x) ⟨ht, hx⟩ (u, x) ⟨hu, hx⟩
  have h7 : ∀ᶠ x : SpaceTime in 𝓝 (s, 0), x ∈ B := Metric.closedBall_mem_nhds _ hε
  refine ⟨c + 1 + d, by positivity, ?_⟩
  filter_upwards [h7.prod_inl_nhds (s, 0), h7.prod_inr_nhds (s, 0)] with ⟨x, y⟩ hx hy t ht
  refine ⟨?_, fun u hu => ?_⟩
  · have h8 := h5 t ht x hx _ (hB0 x hx)
    rw [(h2 hx t ht).2] at h8
    have h9 : ‖x - (x.1, 0)‖ = ‖x.2‖ := by simp [Prod.norm_def]
    rw [h9] at h8
    calc ‖f t x - x‖ ≤ ‖f t x - (x.1, 0)‖ + ‖(x.1, 0) - x‖ := norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ c * ‖x.2‖ + ‖x.2‖ := by
        rw [norm_sub_rev _ x, h9]
        gcongr
      _ ≤ (c + 1 + d) * ‖x.2‖ := by nlinarith [mul_nonneg d.coe_nonneg (norm_nonneg x.2)]
  · calc ‖f t x - f u y‖ ≤ ‖f t x - f t y‖ + ‖f t y - f u y‖ := norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ c * ‖x - y‖ + d * |t - u| * ‖y.2‖ := add_le_add (h5 t ht x hx y hy) (h6 t ht u hu y hy)
      _ ≤ (c + 1 + d) * (‖x - y‖ + |t - u| * ‖y.2‖) := by
        have h8 : 0 ≤ |t - u| * ‖y.2‖ := by positivity
        nlinarith [mul_nonneg c.coe_nonneg h8, mul_nonneg d.coe_nonneg (norm_nonneg (x - y)),
          norm_nonneg (x - y)]

/-- Families of maps of space which commute with dilations and are smooth off the origin are
tame. -/
theorem isTameAt_of_smul {A : ℝ × ℝ → Space → Space} (h : ∀ᶠ σ in 𝓝 s, ∀ t ∈ Icc (0 : ℝ) 1,
      (∀ (r : ℝ) (y : Space), 0 ≤ r → A (t, σ) (r • y) = r • A (t, σ) y) ∧ ∀ y ≠ 0,
        ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × Space => A q.1 q.2) ((t, σ), y)) :
    IsTameAt (fun t x => (x.1, A (t, x.1) x.2)) s := by
  obtain ⟨ε, hε, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h
  set B := Metric.closedBall s ε with hB
  have hk : IsCompact ((Icc (0 : ℝ) 1 ×ˢ B) ×ˢ Metric.sphere (0 : Space) 1) :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).prod (isCompact_sphere _ _)
  have h1 (q) (hq : q ∈ (Icc (0 : ℝ) 1 ×ˢ B) ×ˢ Metric.sphere (0 : Space) 1) :
      ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × Space => A q.1 q.2) q :=
    (h hq.1.2 q.1.1 hq.1.1).2 q.2 (ne_zero_of_mem_unit_sphere ⟨q.2, hq.2⟩)
  obtain ⟨c, h2⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
    (f := fun q : (ℝ × ℝ) × Space => A q.1 q.2) fun q hq => by
      obtain ⟨K, t, ht, hK⟩ := ContDiffAt.exists_lipschitzOnWith ((h1 q hq).of_le (by simp))
      exact ⟨K, t, nhdsWithin_le_nhds ht, hK⟩
  obtain ⟨M, hM⟩ := hk.exists_bound_of_continuousOn h2.continuousOn
  have he (y : Space) (hy : y ≠ 0) : ‖y‖⁻¹ • y ∈ Metric.sphere (0 : Space) 1 := by
    simp [norm_smul, hy]
  have hA (p) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ B) (y : Space) : A p y = ‖y‖ • A p (‖y‖⁻¹ • y) := by
    rw [← (h hp.2 p.1 hp.1).1 _ _ (norm_nonneg y)]
    obtain rfl | hy := eq_or_ne y 0
    · simp
    · rw [smul_inv_smul₀ (norm_ne_zero_iff.2 hy)]
  have hA0 (p) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ B) : A p 0 = 0 := by
    rw [hA p hp 0, norm_zero, zero_smul]
  have h3 (p) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ B) (y : Space) : ‖A p y‖ ≤ |M| * ‖y‖ := by
    obtain rfl | hy := eq_or_ne y 0
    · rw [hA0 p hp, norm_zero, mul_zero]
    · rw [hA p hp y, norm_smul, norm_norm, mul_comm]
      gcongr
      exact (hM (p, _) ⟨hp, he y hy⟩).trans (le_abs_self M)
  have h4 (p) (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ B) (y : Space) (p') (hp' : p' ∈ Icc (0 : ℝ) 1 ×ˢ B)
      (y' : Space) : ‖A p y - A p' y'‖ ≤ (|M| + 2 * c) * ‖y - y'‖ + c * ‖p - p'‖ * ‖y'‖ := by
    have h5 : |M| * ‖y - y'‖ ≤ (|M| + 2 * c) * ‖y - y'‖ + c * ‖p - p'‖ * ‖y'‖ := by
      rw [add_mul, add_assoc]
      exact le_add_of_nonneg_right (by positivity)
    obtain rfl | hy := eq_or_ne y 0
    · rw [zero_sub, norm_neg] at h5
      simpa [hA0 p hp] using (h3 p' hp' y').trans h5
    obtain rfl | hy' := eq_or_ne y' 0
    · rw [sub_zero] at h5
      simpa [hA0 p' hp'] using (h3 p hp y).trans h5
    have h6 : ‖A p (‖y‖⁻¹ • y) - A p' (‖y'‖⁻¹ • y')‖ ≤
        c * (‖p - p'‖ + ‖‖y‖⁻¹ • y - ‖y'‖⁻¹ • y'‖) := by
      refine (dist_eq_norm (A p _) (A p' _) ▸ h2.dist_le_mul (p, _) ⟨hp, he y hy⟩ (p', _)
        ⟨hp', he y' hy'⟩).trans ?_
      gcongr
      rw [dist_eq_norm]
      exact max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
    have h7 : |‖y‖ - ‖y'‖| ≤ ‖y - y'‖ := abs_norm_sub_norm_le y y'
    have h8 : ‖y'‖ * ‖‖y‖⁻¹ • y - ‖y'‖⁻¹ • y'‖ ≤ 2 * ‖y - y'‖ := by
      have h9 : ‖y'‖ • (‖y‖⁻¹ • y - ‖y'‖⁻¹ • y') = y - y' - (‖y‖ - ‖y'‖) • (‖y‖⁻¹ • y) := by
        rw [smul_sub, smul_inv_smul₀ (norm_ne_zero_iff.2 hy'), sub_smul,
          smul_inv_smul₀ (norm_ne_zero_iff.2 hy)]
        abel
      calc ‖y'‖ * ‖‖y‖⁻¹ • y - ‖y'‖⁻¹ • y'‖ = ‖y - y' - (‖y‖ - ‖y'‖) • (‖y‖⁻¹ • y)‖ := by
            rw [← h9, norm_smul, norm_norm]
        _ ≤ ‖y - y'‖ + ‖(‖y‖ - ‖y'‖) • (‖y‖⁻¹ • y)‖ := norm_sub_le _ _
        _ ≤ 2 * ‖y - y'‖ := by
          rw [norm_smul, mem_sphere_zero_iff_norm.1 (he y hy), mul_one, Real.norm_eq_abs]
          linarith
    have h9 : A p y - A p' y' = (‖y‖ - ‖y'‖) • A p (‖y‖⁻¹ • y) +
        ‖y'‖ • (A p (‖y‖⁻¹ • y) - A p' (‖y'‖⁻¹ • y')) := by
      rw [hA p hp y, hA p' hp' y', sub_smul, smul_sub]
      abel
    calc ‖A p y - A p' y'‖ ≤ |‖y‖ - ‖y'‖| * |M| +
          ‖y'‖ * (c * (‖p - p'‖ + ‖‖y‖⁻¹ • y - ‖y'‖⁻¹ • y'‖)) := by
          rw [h9]
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, norm_norm, Real.norm_eq_abs]
          gcongr
          exact (hM (p, _) ⟨hp, he y hy⟩).trans (le_abs_self M)
      _ = |M| * |‖y‖ - ‖y'‖| + c * ‖p - p'‖ * ‖y'‖ +
          c * (‖y'‖ * ‖‖y‖⁻¹ • y - ‖y'‖⁻¹ • y'‖) := by ring
      _ ≤ |M| * ‖y - y'‖ + c * ‖p - p'‖ * ‖y'‖ + c * (2 * ‖y - y'‖) := by gcongr
      _ = _ := by ring
  have h5 : ∀ᶠ x : SpaceTime in 𝓝 (s, 0), x.1 ∈ B ∧ ‖x.2‖ < 1 :=
    ((continuous_fst.tendsto (s, 0)).eventually (Metric.closedBall_mem_nhds s hε)).and
      ((continuous_snd.norm.tendsto (s, 0)).eventually_lt_const (by simp))
  refine ⟨|M| + 3 * c + 1, by positivity, ?_⟩
  filter_upwards [h5.prod_inl_nhds (s, 0), h5.prod_inr_nhds (s, 0)] with ⟨x, y⟩ hx hy t ht
  refine ⟨?_, fun u hu => ?_⟩
  · have h6 := h3 (t, x.1) ⟨ht, hx.1⟩ x.2
    calc ‖(x.1, A (t, x.1) x.2) - x‖ = ‖A (t, x.1) x.2 - x.2‖ := by simp [Prod.norm_def]
      _ ≤ |M| * ‖x.2‖ + ‖x.2‖ := (norm_sub_le _ _).trans (by gcongr)
      _ ≤ (|M| + 3 * c + 1) * ‖x.2‖ := by nlinarith [mul_nonneg c.coe_nonneg (norm_nonneg x.2)]
  · have h6 := h4 (t, x.1) ⟨ht, hx.1⟩ x.2 (u, y.1) ⟨hu, hy.1⟩ y.2
    have h7 : ‖((t, x.1) : ℝ × ℝ) - (u, y.1)‖ ≤ |t - u| + ‖x - y‖ :=
      max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _) |>.trans
        (add_le_add le_rfl (norm_fst_le (x - y)))
    have h8 : ‖x.2 - y.2‖ ≤ ‖x - y‖ := norm_snd_le (x - y)
    have h9 : ‖x.1 - y.1‖ ≤ ‖x - y‖ := norm_fst_le (x - y)
    have h10 : ‖A (t, x.1) x.2 - A (u, y.1) y.2‖ ≤
        (|M| + 3 * c) * ‖x - y‖ + c * (|t - u| * ‖y.2‖) := by
      calc _ ≤ (|M| + 2 * c) * ‖x.2 - y.2‖ + c * ‖((t, x.1) : ℝ × ℝ) - (u, y.1)‖ * ‖y.2‖ := h6
        _ ≤ (|M| + 2 * c) * ‖x - y‖ + c * (|t - u| + ‖x - y‖) * ‖y.2‖ := by gcongr
        _ = (|M| + 2 * c) * ‖x - y‖ + c * (|t - u| * ‖y.2‖) + c * ‖x - y‖ * ‖y.2‖ := by ring
        _ ≤ (|M| + 2 * c) * ‖x - y‖ + c * (|t - u| * ‖y.2‖) + c * ‖x - y‖ * 1 := by
          gcongr
          exact hy.2.le
        _ = _ := by ring
    have h11 : 0 ≤ |t - u| * ‖y.2‖ := by positivity
    refine max_le (h9.trans ?_) (h10.trans ?_)
    · dsimp only
      nlinarith [mul_nonneg c.coe_nonneg (norm_nonneg (x - y)), abs_nonneg M, norm_nonneg (x - y),
        mul_nonneg c.coe_nonneg h11, mul_nonneg (abs_nonneg M) h11,
        mul_nonneg (abs_nonneg M) (norm_nonneg (x - y))]
    · dsimp only
      nlinarith [norm_nonneg (x - y), mul_nonneg c.coe_nonneg h11, mul_nonneg (abs_nonneg M) h11]

end FoamBifolds
