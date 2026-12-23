/-
Straight bands are cones over their legs near the spheres of a cut.
-/
import Canon.Lemmas.FurtherNotions.KirbyIsotopy.RadialGerms
import Canon.Lemmas.FurtherNotions.KirbyValue.Outer

/-!
# Straight bands near the spheres of a cut

The cores of a straight family of bands run radially near the spheres of the cut.  Hence with a
point they contain the whole radial segment through it, as far as it is near the sphere, and along
this segment the direction of the core and the side of its framing do not change.

## Main results

* `FurtherNotions.RelativeHandlebody.Region.IsFrame.unique`: a core has one velocity and one framing
  vector at a point.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsStraight.exists_zone`: the radial segments.
-/

open Set Function Metric Topology TopologicalSpace Skein Filter
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

namespace Region

variable {R : Region} {φ : AttachingMap} {e : Bool} {v : Space}

/-- Near a parameter a band is drawn by a smooth map to the ball of a foot. -/
theorem exists_smooth_ball_lift (hφ : φ ∈ R.feet) (hv : ‖v‖ < 2) {f : ℝ × ℝ → R.Front}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ f) {q : ℝ × ℝ} (h : φ e v ∈ R.trace {f q}) :
    ∃ κ : ℝ × ℝ → Space, κ q = v ∧
      ∀ᶠ z in 𝓝 q, ContDiffAt ℝ ∞ κ z ∧ φ e (κ z) ∈ R.trace {f z} := by
  obtain ⟨k, hk, hkf⟩ := exists_lift hf h
  obtain ⟨κ, h1, h2, h3⟩ := exists_ball_lift hφ e (mem_closedBall_zero_iff.2 hv.le)
    hkf.self_of_nhds.1 hk
  refine ⟨κ, h2, ?_⟩
  have h4 : ∀ᶠ z in 𝓝 q, ContinuousAt κ z := by
    filter_upwards [(h1.of_le (m := 1) (by simp)).eventually (by simp)] with z hz
    exact hz.continuousAt
  have h5 : ∀ᶠ z in 𝓝 q, ‖κ z‖ < 2 :=
    h1.continuousAt.norm.eventually_lt_const (show ‖κ q‖ < 2 by rwa [h2])
  filter_upwards [hkf, h3.eventually_nhds, h4, h5] with z hz hz3 hz4 hz5
  refine ⟨?_, by rw [hz3.self_of_nhds]; exact hz.2⟩
  obtain ⟨κ', h6, h7, h8⟩ := exists_ball_lift hφ e (mem_closedBall_zero_iff.2 hz5.le) hz.1
    hz3.self_of_nhds.symm
  refine h6.congr_of_eventuallyEq ?_
  filter_upwards [hz3, h8, hz4.norm.eventually_lt_const hz5,
    h6.continuousAt.norm.eventually_lt_const (show ‖κ' z‖ < 2 by rwa [h7])] with y h9 h10 h11 h12
  exact (R.isFeet.injective φ hφ φ hφ e e _ (mem_closedBall_zero_iff.2 h11.le) _
    (mem_closedBall_zero_iff.2 h12.le) (h9.trans h10.symm)).2.2

/-- A core has one velocity and one framing vector at a point. -/
theorem IsFrame.unique {n : ℕ} {g : Fin n → ℝ × ℝ → R.Front} (hg : IsBandGerm (𝓡 3) g)
    (hφ : φ ∈ R.feet) (hv : ‖v‖ < 2) {τ ν τ' ν' : Space} (h : R.IsFrame (φ e) g v τ ν)
    (h' : R.IsFrame (φ e) g v τ' ν') : τ = τ' ∧ ν = ν' := by
  obtain ⟨i, s, k, hk, hkg, hks, rfl, rfl⟩ := h
  obtain ⟨i', s', k', hk', hkg', hks', rfl, rfl⟩ := h'
  have h1 : g i (s, 0) = g i' (s', 0) := by
    have h2 := hkg.self_of_nhds
    have h3 := hkg'.self_of_nhds
    rw [hks] at h2
    rw [hks'] at h3
    exact h2.2.symm.trans h3.2
  obtain ⟨rfl, m, rfl⟩ := hg.2.2.2.1 _ _ _ _ h1
  have hadd : ContinuousAt (fun q : ℝ × ℝ => q + ((m : ℝ), 0)) (s, 0) := by fun_prop
  have e1 : ((s, 0) : ℝ × ℝ) + ((m : ℝ), 0) = (s + m, 0) := by simp
  have hk1 : ContinuousAt (fun q : ℝ × ℝ => k' (q + ((m : ℝ), 0))) (s, 0) := by
    refine ContinuousAt.comp (g := k') ?_ hadd
    rw [e1]
    exact hk'.continuousAt
  have hφc := (R.isFeet.contDiff φ hφ e).continuous
  have h2 : φ e ∘ k =ᶠ[𝓝 (s, 0)] φ e ∘ fun q => k' (q + ((m : ℝ), 0)) := by
    refine eventuallyEq_of_lift (p := φ e v) ?_ ?_ hkg ?_
    · have h := (hφc.continuousAt.comp hk.continuousAt).tendsto
      rwa [comp_apply, hks] at h
    · have h := (hφc.continuousAt.comp hk1).tendsto
      rwa [comp_apply, e1, hks'] at h
    · have h := hadd.tendsto
      rw [e1] at h
      filter_upwards [h.eventually hkg'] with q hq
      rwa [← apply_add_int_of_periodic (hg.2.1 i) m q.1 q.2, ← show q + ((m : ℝ), 0) =
        (q.1 + m, q.2) from Prod.ext rfl (add_zero _)]
  have h3 : k =ᶠ[𝓝 (s, 0)] fun q => k' (q + ((m : ℝ), 0)) := by
    filter_upwards [h2, hk.continuousAt.norm.eventually_lt_const (show ‖k (s, 0)‖ < 2 by rwa [hks]),
      hk1.norm.eventually_lt_const (show ‖k' ((s, 0) + ((m : ℝ), 0))‖ < 2 by rwa [e1, hks'])]
      with q h4 h5 h6
    exact (R.isFeet.injective φ hφ φ hφ e e _ (mem_closedBall_zero_iff.2 h5.le) _
      (mem_closedBall_zero_iff.2 h6.le) h4).2.2
  rw [h3.fderiv_eq, fderiv_comp_add_right, e1]
  exact ⟨rfl, rfl⟩

/-- The velocity of a core does not vanish. -/
theorem IsFrame.ne_zero {n : ℕ} {g : Fin n → ℝ × ℝ → R.Front} (hg : IsBandGerm (𝓡 3) g)
    (hφ : φ ∈ R.feet) {τ ν : Space} (h : R.IsFrame (φ e) g v τ ν) : τ ≠ 0 := by
  obtain ⟨i, s, k, hk, hkg, rfl, rfl, rfl⟩ := h
  intro h0
  have hφc := R.isFeet.contDiff φ hφ e
  have hinj := injective_fderiv_of_lift (hg.2.2.1 i s)
    ((hφc.differentiable (by simp) _).comp _ (hk.differentiableAt (by simp))) hkg
  have h1 : fderiv ℝ (φ e ∘ k) (s, 0) (1, 0) = 0 := by
    rw [fderiv_comp _ (hφc.differentiable (by simp) _) (hk.differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply, h0, map_zero]
  simpa using congrArg Prod.fst (hinj (h1.trans (map_zero _).symm))

end Region

namespace OneHandlebody

variable {s t : ℕ} {V : OneHandlebody s t}

/-- The slab is conical at the feet. -/
theorem apply_smul_mem_carrier {φ : AttachingMap} (hφ : φ ∈ V.region.feet) (e : Bool) {v : Space}
    {r : ℝ} (hr : 0 < r) (hv : ‖r • v‖ ≤ 2) (h : φ e v ∈ V.region.carrier) :
    φ e (r • v) ∈ V.region.carrier := by
  have hv' := mem_closedBall_zero_iff.2 hv
  rw [mem_region_carrier] at h ⊢
  obtain (hφ | hφ) | hφ := hφ
  · have h1 := abs_le.1 (abs_sub_le_of_mem_standardFeet hφ e hv')
    obtain ⟨i, -, rfl⟩ := hφ
    rw [standardFoot_apply_two] at h h1 ⊢
    have h2 : 0 < (r • v) 2 := mul_pos hr (show 0 < v 2 by linarith [h.1])
    exact ⟨by linarith, by linarith [V.one_le_height]⟩
  · exact V.mem_slab φ hφ _ _ hv'
  · have h1 := abs_le.1 (abs_sub_le_of_mem_standardFeet hφ e hv')
    obtain ⟨i, -, rfl⟩ := hφ
    rw [standardFoot_apply_two] at h h1 ⊢
    have h2 : (r • v) 2 < 0 := mul_neg_of_pos_of_neg hr (show v 2 < 0 by linarith [h.2])
    exact ⟨by linarith [V.one_le_height], by linarith⟩

variable {ρ : AttachingMap → Bool → ℝ} {n : ℕ} {g : Fin n → ℝ × ℝ → V.region.Front}

/-- The spheres near the spheres of the cut lie in the collars of the feet, and the cores cross them
radially. -/
theorem IsStraight.exists_radial_shell (hg : V.IsStraight ρ g) : ∃ δ > 0, ∀ φ ∈ V.region.feet, ∀ e,
    (∀ x, |x - ρ φ e| < δ → x ∈ Ioo (1 / 2 : ℝ) 2) ∧
      ∀ v τ ν, |‖v‖ - ρ φ e| < δ → V.region.IsFrame (φ e) g v τ ν →
        v 1 = 0 ∧ |v 0| < |v 2| ∧ (∃ a : ℝ, τ = a • v) ∧
          ∃ b > (0 : ℝ), ∃ a : ℝ, ν = a • v - EuclideanSpace.single 1 b := by
  obtain ⟨δ, hδ, h⟩ := hg.exists_radial
  have h1 : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ φ ∈ V.region.feet, ∀ e x, |x - ρ φ e| < η →
      x ∈ Ioo (1 / 2 : ℝ) 2 := by
    refine (V.region.isFeet.finite.eventually_all).2 fun φ hφ => eventually_all.2 fun e => ?_
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isOpen_Ioo _ (hg.isCut.mem φ hφ e)
    filter_upwards [Ioo_mem_nhdsGT hε] with η hη x hx
    exact hb (mem_ball.2 (hx.trans hη.2))
  obtain ⟨η, h2, h3⟩ := (h1.and (Ioo_mem_nhdsGT hδ)).exists
  exact ⟨η, h3.1, fun φ hφ e => ⟨h2 φ hφ e, fun v τ ν hv => h φ hφ e v τ ν (hv.trans h3.2)⟩⟩

/-- A core that runs radially contains a radial segment. -/
theorem eventually_isFrame_smul (hg : IsBandGerm (𝓡 3) g) {φ : AttachingMap}
    (hφ : φ ∈ V.region.feet) {e : Bool} {U : Set Space} (hU : IsOpen U) (hU2 : ∀ v ∈ U, ‖v‖ < 2)
    (h : ∀ v ∈ U, ∀ τ ν, V.region.IsFrame (φ e) g v τ ν →
      v 1 = 0 ∧ |v 0| < |v 2| ∧ ∃ a : ℝ, τ = a • v)
    {w ν : Space} (hw : w ∈ U) {x σ : ℝ} (hx : 0 < σ * x)
    (hf : V.region.IsFrame (φ e) g w (x • w) ν) :
    ∀ᶠ r in 𝓝 (1 : ℝ), ∃ y ν', 0 < σ * y ∧ V.region.IsFrame (φ e) g (r • w) (y • w) ν' := by
  obtain ⟨i, s, k, hk, hkg, hks, hτ, hν⟩ := id hf
  obtain ⟨κ, hκ, hκg⟩ := Region.exists_smooth_ball_lift hφ (hU2 w hw) (hg.1 i) (q := (s, 0))
    (hks ▸ hkg.self_of_nhds)
  have hc := hκg.self_of_nhds.1
  have hx0 : x ≠ 0 := fun h => by simp [h] at hx
  have hxκ : fderiv ℝ κ (s, 0) (1, 0) = x • w := (hf.unique hg hφ (hU2 w hw)
    ⟨i, s, κ, hc, hκg.mono fun _ h => h.2, hκ, rfl, rfl⟩).1.symm
  have hline : Tendsto (fun y : ℝ => (y, (0 : ℝ))) (𝓝 s) (𝓝 (s, 0)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hcoord : ∀ y, DifferentiableAt ℝ κ (y, 0) → ∀ j : Fin 3,
      HasDerivAt (fun y => κ (y, 0) j) (fderiv ℝ κ (y, 0) (1, 0) j) y := fun y hy j =>
    (EuclideanSpace.proj j : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt y <|
      HasFDerivAt.comp_hasDerivAt (f := fun y : ℝ => ((y, 0) : ℝ × ℝ)) y hy.hasFDerivAt
        ((hasDerivAt_id y).prodMk (hasDerivAt_const y 0))
  have h1 : ∀ᶠ y in 𝓝 s, DifferentiableAt ℝ κ (y, 0) ∧ V.region.IsFrame (φ e) g (κ (y, 0))
      (fderiv ℝ κ (y, 0) (1, 0)) (fderiv ℝ κ (y, 0) (0, 1)) ∧ κ (y, 0) ∈ U := by
    filter_upwards [hline.eventually hκg.eventually_nhds,
      hline.eventually (hc.continuousAt.eventually_mem (hU.mem_nhds (by rwa [hκ])))] with y h2 h3
    exact ⟨h2.self_of_nhds.1.differentiableAt (by simp), ⟨i, y, κ, h2.self_of_nhds.1,
      h2.mono fun _ h => h.2, rfl, rfl, rfl⟩, h3⟩
  have hw2 : w 2 ≠ 0 := fun h2 => by
    have := (h w hw _ _ hf).2.1
    rw [h2, abs_zero] at this
    exact (abs_nonneg _).not_gt this
  -- the direction is constant
  obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have h3 : ∀ y ∈ ball s η, κ (y, 0) = (κ (y, 0) 2 / w 2) • w := by
    have hne : ∀ y ∈ ball s η, κ (y, 0) 2 ≠ 0 := fun y hy h3 => by
      have := (h _ (h2 y hy).2.2 _ _ (h2 y hy).2.1).2.1
      rw [h3, abs_zero] at this
      exact (abs_nonneg _).not_gt this
    have hd : ∀ y ∈ ball s η, HasDerivAt (fun y => κ (y, 0) 0 / κ (y, 0) 2) 0 y := fun y hy => by
      obtain ⟨h4, h5, h6⟩ := h2 y hy
      obtain ⟨a, ha⟩ := (h _ h6 _ _ h5).2.2
      refine ((hcoord y h4 0).div (hcoord y h4 2) (hne y hy)).congr_deriv ?_
      rw [ha]
      show (a * κ (y, 0) 0 * κ (y, 0) 2 - κ (y, 0) 0 * (a * κ (y, 0) 2)) / _ = 0
      rw [div_eq_zero_iff]
      left
      ring
    intro y hy
    have h4 : κ (y, 0) 0 / κ (y, 0) 2 = κ (s, 0) 0 / κ (s, 0) 2 :=
      isOpen_ball.is_const_of_deriv_eq_zero (convex_ball s η).isPreconnected
        (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
        (fun y hy => (hd y hy).deriv) hy (mem_ball_self hη)
    rw [hκ] at h4
    ext j
    fin_cases j
    · show κ (y, 0) 0 = κ (y, 0) 2 / w 2 * w 0
      have := hne y hy
      field_simp at h4 ⊢
      linarith
    · show κ (y, 0) 1 = κ (y, 0) 2 / w 2 * w 1
      rw [(h _ (h2 y hy).2.2 _ _ (h2 y hy).2.1).1, (h w hw _ _ hf).1, mul_zero]
    · show κ (y, 0) 2 = κ (y, 0) 2 / w 2 * w 2
      rw [div_mul_cancel₀ _ hw2]
  -- the core runs through all radii near that of `w`
  have h4 : ContDiffAt ℝ ∞ (fun y : ℝ => κ (y, 0) 2 / w 2) s :=
    (contDiffAt_euclidean.1 (ContDiffAt.comp (f := fun y : ℝ => ((y, 0) : ℝ × ℝ)) s hc
      (contDiffAt_id.prodMk contDiffAt_const)) 2).div_const _
  have hx2 : fderiv ℝ κ (s, 0) (1, 0) 2 / w 2 = x := by
    rw [hxκ]
    exact mul_div_cancel_right₀ x hw2
  have h5 : HasStrictDerivAt (fun y : ℝ => κ (y, 0) 2 / w 2) x s :=
    h4.hasStrictDerivAt'
      (((hcoord s (hc.differentiableAt (by simp)) 2).div_const _).congr_deriv hx2) (by simp)
  have h6 : ∀ᶠ y in 𝓝 s, 0 < σ * (fderiv ℝ κ (y, 0) (1, 0) 2 / w 2) := by
    have h7 : ContinuousAt (fun q => fderiv ℝ κ q (1, 0)) (s, 0) :=
      (hc.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const
    have h8 : Tendsto (fun y : ℝ => σ * (fderiv ℝ κ (y, 0) (1, 0) 2 / w 2)) (𝓝 s)
        (𝓝 (σ * (fderiv ℝ κ (s, 0) (1, 0) 2 / w 2))) :=
      (((EuclideanSpace.proj 2 : Space →L[ℝ] ℝ).continuous.continuousAt.tendsto.comp
        (h7.tendsto.comp hline)).div_const _).const_mul σ
    exact h8.eventually_const_lt (by rwa [hx2])
  have h7 := h5.map_nhds_eq hx0
  rw [hκ, div_self hw2] at h7
  rw [← h7, eventually_map]
  filter_upwards [ball_mem_nhds s hη, h6] with y hy h8
  obtain ⟨-, h9, h10⟩ := h2 y hy
  obtain ⟨a, ha⟩ := (h _ h10 _ _ h9).2.2
  have h11 : (fderiv ℝ κ (y, 0) (1, 0) 2 / w 2) • w = fderiv ℝ κ (y, 0) (1, 0) := by
    rw [ha]
    nth_rw 2 [h3 y hy]
    rw [smul_smul]
    congr 1
    exact mul_div_assoc _ _ _
  exact ⟨_, _, h8, by rwa [← h3 y hy, h11]⟩

/-- **The radial segments.**  Near the spheres of the cut the cores contain with a point the radial
segment through it, and the side of the framing vectors does not change along it. -/
theorem IsStraight.exists_zone (hg : V.IsStraight ρ g) : ∃ δ > 0, ∀ φ ∈ V.region.feet, ∀ e,
    (∀ x, |x - ρ φ e| < δ → x ∈ Ioo (1 / 2 : ℝ) 2) ∧
      ∀ v τ ν, |‖v‖ - ρ φ e| < δ → V.region.IsFrame (φ e) g v τ ν →
        (v 1 = 0 ∧ |v 0| < |v 2| ∧ (∃ a : ℝ, a ≠ 0 ∧ τ = a • v) ∧
          ∃ b > (0 : ℝ), ∃ a : ℝ, ν = a • v - EuclideanSpace.single 1 b) ∧
        ∀ r > (0 : ℝ), |‖r • v‖ - ρ φ e| < δ → ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ k : ℝ,
          V.region.IsFrame (φ e) g (r • v) (x • τ) (y • ν + k • τ) := by
  obtain ⟨δ, hδ, h⟩ := hg.exists_radial_shell
  refine ⟨δ, hδ, fun φ hφ e => ⟨(h φ hφ e).1, fun v τ ν hv hf => ?_⟩⟩
  obtain ⟨h1, h2, ⟨a, rfl⟩, b, hb, b', rfl⟩ := (h φ hφ e).2 v τ ν hv hf
  have ha : a ≠ 0 := fun h0 => hf.ne_zero hg.isBandGerm hφ (by rw [h0, zero_smul])
  refine ⟨⟨h1, h2, ⟨a, ha, rfl⟩, b, hb, b', rfl⟩, fun r hr hrv => ?_⟩
  have hv0 : v ≠ 0 := fun h0 => by simp [h0] at h2
  have hshell : ∀ {r : ℝ}, |‖r • v‖ - ρ φ e| < δ → r • v ∈ shell := fun {r} hr => (h φ hφ e).1 _ hr
  obtain ⟨x₀⟩ : Nonempty V.region.Front := inferInstance
  set J : Set ℝ := {r | 0 < r ∧ |‖r • v‖ - ρ φ e| < δ} with hJ
  have hJo : IsOpen J := (isOpen_lt continuous_const continuous_id).inter
    (isOpen_lt (((continuous_id.smul continuous_const).norm.sub continuous_const).abs)
      continuous_const)
  have hJc : IsPreconnected J := by
    refine OrdConnected.isPreconnected ⟨fun r₁ h₁ r₂ h₂ r hr => ?_⟩
    have h0 := h₁.1.trans_le hr.1
    have h3 := abs_lt.1 h₁.2
    have h4 := abs_lt.1 h₂.2
    rw [norm_smul, Real.norm_of_nonneg h₁.1.le] at h3
    rw [norm_smul, Real.norm_of_nonneg h₂.1.le] at h4
    have h5 := mul_le_mul_of_nonneg_right hr.1 (norm_nonneg v)
    have h6 := mul_le_mul_of_nonneg_right hr.2 (norm_nonneg v)
    refine ⟨h0, abs_lt.2 ?_⟩
    rw [norm_smul, Real.norm_of_nonneg h0.le]
    exact ⟨by linarith, by linarith⟩
  have hJout : ∀ r ∈ J, φ e (r • v) ∈ V.region.outside := fun r hr => by
    obtain ⟨i, s, k, -, hkg, rfl, -⟩ := hf
    exact apply_mem_outside hφ (hshell hr.2) (apply_smul_mem_carrier hφ e hr.1
      (mem_closedBall_zero_iff.1 (mem_closedBall_of_mem_shell (hshell hr.2)))
      hkg.self_of_nhds.1.1)
  set U : ℝ → Set ℝ := fun σ => {r | r ∈ J ∧ ∃ x ν', 0 < σ * x ∧
    V.region.IsFrame (φ e) g (r • v) (x • v) ν'} with hU
  have hUo : ∀ σ, IsOpen (U σ) := fun σ => by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro r₀ ⟨hr₀, x, ν', hx, hf'⟩
    have h3 := eventually_isFrame_smul hg.isBandGerm hφ
      (U := {w | |‖w‖ - ρ φ e| < δ}) (isOpen_lt (by fun_prop) continuous_const)
      (fun w hw => ((h φ hφ e).1 _ hw).2) (fun w hw τ ν hf => by
        obtain ⟨h4, h5, h6, -⟩ := (h φ hφ e).2 w τ ν hw hf
        exact ⟨h4, h5, h6⟩) hr₀.2 (x := x / r₀) (σ := σ)
      (by rw [← mul_div_assoc]; exact div_pos hx hr₀.1)
      (by rwa [smul_smul, div_mul_cancel₀ _ hr₀.1.ne'])
    have h4 : Tendsto (fun r => r / r₀) (𝓝 r₀) (𝓝 1) := by
      have := (continuous_id.div_const r₀).tendsto r₀
      rwa [id, div_self hr₀.1.ne'] at this
    filter_upwards [h4.eventually h3, hJo.mem_nhds hr₀] with r ⟨y, ν', h5, h6⟩ h7
    refine ⟨h7, y * r₀, ν', ?_, ?_⟩
    · rw [← mul_assoc]
      exact mul_pos h5 hr₀.1
    · rwa [smul_smul, smul_smul, div_mul_cancel₀ _ hr₀.1.ne'] at h6
  set K : Set V.region.Front := ⋃ i, (fun s : ℝ => g i (s, 0)) '' Icc 0 1 with hK
  have hKc : IsClosed K := (isCompact_iUnion fun i => isCompact_Icc.image
    ((hg.isBandGerm.1 i).continuous.comp (by fun_prop))).isClosed
  set W : Set ℝ := J ∩ (fun r : ℝ => V.region.point x₀ (φ e (r • v))) ⁻¹' Kᶜ with hW
  have hWo : IsOpen W := by
    refine ContinuousOn.isOpen_inter_preimage (fun r hr => ContinuousAt.continuousWithinAt ?_) hJo
      hKc.isOpen_compl
    exact (Region.contMDiffAt_point (hJout r hr)).continuousAt.comp
      (f := fun r : ℝ => φ e (r • v)) ((V.region.isFeet.contDiff φ hφ e).continuous.comp
        (continuous_id.smul continuous_const)).continuousAt
  have hdisj : Disjoint (U a) (U (-a) ∪ W) := by
    refine disjoint_left.2 ?_
    rintro r ⟨hr, x, ν', hx, hf'⟩ (⟨-, y, ν'', hy, hf''⟩ | hW)
    · have h3 := (hf'.unique hg.isBandGerm hφ (hshell hr.2).2 hf'').1
      have h4 := smul_left_injective ℝ hv0 h3
      subst h4
      linarith
    · obtain ⟨i, s, hs, k, -, hkg, h3, -⟩ := hf'.exists_mem_Icc hg.isBandGerm.2.1
      have h4 := hkg.self_of_nhds
      rw [h3] at h4
      exact hW.2 (mem_iUnion.2 ⟨i, s, hs, h4.2.symm.trans (Region.point_of_mem h4.1).symm⟩)
  have hsub : J ⊆ U a ∪ (U (-a) ∪ W) := fun r hr => by
    by_cases hK' : V.region.point x₀ (φ e (r • v)) ∈ K
    · obtain ⟨i, s, -, h3⟩ := mem_iUnion.1 hK'
      have h4 : φ e (r • v) ∈ V.region.trace {g i (s, 0)} :=
        (Region.mem_trace_iff_point (x₀ := x₀) (hJout r hr)).2 h3.symm
      obtain ⟨κ, h5, h6⟩ := Region.exists_smooth_ball_lift hφ (hshell hr.2).2
        (hg.isBandGerm.1 i) h4
      have h7 : V.region.IsFrame (φ e) g (r • v) (fderiv ℝ κ (s, 0) (1, 0))
          (fderiv ℝ κ (s, 0) (0, 1)) :=
        ⟨i, s, κ, h6.self_of_nhds.1, h6.mono fun _ h => h.2, h5, rfl, rfl⟩
      obtain ⟨a', ha'⟩ := ((h φ hφ e).2 _ _ _ hr.2 h7).2.2.1
      have ha0 : a' ≠ 0 := fun h0 =>
        h7.ne_zero hg.isBandGerm hφ (by rw [ha', h0, zero_smul])
      rw [ha', smul_smul] at h7
      rcases lt_or_gt_of_ne (mul_ne_zero ha (mul_ne_zero ha0 hr.1.ne')) with h8 | h8
      · exact Or.inr (Or.inl ⟨hr, _, _, by rw [neg_mul]; exact neg_pos.2 h8, h7⟩)
      · exact Or.inl ⟨hr, _, _, h8, h7⟩
    · exact Or.inr (Or.inr ⟨hr, hK'⟩)
  obtain ⟨x, ν', hx, hf'⟩ : ∃ x ν', 0 < a * x ∧ V.region.IsFrame (φ e) g (r • v) (x • v) ν' :=
    (hJc.subset_left_of_subset_union (hUo a) ((hUo (-a)).union hWo) hdisj hsub
      ⟨1, ⟨one_pos, by rwa [one_smul]⟩, ⟨one_pos, by rwa [one_smul]⟩, a, _, mul_self_pos.2 ha,
        by rwa [one_smul]⟩ ⟨hr, hrv⟩).2
  obtain ⟨-, -, -, c, hc, c', rfl⟩ := (h φ hφ e).2 _ _ _ hrv hf'
  refine ⟨x / a, by rw [← mul_div_mul_left _ _ ha]; exact div_pos hx (mul_self_pos.2 ha), c / b,
    div_pos hc hb, (c' * r - c / b * b') / a, ?_⟩
  convert hf' using 1
  · rw [smul_smul, div_mul_cancel₀ _ ha]
  · rw [smul_sub, smul_smul, smul_smul, smul_smul, div_mul_cancel₀ _ ha, sub_smul]
    have e1 : (c / b) • (EuclideanSpace.single 1 b : Space) = EuclideanSpace.single 1 c := by
      ext j
      fin_cases j <;> simp [hb.ne']
    rw [e1]
    abel

end OneHandlebody

end FurtherNotions.RelativeHandlebody

end
