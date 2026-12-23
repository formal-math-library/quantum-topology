/-
Perturbations with prescribed effect on a closed orbit.
-/
import Canon.Lemmas.GaugeAnalysis.ReebGeneric.Chart
import Canon.Lemmas.GaugeAnalysis.ReebGeneric.Variation
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Functions concentrated at one passage of a closed orbit

Along an orbit with least period `T`, a function supported near the point half way round has, as
its integral over the orbits starting near `z`, any power of any first-order datum of the
transverse coordinate.

## Main results

* `GaugeAnalysis.ReebGeneric.ContactModel.exists_integrand`.
* `GaugeAnalysis.ReebGeneric.ContactModel.exists_shift`: directions moving the return point.
* `GaugeAnalysis.ReebGeneric.ContactModel.exists_shear`: directions changing only the linearisation.
-/

open Set Filter Topology MeasureTheory Function
open scoped ContDiff InnerProductSpace

noncomputable section

namespace GaugeAnalysis.ReebGeneric.ContactModel

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (C : ContactModel E) (G : SmoothFun E) {z : E} {T : ℝ}

/-- A transverse function near a periodic point and, for each exponent, a function whose orbit
integrals are its powers. -/
theorem exists_integrand (hz : z ∈ C.carrier) (hT : 0 < T)
    (hmin : ∀ s ∈ Ioo 0 T, C.flow G s z ≠ z) (η : E →L[ℝ] ℝ)
    (hη : η (C.field G z) = 0) :
    ∃ g : E → ℝ, g z = 0 ∧ (∀ v, C.Tangent z v → fderiv ℝ g z v = η v) ∧
      (∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ g y) ∧
      (∀ᶠ q in 𝓝 (z, (0 : ℝ)), q.1 ∈ C.carrier → g (C.flow G q.2 q.1) = g q.1) ∧
      ∀ j : ℕ, ∃ K : SmoothFun E, ∀ᶠ y in 𝓝 z, y ∈ C.carrier →
        C.orbitIntegral G K T y = g y ^ j := by
  set z₁ := C.flow G (T / 2) z
  have hz₁ : z₁ ∈ C.carrier := C.flow_mem G hz _
  obtain ⟨τ, w, hτ0, hw0, hsm, hbox, hwd⟩ := C.exists_flowBox G hz₁
  -- the functional at the half way point
  set D := C.flowDeriv G (-(T / 2)) z₁
  set ℓ : E →L[ℝ] ℝ := η.comp D
  have hhalf : C.flow G (-(T / 2)) z₁ = z := C.flow_neg_flow G _ _
  have hlim : Tendsto (C.flow G (T / 2)) (𝓝 z) (𝓝 z₁) :=
    (C.contDiff_flow_time G _).continuous.tendsto z
  have hℓW : ℓ (C.field G z₁) = 0 := by
    simp [ℓ, D, C.flowDeriv_field, hhalf, hη]
  refine ⟨fun y => ℓ (w (C.flow G (T / 2) y)), by simp [z₁, hw0], ?_, ?_, ?_, fun j => ?_⟩
  · intro v hv
    have hv₁ : C.Tangent z₁ (C.flowDeriv G (T / 2) z v) := C.tangent_flow G hz hv _
    have hwc : HasFDerivAt w (fderiv ℝ w z₁) z₁ :=
      (hsm.self_of_nhds.2.differentiableAt (by simp)).hasFDerivAt
    have h : HasFDerivAt (fun y => ℓ (w (C.flow G (T / 2) y)))
        (ℓ.comp ((fderiv ℝ w z₁).comp (C.flowDeriv G (T / 2) z))) z :=
      ℓ.hasFDerivAt.comp z (hwc.comp z (C.hasFDerivAt_flow G _ z))
    rw [h.fderiv]
    show ℓ (fderiv ℝ w z₁ (C.flowDeriv G (T / 2) z v)) = η v
    rw [hwd _ hv₁, C.horizontal_apply, show C.P z₁ (C.flowDeriv G (T / 2) z v) = _ from hv₁,
      map_sub, map_smul,
      hℓW, smul_zero, sub_zero]
    show η (C.flowDeriv G (-(T / 2)) (C.flow G (T / 2) z) (C.flowDeriv G (T / 2) z v)) = η v
    rw [C.flowDeriv_neg_apply]
  · filter_upwards [hlim.eventually hsm] with y hy
    exact ℓ.contDiff.contDiffAt.comp y (hy.2.comp y (C.contDiff_flow_time G _).contDiffAt)
  · have h : Tendsto (fun q : E × ℝ => (C.flow G (T / 2) q.1, q.2)) (𝓝 (z, 0)) (𝓝 (z₁, 0)) :=
      (hlim.comp (continuousAt_fst (p := (z, (0 : ℝ))))).prodMk_nhds continuousAt_snd
    filter_upwards [h.eventually hbox] with q hq hqS
    have e : C.flow G (T / 2) (C.flow G q.2 q.1) = C.flow G q.2 (C.flow G (T / 2) q.1) := by
      rw [← C.flow_add, ← C.flow_add, add_comm]
    simp only [e, (hq (C.flow_mem G hqS _)).2]
  -- the integrand
  obtain ⟨U₀, δ, hU₀, hz₁U, hδ, hsm', hbox'⟩ : ∃ (U : Set E) (δ : ℝ), IsOpen U ∧ z₁ ∈ U ∧ 0 < δ ∧
      (∀ y ∈ U, ContDiffAt ℝ ∞ τ y ∧ ContDiffAt ℝ ∞ w y) ∧
      ∀ y ∈ U, y ∈ C.carrier → ∀ s : ℝ, |s| < δ →
        τ (C.flow G s y) = τ y + s ∧ w (C.flow G s y) = w y := by
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hbox
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hB
    obtain ⟨U, hUsub, hU, hz₁U⟩ := mem_nhds_iff.1 (Filter.inter_mem hA hsm)
    exact ⟨U, δ, hU, hz₁U, hδ, fun y hy => (hUsub hy).2, fun y hy hyS s hs =>
      hAB (mk_mem_prod (hUsub hy).1 (hball (by simpa [Real.dist_eq] using hs))) hyS⟩
  let J : Set ℝ := {s | |s| ≤ T / 2 ∧ δ ≤ |s|}
  have hJ : IsCompact J :=
    (isCompact_Icc (a := -(T / 2)) (b := T / 2)).of_isClosed_subset
      ((isClosed_le continuous_abs continuous_const).inter
        (isClosed_le continuous_const continuous_abs))
      fun s hs => abs_le.1 hs.1
  have hflowJ : Continuous fun q : E × ℝ => C.flow G q.2 q.1 :=
    (C.contDiff_flow G).continuous.comp (continuous_snd.prodMk continuous_fst)
  let A : Set E := (fun s => C.flow G s z₁) '' J
  have hA : IsCompact A := hJ.image (C.continuous_flow_orbit G z₁)
  have hz₁A : z₁ ∉ A := by
    rintro ⟨s, ⟨hs1, hs2⟩, hs3⟩
    simp only [z₁, ← C.flow_add] at hs3
    have hs : C.flow G |s| z = z := by
      have h : s ∈ C.periods G z := by
        show C.flow G s z = z
        have h2 := congrArg (C.flow G (-(T / 2))) hs3
        rwa [← C.flow_add, ← C.flow_add, neg_add_cancel_comm_assoc, neg_add_cancel,
          C.flow_zero] at h2
      rcases abs_choice s with e | e
      · rw [e]; exact h
      · rw [e]; exact (C.periods G z).neg_mem h
    exact hmin |s| ⟨hδ.trans_le hs2, by linarith⟩ hs
  let U₁ : Set E := U₀ ∩ Aᶜ
  have hU₁ : IsOpen U₁ := hU₀.inter hA.isClosed.isOpen_compl
  obtain ⟨χ, hχ, hχc, hχU, hχ1⟩ :=
    exists_cutoff (isCompact_singleton (x := z₁)) hU₁ (singleton_subset_iff.2 ⟨hz₁U, hz₁A⟩)
  obtain ⟨r, hr, hr1⟩ : ∃ r > 0, ∀ q : E × ℝ, dist q (z₁, (0 : ℝ)) < r →
      χ (C.flow G q.2 q.1) = 1 ∧ q.1 ∈ U₀ := by
    have ht : Tendsto (fun q : E × ℝ => C.flow G q.2 q.1) (𝓝 (z₁, 0)) (𝓝 z₁) := by
      simpa [C.flow_zero] using hflowJ.tendsto (z₁, (0 : ℝ))
    exact Metric.eventually_nhds_iff.1
      ((ht.eventually (hχ1 z₁ rfl)).and (continuousAt_fst.eventually_mem (hU₀.mem_nhds hz₁U)))
  -- the time profile
  let ε : ℝ := min (min (δ / 4) (T / 8)) (r / 4)
  have hε : 0 < ε := by simp only [ε, lt_min_iff]; exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  have hεδ : ε ≤ δ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hεT : ε ≤ T / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hεr : ε ≤ r / 4 := min_le_right _ _
  let b : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  let ρ : ℝ → ℝ := b.normed volume
  have hρ : ContDiff ℝ ∞ ρ := b.contDiff_normed
  have hρsupp : ∀ s, ε ≤ |s| → ρ s = 0 := fun s hs => by
    have h := b.support_normed_eq (μ := (volume : Measure ℝ))
    by_contra hne
    have : s ∈ Function.support ρ := hne
    rw [h, Metric.mem_ball, Real.dist_eq, sub_zero] at this
    exact absurd this (not_lt.2 hs)
  let K₀ : E → ℝ := fun y => χ y * (ρ (τ y) * ℓ (w y) ^ j)
  have hK₀ : ContDiff ℝ ∞ K₀ := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y ∈ tsupport χ
    · obtain ⟨h1, h2⟩ := hsm' y (hχU hy).1
      exact hχ.contDiffAt.mul ((hρ.contDiffAt.comp y h1).mul
        ((ℓ.contDiff.contDiffAt.comp y h2).pow j))
    · refine ContDiffAt.congr_of_eventuallyEq (f := fun _ => (0 : ℝ)) contDiffAt_const ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy] with x hx
      simp [K₀, hx]
  refine ⟨⟨K₀, hK₀⟩, ?_⟩
  have hoff : ∀ᶠ y in 𝓝 z₁, ∀ s ∈ J, C.flow G s y ∉ tsupport χ := by
    refine hJ.eventually_forall_of_forall_eventually fun s hs => ?_
    exact hflowJ.continuousAt.preimage_mem_nhds
      ((isClosed_tsupport χ).isOpen_compl.mem_nhds fun h => (hχU h).2 ⟨s, hs, rfl⟩)
  have hτc : ∀ᶠ y in 𝓝 z₁, |τ y| < ε := by
    have h := hsm.self_of_nhds.1.continuousAt.abs
    exact h.eventually_lt continuousAt_const (by simpa [hτ0] using hε)
  filter_upwards [hlim.eventually (hoff.and (hτc.and ((Metric.ball_mem_nhds z₁ hr : Metric.ball z₁ r
    ∈ 𝓝 z₁))))] with y ⟨hy1, hy2, hy3⟩ hyS
  set y₁ := C.flow G (T / 2) y
  have hy₁U : y₁ ∈ U₀ := (hr1 (y₁, 0) (by
    rw [dist_prod_same_right]; exact hy3)).2
  have hint : ∀ u ∈ Icc (0 : ℝ) T,
      K₀ (C.flow G u y) = ρ (τ y₁ + (u - T / 2)) * ℓ (w y₁) ^ j := by
    intro u hu
    have e : C.flow G u y = C.flow G (u - T / 2) y₁ := by
      rw [← C.flow_add, sub_add_cancel]
    rw [e]
    set s := u - T / 2
    have hs : |s| ≤ T / 2 := abs_le.2 ⟨by simp only [s]; linarith [hu.1],
      by simp only [s]; linarith [hu.2]⟩
    rcases lt_or_ge |s| δ with hsδ | hsδ
    · obtain ⟨h1, h2⟩ := hbox' y₁ hy₁U (C.flow_mem G hyS _) s hsδ
      simp only [K₀, h1, h2]
      by_cases hρ0 : ρ (τ y₁ + s) = 0
      · simp [hρ0]
      · have hτs : |τ y₁ + s| < ε := not_le.1 fun h => hρ0 (hρsupp _ h)
        have hs2 : |s| < 2 * ε := by
          rw [abs_lt] at hτs hy2 ⊢
          constructor <;> linarith [hτs.1, hτs.2, hy2.1, hy2.2]
        have hχs : χ (C.flow G s y₁) = 1 := (hr1 (y₁, s) (by
          rw [Prod.dist_eq]
          exact max_lt hy3 (by rw [Real.dist_eq, sub_zero]; linarith))).1
        rw [hχs, one_mul]
    · have h0 : χ (C.flow G s y₁) = 0 := image_eq_zero_of_notMem_tsupport (hy1 s ⟨hs, hsδ⟩)
      have h1 : ρ (τ y₁ + s) = 0 := by
        refine hρsupp _ ?_
        have h2 := abs_sub_abs_le_abs_sub s (-τ y₁)
        rw [sub_neg_eq_add, abs_neg, add_comm s] at h2
        linarith
      simp [K₀, h0, h1]
  rw [C.orbitIntegral_eq]
  show ∫ u in (0 : ℝ)..T, K₀ (C.flow G u y) = ℓ (w y₁) ^ j
  rw [intervalIntegral.integral_congr (g := fun u => ρ (τ y₁ + (u - T / 2)) * ℓ (w y₁) ^ j)
    (fun u hu => hint u (by rwa [uIcc_of_le hT.le] at hu)), intervalIntegral.integral_mul_const]
  suffices ∫ u in (0 : ℝ)..T, ρ (τ y₁ + (u - T / 2)) = 1 by rw [this, one_mul]
  have e : ∀ u : ℝ, τ y₁ + (u - T / 2) = u + (τ y₁ - T / 2) := fun u => by ring
  simp only [e]
  rw [intervalIntegral.integral_comp_add_right,
    intervalIntegral.integral_eq_integral_of_support_subset]
  · exact b.integral_normed
  · intro s hs
    have h : |s| < ε := not_le.1 fun h => hs (hρsupp s h)
    rw [abs_lt] at h hy2
    exact ⟨by linarith [h.1, hy2.2], by linarith [h.2, hy2.1]⟩

/-- The orbit integral after the retraction agrees with the prescribed function. -/
theorem eventuallyEq_orbitIntegral_proj (hz : z ∈ C.carrier) {K : E → ℝ} {h : E → ℝ}
    (hK : ∀ᶠ y in 𝓝 z, y ∈ C.carrier → C.orbitIntegral G K T y = h y) :
    C.orbitIntegral G K T ∘ C.proj =ᶠ[𝓝 z] h ∘ C.proj := by
  have hc : Tendsto C.proj (𝓝 z) (𝓝 z) := by
    simpa [C.proj_eq z hz] using C.contDiff_proj.continuous.tendsto z
  filter_upwards [hc.eventually hK, C.mem_nhd_nhds hz] with y hy hyn
  exact hy (C.proj_mem y hyn)

/-- A direction which moves the return point by a given horizontal vector. -/
theorem exists_shift (hz : z ∈ C.carrier) (hT : 0 < T)
    (hmin : ∀ s ∈ Ioo 0 T, C.flow G s z ≠ z) {x : E} (hx : C.Tangent z x)
    (hx0 : C.scaled G z x = 0) :
    ∃ K : SmoothFun E, C.variation G (C.orbitIntegral G K T) z = x := by
  set η : E →L[ℝ] ℝ :=
    (fderiv ℝ (C.scaled G) z x - (fderiv ℝ (C.scaled G) z).flip x).comp (C.P z)
  have hη : ∀ v, η v = formDeriv (C.scaled G) z x (C.P z v) := fun v => by simp [η, formDeriv]
  have hηW : η (C.field G z) = 0 := by
    rw [hη, show C.P z (C.field G z) = C.field G z from C.tangent_field G hz, formDeriv_swap,
      C.formDeriv_scaled_field G.smooth hz hx, neg_zero]
  obtain ⟨g, hg0, hgd, hgs, -, hK⟩ := C.exists_integrand G hz hT hmin η hηW
  obtain ⟨K, hK⟩ := hK 1
  have hO : ContDiff ℝ ∞ (C.orbitIntegral G K T) :=
    (C.contDiff_orbitIntegral G K.smooth).comp (contDiff_const.prodMk contDiff_id)
  have he := C.eventuallyEq_orbitIntegral_proj G hz hK
  simp only [pow_one] at he
  have hval : C.orbitIntegral G K T z = 0 := by
    have := he.self_of_nhds
    simpa [C.proj_eq z hz, hg0] using this
  have hder : ∀ v, C.Tangent z v → fderiv ℝ (C.orbitIntegral G K T) z v = η v := by
    intro v hv
    have hg : HasFDerivAt g (fderiv ℝ g z) (C.proj z) := by
      rw [C.proj_eq z hz]
      exact (hgs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have h1 := ((hO.differentiable (by simp) _).hasFDerivAt.comp z
      (C.hasFDerivAt_proj z)).congr_of_eventuallyEq he.symm
    have h2 := DFunLike.congr_fun (h1.unique (HasFDerivAt.comp z hg (C.hasFDerivAt_proj z))) v
    simpa [C.proj_eq z hz, show C.P z v = v from hv, hgd v hv] using h2
  refine ⟨K, sub_eq_zero.1 (C.eq_zero_of_annihilates (c := 0) G.smooth hz
    (C.tangent_sub (C.tangent_variation G _ hz) hx) ?_ fun v hv => ?_)⟩
  · rw [map_sub, C.scaled_variation G _ hz, hval, hx0]
    simp
  · have h1 := C.formDeriv_scaled_variation (H := C.orbitIntegral G K T) G.smooth hz hv
    rw [hder v hv, hder _ (C.tangent_field G hz), hηW, zero_mul, sub_zero, hη,
      show C.P z v = v from hv] at h1
    simp only [formDeriv, map_sub, sub_apply] at h1 ⊢
    linarith

/-- A direction which fixes the return point and shears the linearised return map. -/
theorem exists_shear (hz : z ∈ C.carrier) (hT : 0 < T)
    (hmin : ∀ s ∈ Ioo 0 T, C.flow G s z ≠ z) {x : E} (hx : C.Tangent z x)
    (hx0 : C.scaled G z x = 0) :
    ∃ K : SmoothFun E, C.variation G (C.orbitIntegral G K T) z = 0 ∧
      ∀ v, fderiv ℝ (fun y => C.variation G (C.orbitIntegral G K T) (C.proj y)) z v =
        (2 * formDeriv (C.scaled G) z x (C.P z v)) • x := by
  set η : E →L[ℝ] ℝ :=
    (fderiv ℝ (C.scaled G) z x - (fderiv ℝ (C.scaled G) z).flip x).comp (C.P z)
  have hη : ∀ v, η v = formDeriv (C.scaled G) z x (C.P z v) := fun v => by simp [η, formDeriv]
  have hηW : η (C.field G z) = 0 := by
    rw [hη, show C.P z (C.field G z) = C.field G z from C.tangent_field G hz, formDeriv_swap,
      C.formDeriv_scaled_field G.smooth hz hx, neg_zero]
  obtain ⟨g, hg0, hgd, hgs, hginv, hK⟩ := C.exists_integrand G hz hT hmin η hηW
  obtain ⟨K, hK⟩ := hK 2
  set h := C.orbitIntegral G K T
  have hh : ContDiff ℝ ∞ h :=
    (C.contDiff_orbitIntegral G K.smooth).comp (contDiff_const.prodMk contDiff_id)
  have he : h ∘ C.proj =ᶠ[𝓝 z] fun y => g (C.proj y) * g (C.proj y) := by
    filter_upwards [C.eventuallyEq_orbitIntegral_proj G hz hK] with y hy
    simpa [pow_two] using hy
  set g' := fun y => g (C.proj y)
  have hg' : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ g' y := by
    have hc : Tendsto C.proj (𝓝 z) (𝓝 z) := by
      simpa [C.proj_eq z hz] using C.contDiff_proj.continuous.tendsto z
    filter_upwards [hc.eventually hgs] with y hy
    exact hy.comp y C.contDiff_proj.contDiffAt
  have hg'0 : g' z = 0 := by simp [g', C.proj_eq z hz, hg0]
  have hg'd : ∀ v, fderiv ℝ g' z v = η v := fun v => by
    have hg : HasFDerivAt g (fderiv ℝ g z) (C.proj z) := by
      rw [C.proj_eq z hz]
      exact (hgs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have hf : HasFDerivAt g' ((fderiv ℝ g z).comp (C.P z)) z := hg.comp z (C.hasFDerivAt_proj z)
    rw [hf.fderiv, ContinuousLinearMap.comp_apply, hgd _ (C.tangent_P hz v), hη, hη,
      C.P_comp_P hz]
  have hval : h z = 0 := by
    have := he.self_of_nhds
    simpa [C.proj_eq z hz, hg0] using this
  have hd1 : fderiv ℝ (fun y => g' y * g' y) =ᶠ[𝓝 z] fun y => (2 * g' y) • fderiv ℝ g' y := by
    filter_upwards [hg'] with y hy
    have h1 : HasFDerivAt g' (fderiv ℝ g' y) y := (hy.differentiableAt (by simp)).hasFDerivAt
    rw [(h1.fun_mul h1).fderiv, ← add_smul]
    congr 1
    ring
  have hfd : fderiv ℝ (h ∘ C.proj) =ᶠ[𝓝 z] fun y => (2 * g' y) • fderiv ℝ g' y :=
    he.fderiv.trans hd1
  have h1 : fderiv ℝ (h ∘ C.proj) z = 0 := by
    simp [hfd.self_of_nhds, hg'0]
  have h2 : ∀ v w, fderiv ℝ (fderiv ℝ (h ∘ C.proj)) z v w = 2 * η v * η w := fun v w => by
    have hg1 := (hg'.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have hg2 := (((hg'.self_of_nhds).fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)).hasFDerivAt
    have hpr := (hg1.const_mul 2).fun_smul hg2
    rw [hfd.fderiv_eq, hpr.fderiv]
    simp [hg'0, hg'd]
  have hinv : ∀ᶠ y in 𝓝 z, fderiv ℝ h (C.proj y) (C.field G (C.proj y)) = 0 := by
    obtain ⟨A₁, hA₁, B₁, hB₁, hAB⟩ := mem_nhds_prod_iff.1 hginv
    have hKs : ∀ᶠ y in 𝓝 z, ∀ᶠ s : ℝ in 𝓝 0, y ∈ C.carrier → C.orbitIntegral G K T (C.flow G s y) =
        g (C.flow G s y) ^ 2 := by
      have ht : Tendsto (fun q : E × ℝ => C.flow G q.2 q.1) (𝓝 (z, 0)) (𝓝 z) := by
        have hc : Continuous fun q : E × ℝ => C.flow G q.2 q.1 :=
          (C.contDiff_flow G).continuous.comp (continuous_snd.prodMk continuous_fst)
        simpa [C.flow_zero] using hc.tendsto (z, (0 : ℝ))
      exact (ht.eventually hK).curry_nhds.mono fun y hy =>
        hy.mono fun s hs hyS => hs (C.flow_mem G hyS s)
    have hc : Tendsto C.proj (𝓝 z) (𝓝 z) := by
      simpa [C.proj_eq z hz] using C.contDiff_proj.continuous.tendsto z
    filter_upwards [hc.eventually hA₁, hc.eventually hKs, C.mem_nhd_nhds hz] with y hy1 hy2 hy3
    set q := C.proj y
    have hqS : q ∈ C.carrier := C.proj_mem y hy3
    have hconst : (fun s => h (C.flow G s q)) =ᶠ[𝓝 0] fun _ => g q ^ 2 := by
      filter_upwards [hy2, hB₁] with s hs1 hs2
      have := hAB (mk_mem_prod hy1 hs2) hqS
      simp only [h, hs1 hqS, this]
    have hder := (hh.differentiable (by simp) (C.flow G 0 q)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (C.hasDerivAt_flow G 0 q)
    have := hder.unique ((hasDerivAt_const (0 : ℝ) (g q ^ 2)).congr_of_eventuallyEq hconst)
    simpa [C.flow_zero] using this
  refine ⟨K, (C.formDeriv_fderiv_variation G hz hh hval h1 hinv 0).1, fun v => ?_⟩
  obtain ⟨-, ht, hs, hd⟩ := C.formDeriv_fderiv_variation G hz hh hval h1 hinv v
  set Sv := fderiv ℝ (fun y => C.variation G h (C.proj y)) z v
  refine sub_eq_zero.1 (C.eq_zero_of_annihilates (c := 0) G.smooth hz
    (C.tangent_sub ht (C.tangent_smul _ hx)) ?_ fun w hw => ?_)
  · rw [map_sub, map_smul, hs, hx0]
    simp
  · have h3 := hd w hw
    rw [h2, hη, hη, show C.P z w = w from hw] at h3
    simp only [formDeriv, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul] at h3 ⊢
    linear_combination h3

end GaugeAnalysis.ReebGeneric.ContactModel
