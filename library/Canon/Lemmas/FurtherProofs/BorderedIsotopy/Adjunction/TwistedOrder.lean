/-
Orders of coincidences of two maps before and after a twist.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.DifferenceOrder
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Adjunction.FamilyOrder
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Twist

/-!
# Coincidences of twisted maps

Two maps from the plane to the surface of a diagram that agree at a point have a difference in a
chart.  Its order there does not depend on the chart, and it is the same for the two maps followed
by a twist.  So the coincidences of maps that become curves of one path of structures after the
twist are positive.

## Main results

* `BorderedFloer.Strips.Adjunction.HasOrder.chart_change`: other charts.
* `BorderedFloer.Isotopy.Twist.hasOrder_difference`: before and after a twist.
* `BorderedFloer.Isotopy.exists_hasOrder_difference`: positivity.
-/

open scoped Manifold ContDiff Topology
open Set Filter FloerAnalysis FloerAnalysis.IND CauchyTransform HeegaardFloer

noncomputable section

namespace BorderedFloer.Strips.Adjunction

/-- **The order of a difference does not depend on the chart.** -/
theorem HasOrder.chart_change {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {u₁ u₂ : ℂ → S} {z₀ : ℂ} {m : ℤ} {χ φ : OpenPartialHomeomorph S ℂ}
    (h : HasOrder (fun z => χ (u₂ z) - χ (u₁ z)) z₀ m)
    (hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (h₁ : ∀ᶠ z in 𝓝 z₀, ContinuousAt u₁ z) (h₂ : ∀ᶠ z in 𝓝 z₀, ContinuousAt u₂ z)
    (hs₁ : u₁ z₀ ∈ χ.source ∩ φ.source) (hs₂ : u₂ z₀ ∈ χ.source ∩ φ.source) :
    HasOrder (fun z => φ (u₂ z) - φ (u₁ z)) z₀ m := by
  have hO := (χ.open_source.inter φ.open_source)
  have hev : ∀ᶠ z in 𝓝 z₀, (ContinuousAt u₁ z ∧ u₁ z ∈ χ.source ∩ φ.source) ∧
      ContinuousAt u₂ z ∧ u₂ z ∈ χ.source ∩ φ.source :=
    (h₁.and (h₁.self_of_nhds.eventually_mem (hO.mem_nhds hs₁))).and
      (h₂.and (h₂.self_of_nhds.eventually_mem (hO.mem_nhds hs₂)))
  have hσ := hasOrder_zero_of_ne (G := fun z => chartSlope χ φ (u₁ z) (u₂ z)) (a := z₀)
    (hev.mono fun z hz => ((continuousOn_chartSlope hχ hφ).continuousAt
      ((hO.prod hO).mem_nhds ⟨hz.1.2, hz.2.2⟩)).comp (f := fun z => (u₁ z, u₂ z))
        (hz.1.1.prodMk hz.2.1))
    (chartSlope_ne_zero hχ hφ hs₁.1 hs₁.2 hs₂.1 hs₂.2)
  have h3 := hσ.mul h
  rw [zero_add] at h3
  refine h3.congr ?_
  filter_upwards [nhdsWithin_le_nhds hev] with z hz
  exact sub_eq_chartSlope_mul hz.1.2.1 hz.2.2.1

end BorderedFloer.Strips.Adjunction

namespace BorderedFloer.Isotopy

open Strips.Adjunction

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- The determinant of a holomorphic chart and that of its inverse are positive. -/
theorem planeDet_chartAt_pos {b c : H.Surface} (hb : b ∈ (chartAt ℂ c).source) :
    0 < CPT.planeDet (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ c) b) ∧
      0 < CPT.planeDet (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ c).symm (chartAt ℂ c b)) := by
  have h1 : CPT.planeDet (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ c).symm (chartAt ℂ c b)) *
      CPT.planeDet (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ c) b) = 1 :=
    (CPT.planeDet_comp _ _).symm.trans ((congrArg _ (ContinuousLinearMap.ext
      (mfderiv_symm_apply_mfderiv (IsManifold.chart_mem_maximalAtlas c) hb))).trans CPT.planeDet_id)
  have h0 := CurveBootstrap.planeDet_mfderiv_chartAt_nonneg hb
  have h2 := h0.lt_of_ne' (right_ne_zero_of_mul (h1 ▸ one_ne_zero))
  exact ⟨h2, pos_of_mul_pos_left (h1 ▸ one_pos) h0⟩

namespace Twist

variable (T : Twist H)

/-- In holomorphic charts a twist preserves the orientation. -/
theorem det_readingFibre_pos {b c : H.Surface} {q : ℂ × ℂ}
    (hq : q ∈ T.readingDomain (chartAt ℂ b) (chartAt ℂ c)) :
    0 < (T.readingFibre (chartAt ℂ b) (chartAt ℂ c) q).det := by
  have hb := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := ∞) b
  have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := ∞) c
  have h : T.readingFibre (chartAt ℂ b) (chartAt ℂ c) q =
      (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ c)
        (T q.1 ((chartAt ℂ b).symm q.2))).comp ((T.deriv q.1 ((chartAt ℂ b).symm q.2)).comp
        (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ b).symm q.2)) :=
    ContinuousLinearMap.ext fun v => T.readingFibre_apply hb hc hq v
  have h2 := (planeDet_chartAt_pos ((chartAt ℂ b).map_target hq.1)).2
  rw [(chartAt ℂ b).right_inv hq.1] at h2
  have h3 : 0 < CPT.planeDet (T.readingFibre (chartAt ℂ b) (chartAt ℂ c) q) := by
    rw [h, CPT.planeDet_comp, CPT.planeDet_comp]
    exact mul_pos (planeDet_chartAt_pos hq.2).1 (mul_pos (T.planeDet_pos _ _) h2)
  rw [DomainCount.det_eq_im]
  rw [CPT.planeDet] at h3
  simpa [sub_eq_add_neg] using h3

variable {T} {W : ℂ → ℂ} {u u₁ u₂ : ℂ → H.Surface} {z₀ : ℂ} {m : ℤ}

/-- A map is continuous where the twisted one is. -/
theorem continuousAt_of_twisted (h : ContinuousAt (fun z => T (W z) (u z)) z₀)
    (hW : ContinuousAt W z₀) : ContinuousAt u z₀ := by
  have h' : ContinuousAt (fun z => T.inv (W z) (T (W z) (u z))) z₀ :=
    (T.contMDiff_inv.continuous.continuousAt).comp (f := fun z => (W z, T (W z) (u z)))
      (hW.prodMk h)
  simpa only [T.inv_toFun] using h'

/-- **The order of a difference before and after a twist.** -/
theorem hasOrder_difference {ψ φ : OpenPartialHomeomorph H.Surface ℂ}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω H.Surface)
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω H.Surface)
    (h : HasOrder (fun z => ψ (T (W z) (u₂ z)) - ψ (T (W z) (u₁ z))) z₀ m)
    (hW : ContDiffAt ℝ 1 W z₀) (h₁ : ∀ᶠ z in 𝓝 z₀, ContinuousAt u₁ z)
    (h₂ : ∀ᶠ z in 𝓝 z₀, ContinuousAt u₂ z) (h0 : u₁ z₀ = u₂ z₀)
    (hsψ : T (W z₀) (u₁ z₀) ∈ ψ.source) (hsφ : u₁ z₀ ∈ φ.source) :
    HasOrder (fun z => φ (u₂ z) - φ (u₁ z)) z₀ m := by
  set a := u₁ z₀ with ha
  set b := T (W z₀) a with hb
  have hWc : ∀ᶠ z in 𝓝 z₀, ContinuousAt W z :=
    (hW.eventually (by simp)).mono fun z hz => hz.continuousAt
  have hT : ∀ {u : ℂ → H.Surface}, (∀ᶠ z in 𝓝 z₀, ContinuousAt u z) →
      ∀ᶠ z in 𝓝 z₀, ContinuousAt (fun z => T (W z) (u z)) z := fun hu =>
    (hWc.and hu).mono fun z hz => (T.contMDiff_toFun.continuous.continuousAt).comp
      (hz.1.prodMk hz.2)
  have hmem : ∀ {u : ℂ → H.Surface}, (∀ᶠ z in 𝓝 z₀, ContinuousAt u z) → u z₀ = a →
      ∀ᶠ z in 𝓝 z₀, u z ∈ (chartAt ℂ a).source ∧ T (W z) (u z) ∈ (chartAt ℂ b).source :=
    fun hu hua => (hu.self_of_nhds.eventually_mem ((chartAt ℂ a).open_source.mem_nhds
      (hua ▸ mem_chart_source ℂ a))).and ((hT hu).self_of_nhds.eventually_mem
        ((chartAt ℂ b).open_source.mem_nhds (by rw [hua]; exact mem_chart_source ℂ b)))
  have hχ : HasOrder (fun z => chartAt ℂ b (T (W z) (u₂ z)) - chartAt ℂ b (T (W z) (u₁ z))) z₀ m :=
    HasOrder.chart_change (u₁ := fun z => T (W z) (u₁ z)) (u₂ := fun z => T (W z) (u₂ z)) h hψ
      (IsManifold.chart_mem_maximalAtlas b) (hT h₁) (hT h₂) ⟨hsψ, mem_chart_source ℂ b⟩
      (h0 ▸ ⟨hsψ, mem_chart_source ℂ b⟩)
  set R := T.symm.reading (chartAt ℂ b) (chartAt ℂ a)
  have hq : (W z₀, chartAt ℂ b b) ∈ T.symm.readingDomain (chartAt ℂ b) (chartAt ℂ a) :=
    ⟨mem_chart_target ℂ b, by
      show T.inv (W z₀) ((chartAt ℂ b).symm (chartAt ℂ b b)) ∈ _
      rw [(chartAt ℂ b).left_inv (mem_chart_source ℂ b), hb, T.inv_toFun]
      exact mem_chart_source ℂ a⟩
  have hR : ContDiffAt ℝ 1 R (W z₀, chartAt ℂ b b) :=
    (((T.symm.contDiffOn_reading (IsManifold.chart_mem_maximalAtlas b)
      (IsManifold.chart_mem_maximalAtlas a)).contDiffAt
        ((T.symm.isOpen_readingDomain _ _).mem_nhds hq))).of_le (by exact_mod_cast le_top)
  have hg : ContDiffAt ℝ 1 (fun q : ℂ × ℂ => R (W q.1, q.2)) (z₀, chartAt ℂ b b) :=
    ContDiffAt.comp (g := R) (f := fun q : ℂ × ℂ => (W q.1, q.2)) _ hR
      ((hW.comp (f := Prod.fst) (z₀, chartAt ℂ b b) contDiffAt_fst).prodMk contDiffAt_snd)
  have heq : ∀ {u : ℂ → H.Surface}, (∀ᶠ z in 𝓝 z₀, ContinuousAt u z) → u z₀ = a →
      ∀ᶠ z in 𝓝 z₀, R (W z, chartAt ℂ b (T (W z) (u z))) = chartAt ℂ a (u z) := fun hu hua => by
    filter_upwards [hmem hu hua] with z hz
    show chartAt ℂ a (T.inv (W z) ((chartAt ℂ b).symm (chartAt ℂ b (T (W z) _)))) = _
    rw [(chartAt ℂ b).left_inv hz.2, T.inv_toFun]
  have hcont : ∀ {u : ℂ → H.Surface}, (∀ᶠ z in 𝓝 z₀, ContinuousAt u z) → u z₀ = a →
      ∀ᶠ z in 𝓝 z₀, ContinuousAt (fun z => R (W z, chartAt ℂ b (T (W z) (u z)))) z :=
    fun hu hua => by
      filter_upwards [(heq hu hua).eventually_nhds, hu, hmem hu hua] with z hz hzc hzs
      exact (((chartAt ℂ a).continuousAt hzs.1).comp hzc).congr
        (Filter.EventuallyEq.symm hz)
  have hfin := HasOrder.difference_family hχ (g := fun q : ℂ × ℂ => R (W q.1, q.2))
    (D := fderiv ℝ (fun q : ℂ × ℂ => R (W q.1, q.2)) (z₀, chartAt ℂ b b))
    (hg.hasStrictFDerivAt one_ne_zero) ?_
    (((chartAt ℂ b).continuousAt (mem_chart_source ℂ b)).comp (f := fun z => T (W z) (u₁ z))
      (hT h₁).self_of_nhds)
    (((chartAt ℂ b).continuousAt (h0 ▸ mem_chart_source ℂ b)).comp (f := fun z => T (W z) (u₂ z))
      (hT h₂).self_of_nhds) (by rw [← h0])
    (nhdsWithin_le_nhds (((hcont h₂ h0.symm).and (hcont h₁ rfl)).mono fun z hz => hz.1.sub hz.2))
  · have := hfin.congr (F := fun z => chartAt ℂ a (u₂ z) - chartAt ℂ a (u₁ z)) (by
      filter_upwards [nhdsWithin_le_nhds (heq h₂ h0.symm), nhdsWithin_le_nhds (heq h₁ rfl)]
        with z hz hz'
      rw [hz, hz'])
    exact this.chart_change (IsManifold.chart_mem_maximalAtlas a) hφ h₁ h₂
      ⟨mem_chart_source ℂ a, hsφ⟩ (h0 ▸ ⟨mem_chart_source ℂ a, hsφ⟩)
  · have hD : (fderiv ℝ (fun q : ℂ × ℂ => R (W q.1, q.2)) (z₀, chartAt ℂ b b)).comp
        (ContinuousLinearMap.inr ℝ ℂ ℂ) =
        T.symm.readingFibre (chartAt ℂ b) (chartAt ℂ a) (W z₀, chartAt ℂ b b) := by
      have h1 := (hg.differentiableAt one_ne_zero).hasFDerivAt.comp (chartAt ℂ b b)
        (hasFDerivAt_prodMk_right z₀ (chartAt ℂ b b))
      have h2 := (hR.differentiableAt one_ne_zero).hasFDerivAt.comp (chartAt ℂ b b)
        (hasFDerivAt_prodMk_right (W z₀) (chartAt ℂ b b))
      exact h1.unique h2
    rw [hD]
    exact T.symm.det_readingFibre_pos hq

end Twist

end BorderedFloer.Isotopy
