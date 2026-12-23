/-
Sections along a curve with bounded derivatives in charts.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.NormalInChart
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Basic

/-!
# Bounded sections along a curve

Sections along a curve in `ℝ × M` that are bounded in a chart of `M`, with derivatives bounded by
that of the curve, and the derivative of the curve moved along such a section.

## Main definitions

* `FarFloer.Taubes.chartSection`, `FarFloer.Taubes.chartVelocity`: a section and the derivative of
  the curve in a chart.
* `FarFloer.Taubes.IsBoundedAt x₀ v η C z`: the bounds at a point.

## Main results

* `FarFloer.Taubes.IsBoundedAt.complexStructure`: the complex structure keeps sections bounded.
* `FarFloer.Taubes.exists_hasMFDerivAt_motion`: bounds for motions along bounded sections.
* `FarFloer.Taubes.chartVelocity_moved`: the derivative of a moved curve.
-/

universe u

open Complex EmbeddedContact Filter Manifold Manifold3 Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M} {η : v.Domain → ℝ × Space}
  {e : v.Domain → ℝ × Space} {z : v.Domain} {x₀ : M} {C C' : ℝ}

/-- The section `η` along the curve `v` in the chart at `x₀`. -/
def chartSection (x₀ : M) (v : Parametrisation M) (η : v.Domain → ℝ × Space) (z : v.Domain) :
    ℝ × Space :=
  lineChange (v.map z).2 x₀ (v.map z).2 (η z)

/-- The derivative of the curve `v` in the chart at `x₀`. -/
def chartVelocity (x₀ : M) (v : Parametrisation M) (z : v.Domain) : ℂ →L[ℝ] ℝ × Space :=
  (lineChange (v.map z).2 x₀ (v.map z).2).comp (curveDeriv v z)

/-- In the chart at `x₀` the section `η` is bounded by `C` at the point `z`, and so is its
derivative, compared with that of the curve. -/
structure IsBoundedAt (x₀ : M) (v : Parametrisation M) (η : v.Domain → ℝ × Space) (C : ℝ)
    (z : v.Domain) : Prop where
  norm_le : ‖chartSection x₀ v η z‖ ≤ C
  exists_hasMFDerivAt : ∃ D : ℂ →L[ℝ] ℝ × Space,
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × Space) (chartSection x₀ v η) z D ∧
      ∀ a, ‖D a‖ ≤ C * ‖chartVelocity x₀ v z a‖

theorem hasMFDerivAt_chart (hv : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) v.map z)
    (hx : (v.map z).2 ∈ (extChartAt (𝓡 3) x₀).source) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × Space)
      (fun y => ((v.map y).1, extChartAt (𝓡 3) x₀ (v.map y).2)) z (chartVelocity x₀ v z) := by
  have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, Space) (extChartAt (𝓡 3) x₀) (v.map z).2
      (tangentCoordChange (𝓡 3) (v.map z).2 x₀ (v.map z).2) := by
    rw [extChartAt_source] at hx
    rw [← mfderiv_extChartAt_eq_tangentCoordChange hx]
    exact (mdifferentiableAt_extChartAt hx).hasMFDerivAt
  have h2 := hv.fst.hasMFDerivAt
  have h3 := h1.comp z hv.snd.hasMFDerivAt
  exact ⟨h2.1.prodMk h3.1, h2.2.prodMk h3.2⟩

theorem chartSection_complexStructure (hx : (v.map z).2 ∈ (extChartAt (𝓡 3) x₀).source) :
    chartSection x₀ v (fun y => complexStructure α J (v.map y).2 (η y)) z =
      structureInChart α J x₀ (extChartAt (𝓡 3) x₀ (v.map z).2) (chartSection x₀ v η z) :=
  (chartStructure_lineChange hx _ _).symm

/-- The complex structure takes bounded sections to bounded ones. -/
theorem IsBoundedAt.complexStructure (h : IsBoundedAt x₀ v η C z)
    (hv : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) v.map z)
    (hx : (v.map z).2 ∈ (extChartAt (𝓡 3) x₀).source)
    (hS : DifferentiableAt ℝ (structureInChart α J x₀) (extChartAt (𝓡 3) x₀ (v.map z).2))
    {B : ℝ} (hB : ‖structureInChart α J x₀ (extChartAt (𝓡 3) x₀ (v.map z).2)‖ ≤ B)
    (hB' : ‖fderiv ℝ (structureInChart α J x₀) (extChartAt (𝓡 3) x₀ (v.map z).2)‖ ≤ B) :
    IsBoundedAt x₀ v (fun y => complexStructure α J (v.map y).2 (η y)) (2 * B * C) z := by
  obtain ⟨D, hD, hDC⟩ := h.exists_hasMFDerivAt
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  have hC0 : 0 ≤ C := (norm_nonneg _).trans h.norm_le
  set y₀ := extChartAt (𝓡 3) x₀ (v.map z).2
  have h1 := hasMFDerivAt_chart hv hx
  have h2 : HasFDerivAt (fun p : (ℝ × Space) × (ℝ × Space) => structureInChart α J x₀ p.1.2 p.2) _
      (((v.map z).1, y₀), chartSection x₀ v η z) :=
    (hS.hasFDerivAt.comp (((v.map z).1, y₀), chartSection x₀ v η z)
      (f := fun p : (ℝ × Space) × (ℝ × Space) => p.1.2) (hasFDerivAt_snd.comp _
        hasFDerivAt_fst)).clm_apply hasFDerivAt_snd
  have h3 := (h2.hasMFDerivAt.comp z (f := fun y => (((v.map y).1, extChartAt (𝓡 3) x₀ (v.map y).2),
    chartSection x₀ v η y)) ⟨h1.1.prodMk hD.1, h1.2.prodMk hD.2⟩).congr_of_eventuallyEq
      (f₁ := chartSection x₀ v fun y => Taubes.complexStructure α J (v.map y).2 (η y)) (by
        filter_upwards [hv.snd.continuousAt.preimage_mem_nhds
          ((isOpen_extChartAt_source x₀).mem_nhds hx)] with y hy
        exact chartSection_complexStructure hy)
  refine ⟨?_, _, h3, fun a => ?_⟩
  · rw [chartSection_complexStructure hx]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul hB h.norm_le (norm_nonneg _)
      hB0).trans ?_)
    nlinarith [mul_nonneg hB0 hC0]
  · change ‖structureInChart α J x₀ y₀ (D a) + fderiv ℝ (structureInChart α J x₀) y₀
      (chartVelocity x₀ v z a).2 (chartSection x₀ v η z)‖ ≤ _
    have h4 := (ContinuousLinearMap.le_opNorm (structureInChart α J x₀ y₀) (D a)).trans
      (mul_le_mul hB (hDC a) (norm_nonneg _) hB0)
    have h5 := (ContinuousLinearMap.le_opNorm₂ (fderiv ℝ (structureInChart α J x₀) y₀)
      (chartVelocity x₀ v z a).2 (chartSection x₀ v η z)).trans (mul_le_mul (mul_le_mul hB'
        (norm_snd_le _) (norm_nonneg _) hB0) h.norm_le (norm_nonneg _) (by positivity))
    refine (norm_add_le _ _).trans ((add_le_add h4 h5).trans_eq ?_)
    ring

variable {k : ℕ} {τ : Fin k → v.Domain → ℝ × Space} {h h' : v.Domain → ℂ}
  {κ κ' : EuclideanSpace ℝ (Fin k)}

theorem chartSection_motion (y : v.Domain) : chartSection x₀ v (motion α J v e τ h κ) y =
    (h y).re • chartSection x₀ v e y +
      (h y).im • chartSection x₀ v (fun y => complexStructure α J (v.map y).2 (e y)) y +
        ∑ i, κ i • chartSection x₀ v (τ i) y := by
  simp only [chartSection, motion, frameSection, complexLine_apply, map_add, map_smul, map_sum]

theorem chartSection_motion_sub (y : v.Domain) :
    chartSection x₀ v (motion α J v e τ (h' - h) (κ' - κ)) y =
      chartSection x₀ v (motion α J v e τ h' κ') y -
        chartSection x₀ v (motion α J v e τ h κ) y := by
  simp only [chartSection_motion, Pi.sub_apply, sub_re, sub_im, sub_smul, PiLp.sub_apply,
    Finset.sum_sub_distrib]
  abel

/-- **Motions of a curve** along bounded sections. -/
theorem exists_hasMFDerivAt_motion {g : ℝ} (hg : 0 ≤ g) (he : IsBoundedAt x₀ v e C z)
    (he' : IsBoundedAt x₀ v (fun y => complexStructure α J (v.map y).2 (e y)) C z)
    (hτ : ∀ i, IsBoundedAt x₀ v (τ i) (C * g) z) {dh : ℂ →L[ℝ] ℂ}
    (hh : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h z dh) (κ : EuclideanSpace ℝ (Fin k)) :
    ‖chartSection x₀ v (motion α J v e τ h κ) z‖ ≤ (2 + k) * C * (‖h z‖ + g * ‖κ‖) ∧
      ∃ D : ℂ →L[ℝ] ℝ × Space, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × Space)
        (chartSection x₀ v (motion α J v e τ h κ)) z D ∧ ∀ a, ‖D a‖ ≤
          (2 + k) * C * (‖dh a‖ + (‖h z‖ + g * ‖κ‖) * ‖chartVelocity x₀ v z a‖) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans he.norm_le
  obtain ⟨D, hD, hDC⟩ := he.exists_hasMFDerivAt
  obtain ⟨D', hD', hDC'⟩ := he'.exists_hasMFDerivAt
  choose Dτ hDτ hDCτ using fun i => (hτ i).exists_hasMFDerivAt
  set s := chartSection x₀ v e
  set s' := chartSection x₀ v fun y => complexStructure α J (v.map y).2 (e y)
  set V := chartVelocity x₀ v z
  have hκ (i : Fin k) : |κ i| ≤ ‖κ‖ := PiLp.norm_apply_le κ i
  have hsum {f : Fin k → ℝ × Space} {b : ℝ} (hf : ∀ i, ‖f i‖ ≤ C * g * b) (hb : 0 ≤ b) :
      ‖∑ i, κ i • f i‖ ≤ k * (C * g * ‖κ‖ * b) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans_eq
      (b := ∑ _i : Fin k, C * g * ‖κ‖ * b) (by simp))
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul (hκ i) (hf i) (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring)
  have hre (c : ℂ) (w w' : ℝ × Space) : ‖c.re • w + c.im • w'‖ ≤ ‖c‖ * (‖w‖ + ‖w'‖) := by
    rw [mul_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (abs_re_le_norm c) (norm_nonneg _)
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (abs_im_le_norm c) (norm_nonneg _)
  constructor
  · rw [chartSection_motion]
    refine (norm_add_le _ _).trans ((add_le_add ((hre _ _ _).trans (mul_le_mul_of_nonneg_left
      (add_le_add he.norm_le he'.norm_le) (norm_nonneg _))) (hsum (b := 1)
        (fun i => by simpa using (hτ i).norm_le) zero_le_one)).trans ?_)
    have h1 : 0 ≤ k * (C * ‖h z‖) := by positivity
    have h2 : 0 ≤ C * g * ‖κ‖ := by positivity
    linarith
  have h1 : HasFDerivAt (fun p : ℂ × (ℝ × Space) × ℝ × Space => p.1.re • p.2.1 + p.1.im • p.2.2) _
      (h z, s z, s' z) :=
    ((reCLM.hasFDerivAt.comp _ hasFDerivAt_fst).smul (hasFDerivAt_fst.comp _ hasFDerivAt_snd)).add
      ((imCLM.hasFDerivAt.comp _ hasFDerivAt_fst).smul (hasFDerivAt_snd.comp _ hasFDerivAt_snd))
  have h2 := (h1.hasMFDerivAt.comp z (f := fun y => (h y, s y, s' y))
    ⟨hh.1.prodMk (hD.1.prodMk hD'.1), hh.2.prodMk (hD.2.prodMk hD'.2)⟩).add
      (HasMFDerivAt.sum (t := Finset.univ) fun i _ => (hDτ i).const_smul (κ i))
  refine ⟨_, h2.congr_of_eventuallyEq (.of_forall fun y => ?_), fun a => ?_⟩
  · rw [chartSection_motion]
    simp [s, s']
  · have h3 : ‖((h z).re • D a + (dh a).re • s z) + ((h z).im • D' a + (dh a).im • s' z) +
        ∑ i, κ i • Dτ i a‖ ≤ (2 + k) * C * (‖dh a‖ + (‖h z‖ + g * ‖κ‖) * ‖V a‖) := by
      have h4 : ((h z).re • D a + (dh a).re • s z) + ((h z).im • D' a + (dh a).im • s' z) =
          ((h z).re • D a + (h z).im • D' a) + ((dh a).re • s z + (dh a).im • s' z) := by abel
      rw [h4]
      refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add
        ((hre _ _ _).trans (mul_le_mul_of_nonneg_left (add_le_add (hDC a) (hDC' a))
          (norm_nonneg _))) ((hre _ _ _).trans (mul_le_mul_of_nonneg_left
            (add_le_add he.norm_le he'.norm_le) (norm_nonneg _)))))
              (hsum (b := ‖V a‖) (fun i => hDCτ i a) (norm_nonneg _))).trans ?_)
      have h5 : 0 ≤ k * (C * ‖dh a‖) := by positivity
      have h6 : 0 ≤ C * g * ‖κ‖ * ‖V a‖ := by positivity
      have h7 : 0 ≤ k * (C * ‖h z‖ * ‖V a‖) := by positivity
      linarith
    exact (le_of_eq (congrArg (fun w : ℝ × Space => ‖(h z).re • D a + (dh a).re • s z +
      ((h z).im • D' a + (dh a).im • s' z) + w‖) (sum_apply Finset.univ (fun i => κ i • Dτ i)
        a))).trans h3

section Moved

variable {E : TangentBundle (𝓡 3) M → M}

theorem chartVector_chartSection (hx : (v.map z).2 ∈ (extChartAt (𝓡 3) x₀).source) :
    chartVector x₀ (extChartAt (𝓡 3) x₀ (v.map z).2) (chartSection x₀ v η z).2 =
      ⟨(v.map z).2, (η z).2⟩ := by
  rw [chartVector_extChartAt hx]
  exact congrArg (Bundle.TotalSpace.mk _) ((tangentCoordChange_comp
    ⟨⟨mem_extChartAt_source _, hx⟩, mem_extChartAt_source _⟩).trans
      (tangentCoordChange_self (mem_extChartAt_source _)))

theorem moved_map_eq (hx : (v.map z).2 ∈ (extChartAt (𝓡 3) x₀).source) :
    (moved E v η).map z = ((v.map z).1 + (chartSection x₀ v η z).1,
      E (chartVector x₀ (extChartAt (𝓡 3) x₀ (v.map z).2) (chartSection x₀ v η z).2)) :=
  Prod.ext rfl (congrArg E (chartVector_chartSection hx).symm)

/-- **Moved curves in a chart.** -/
theorem chartVelocity_moved (hv : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) v.map z)
    (hx : (v.map z).2 ∈ (extChartAt (𝓡 3) x₀).source) {D : ℂ →L[ℝ] ℝ × Space}
    (hD : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × Space) (chartSection x₀ v η) z D)
    (hE : (extChartAt (𝓡 3) x₀ (v.map z).2, (chartSection x₀ v η z).2) ∈ additionDomain x₀ E) :
    ((moved E v η).map z).2 ∈ (extChartAt (𝓡 3) x₀).source ∧
      extChartAt (𝓡 3) x₀ ((moved E v η).map z).2 = chartAddition x₀ E
        (extChartAt (𝓡 3) x₀ (v.map z).2, (chartSection x₀ v η z).2) ∧
      ∀ a, chartVelocity x₀ (moved E v η) z a =
        ((chartVelocity x₀ v z a).1 + (D a).1, fderiv ℝ (chartAddition x₀ E)
          (extChartAt (𝓡 3) x₀ (v.map z).2, (chartSection x₀ v η z).2)
            ((chartVelocity x₀ v z a).2, (D a).2)) := by
  have h0 : ((moved E v η).map z).2 ∈ (extChartAt (𝓡 3) x₀).source := by
    rw [moved_map_eq hx]
    exact hE.2.2
  refine ⟨h0, by rw [moved_map_eq hx]; rfl, fun a => ?_⟩
  have h1 := hasMFDerivAt_chart hv hx
  have hs := hv.snd.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source x₀).mem_nhds hx)
  set y₀ := extChartAt (𝓡 3) x₀ (v.map z).2
  set n := chartSection x₀ v η z
  -- the moved curve is differentiable
  have h2 : HasFDerivAt (fun p : (ℝ × Space) × ℝ × Space => (p.1.2, p.2.2))
      (((ContinuousLinearMap.snd ℝ ℝ Space).comp (.fst ℝ (ℝ × Space) (ℝ × Space))).prod
        ((ContinuousLinearMap.snd ℝ ℝ Space).comp (.snd ℝ (ℝ × Space) (ℝ × Space))))
      (((v.map z).1, y₀), n) :=
    (((ContinuousLinearMap.snd ℝ ℝ Space).comp (.fst ℝ (ℝ × Space) (ℝ × Space))).prod
        ((ContinuousLinearMap.snd ℝ ℝ Space).comp (.snd ℝ (ℝ × Space) (ℝ × Space)))).hasFDerivAt
  have h3 := h2.hasMFDerivAt.comp z (f := fun y => (((v.map y).1, extChartAt (𝓡 3) x₀ (v.map y).2),
    chartSection x₀ v η y)) ⟨h1.1.prodMk hD.1, h1.2.prodMk hD.2⟩
  have h4 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun y => (v.map y).1 + (chartSection x₀ v η y).1) z _ :=
    (hasFDerivAt_fst.hasMFDerivAt.comp z h1).add (hasFDerivAt_fst.hasMFDerivAt.comp z hD)
  have h5 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (moved E v η).map z := by
    have h6 := ((contMDiffAt_chartVector hE).mdifferentiableAt (by simp)).comp z
      h3.mdifferentiableAt
    refine (h4.mdifferentiableAt.prodMk h6).congr_of_eventuallyEq ?_
    filter_upwards [hs] with y hy using moved_map_eq hy
  have h6 : HasFDerivAt (chartAddition x₀ E) _ (y₀, n.2) :=
    ((contDiffOn_chartAddition.contDiffAt (isOpen_additionDomain.mem_nhds hE)).differentiableAt
      (by simp)).hasFDerivAt
  have h7 := h6.hasMFDerivAt.comp z h3
  have h8 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × Space) (fun y => ((v.map y).1 + (chartSection x₀ v η y).1,
      chartAddition x₀ E (extChartAt (𝓡 3) x₀ (v.map y).2, (chartSection x₀ v η y).2))) z _ :=
    ⟨h4.1.prodMk h7.1, h4.2.prodMk h7.2⟩
  have h9 := hasMFDerivAt_unique (hasMFDerivAt_chart h5 h0) (h8.congr_of_eventuallyEq (by
    filter_upwards [hs] with y hy
    rw [moved_map_eq hy]
    rfl))
  exact DFunLike.congr_fun h9 a

end Moved

end FarFloer.Taubes
