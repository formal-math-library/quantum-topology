/-
Stokes' formula for twisted one-forms on a surface with edge.
-/
import Canon.Lemmas.Knot.LevelField
import Canon.Lemmas.Knot.GordonLitherland.EdgeChart
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Stokes' formula on a surface with edge, orientable or not

A twisted one-form on a surface `F` in space is given by a field `Ω x n w`, linear in a normal
vector `n` and in a tangent vector `w`: in a half-plane parametrisation it is pulled back with
the unit normal of the parametrisation, and changing the orientation of the parameters changes
its sign.  With a finite partition of unity subordinate to half-plane charts the formula of
Stokes follows from the one on the half-plane and from the change of variables in the plane; no
measure on the surface is needed.

## Main definitions

* `Knot.EdgeParam.pullForm`, `Knot.EdgeParam.curl`: the pullback and its exterior derivative.
* `Knot.EdgeParam.upper`, `Knot.EdgeParam.axis`: the open half and the edge of the domain.

## Main results

* `Knot.setIntegral_curl_halfPlane`: Stokes' formula on the half-plane.
* `Knot.exists_edgePartition`: partitions of unity subordinate to half-plane charts.
* `Knot.EdgeParam.setIntegral_change`: the change of variables.
* `Knot.sum_setIntegral_mul_curl_eq`: Stokes' formula.
-/

open scoped Manifold ContDiff Topology InnerProductSpace
open Set Filter MeasureTheory

noncomputable section

namespace Knot

/-- The open half-plane is open. -/
theorem isOpen_upperHalfPlane : IsOpen {q : (ℝ × ℝ) | 0 < q.2} :=
  isOpen_lt continuous_const continuous_snd

/-- A function continuous on an open set and vanishing there outside a compact subset is
integrable on every measurable part of the open set. -/
theorem integrableOn_of_vanishing {g : (ℝ × ℝ) → ℝ} {O K s : Set (ℝ × ℝ)} (hg : ContinuousOn g O)
    (hK : IsCompact K) (hKO : K ⊆ O) (hs : MeasurableSet s) (hsO : s ⊆ O)
    (h0 : ∀ q ∈ O \ K, g q = 0) : IntegrableOn g s :=
  ((hg.mono hKO).integrableOn_compact hK).of_forall_sdiff_eq_zero hs
    fun _ hq => h0 _ ⟨hsO hq.1, hq.2⟩

/-- **Stokes' formula on the half-plane** for a one-form of compact support on an open set. -/
theorem setIntegral_curl_halfPlane {O K : Set (ℝ × ℝ)} {P Q : (ℝ × ℝ) → ℝ} (hO : IsOpen O)
    (hK : IsCompact K) (hKO : K ⊆ O) (hP : ContDiffOn ℝ 1 P O) (hQ : ContDiffOn ℝ 1 Q O)
    (hP0 : ∀ q ∈ O \ K, P q = 0) (hQ0 : ∀ q ∈ O \ K, Q q = 0) :
    ∫ q in O ∩ {q | 0 < q.2}, (fderiv ℝ Q q (1, 0) - fderiv ℝ P q (0, 1)) =
      ∫ p in {p : ℝ | (p, (0 : ℝ)) ∈ O}, P (p, 0) := by
  classical
  have hext : ∀ R : (ℝ × ℝ) → ℝ, ContDiffOn ℝ 1 R O → (∀ q ∈ O \ K, R q = 0) →
      ContDiff ℝ 1 (O.indicator R) ∧ HasCompactSupport (O.indicator R) ∧
        (∀ q ∈ O, fderiv ℝ (O.indicator R) q = fderiv ℝ R q) ∧
        ∀ q ∉ O, fderiv ℝ (O.indicator R) q = 0 := by
    intro R hR hR0
    have hzero : ∀ q ∉ K, O.indicator R q = 0 := fun q hq => by
      by_cases h : q ∈ O
      · rw [indicator_of_mem h]
        exact hR0 q ⟨h, hq⟩
      · rw [indicator_of_notMem h]
    have hin : ∀ q ∈ O, O.indicator R =ᶠ[𝓝 q] R := fun q hq => by
      filter_upwards [hO.mem_nhds hq] with r hr using indicator_of_mem hr R
    have hout : ∀ q ∉ K, O.indicator R =ᶠ[𝓝 q] fun _ => (0 : ℝ) := fun q hq => by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hq] with r hr using hzero r hr
    refine ⟨contDiff_iff_contDiffAt.2 fun q => ?_, HasCompactSupport.intro hK hzero,
      fun q hq => (hin q hq).fderiv_eq, fun q hq => ?_⟩
    · by_cases hq : q ∈ O
      · exact (hR.contDiffAt (hO.mem_nhds hq)).congr_of_eventuallyEq (hin q hq)
      · exact contDiffAt_const.congr_of_eventuallyEq (hout q fun h => hq (hKO h))
    · rw [(hout q fun h => hq (hKO h)).fderiv_eq, fderiv_const_apply]
  obtain ⟨hPc, hPs, hPi, hPo⟩ := hext P hP hP0
  obtain ⟨hQc, hQs, hQi, hQo⟩ := hext Q hQ hQ0
  set A := fun q : (ℝ × ℝ) => fderiv ℝ (O.indicator Q) q (1, 0) with hA
  set B := fun q : (ℝ × ℝ) => fderiv ℝ (O.indicator P) q (0, 1) with hB
  have hAi : Integrable A :=
    ((hQc.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport
      (hQs.fderiv ℝ |>.comp_left (g := fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (1, 0)) rfl)
  have hBi : Integrable B :=
    ((hPc.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport
      (hPs.fderiv ℝ |>.comp_left (g := fun L : (ℝ × ℝ) →L[ℝ] ℝ => L (0, 1)) rfl)
  -- pass to the whole half-plane
  have h1 : ∫ q in O ∩ {q | 0 < q.2}, (fderiv ℝ Q q (1, 0) - fderiv ℝ P q (0, 1)) =
      ∫ q in univ ×ˢ Ioi (0 : ℝ), (A q - B q) := by
    have hH : (univ ×ˢ Ioi (0 : ℝ) : Set (ℝ × ℝ)) = {q | 0 < q.2} := by ext q; simp
    rw [hH, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isOpen_upperHalfPlane.measurableSet
      inter_subset_right (f := fun q => A q - B q) ?_]
    · exact setIntegral_congr_fun (hO.inter isOpen_upperHalfPlane).measurableSet fun q hq => by
        simp only [hA, hB, hPi q hq.1, hQi q hq.1]
    · rintro q ⟨hq, hq'⟩
      have : q ∉ O := fun h => hq' ⟨h, hq⟩
      simp [hA, hB, hPo q this, hQo q this]
  rw [h1, integral_sub hAi.integrableOn hBi.integrableOn]
  rw [Measure.volume_eq_prod] at hAi hBi ⊢
  -- the derivative along the edge integrates to zero
  have hA0 : ∫ q in univ ×ˢ Ioi (0 : ℝ), A q ∂(volume.prod volume) = 0 := by
    rw [← Measure.prod_restrict, Measure.restrict_univ,
      integral_prod_symm _ (hAi.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self))]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    have hline : ContDiff ℝ 1 fun x => O.indicator Q (x, y) :=
      hQc.comp (contDiff_id.prodMk contDiff_const)
    have hsup : HasCompactSupport fun x => O.indicator Q (x, y) :=
      HasCompactSupport.intro (hQs.isCompact.image continuous_fst) fun x hx =>
        image_eq_zero_of_notMem_tsupport fun h => hx ⟨_, h, rfl⟩
    have hder : (fun x => A (x, y)) = deriv fun x => O.indicator Q (x, y) := funext fun x => by
      have := ((hQc.differentiable one_ne_zero (x, y)).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))).deriv
      simpa [Function.comp_def] using this.symm
    show ∫ x, A (x, y) = 0
    rw [hder]
    have h0 := hsup.integral_Iic_deriv_eq hline 0
    have h2 := hsup.integral_Ioi_deriv_eq hline 0
    rw [← intervalIntegral.integral_Iic_add_Ioi
      ((hline.continuous_deriv le_rfl).integrable_of_hasCompactSupport hsup.deriv).integrableOn
      ((hline.continuous_deriv le_rfl).integrable_of_hasCompactSupport hsup.deriv).integrableOn,
      h0, h2]
    ring
  -- the derivative across the edge integrates to the values on the edge
  have hslice : ∀ p, ∫ y in Ioi (0 : ℝ), B (p, y) = -O.indicator P (p, 0) := fun p => by
    have hline : ContDiff ℝ 1 fun y => O.indicator P (p, y) :=
      hPc.comp (contDiff_const.prodMk contDiff_id)
    have hsup : HasCompactSupport fun y => O.indicator P (p, y) :=
      HasCompactSupport.intro (hPs.isCompact.image continuous_snd) fun y hy =>
        image_eq_zero_of_notMem_tsupport fun h => hy ⟨_, h, rfl⟩
    have hder : (fun y => B (p, y)) = deriv fun y => O.indicator P (p, y) := funext fun y => by
      have := ((hPc.differentiable one_ne_zero (p, y)).hasFDerivAt.comp_hasDerivAt y
        ((hasDerivAt_const y p).prodMk (hasDerivAt_id y))).deriv
      simpa [Function.comp_def] using this.symm
    rw [hder, hsup.integral_Ioi_deriv_eq hline 0]
  have hB0 : ∫ q in univ ×ˢ Ioi (0 : ℝ), B q ∂(volume.prod volume) =
      -∫ p in {p : ℝ | (p, (0 : ℝ)) ∈ O}, P (p, 0) := by
    rw [setIntegral_prod _ hBi.integrableOn, setIntegral_univ, ← integral_neg,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero
        (s := {p : ℝ | (p, (0 : ℝ)) ∈ O}) (f := fun p => ∫ y in Ioi (0 : ℝ), B (p, y))]
    · refine setIntegral_congr_fun ((hO.preimage (by fun_prop :
        Continuous fun p : ℝ => ((p, (0 : ℝ)) : (ℝ × ℝ)))).measurableSet) fun p hp => ?_
      rw [hslice p, indicator_of_mem (show ((p, (0 : ℝ)) : (ℝ × ℝ)) ∈ O from hp)]
    · intro p hp
      rw [hslice p, indicator_of_notMem (by simpa using hp), neg_zero]
  rw [hA0, hB0, zero_sub, neg_neg]

namespace EdgeParam

variable {F C : Set (EuclideanSpace ℝ (Fin 3))} (c d : EdgeParam F C) (Ω : EuclideanSpace ℝ (Fin 3)
    → EuclideanSpace ℝ (Fin 3) →L[ℝ] (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ)

/-- The part of the domain of a parametrisation over the open half-plane. -/
def upper : Set (ℝ × ℝ) := c.dom ∩ {q | 0 < q.2}

/-- The parameters of the edge. -/
def axis : Set ℝ := {p | (p, (0 : ℝ)) ∈ c.dom}

/-- The upper part of the domain is open. -/
theorem isOpen_upper : IsOpen c.upper := c.isOpen_dom.inter isOpen_upperHalfPlane

/-- The pullback of a twisted form by a parametrisation. -/
def pullForm (q : (ℝ × ℝ)) (ξ : (ℝ × ℝ)) : ℝ := Ω (c.param q) (c.normal q) (fderiv ℝ c.param q ξ)

/-- The exterior derivative of the pullback. -/
def curl (q : (ℝ × ℝ)) : ℝ :=
  fderiv ℝ (fun r => c.pullForm Ω r (0, 1)) q (1, 0) -
    fderiv ℝ (fun r => c.pullForm Ω r (1, 0)) q (0, 1)

/-- The product of the differential of a function with the pullback. -/
def wedge (r : EuclideanSpace ℝ (Fin 3) → ℝ) (q : (ℝ × ℝ)) : ℝ :=
  fderiv ℝ r (c.param q) (fderiv ℝ c.param q (1, 0)) * c.pullForm Ω q (0, 1) -
    fderiv ℝ r (c.param q) (fderiv ℝ c.param q (0, 1)) * c.pullForm Ω q (1, 0)

variable {Ω} {W : Set (EuclideanSpace ℝ (Fin 3))}

/-- The pullback of a form smooth near the surface is smooth. -/
theorem contDiffOn_pullForm (hΩ : ContDiffOn ℝ ∞ Ω W) (ξ : (ℝ × ℝ)) :
    ContDiffOn ℝ ∞ (fun q => c.pullForm Ω q ξ) (c.dom ∩ c.param ⁻¹' W) :=
  ((hΩ.comp (c.contDiffOn_param.mono inter_subset_left) fun _ h => h.2).clm_apply
    (c.contDiffOn_normal.mono inter_subset_left)).clm_apply
    (((c.contDiffOn_param.fderiv_of_isOpen c.isOpen_dom (by simp)).clm_apply
      contDiffOn_const).mono inter_subset_left)

variable (Ω)

/-- The pullbacks by two parametrisations differ by the sign of the change of parameters. -/
theorem pullForm_change {q : (ℝ × ℝ)} (hq : q ∈ c.common d) (h0 : 0 < q.2) (ξ : (ℝ × ℝ)) :
    |(fderiv ℝ (c.change d) q).det| * c.pullForm Ω q ξ = (fderiv ℝ (c.change d) q).det *
      d.pullForm Ω (c.change d q) (fderiv ℝ (c.change d) q ξ) := by
  have hN := c.normal_change d hq h0
  unfold pullForm
  rw [← c.fderiv_param_comp_change d hq h0, (c.param_change d hq h0.le).2.2]
  have := congrArg (fun n => Ω (c.param q) n (fderiv ℝ c.param q ξ)) hN
  simpa only [map_smul, smul_apply, smul_eq_mul] using this

/-- The product with the differential of a function is a density. -/
theorem wedge_change {q : (ℝ × ℝ)} (hq : q ∈ c.common d) (h0 : 0 < q.2)
    (r : EuclideanSpace ℝ (Fin 3) → ℝ) :
    c.wedge Ω r q = |(fderiv ℝ (c.change d) q).det| * d.wedge Ω r (c.change d q) := by
  have hne : |(fderiv ℝ (c.change d) q).det| ≠ 0 :=
    abs_ne_zero.2 (c.det_change_ne_zero d hq h0)
  refine mul_left_cancel₀ hne ?_
  have hp1 := c.pullForm_change d Ω hq h0 (1, 0)
  have hp2 := c.pullForm_change d Ω hq h0 (0, 1)
  rw [← mul_assoc, abs_mul_abs_self]
  unfold wedge
  rw [c.fderiv_param_comp_change d hq h0, c.fderiv_param_comp_change d hq h0,
    (c.param_change d hq h0.le).2.2]
  set A := fderiv ℝ (c.change d) q with hA
  set D := fderiv ℝ d.param (c.change d q) with hD
  set δ := fderiv ℝ r (c.param q) with hδ
  have hlin : ∀ ξ : (ℝ × ℝ), D ξ = ξ.1 • D (1, 0) + ξ.2 • D (0, 1) := fun ξ => by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  have hform : ∀ ξ : (ℝ × ℝ), d.pullForm Ω (c.change d q) ξ =
      ξ.1 * d.pullForm Ω (c.change d q) (1, 0) + ξ.2 * d.pullForm Ω (c.change d q) (0, 1) :=
    fun ξ => by
      unfold pullForm
      rw [← hD, hlin ξ, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hform (A (1, 0))] at hp1
  rw [hform (A (0, 1))] at hp2
  rw [hlin (A (1, 0)), hlin (A (0, 1))]
  simp only [map_add, map_smul, smul_eq_mul]
  rw [det_plane] at hp1 hp2 ⊢
  linear_combination ((A (1, 0)).1 * δ (D (1, 0)) + (A (1, 0)).2 * δ (D (0, 1))) * hp2 -
    ((A (0, 1)).1 * δ (D (1, 0)) + (A (0, 1)).2 * δ (D (0, 1))) * hp1

/-- **The change of variables** between two parametrisations. -/
theorem setIntegral_change (h : (ℝ × ℝ) → ℝ) :
    ∫ q in c.common d ∩ {q | 0 < q.2}, |(fderiv ℝ (c.change d) q).det| * h (c.change d q) =
      ∫ q in d.common c ∩ {q | 0 < q.2}, h q := by
  have himg : c.change d '' (c.common d ∩ {q | 0 < q.2}) = d.common c ∩ {q | 0 < q.2} := by
    refine Subset.antisymm ?_ fun r hr => ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨(c.param_change d hq.1 (le_of_lt hq.2)).1, c.change_snd_pos d hq.1 hq.2⟩
    · exact ⟨d.change c r, ⟨(d.param_change c hr.1 (le_of_lt hr.2)).1,
        d.change_snd_pos c hr.1 hr.2⟩, d.change_change c hr.1 (le_of_lt hr.2)⟩
  have hinj : InjOn (c.change d) (c.common d ∩ {q | 0 < q.2}) := fun q hq q' hq' h => by
    rw [← c.change_change d hq.1 (le_of_lt hq.2), h, c.change_change d hq'.1 (le_of_lt hq'.2)]
  have hopen := (c.isOpen_common d).inter isOpen_upperHalfPlane
  have := integral_image_eq_integral_abs_det_fderiv_smul volume hopen.measurableSet
    (f' := fderiv ℝ (c.change d)) (fun q hq =>
      (((c.contDiffOn_change d).contDiffAt ((c.isOpen_common d).mem_nhds hq.1)).differentiableAt
        (by simp)).hasFDerivAt.hasFDerivWithinAt) hinj h
  rw [himg] at this
  simpa [smul_eq_mul] using this.symm

/-- A density that lives where two parametrisations overlap has the same integral in both. -/
theorem setIntegral_upper_change {g h : (ℝ × ℝ) → ℝ} (hg : ∀ q ∈ c.upper \ c.common d, g q = 0)
    (hh : ∀ q ∈ d.upper \ d.common c, h q = 0)
    (hgh : ∀ q ∈ c.common d, 0 < q.2 →
      g q = |(fderiv ℝ (c.change d) q).det| * h (c.change d q)) :
    ∫ q in c.upper, g q = ∫ q in d.upper, h q := by
  have hsub : ∀ c d : EdgeParam F C, c.common d ∩ {q | 0 < q.2} ⊆ c.upper := fun c d q hq =>
    ⟨hq.1.1, hq.2⟩
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero c.isOpen_upper.measurableSet (hsub c d)
      fun q hq => hg q ⟨hq.1, fun h => hq.2 ⟨h, hq.1.2⟩⟩,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero d.isOpen_upper.measurableSet (hsub d c)
      fun q hq => hh q ⟨hq.1, fun h => hq.2 ⟨h, hq.1.2⟩⟩, ← c.setIntegral_change d h]
  exact setIntegral_congr_fun ((c.isOpen_common d).inter isOpen_upperHalfPlane).measurableSet
    fun q hq => hgh q hq.1 hq.2

/-- A compact set of space in the domain of the chart has compact parameters. -/
theorem isCompact_preimage {T : Set (EuclideanSpace ℝ (Fin 3))} (hT : IsCompact T) (hTs : T ⊆
    c.chart.source) :
    IsCompact (EdgeParam.planeEmb ⁻¹' (c.chart '' T)) ∧ EdgeParam.planeEmb ⁻¹' (c.chart '' T) ⊆
        c.dom ∧
      ∀ q ∈ c.dom, c.param q ∈ T → q ∈ EdgeParam.planeEmb ⁻¹' (c.chart '' T) := by
  have hcl : Topology.IsClosedEmbedding (planeEmb : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 3)) :=
    planeEmb.toLinearMap.isClosedEmbedding_of_injective
      (LinearMap.ker_eq_bot.2 fun ξ η h => Prod.ext
        (by simpa using congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) h)
        (by simpa using congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 1) h))
  refine ⟨hcl.isCompact_preimage
    (hT.image_of_continuousOn (c.chart.continuousOn.mono hTs)), ?_, fun q hq hqT => ?_⟩
  · exact preimage_mono (image_subset_iff.2 fun x hx => c.chart.map_source (hTs hx))
  · exact ⟨c.param q, hqT, c.chart_param hq⟩

end EdgeParam

variable {F C : Set (EuclideanSpace ℝ (Fin 3))} {W : Set (EuclideanSpace ℝ (Fin 3))}

/-- A compact surface with closed edge has a finite partition of unity subordinate to half-plane
charts, inside a given open set containing the surface. -/
theorem exists_edgePartition (hF : IsCompact F) (hC : IsClosed C)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    (hW : IsOpen W) (hFW : F ⊆ W) :
    ∃ (s : Finset (EuclideanSpace ℝ (Fin 3))) (c : s → EdgeParam F C)
      (ρ : s → EuclideanSpace ℝ (Fin 3) → ℝ),
      (∀ i, ContDiff ℝ ∞ (ρ i) ∧ HasCompactSupport (ρ i) ∧
        tsupport (ρ i) ⊆ (c i).chart.source ∩ W) ∧
      ∀ x ∈ F, ∑ i, ρ i x = 1 := by
  classical
  have hc : ∀ p ∈ F, ∃ c : EdgeParam F C, p ∈ c.chart.source :=
    fun p hp => exists_edgeParam hC hint hedge hp
  rcases F.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact ⟨∅, fun i => absurd i.2 (Finset.notMem_empty _),
      fun i => absurd i.2 (Finset.notMem_empty _), fun i => absurd i.2 (Finset.notMem_empty _),
      fun x hx => absurd hx (notMem_empty _)⟩
  have : Nonempty (EdgeParam F C) := ⟨(hc p₀ hp₀).choose⟩
  choose! c hcs using hc
  have hb : ∀ p ∈ F, ∃ χ : EuclideanSpace ℝ (Fin 3) → ℝ, tsupport χ ⊆ (c p).chart.source ∩ W ∧
      HasCompactSupport χ ∧
      ContDiff ℝ ∞ χ ∧ range χ ⊆ Icc 0 1 ∧ χ p = 1 := fun p hp =>
    exists_contDiff_tsupport_subset
      (((c p).chart.open_source.inter hW).mem_nhds ⟨hcs p hp, hFW hp⟩)
  choose! χ hχU hχc hχs hχr hχ1 using hb
  obtain ⟨s, hsF, hcov⟩ := hF.elim_nhds_subcover (fun p => {q | 0 < χ p q}) fun p hp =>
    (isOpen_lt continuous_const (hχs p hp).continuous).mem_nhds (by simp [hχ1 p hp])
  have hχ0 : ∀ p ∈ s, ∀ q, 0 ≤ χ p q := fun p hp q => (hχr p (hsF p hp) (mem_range_self q)).1
  set S : EuclideanSpace ℝ (Fin 3) → ℝ := fun q => ∑ p ∈ s, χ p q with hSdef
  have hS : ContDiff ℝ ∞ S := ContDiff.sum fun p hp => hχs p (hsF p hp)
  obtain ⟨x₁, hx₁, hmin⟩ := hF.exists_isMinOn ⟨p₀, hp₀⟩ hS.continuous.continuousOn
  have hm : 0 < S x₁ := by
    obtain ⟨p, hp, hpq⟩ := mem_iUnion₂.1 (hcov hx₁)
    exact Finset.sum_pos' (fun i hi => hχ0 i hi x₁) ⟨p, hp, hpq⟩
  set m := S x₁ with hmdef
  set η : ℝ → ℝ := fun u => Real.smoothTransition ((2 * u - m) / m) / u with hη
  have hηs : ContDiff ℝ ∞ η := by
    rw [contDiff_iff_contDiffAt]
    intro u
    by_cases hu : u < m / 2
    · refine contDiffAt_const.congr_of_eventuallyEq (f := fun _ => (0 : ℝ)) ?_
      filter_upwards [Iio_mem_nhds hu] with v hv
      rw [hη]
      simp only
      rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (by linarith [mem_Iio.1 hv]) hm.le), zero_div]
    · exact ((Real.smoothTransition.contDiff.comp
        (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const m)).contDiffAt).div
          contDiffAt_id (by linarith [not_lt.1 hu])
  refine ⟨s, fun i => c i.1, fun i q => χ i.1 q * η (S q), fun i => ⟨?_, ?_, ?_⟩, fun x hx => ?_⟩
  · exact (hχs _ (hsF _ i.2)).mul (hηs.comp hS)
  · exact (hχc _ (hsF _ i.2)).mul_right
  · exact (tsupport_mul_subset_left (f := χ i.1) (g := fun q => η (S q))).trans
      (hχU _ (hsF _ i.2))
  · rw [← Finset.sum_mul, Finset.sum_coe_sort s fun p => χ p x]
    have h1 : m ≤ S x := hmin hx
    have h2 : Real.smoothTransition ((2 * S x - m) / m) = 1 :=
      Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hm]; linarith)
    show S x * η (S x) = 1
    rw [hη]
    simp only
    rw [h2, mul_div_cancel₀ _ (by linarith)]

/-- **Stokes' formula on a surface with edge.**  For a finite partition of unity subordinate to
half-plane parametrisations and a twisted form that is smooth near the surface, the integrals of
the exterior derivative add up to the integrals of the form over the edge. -/
theorem sum_setIntegral_mul_curl_eq {ι : Type*} [Fintype ι] {c : ι → EdgeParam F C}
    {ρ : ι → EuclideanSpace ℝ (Fin 3) → ℝ} {Ω : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)
        →L[ℝ] (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ} (hW : IsOpen W) (hFW : F ⊆ W)
    (hΩ : ContDiffOn ℝ ∞ Ω W)
    (hρ : ∀ i, ContDiff ℝ ∞ (ρ i) ∧ HasCompactSupport (ρ i) ∧
      tsupport (ρ i) ⊆ (c i).chart.source ∩ W)
    (hsum : ∀ x ∈ F, ∑ i, ρ i x = 1) :
    ∑ i, ∫ q in (c i).upper, ρ i ((c i).param q) * (c i).curl Ω q =
      ∑ i, ∫ p in (c i).axis, ρ i ((c i).param (p, 0)) * (c i).pullForm Ω (p, 0) (1, 0) := by
  set O : ι → Set (ℝ × ℝ) := fun i => (c i).dom ∩ (c i).param ⁻¹' W with hO
  have hOo : ∀ i, IsOpen (O i) := fun i =>
    (c i).contDiffOn_param.continuousOn.isOpen_inter_preimage (c i).isOpen_dom hW
  set K : ι → Set (ℝ × ℝ) := fun i => EdgeParam.planeEmb ⁻¹' ((c i).chart '' tsupport (ρ i)) with hK
  have hKc : ∀ i, IsCompact (K i) := fun i =>
    ((c i).isCompact_preimage (hρ i).2.1 ((hρ i).2.2.trans inter_subset_left)).1
  have hKdom : ∀ i, K i ⊆ (c i).dom := fun i =>
    ((c i).isCompact_preimage (hρ i).2.1 ((hρ i).2.2.trans inter_subset_left)).2.1
  have hKO : ∀ i, K i ⊆ O i := fun i q hq => by
    refine ⟨hKdom i hq, ?_⟩
    obtain ⟨x, hx, he⟩ := hq
    show (c i).param q ∈ W
    rw [EdgeParam.param, Function.comp_apply, ← he,
      (c i).chart.left_inv ((hρ i).2.2 hx).1]
    exact ((hρ i).2.2 hx).2
  have hvan : ∀ i, ∀ q ∈ (c i).dom \ K i, (c i).param q ∉ tsupport (ρ i) := fun i q hq h =>
    hq.2 (((c i).isCompact_preimage (hρ i).2.1 ((hρ i).2.2.trans inter_subset_left)).2.2 q hq.1 h)
  have hupper : ∀ i, (c i).upper ⊆ O i := fun i q hq =>
    ⟨hq.1, hFW ((c i).param_mem hq.1 (le_of_lt hq.2))⟩
  have hupper' : ∀ i, O i ∩ {q | 0 < q.2} = (c i).upper := fun i =>
    Subset.antisymm (fun q hq => ⟨hq.1.1, hq.2⟩) fun q hq => ⟨hupper i hq, hq.2⟩
  have haxis : ∀ i, {p : ℝ | (p, (0 : ℝ)) ∈ O i} = (c i).axis := fun i =>
    Subset.antisymm (fun p hp => hp.1) fun p hp => ⟨hp, hFW ((c i).param_mem hp le_rfl)⟩
  have hη : ∀ i ξ, ContDiffOn ℝ ∞ (fun q => (c i).pullForm Ω q ξ) (O i) := fun i ξ =>
    (c i).contDiffOn_pullForm hΩ ξ
  have hf : ∀ i j, ContDiffOn ℝ ∞ (fun q => ρ j ((c i).param q)) (O i) := fun i j =>
    (hρ j).1.comp_contDiffOn ((c i).contDiffOn_param.mono inter_subset_left)
  have hdρ : ∀ i j ξ, ContinuousOn
      (fun q => fderiv ℝ (ρ j) ((c i).param q) (fderiv ℝ (c i).param q ξ)) (O i) := fun i j ξ =>
    ((((hρ j).1.continuous_fderiv (by simp)).comp_continuousOn
      ((c i).contDiffOn_param.continuousOn.mono inter_subset_left))).clm_apply
      ((((c i).contDiffOn_param.continuousOn_fderiv_of_isOpen (c i).isOpen_dom (by simp)).clm_apply
        continuousOn_const).mono inter_subset_left)
  -- Stokes in each parametrisation
  have hchart : ∀ i, ∫ q in (c i).upper, ρ i ((c i).param q) * (c i).curl Ω q =
      (∫ p in (c i).axis, ρ i ((c i).param (p, 0)) * (c i).pullForm Ω (p, 0) (1, 0)) -
        ∫ q in (c i).upper, (c i).wedge Ω (ρ i) q := by
    intro i
    have hP : ContDiffOn ℝ ∞
        (fun q => ρ i ((c i).param q) * (c i).pullForm Ω q (1, 0)) (O i) := (hf i i).mul (hη i _)
    have hQ : ContDiffOn ℝ ∞
        (fun q => ρ i ((c i).param q) * (c i).pullForm Ω q (0, 1)) (O i) := (hf i i).mul (hη i _)
    have h0 : ∀ ξ, ∀ q ∈ O i \ K i, ρ i ((c i).param q) * (c i).pullForm Ω q ξ = 0 :=
      fun ξ q hq => by
        rw [image_eq_zero_of_notMem_tsupport (hvan i q ⟨hq.1.1, hq.2⟩), zero_mul]
    have hst := setIntegral_curl_halfPlane (hOo i) (hKc i) (hKO i) (hP.of_le (by simp))
      (hQ.of_le (by simp)) (h0 (1, 0)) (h0 (0, 1))
    rw [hupper' i, haxis i] at hst
    rw [← hst, eq_sub_iff_add_eq, ← integral_add ?_ ?_]
    · refine setIntegral_congr_fun (c i).isOpen_upper.measurableSet fun q hq => ?_
      have hd : ∀ ξ : (ℝ × ℝ), DifferentiableAt ℝ (fun r => (c i).pullForm Ω r ξ) q := fun ξ =>
        ((hη i ξ).contDiffAt ((hOo i).mem_nhds (hupper i hq))).differentiableAt (by simp)
      have hρd : HasFDerivAt (fun r => ρ i ((c i).param r))
          ((fderiv ℝ (ρ i) ((c i).param q)).comp (fderiv ℝ (c i).param q)) q :=
        ((hρ i).1.differentiable (by simp) _).hasFDerivAt.comp q
          ((c i).hasFDerivAt_param hq.1)
      rw [(hρd.mul (hd (0, 1)).hasFDerivAt).fderiv (f := fun r =>
          ρ i ((c i).param r) * (c i).pullForm Ω r (0, 1)),
        (hρd.mul (hd (1, 0)).hasFDerivAt).fderiv (f := fun r =>
          ρ i ((c i).param r) * (c i).pullForm Ω r (1, 0))]
      simp only [EdgeParam.curl, EdgeParam.wedge, add_apply, smul_apply,
        ContinuousLinearMap.comp_apply, smul_eq_mul]
      ring
    · refine integrableOn_of_vanishing (O := O i) (K := K i) ?_ (hKc i) (hKO i)
        (c i).isOpen_upper.measurableSet (hupper i) fun q hq => by
          rw [image_eq_zero_of_notMem_tsupport (hvan i q ⟨hq.1.1, hq.2⟩), zero_mul]
      exact (hf i i).continuousOn.mul
        ((((hη i (0, 1)).continuousOn_fderiv_of_isOpen (hOo i) (by simp)).clm_apply
          continuousOn_const).sub
          (((hη i (1, 0)).continuousOn_fderiv_of_isOpen (hOo i) (by simp)).clm_apply
          continuousOn_const))
    · refine integrableOn_of_vanishing (O := O i) (K := K i) ?_ (hKc i) (hKO i)
        (c i).isOpen_upper.measurableSet (hupper i) fun q hq => by
          have h := fderiv_of_notMem_tsupport (𝕜 := ℝ) (hvan i q ⟨hq.1.1, hq.2⟩)
          simp [EdgeParam.wedge, h]
      exact ((hdρ i i _).mul (hη i _).continuousOn).sub
        ((hdρ i i _).mul (hη i _).continuousOn)
  -- the differentials of the partition cancel
  have hcancel : ∑ i, ∫ q in (c i).upper, (c i).wedge Ω (ρ i) q = 0 := by
    have hint : ∀ i j k, (∀ q ∈ (c i).dom \ K i,
        ρ j ((c i).param q) * (c i).wedge Ω (ρ k) q = 0) →
        IntegrableOn (fun q => ρ j ((c i).param q) * (c i).wedge Ω (ρ k) q) (c i).upper :=
      fun i j k h => integrableOn_of_vanishing (O := O i) (K := K i)
        ((hf i j).continuousOn.mul (((hdρ i k _).mul (hη i _).continuousOn).sub
          ((hdρ i k _).mul (hη i _).continuousOn))) (hKc i) (hKO i)
        (c i).isOpen_upper.measurableSet (hupper i) fun q hq => h q ⟨hq.1.1, hq.2⟩
    have hint₁ : ∀ i j, IntegrableOn (fun q => ρ j ((c i).param q) * (c i).wedge Ω (ρ i) q)
        (c i).upper := fun i j => hint i j i fun q hq => by
      simp [EdgeParam.wedge, fderiv_of_notMem_tsupport (𝕜 := ℝ) (hvan i q hq)]
    have hint₂ : ∀ i k, IntegrableOn (fun q => ρ i ((c i).param q) * (c i).wedge Ω (ρ k) q)
        (c i).upper := fun i k => hint i i k fun q hq => by
      rw [image_eq_zero_of_notMem_tsupport (hvan i q hq), zero_mul]
    have hswap : ∀ i j, ∫ q in (c i).upper, ρ j ((c i).param q) * (c i).wedge Ω (ρ i) q =
        ∫ q in (c j).upper, ρ j ((c j).param q) * (c j).wedge Ω (ρ i) q := fun i j => by
      refine (c i).setIntegral_upper_change (c j) (fun q hq => ?_) (fun q hq => ?_)
        fun q hq h0 => ?_
      · have : (c i).param q ∉ tsupport (ρ j) := fun h =>
          hq.2 ⟨hq.1.1, ((hρ j).2.2 h).1⟩
        rw [image_eq_zero_of_notMem_tsupport this, zero_mul]
      · have : (c j).param q ∉ tsupport (ρ i) := fun h =>
          hq.2 ⟨hq.1.1, ((hρ i).2.2 h).1⟩
        simp [EdgeParam.wedge, fderiv_of_notMem_tsupport (𝕜 := ℝ) this]
      · rw [(c i).wedge_change (c j) Ω hq h0, ((c i).param_change (c j) hq h0.le).2.2]
        ring
    calc ∑ i, ∫ q in (c i).upper, (c i).wedge Ω (ρ i) q
        = ∑ i, ∑ j, ∫ q in (c i).upper, ρ j ((c i).param q) * (c i).wedge Ω (ρ i) q := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← integral_finsetSum _ fun j _ => hint₁ i j]
          refine setIntegral_congr_fun (c i).isOpen_upper.measurableSet fun q hq => ?_
          rw [← Finset.sum_mul, hsum _ ((c i).param_mem hq.1 (le_of_lt hq.2)), one_mul]
      _ = ∑ j, ∑ i, ∫ q in (c j).upper, ρ j ((c j).param q) * (c j).wedge Ω (ρ i) q := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => hswap i j
      _ = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [← integral_finsetSum _ fun i _ => hint₂ j i]
          refine setIntegral_eq_zero_of_forall_eq_zero fun q hq => ?_
          have hD : ∀ ξ : (ℝ × ℝ),
              ∑ i, fderiv ℝ (ρ i) ((c j).param q) (fderiv ℝ (c j).param q ξ) = 0 := fun ξ => by
            have h1 : HasFDerivAt (fun r => ∑ i, ρ i ((c j).param r))
                (∑ i, (fderiv ℝ (ρ i) ((c j).param q)).comp (fderiv ℝ (c j).param q)) q :=
              HasFDerivAt.fun_sum fun i _ => ((hρ i).1.differentiable (by simp) _).hasFDerivAt.comp
                q ((c j).hasFDerivAt_param hq.1)
            have h2 : (fun r => ∑ i, ρ i ((c j).param r)) =ᶠ[𝓝 q] fun _ => (1 : ℝ) := by
              filter_upwards [(c j).isOpen_upper.mem_nhds hq] with r hr
              exact hsum _ ((c j).param_mem hr.1 (le_of_lt hr.2))
            have h3 := h2.fderiv_eq (𝕜 := ℝ)
            rw [h1.fderiv, fderiv_const_apply] at h3
            have h4 := congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L ξ) h3
            simpa using h4
          rw [← Finset.mul_sum]
          simp only [EdgeParam.wedge, Finset.sum_sub_distrib, ← Finset.sum_mul, hD]
          ring
  rw [Finset.sum_congr rfl fun i _ => hchart i, Finset.sum_sub_distrib, hcancel, sub_zero]

end Knot
