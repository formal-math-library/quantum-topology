/-
Dilations of the half-space and its weighted norms.
-/
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Dilations of the half-space

On the half-space `ℝ⁴₊` with coordinates `(w, s)` the dilation by `r` multiplies the norm of
`s^λ L²` by `r^(λ - 2)` and preserves the edge vector fields `s ∂ᵤ`.  So `s⁻¹` times an operator
with constant coefficients in these fields is invertible only between spaces whose weights differ by
one.
-/

namespace FurtherTheorems.NahmPole

open MeasureTheory Set Filter Metric
open scoped ContDiff Distributions ENNReal Topology

section Parts

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  {U : TopologicalSpace.Opens E}

/-- The product of a continuous function with compact support in an open set and a function that is
continuous there is integrable. -/
theorem integrable_mul_of_continuousOn [IsFiniteMeasureOnCompacts μ] {g h : E → ℝ}
    (hg : Continuous g) (hc : HasCompactSupport g) (hU : tsupport g ⊆ U) (hh : ContinuousOn h U) :
    Integrable (fun z => g z * h z) μ :=
  (integrableOn_iff_integrable_of_support_subset fun _ hz =>
    subset_tsupport g fun h => hz (by simp [h])).1
      ((hg.continuousOn.mul (hh.mono hU)).integrableOn_compact hc.isCompact)

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]

/-- Integration by parts against a test function. -/
theorem setIntegral_fderiv_mul_eq {h : E → ℝ} (hh : ContDiffOn ℝ 1 h U) (χ : 𝓓(U, ℝ)) (v : E) :
    ∫ z in U, fderiv ℝ χ z v * h z ∂μ = -∫ z in U, χ z * fderiv ℝ h z v ∂μ := by
  have hout : ∀ z ∉ (U : Set E), z ∉ tsupport χ := fun z hz h => hz (χ.tsupport_subset h)
  have h0 : ∀ z, z ∉ tsupport χ → fderiv ℝ χ z v = 0 := fun z hz => by
    simp [fderiv_of_notMem_tsupport ℝ hz]
  have hd : tsupport (fun z => fderiv ℝ χ z v) ⊆ tsupport χ :=
    closure_minimal (fun z hz => by_contra fun h => hz (h0 z h)) isClosed_closure
  have hχ : Continuous fun z => fderiv ℝ χ z v :=
    (χ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [h0 z (hout z hz), zero_mul],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport (hout z hz), zero_mul],
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable, neg_neg]
  · exact integrable_mul_of_continuousOn hχ (χ.hasCompactSupport.mono' (subset_closure.trans hd))
      (hd.trans χ.tsupport_subset) hh.continuousOn
  · exact integrable_mul_of_continuousOn χ.continuous χ.hasCompactSupport χ.tsupport_subset
      ((hh.continuousOn_fderiv_of_isOpen U.isOpen le_rfl).clm_apply continuousOn_const)
  · exact integrable_mul_of_continuousOn χ.continuous χ.hasCompactSupport χ.tsupport_subset
      hh.continuousOn
  · exact fun z _ => (χ.contDiff.differentiable (by simp)) z
  · exact fun z hz => (hh.differentiableOn one_ne_zero).differentiableAt
      (U.isOpen.mem_nhds (χ.tsupport_subset hz))

end Parts

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivatives `s ∂ᵤ u` of a continuously differentiable function are weak ones. -/
theorem setIntegral_edge_eq {U : TopologicalSpace.Opens (Fin 4 → ℝ)} (hU : ∀ z ∈ U, z 3 ≠ 0)
    {u : (Fin 4 → ℝ) → V} (hu : ContDiffOn ℝ 1 u U) (χ : 𝓓(U, ℝ)) (ℓ : V →L[ℝ] ℝ) (μ : Fin 4) :
    ∫ z in U, fderiv ℝ χ z (Pi.single μ 1) * ℓ (u z) =
      -∫ z in U, χ z / z 3 * ℓ (z 3 • fderiv ℝ u z (Pi.single μ 1)) := by
  refine (setIntegral_fderiv_mul_eq (h := fun z => ℓ (u z)) (ℓ.contDiff.comp_contDiffOn hu) χ
    _).trans (congrArg Neg.neg (setIntegral_congr_fun U.isOpen.measurableSet fun z hz => ?_))
  have hd : DifferentiableAt ℝ u z := (hu.differentiableOn one_ne_zero).differentiableAt
    (U.isOpen.mem_nhds hz)
  have h1 : fderiv ℝ (fun z => ℓ (u z)) z = ℓ.comp (fderiv ℝ u z) :=
    (ℓ.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  have hz0 := hU z hz
  simp only [h1, ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul]
  field_simp

/-- The half-space is open. -/
theorem isOpen_pos_three : IsOpen {z : Fin 4 → ℝ | 0 < z 3} :=
  isOpen_lt continuous_const (continuous_apply 3)

variable {ν : ℝ → Measure (Fin 4 → ℝ)} (hν : ∀ lam, ν lam = (volume.restrict
  {z : Fin 4 → ℝ | 0 < z 3}).withDensity fun z => ENNReal.ofReal (z 3 ^ (-2 * lam)))

include hν

/-- The measure `s^(-2λ) dw ds` on the half-space under a dilation. -/
theorem map_smul_weighted (lam : ℝ) {r : ℝ} (hr : 0 < r) :
    (ν lam).map (r • ·) = ENNReal.ofReal (r ^ (2 * lam - 4)) • ν lam := by
  have hmr : Measurable fun z : Fin 4 → ℝ => r • z := measurable_const_smul r
  have hm : Measurable fun z : Fin 4 → ℝ => ENNReal.ofReal (z 3 ^ (-2 * lam)) := by fun_prop
  have hH := isOpen_pos_three.measurableSet
  refine Measure.ext fun S hS => ?_
  have h1 : ∀ S, MeasurableSet S → ν lam S = ∫⁻ z, (S ∩ {z : Fin 4 → ℝ | 0 < z 3}).indicator
      (fun z => ENNReal.ofReal (z 3 ^ (-2 * lam))) z := fun S hS => by
    rw [hν, withDensity_apply _ hS, Measure.restrict_restrict hS, lintegral_indicator (hS.inter hH)]
  rw [Measure.map_apply hmr hS, Measure.smul_apply, h1 _ (hmr hS), h1 _ hS, smul_eq_mul]
  have h2 : ∀ z : Fin 4 → ℝ, ((r • ·) ⁻¹' S ∩ {z : Fin 4 → ℝ | 0 < z 3}).indicator
      (fun z => ENNReal.ofReal (z 3 ^ (-2 * lam))) z = ENNReal.ofReal (r ^ (2 * lam)) *
        (S ∩ {z : Fin 4 → ℝ | 0 < z 3}).indicator
          (fun z => ENNReal.ofReal (z 3 ^ (-2 * lam))) (r • z) := by
    intro z
    have h3 : z ∈ (r • ·) ⁻¹' S ∩ {z : Fin 4 → ℝ | 0 < z 3} ↔
        r • z ∈ S ∩ {z : Fin 4 → ℝ | 0 < z 3} :=
      and_congr_right fun _ => (mul_pos_iff_of_pos_left hr).symm
    by_cases hz : z ∈ (r • ·) ⁻¹' S ∩ {z : Fin 4 → ℝ | 0 < z 3}
    · have hz0 : 0 < z 3 := hz.2
      rw [indicator_of_mem hz, indicator_of_mem (h3.1 hz), ← ENNReal.ofReal_mul (by positivity),
        Pi.smul_apply, smul_eq_mul, Real.mul_rpow hr.le hz0.le, ← mul_assoc, ← Real.rpow_add hr]
      simp
    · rw [indicator_of_notMem hz, indicator_of_notMem (mt h3.2 hz), mul_zero]
  have hind : Measurable ((S ∩ {z : Fin 4 → ℝ | 0 < z 3} : Set (Fin 4 → ℝ)).indicator
      fun z => ENNReal.ofReal (z 3 ^ (-2 * lam))) := hm.indicator (hS.inter hH)
  have h4 := lintegral_const_mul (μ := volume) (ENNReal.ofReal (r ^ (2 * lam))) (hind.comp hmr)
  have h5 := lintegral_map (μ := volume) hind hmr
  simp only [Function.comp_apply] at h4
  simp only [h2]
  rw [h4, ← h5, Measure.map_addHaar_smul volume hr.ne', lintegral_smul_measure, smul_eq_mul,
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [abs_of_nonneg (by positivity), Module.finrank_fin_fun, Real.rpow_sub hr, div_eq_mul_inv]
  norm_cast

omit [NormedSpace ℝ V] in
/-- The weighted norms under a dilation. -/
theorem eLpNorm_comp_smul_weighted (g : (Fin 4 → ℝ) → V) (lam : ℝ) {r : ℝ} (hr : 0 < r) :
    eLpNorm (fun z => g (r • z)) 2 (ν lam) =
      ENNReal.ofReal (r ^ (lam - 2)) * eLpNorm g 2 (ν lam) := by
  have h1 : MeasurableEmbedding fun z : Fin 4 → ℝ => r • z :=
    (Homeomorph.smulOfNeZero r hr.ne').measurableEmbedding
  refine (h1.eLpNorm_map_measure (p := 2) (g := g) (μ := ν lam)).symm.trans ?_
  rw [map_smul_weighted hν lam hr, eLpNorm_smul_measure_of_ne_top ENNReal.ofNat_ne_top, smul_eq_mul,
    ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul hr.le]
  norm_num
  congr 3
  ring

/-- What holds almost everywhere for the weighted measure does so for the volume. -/
theorem ae_restrict_of_ae_weighted {lam : ℝ} {p : (Fin 4 → ℝ) → Prop}
    (h : ∀ᵐ z ∂ν lam, p z) : ∀ᵐ z ∂volume.restrict {z : Fin 4 → ℝ | 0 < z 3}, p z := by
  rw [hν] at h
  filter_upwards [(ae_withDensity_iff (by fun_prop)).1 h,
    ae_restrict_mem isOpen_pos_three.measurableSet] with z hz hz0
  exact hz (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hz0 _)).ne'

omit [NormedSpace ℝ V] in
/-- A continuous function with compact support in the half-space lies in every weighted space. -/
theorem memLp_weighted {f : (Fin 4 → ℝ) → V} (hf : Continuous f) {K : Set (Fin 4 → ℝ)}
    (hK : IsCompact K) (hKS : K ⊆ {z | 0 < z 3}) (h0 : ∀ z ∉ K, f z = 0) (lam : ℝ) :
    MemLp f 2 (ν lam) := by
  have hfin : ν lam K < ⊤ := by
    rw [hν, withDensity_apply _ hK.measurableSet, Measure.restrict_restrict hK.measurableSet,
      inter_eq_self_of_subset_left hKS]
    exact Integrable.lintegral_lt_top (((continuous_apply 3).continuousOn.rpow_const
      fun z hz => Or.inl (ne_of_gt (hKS hz))).integrableOn_compact hK)
  have : IsFiniteMeasure ((ν lam).restrict K) := ⟨by simpa using hfin⟩
  rw [← indicator_eq_self.2 fun z hz => by_contra fun h => hz (h0 z h),
    memLp_indicator_iff_restrict hK.measurableSet]
  exact hf.memLp_of_hasCompactSupport (HasCompactSupport.intro hK h0)

/-- The weighted spaces between which `s⁻¹` times an operator with constant coefficients in the edge
vector fields is an isomorphism have weights that differ by one. -/
theorem eq_add_one_of_dilation {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial V]
    {E : Submodule ℝ F} {a : Fin 4 → V →L[ℝ] F} {b : V →L[ℝ] F} {α β : ℝ}
    {S : Submodule ℝ (Lp (V × (Fin 4 → V)) 2 (ν α))}
    (hS : ∀ u : (Fin 4 → ℝ) → V, ContDiff ℝ ∞ u → ∀ f : Lp (V × (Fin 4 → V)) 2 (ν α),
      f =ᵐ[ν α] (fun z => (u z, fun μ => z 3 • fderiv ℝ u z (Pi.single μ 1))) → f ∈ S)
    (T : S ≃L[ℝ] Lp E 2 (ν β))
    (hT : ∀ f, ∀ᵐ z ∂volume.restrict {z : Fin 4 → ℝ | 0 < z 3},
      (T f z : F) = (z 3)⁻¹ • (∑ μ, a μ ((f.1 z).2 μ) + b (f.1 z).1)) : α = β + 1 := by
  have hm := isOpen_pos_three.measurableSet
  obtain ⟨p, hp⟩ := exists_ne (0 : V)
  let c : Fin 4 → ℝ := fun _ => 1 / 2
  let κ : ContDiffBump c := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  have hκ : ∀ z : Fin 4 → ℝ, z ∉ closedBall c (1 / 4) → κ z = 0 := fun z hz =>
    κ.zero_of_le_dist (not_le.1 hz).le
  let u : (Fin 4 → ℝ) → V := fun z => κ z • p
  have hu : ContDiff ℝ ∞ u := κ.contDiff.smul contDiff_const
  -- the jet of `u` and of its dilations
  let J : (Fin 4 → ℝ) → V × (Fin 4 → V) := fun z =>
    (u z, fun μ => z 3 • fderiv ℝ u z (Pi.single μ 1))
  have hJ : Continuous J := hu.continuous.prodMk (continuous_pi fun μ => (continuous_apply 3).smul
    ((hu.continuous_fderiv (by simp)).clm_apply continuous_const))
  have hd : ∀ (r : ℝ) (z : Fin 4 → ℝ), (u (r • z), fun μ => z 3 • fderiv ℝ (fun z => u (r • z)) z
      (Pi.single μ 1)) = J (r • z) := fun r z => Prod.ext rfl (funext fun μ => by
    show z 3 • fderiv ℝ (fun z => u (r • z)) z _ = (r * z 3) • fderiv ℝ u (r • z) _
    rw [fderiv_comp_smul, smul_apply, smul_smul, mul_comm])
  have hH : ∀ z ∈ closedBall c (1 / 4), 0 < z 3 := fun z hz => by
    have h1 := (dist_le_pi_dist z c 3).trans (mem_closedBall.1 hz)
    rw [Real.dist_eq, show c 3 = 1 / 2 from rfl, abs_le] at h1
    linarith [h1.1]
  have hL : MemLp J 2 (ν α) := memLp_weighted hν hJ (isCompact_closedBall c (1 / 4)) hH
    (fun z hz => by
      have h1 : u =ᶠ[𝓝 z] 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw
        simp [u, hκ w hw]
      simp only [J, h1.fderiv_eq, h1.eq_of_nhds]
      simp [Pi.zero_def]) α
  let g : (Fin 4 → ℝ) → F := fun z => (z 3)⁻¹ • (∑ μ, a μ ((J z).2 μ) + b (J z).1)
  set N := (eLpNorm J 2 (ν α)).toReal
  set M := (eLpNorm g 2 (ν β)).toReal
  have hN : 0 < N := by
    refine ENNReal.toReal_pos (fun h0 => hp ?_) hL.eLpNorm_ne_top
    rw [eLpNorm_eq_zero_iff hL.1 two_ne_zero] at h0
    have h1 := Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_weighted hν h0) isOpen_pos_three
      hJ.continuousOn continuousOn_const (hH c (mem_closedBall_self (by norm_num)))
    have h2 : κ c • p = 0 := congrArg Prod.fst h1
    rwa [κ.one_of_mem_closedBall (mem_closedBall_self κ.rIn_pos.le), one_smul] at h2
  have hac : ∀ lam : ℝ, ν lam ≪ volume.restrict {z : Fin 4 → ℝ | 0 < z 3} := fun lam =>
    hν lam ▸ withDensity_absolutelyContinuous _ _
  have key : ∀ r : ℝ, 0 < r → r ^ (α - 2) * N ≤ ‖T.symm.toContinuousLinearMap‖ *
      (r * (r ^ (β - 2) * M)) := fun r hr => by
    have hLr : MemLp (fun z => J (r • z)) 2 (ν α) :=
      ⟨(hJ.comp (continuous_const_smul r)).aestronglyMeasurable, by
        rw [eLpNorm_comp_smul_weighted hν _ _ hr]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hL.2⟩
    let f : S := ⟨hLr.toLp _, hS (fun z => u (r • z)) (hu.comp (contDiff_const_smul r)) _
      (hLr.coeFn_toLp.trans (Eventually.of_forall fun z => (hd r z).symm))⟩
    have h1 : ‖f‖ = r ^ (α - 2) * N := by
      refine (congrArg ENNReal.toReal ((eLpNorm_congr_ae hLr.coeFn_toLp).trans
        (eLpNorm_comp_smul_weighted hν J α hr))).trans ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have h2 : ‖T f‖ = r * (r ^ (β - 2) * M) := by
      have h3 : ∀ᵐ z ∂volume.restrict {z : Fin 4 → ℝ | 0 < z 3},
          ‖T f z‖ = ‖(r • fun z => g (r • z)) z‖ := by
        filter_upwards [hT f, ae_restrict_of_ae_weighted hν hLr.coeFn_toLp, ae_restrict_mem hm]
          with z h3 h4 hz
        rw [Submodule.coe_norm, h3, h4, Pi.smul_apply, smul_smul, Pi.smul_apply, smul_eq_mul,
          mul_inv, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
      refine (congrArg ENNReal.toReal ((eLpNorm_congr_norm_ae ((hac β).ae_le h3)).trans
        (eLpNorm_const_smul _ _ _ _))).trans ?_
      rw [eLpNorm_comp_smul_weighted hν g β hr, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), Real.enorm_of_nonneg hr.le,
        ENNReal.toReal_ofReal hr.le]
    have h3 : ‖f‖ ≤ ‖T.symm.toContinuousLinearMap‖ * ‖T f‖ := by
      simpa using T.symm.toContinuousLinearMap.le_opNorm (T f)
    rwa [h1, h2] at h3
  by_contra h
  have he : α - β - 1 ≠ 0 := fun h0 => h (by linarith)
  set C := ‖T.symm.toContinuousLinearMap‖ * M / N
  have hC : 0 ≤ C := by positivity
  obtain ⟨r, hr, hr'⟩ : ∃ r : ℝ, 0 < r ∧ r ^ (α - β - 1) = C + 1 :=
    ⟨(C + 1) ^ (α - β - 1)⁻¹, by positivity, Real.rpow_inv_rpow (by positivity) he⟩
  have h1 := key r hr
  have h2 : r ^ (α - 2) = (C + 1) * (r * r ^ (β - 2)) := by
    rw [← hr', mul_comm r, ← Real.rpow_add_one hr.ne', ← Real.rpow_add hr]
    congr 1
    ring
  have h3 : ‖T.symm.toContinuousLinearMap‖ * M = C * N := (div_mul_cancel₀ _ hN.ne').symm
  have h4 : 0 < r * r ^ (β - 2) * N := by positivity
  rw [h2] at h1
  linarith [show ‖T.symm.toContinuousLinearMap‖ * (r * (r ^ (β - 2) * M)) =
    C * N * (r * r ^ (β - 2)) by rw [← h3]; ring]

end FurtherTheorems.NahmPole
