/-
The variation of the Chern–Simons functional on a closed manifold.
-/
import Canon.Lemmas.Analysis.ParametricSetIntegral
import Canon.Lemmas.Gauge.KirkKlassen.Family
import Canon.Lemmas.Manifold.Integral.InteriorStokes

/-!
# The Chern–Simons functional of a family of connections on a closed manifold

Let `B q`, with `q` in an open set `U` of a finite-dimensional space, be connections on a closed
oriented three-manifold which, read in every chart, are smooth in `(q, y)` together.

* `Gauge.variationForm`: the derivative of the family at a parameter in a direction.
* `Gauge.contDiffOn_chernSimons`: the Chern–Simons functional is smooth in `q`.
* `Gauge.fderiv_chernSimons`: its derivative in the direction `v` is
  `1 / (4 π²) ∫ trace (∂ᵥB ∧ F)`, with `F` the curvature.
-/

open Set Filter Module MeasureTheory Manifold
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

variable (B : P → Connection I M G)

/-- A family with parameters read in the chart at `x₀`. -/
def parameterFamilyInChart (x₀ : M) (q : P × E) : E [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  formInChartB I x₀ (B q.1).toFun q.2

/-- The derivative of the family at the parameter `p` in the direction `v`. -/
def variationForm (p v : P) (x : M) :
    TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  show E [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ from
    lineDeriv ℝ (fun q => (show E [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ from B q x)) p v

variable {B} {U : Set P} (hU : IsOpen U)
  (hB : ∀ x₀ : M, ContDiffOn ℝ ∞ (parameterFamilyInChart B x₀)
    (U ×ˢ (extChartAt I x₀).target))

include hU hB

set_option maxSynthPendingDepth 3 in
/-- At each point the family is differentiable in the parameter. -/
theorem hasLineDerivAt_variationForm (x : M) {p : P} (hp : p ∈ U) (v : P) :
    HasLineDerivAt ℝ (fun q => (show E [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ from B q x))
      (variationForm B p v x) p v := by
  refine LineDifferentiableAt.hasLineDerivAt (DifferentiableAt.lineDifferentiableAt ?_)
  have h1 : DifferentiableWithinAt ℝ
      (fun q => parameterFamilyInChart B x (q, extChartAt I x x)) U p :=
    ((hB x).differentiableOn (by simp) _ (mk_mem_prod hp (mem_extChartAt_target x))).comp p
      (differentiableWithinAt_id.prodMk (differentiableWithinAt_const _))
      fun q hq => mk_mem_prod hq (mem_extChartAt_target x)
  exact (h1.congr (fun q _ => (formInChart_extChartAt_self (B q).toFun x).symm)
    (formInChart_extChartAt_self (B p).toFun x).symm).differentiableAt (hU.mem_nhds hp)

set_option maxSynthPendingDepth 3 in
/-- The derivative of the family read in a chart. -/
theorem formInChart_variationForm {x₀ : M} {p : P} {z : E} (hp : p ∈ U)
    (hz : z ∈ (extChartAt I x₀).target) (v : P) :
    formInChartB I x₀ (variationForm B p v) z = fderivWithin ℝ (parameterFamilyInChart B x₀)
      (U ×ˢ (extChartAt I x₀).target) (p, z) (v, 0) := by
  set x : M := (extChartAt I x₀).symm z with hx
  set L : (E [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ) →L[ℝ]
      E [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM (tangentCoordChange I x₀ x x : E →L[ℝ] E)
  have h3 : HasLineDerivAt ℝ (fun q => parameterFamilyInChart B x₀ (q, z))
      (L (variationForm B p v x)) p v :=
    L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasLineDerivAt_variationForm hU hB x hp v)
  have h2 : HasFDerivAt (fun q => parameterFamilyInChart B x₀ (q, z))
      ((fderivWithin ℝ (parameterFamilyInChart B x₀) (U ×ˢ (extChartAt I x₀).target) (p, z)).comp
        (ContinuousLinearMap.inl ℝ P E)) p :=
    (HasFDerivWithinAt.comp (f := fun q : P => (q, z)) (g := parameterFamilyInChart B x₀) p
      ((hB x₀).differentiableOn (by simp) (p, z) (mk_mem_prod hp hz)).hasFDerivWithinAt
      (hasFDerivAt_prodMk_left p z).hasFDerivWithinAt (s := U)
      fun q hq => mk_mem_prod hq hz).hasFDerivAt (hU.mem_nhds hp)
  exact h3.lineDeriv.symm.trans (h2.hasLineDerivAt v).lineDeriv

set_option maxSynthPendingDepth 3 in
/-- The derivative of the family is a smooth form. -/
theorem isSmoothForm_variationForm {p : P} (hp : p ∈ U) (v : P) :
    IsSmoothForm I (variationForm B p v) := fun x₀ => by
  have hu : UniqueDiffOn ℝ (U ×ˢ (extChartAt I x₀).target) :=
    hU.uniqueDiffOn.prod (uniqueDiffOn_extChartAt_target x₀)
  have h := (hB x₀).fderivWithin hu (m := ∞) (by simp)
  exact ((ContinuousLinearMap.apply ℝ _ ((v, 0) : P × E)).contDiff.comp_contDiffOn
    (h.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz => ⟨hp, hz⟩)).congr
      fun z hz => (formInChart_variationForm hU hB hp hz v).trans rfl

omit hU hB in
/-- The form `trace (∂ᵥB ∧ F)` is smooth when the variation is. -/
theorem isSmoothForm_trace_wedge_curvature (A : Connection I M G)
    {η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ}
    (hη : IsSmoothForm I η) :
    IsSmoothForm I (wedgeOne I (mulForm (traceCLM n)) η A.curvature) :=
  hη.wedgeOne _ (A.smooth'.extDeriv.add (A.smooth'.wedgeOne _ A.smooth'))

set_option maxSynthPendingDepth 3 in
/-- The derivative of the Chern–Simons density of the family in a chart. -/
theorem fderivWithin_csDensity_parameterFamilyInChart {x₀ : M} {p : P} {z : E} (hp : p ∈ U)
    (hz : z ∈ (extChartAt I x₀).target) (v : P) (b : Fin 3 → E) :
    fderivWithin ℝ (fun q => csDensity (traceCLM n) (parameterFamilyInChart B x₀)
        (extChartAt I x₀).target q b) (U ×ˢ (extChartAt I x₀).target) (p, z) (v, 0) =
      (2 : ℝ) • formInChartB I x₀
          (wedgeOne I (mulForm (traceCLM n)) (variationForm B p v) (B p).curvature) z b -
        formInChartB I x₀ (Manifold.extDeriv I
          (wedgeOne I (mulForm (traceCLM n)) (B p).toFun (variationForm B p v))) z b := by
  set s := (extChartAt I x₀).target
  set a := parameterFamilyInChart B x₀
  set T : Set ℝ := (fun r : ℝ => p + r • v) ⁻¹' U
  set a' : ℝ × E → E [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ := fun q => a (p + q.1 • v, q.2)
  have hT : IsOpen T := hU.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have h0 : (0 : ℝ) ∈ T := by
    show p + (0 : ℝ) • v ∈ U
    rwa [zero_smul, add_zero]
  have hp0 : p + (0 : ℝ) • v = p := by rw [zero_smul, add_zero]
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_extChartAt_target x₀
  have ha' : ContDiffOn ℝ 2 a' (T ×ˢ s) :=
    ((hB x₀).of_le ENat.LEInfty.out).comp
      (((contDiff_const (c := p)).add (contDiff_fst.smul contDiff_const)).prodMk
        contDiff_snd).contDiffOn fun q hq => mk_mem_prod hq.1 hq.2
  have hcurve : HasDerivWithinAt (fun r : ℝ => (p + r • v, z)) (v, (0 : E)) T 0 :=
    ((((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p).prodMk
      (hasDerivAt_const (0 : ℝ) z) |>.congr_deriv (by simp)).hasDerivWithinAt
  have hvel : ∀ y ∈ s, fderivWithin ℝ a' (T ×ˢ s) (0, y) (1, 0) =
      formInChartB I x₀ (variationForm B p v) y := by
    intro y hy
    rw [formInChart_variationForm hU hB hp hy]
    have hcy : HasDerivWithinAt (fun r : ℝ => (p + r • v, y)) (v, (0 : E)) T 0 :=
      ((((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p).prodMk
        (hasDerivAt_const (0 : ℝ) y) |>.congr_deriv (by simp)).hasDerivWithinAt
    refine (hT.uniqueDiffOn 0 h0).eq_deriv _ (hasDerivWithinAt_family
      (ha'.differentiableOn (by norm_num) (0, y) (mk_mem_prod h0 hy)) hy) ?_
    exact (((hB x₀).differentiableOn (by simp) (p, y)
      (mk_mem_prod hp hy)).hasFDerivWithinAt.comp_hasDerivWithinAt_of_eq (0 : ℝ) hcy
        (fun r hr => mk_mem_prod hr hy) (by rw [hp0]))
  have hcl : ((0 : ℝ), z) ∈ closure (interior (T ×ˢ s)) := by
    rw [interior_prod_eq, closure_prod_eq, hT.interior_eq]
    exact ⟨subset_closure h0, extChartAt_target_subset_closure_interior hz⟩
  have hη := (B p).smooth'.wedgeOne (mulForm (traceCLM n)) (isSmoothForm_variationForm hU hB hp v)
  have hsl : ∀ y, a' (0, y) = formInChartB I x₀ (B p).toFun y := fun y => by
    show formInChartB I x₀ (B (p + (0 : ℝ) • v)).toFun y = _
    rw [hp0]
  have htr : ∀ y ∈ s, transgression (traceCLM n) a' T s (0, y) =
      formInChartB I x₀ (wedgeOne I (mulForm (traceCLM n)) (B p).toFun (variationForm B p v)) y :=
    fun y hy => by rw [transgression, hvel y hy, hsl, formInChart_wedgeOne]
  have hkey := hasDerivWithinAt_csDensity_apply_curvature hT.uniqueDiffOn hs ha' h0 hz hcl
    (traceCLM n) traceCLM_mul_comm (b 0) (b 1) (b 2)
  have hdens : ContDiffOn ℝ 1 (fun q => csDensity (traceCLM n) a s q b) (U ×ˢ s) :=
    contDiffOn_csDensity_apply (traceCLM n) hU.uniqueDiffOn hs (m := 1)
      ((hB x₀).of_le ENat.LEInfty.out) b
  have hd : HasDerivWithinAt (fun r => csDensity (traceCLM n) a s (p + r • v, z) b)
      (fderivWithin ℝ (fun q => csDensity (traceCLM n) a s q b) (U ×ˢ s) (p, z) (v, 0)) T 0 :=
    (hdens.differentiableOn one_ne_zero (p, z)
      (mk_mem_prod hp hz)).hasFDerivWithinAt.comp_hasDerivWithinAt_of_eq (0 : ℝ) hcurve
        (fun r hr => mk_mem_prod hr hz) (by rw [hp0])
  rw [← vec_three b] at hkey
  rw [(hT.uniqueDiffOn 0 h0).eq_deriv _ hd hkey, hvel z hz, formInChart_extDeriv hη x₀ hz,
    ← extDerivWithin_target_eq hz (hη.differentiableWithinAt_of_mem_target x₀ hz),
    extDerivWithin_congr htr (htr z hz), formInChart_wedgeOne, formInChart_curvature (B p) hz,
    funext hsl]
  congr 2
  refine Eq.trans ?_ (congrArg _ (vec_three b).symm)
  rw [hsl]
  refine Eq.trans ?_ (ContinuousAlternatingMap.alternatizeUncurryFin_wedge_apply_two _ _ _
    (b 0) (b 1) (b 2)).symm
  simp only [mulForm_apply, ContinuousAlternatingMap.add_apply, wedgeOneAt_apply_two,
    ContinuousLinearMap.mul_apply', mul_add, mul_sub, map_add, map_sub]
  rfl

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [CompactSpace M]

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [T2Space M] [CompactSpace M] in
/-- The coefficient of the Chern–Simons form in a chart is smooth in the parameter and the
point. -/
theorem contDiffOn_csDensity_parameterFamilyInChart (c : M) (b : Fin 3 → E) :
    ContDiffOn ℝ ∞ (fun q => csDensity (traceCLM n) (parameterFamilyInChart B c)
      (extChartAt I c).target q b) (U ×ˢ (extChartAt I c).target) :=
  contDiffOn_csDensity_apply (traceCLM n) hU.uniqueDiffOn (uniqueDiffOn_extChartAt_target c)
    (m := ⊤) ((hB c).of_le (by simp)) b

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] in
set_option maxSynthPendingDepth 3 in
/-- A chart integral of the Chern–Simons form of the family: its smoothness and derivative. -/
theorem chartTerm_chernSimons {c : M} {w : E → ℝ} {K : Set E} (hK : IsCompact K)
    (hKs : K ⊆ (extChartAt I c).target) (hw : ContinuousOn w (extChartAt I c).target)
    (μ : Measure E) [IsFiniteMeasureOnCompacts μ] (b : Fin 3 → E) :
    ContDiffOn ℝ ∞
        (fun q => ∫ y in K, w y • formInChartB I c (chernSimons.form (B q)) y b ∂μ) U ∧
      ∀ p ∈ U, ∀ v, fderiv ℝ
          (fun q => ∫ y in K, w y • formInChartB I c (chernSimons.form (B q)) y b ∂μ) p v =
        (2 : ℝ) • (∫ y in K, w y • formInChartB I c
            (wedgeOne I (mulForm (traceCLM n)) (variationForm B p v) (B p).curvature) y b ∂μ) -
          ∫ y in K, w y • formInChartB I c (Manifold.extDeriv I
            (wedgeOne I (mulForm (traceCLM n)) (B p).toFun (variationForm B p v))) y b ∂μ := by
  set s := (extChartAt I c).target
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_extChartAt_target c
  have hd := contDiffOn_csDensity_parameterFamilyInChart hU hB c b
  have heq : ∀ q, (∫ y in K, w y • formInChartB I c (chernSimons.form (B q)) y b ∂μ) =
      ∫ y in K, w y • csDensity (traceCLM n) (parameterFamilyInChart B c) s (q, y) b ∂μ :=
    fun q => setIntegral_congr_fun hK.measurableSet fun y hy => by
      show w y • formInChartB I c (chernSimons.form (B q)) y b = _
      rw [formInChart_chernSimons_form (parameterFamilyInChart B c) (fun _ => rfl) (hKs hy)]
  simp only [heq]
  refine ⟨ParametricSetIntegral.contDiffOn_setIntegral hU hs hK hKs hw hd, fun p hp v => ?_⟩
  have hsm := fun {k : ℕ} {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ}
      (hη : IsSmoothForm I η) (u : Fin k → E) => ((hw.mono hKs).smul
        ((continuous_eval_const u).comp_continuousOn
          ((hη c).continuousOn.mono hKs))).integrableOn_compact (μ := μ) hK
  have hv := isSmoothForm_variationForm hU hB hp v
  rw [ParametricSetIntegral.fderiv_setIntegral_apply hU hs hK hKs hw (hd.of_le (by simp)) hp v,
    setIntegral_congr_fun hK.measurableSet fun y hy => by
      rw [fderivWithin_csDensity_parameterFamilyInChart hU hB hp (hKs hy) v b, smul_sub,
        smul_comm], ← integral_smul]
  exact integral_sub ((hsm (isSmoothForm_trace_wedge_curvature (B p) hv) b).smul (2 : ℝ))
    (hsm ((B p).smooth'.wedgeOne _ hv).extDeriv b)

set_option maxSynthPendingDepth 3 in
/-- The Chern–Simons functional is smooth in the parameter. -/
theorem contDiffOn_chernSimons (o : Manifold.Orientation I M) (hE : 3 = finrank ℝ E) :
    ContDiffOn ℝ ∞ (fun q => chernSimons o (B q)) U := by
  obtain ⟨S, w, K, hwc, hK, hint⟩ := exists_weights_integral_eq_sum I ℂ o hE
  simp only [chernSimons, hint]
  exact contDiffOn_const.mul (ContDiffOn.sum fun c _ =>
    (chartTerm_chernSimons hU hB (hK c).1 (hK c).2 (hwc c) _ _).1)

set_option maxSynthPendingDepth 3 in
/-- **The variation of the Chern–Simons functional on a closed manifold**: its derivative in the
direction `v` is `1 / (4 π²) ∫ trace (∂ᵥB ∧ F)`. -/
theorem fderiv_chernSimons [I.Boundaryless] (o : Manifold.Orientation I M)
    (hE : 3 = finrank ℝ E) {p : P} (hp : p ∈ U) (v : P) :
    fderiv ℝ (fun q => chernSimons o (B q)) p v =
      1 / (4 * Real.pi ^ 2) * Manifold.integral I o
        (wedgeOne I (mulForm (traceCLM n)) (variationForm B p v) (B p).curvature) := by
  obtain ⟨S, w, K, hwc, hK, hint⟩ := exists_weights_integral_eq_sum I ℂ o hE
  have hterm := fun c => chartTerm_chernSimons hU hB (hK c).1 (hK c).2 (hwc c)
    (finBasis ℝ E).addHaar (fun i => finBasis ℝ E (Fin.cast hE i))
  have hdiff := fun c => ((hterm c).1.differentiableOn (by simp)).differentiableAt
    (hU.mem_nhds hp)
  have h0 := integral_extDeriv_eq_zero o (k := 2) hE
    ((B p).smooth'.wedgeOne (mulForm (traceCLM n)) (isSmoothForm_variationForm hU hB hp v))
  simp only [chernSimons, hint] at h0 ⊢
  rw [fderiv_const_mul (DifferentiableAt.fun_sum fun c _ => hdiff c),
    smul_apply, fderiv_fun_sum fun c _ => hdiff c, sum_apply,
    Finset.sum_congr rfl fun c _ => (hterm c).2 p hp v, Finset.sum_sub_distrib,
    ← Finset.smul_sum, h0, sub_zero, smul_eq_mul, Complex.real_smul]
  push_cast
  ring

end Gauge
