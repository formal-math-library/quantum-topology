/-
The fibre data of the connection form of Seifert blocks.
-/
import Canon.Lemmas.Gauge.SeifertFlow.OperatorFormula.Fibre
import Canon.Lemmas.Manifold3.SeifertBlocks.ContactForm

/-!
# The fibre data of Seifert blocks

The generator of the circle action of Seifert blocks, the connection form and the metric with
fibres of length `2π` are fibre data: the derivative of the form is horizontal, with a coefficient
which is the curvature of the base in the chart and vanishes around the cores.

## Main results

* `Manifold3.SeifertBlocks.fibreData`: the data.
* `Manifold3.SeifertBlocks.contactCurvature_chart`, `contactCurvature_torus`: the coefficient.
-/

open Set Function Filter Topology Bundle Manifold Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.SeifertBlocks

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}

/-- The coefficient of the derivative of the connection form. -/
def contactCurvature (B : SeifertBlocks o α β a b) (x : M) : ℝ :=
  (B.blockSource x).1.elim (baseCurvature α β (B.blockSource x).2.2) fun _ => 0

variable (B : SeifertBlocks o α β a b) (hβ : ∀ i, 0 < β i)

include hβ in
/-- The coefficient in the chart. -/
theorem contactCurvature_chart {p : ℝ × ℂ} (hp : p.2 ∈ ({0, 1}ᶜ : Set ℂ)) :
    B.contactCurvature (B.chart p) = baseCurvature α β p.2 := by
  obtain ⟨⟨φ, hs⟩, -⟩ := B.exists_blockSource_chart hβ hp
  simp [contactCurvature, hs]

include hβ in
/-- The derivative of the connection form in the chart. -/
theorem extDeriv_contactForm_chart {p : ℝ × ℂ} (hp : p.2 ∈ ({0, 1}ᶜ : Set ℂ)) (u v : ℝ × ℂ) :
    Manifold.extDeriv (𝓡 3) B.contactForm (B.chart p)
        ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart p u, mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart p v] =
      fderiv ℝ (connectionForm α β) p.2 u.2 v.2 - fderiv ℝ (connectionForm α β) p.2 v.2 u.2 := by
  obtain ⟨h0, h1⟩ : p.2 ≠ 0 ∧ p.2 ≠ 1 := by simpa using hp
  have hU := (toFinite ({0, 1} : Set ℂ)).isClosed.isOpen_compl.preimage
    (continuous_snd (X := ℝ))
  let G : ℝ × ℂ → (ℝ × ℂ) [⋀^Fin 1]→L[ℝ] ℝ := fun q =>
    ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℂ) ℝ (0 : Fin 1) (chartForm α β q.2)
  have hf : ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ B.chart q :=
    eventually_of_mem (hU.mem_nhds hp) fun q hq => B.contMDiffAt_chart hβ hq
  have hpe := extDeriv_pullback_apply hf
    ((B.isSmoothForm_contactForm hβ).contDiffWithinAt (B.chart p) |>.differentiableWithinAt
      (by simp))
  have he : Manifold.extDeriv 𝓘(ℝ, ℝ × ℂ) (pullback 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart B.contactForm) p =
      Manifold.extDeriv 𝓘(ℝ, ℝ × ℂ) (M := ℝ × ℂ) G p :=
    extDeriv_congr_of_eventuallyEq (eventually_of_mem (hU.mem_nhds hp) fun q hq =>
      ContinuousAlternatingMap.ext fun w => B.contactForm_chart hβ hq (w 0))
  have hA : HasFDerivAt (connectionForm α β) (fderiv ℝ (connectionForm α β) p.2) p.2 :=
    ((contDiffAt_connectionForm h0 h1).differentiableAt (by simp)).hasFDerivAt
  have happ : ∀ w : ℝ × ℂ, HasFDerivAt (fun q : ℝ × ℂ => chartForm α β q.2 w)
      (((ContinuousLinearMap.apply ℝ ℝ w.2).comp (fderiv ℝ (connectionForm α β) p.2)).comp
        (ContinuousLinearMap.snd ℝ ℝ ℂ)) p := fun w => by
    refine ((((ContinuousLinearMap.apply ℝ ℝ w.2).hasFDerivAt.comp p.2 hA).comp p
      (hasFDerivAt_snd (𝕜 := ℝ))).const_add w.1).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun q => by simp [chartForm]
  have hGd : DifferentiableAt ℝ G p :=
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℝ × ℂ) (F := ℝ)
        (0 : Fin 1)).contDiff (n := ∞)).contDiffAt.comp p (contDiffAt_const.add
      (((contDiffAt_connectionForm h0 h1).comp p contDiffAt_snd).clm_comp contDiffAt_const))
      |>.differentiableAt (by simp)
  have key := extDeriv_oneForm_apply hGd u v
  have hv : ∀ w : ℝ × ℂ, (fun q => G q ![w]) = fun q => chartForm α β q.2 w := fun w => rfl
  rw [hv, hv, (happ v).fderiv, (happ u).fderiv, ← he, hpe] at key
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.apply_apply] at key
  refine Eq.trans ?_ key
  rw [pullback_apply]
  congr 1
  funext j
  fin_cases j <;> rfl

include hβ in
/-- The derivative of the connection form vanishes around the cores. -/
theorem extDeriv_contactForm_torus (i : Fin 3) {p : ℝ × ℂ} (hp : ‖p.2‖ < 1 / 2) :
    Manifold.extDeriv (𝓡 3) B.contactForm (B.torus i p) = 0 := by
  let G : ℝ × ℂ → (ℝ × ℂ) [⋀^Fin 1]→L[ℝ] ℝ := fun _ =>
    ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℂ) ℝ (0 : Fin 1) (coreForm β i)
  have hf : ∀ᶠ q in 𝓝 p, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (B.torus i) q :=
    Eventually.of_forall fun q => (B.contMDiff_torus i).contMDiffAt
  have hpe := extDeriv_pullback_apply hf
    ((B.isSmoothForm_contactForm hβ).contDiffWithinAt (B.torus i p) |>.differentiableWithinAt
      (by simp))
  have he : Manifold.extDeriv 𝓘(ℝ, ℝ × ℂ) (pullback 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i) B.contactForm)
      p = Manifold.extDeriv 𝓘(ℝ, ℝ × ℂ) (M := ℝ × ℂ) G p :=
    extDeriv_congr_of_eventuallyEq (eventually_of_mem
      ((continuous_snd.norm.isOpen_preimage _ isOpen_Iio).mem_nhds hp) fun q hq =>
        ContinuousAlternatingMap.ext fun w => B.contactForm_torus hβ i hq (w 0))
  refine ContinuousAlternatingMap.ext_fin_two fun v w => ?_
  have hb := ((B.isLocalDiffeomorph_torus i p).mfderivToContinuousLinearEquiv (by simp)).surjective
  obtain ⟨u, rfl⟩ : ∃ u : ℝ × ℂ, mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i) p u = v := hb v
  obtain ⟨u', rfl⟩ : ∃ u' : ℝ × ℂ, mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (B.torus i) p u' = w := hb w
  have key := extDeriv_oneForm_apply (η := G) (x := p) (differentiableAt_const _) u u'
  rw [← he, hpe] at key
  refine Eq.trans ?_ (key.trans (by simp [G]))
  rw [pullback_apply]
  congr 1
  funext j
  fin_cases j <;> rfl

include hβ in
/-- A positive orthonormal frame in the chart which starts with the generator. -/
theorem exists_frame_chart {p : ℝ × ℂ} (hp : p.2 ∈ ({0, 1}ᶜ : Set ℂ)) :
    ∃ F : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (B.chart p)),
      (∀ i j, (B.contactMetric hβ one_ne_zero).inner (B.chart p) (F i) (F j) =
        if i = j then 1 else 0) ∧
      (F.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun (B.chart p) ∧
      F 0 = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart p ((1, 0) : ℝ × ℂ) ∧
      ∃ c : ℝ, c = (baseDensity β p.2)⁻¹ ∧
        F 1 = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart p
          ((-(c * connectionForm α β p.2 1), (c : ℂ)) : ℝ × ℂ) ∧
        F 2 = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart p
          ((-(c * connectionForm α β p.2 Complex.I), (c : ℂ) * Complex.I) : ℝ × ℂ) := by
  obtain ⟨h0, h1⟩ : p.2 ≠ 0 ∧ p.2 ≠ 1 := by simpa using hp
  have hd := baseDensity_pos hβ h0 h1
  set c := (baseDensity β p.2)⁻¹ with hc
  let f : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ :=
    (LinearMap.fst ℝ ℝ ℂ - c • (connectionForm α β p.2 : ℂ →ₗ[ℝ] ℝ).comp
      (LinearMap.snd ℝ ℝ ℂ)).prod (c • LinearMap.snd ℝ ℝ ℂ)
  have hdet : 0 < LinearMap.det f := by
    rw [det_eq_det_matrix, Matrix.det_fin_three]
    simp [f, realComplexBasis_zero, realComplexBasis_one, realComplexBasis_two,
      realComplexBasis_repr_zero, realComplexBasis_repr_one, realComplexBasis_repr_two]
    positivity
  let e : (ℝ × ℂ) ≃ₗ[ℝ] ℝ × ℂ := LinearMap.equivOfDetNeZero f hdet.ne'
  have he : ∀ u, e u = f u := fun u =>
    congrArg (fun L : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ => L u) (LinearEquiv.coe_ofIsUnitDet _)
  obtain ⟨A, hA, hAo⟩ := B.preservesAt_chart hβ hp
  let A' : (ℝ × ℂ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := A
  let F : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (B.chart p)) := (realComplexBasis.map e).map A'
  have hF : ∀ i (u : ℝ × ℂ), f (realComplexBasis i) = u →
      F i = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart p u := fun i u hu =>
    (hA (e (realComplexBasis i))).trans (congrArg _ ((he _).trans hu))
  have hf0 : f (realComplexBasis 0) = (1, 0) := by simp [f, realComplexBasis_zero]
  have hf1 : f (realComplexBasis 1) = (-(c * connectionForm α β p.2 1), (c : ℂ)) := by
    simp [f, realComplexBasis_one]
  have hf2 : f (realComplexBasis 2) =
      (-(c * connectionForm α β p.2 Complex.I), (c : ℂ) * Complex.I) := by
    simp [f, realComplexBasis_two]
  refine ⟨F, fun i j => ?_, ?_, hF 0 _ hf0, c, rfl, hF 1 _ hf1, hF 2 _ hf2⟩
  · rw [hF i _ rfl, hF j _ rfl, contactMetric_inner]
    refine (B.contactBilin_chart hβ 1 hp _ _).trans ?_
    have hlin : ∀ v : ℂ, connectionForm α β p.2 ((c : ℂ) * v) = c * connectionForm α β p.2 v :=
      fun v => by rw [← Complex.real_smul, map_smul, smul_eq_mul]
    have hlin1 : connectionForm α β p.2 (c : ℂ) = c * connectionForm α β p.2 1 := by
      simpa using hlin 1
    have hdc : baseDensity β p.2 * c = 1 := mul_inv_cancel₀ hd.ne'
    clear_value c
    revert i j
    simp [Fin.forall_fin_succ, hf0, hf1, hf2, chartMetric, chartForm, hlin, hlin1, Complex.inner]
    grind
  · have hmap : _root_.Orientation.map (Fin (finrank ℝ (ℝ × ℂ))) e stdOrientationRealComplex =
        stdOrientationRealComplex :=
      (_root_.Orientation.map_eq_iff_det_pos stdOrientationRealComplex e (by simp)).2
        (by rw [LinearEquiv.coe_ofIsUnitDet]; exact hdet)
    have hAo' : _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3)) (finCongr A'.finrank_eq)
        (_root_.Orientation.map (Fin (finrank ℝ (ℝ × ℂ))) A' stdOrientationRealComplex) =
          (o.toFun (B.chart p) : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
            (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))))) := hAo
    rw [← hmap, stdOrientationRealComplex_eq, ← Basis.orientation_map, ← Basis.orientation_map,
      ← Basis.orientation_reindex] at hAo'
    have hr : ∀ (h₁ : 3 = finrank ℝ (ℝ × ℂ))
        (h₂ : finrank ℝ (ℝ × ℂ) = finrank ℝ (EuclideanSpace ℝ (Fin 3))),
        (((realComplexBasis.reindex (finCongr h₁)).map e).map A').reindex (finCongr h₂) =
          ((realComplexBasis.map e).map A').reindex
            (finCongr finrank_euclideanSpace_fin.symm) :=
      fun h₁ h₂ => Basis.eq_of_apply_eq fun i => by simp
    rw [hr] at hAo'
    exact hAo'

include hβ in
/-- The coefficient vanishes around the cores. -/
theorem contactCurvature_torus (i : Fin 3) {p : ℝ × ℂ} (hp : ‖p.2‖ < 1 / 2) :
    B.contactCurvature (B.torus i p) = 0 := by
  obtain ⟨t, w⟩ := p
  rcases eq_or_ne w 0 with rfl | hw
  · obtain ⟨⟨t', hs⟩, -⟩ := B.exists_blockSource_core hβ i t
    simp [contactCurvature, hs]
  · obtain ⟨q, D, hq, hx, -⟩ := B.exists_torus_factor hβ i (p := (t, w)) hw hp
    have hd := B.extDeriv_contactForm_torus hβ i (p := (t, w)) hp
    rw [hx] at hd ⊢
    have h := B.extDeriv_contactForm_chart hβ hq ((0, 1) : ℝ × ℂ) ((0, Complex.I) : ℝ × ℂ)
    rw [hd] at h
    rw [B.contactCurvature_chart hβ hq, baseCurvature, ← h]
    simp

include hβ in
/-- **The derivative of the connection form is horizontal.** -/
theorem extDeriv_contactForm :
    Manifold.extDeriv (𝓡 3) B.contactForm = fun x => B.contactCurvature x •
      Manifold.hodgeStar (B.contactMetric hβ one_ne_zero) o 2 B.contactForm x := by
  refine funext (B.forall_blocks hβ (fun p hp => ?_) fun i t => ?_)
  · obtain ⟨h0, h1⟩ : p.2 ≠ 0 ∧ p.2 ≠ 1 := by simpa using hp
    obtain ⟨F, hF, ho, hF0, c, hc, hF1, hF2⟩ := B.exists_frame_chart hβ hp
    have hd := baseDensity_pos hβ h0 h1
    refine ContinuousAlternatingMap.eq_of_eq_basis2 (W := EuclideanSpace ℝ (Fin 3)) F fun i => ?_
    refine Eq.trans ?_ (congrArg (B.contactCurvature (B.chart p) * ·)
      (Manifold.hodgeStar_one_form_apply_orthonormal_basis (B.contactMetric hβ one_ne_zero) o
        finrank_euclideanSpace_fin F hF ho B.contactForm i)).symm
    have hcs : (c : ℂ) = c • (1 : ℂ) := by simp
    have k2 : ∀ (x y : TangentSpace (𝓡 3) (B.chart p)) (u v : ℝ × ℂ),
        x = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart p u → y = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart p v →
        Manifold.extDeriv (𝓡 3) B.contactForm (B.chart p) ![x, y] =
          fderiv ℝ (connectionForm α β) p.2 u.2 v.2 - fderiv ℝ (connectionForm α β) p.2 v.2 u.2:= by
      rintro _ _ u v rfl rfl
      exact B.extDeriv_contactForm_chart hβ hp u v
    have k1 : ∀ (x : TangentSpace (𝓡 3) (B.chart p)) (u : ℝ × ℂ),
        x = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart p u →
        B.contactForm (B.chart p) ![x] = chartForm α β p.2 u := by
      rintro _ u rfl
      exact B.contactForm_chart hβ hp u
    simp only [B.contactCurvature_chart hβ hp]
    fin_cases i
    on_goal 1 =>
      refine (k2 _ _ _ _ hF1 hF2).trans
        (Eq.trans ?_ (congrArg (baseCurvature α β p.2 * ·) (k1 _ _ hF0)).symm)
    on_goal 2 =>
      refine (k2 _ _ _ _ hF2 hF0).trans
        (Eq.trans ?_ (congrArg (baseCurvature α β p.2 * ·) (k1 _ _ hF1)).symm)
    on_goal 3 =>
      refine (k2 _ _ _ _ hF0 hF1).trans
        (Eq.trans ?_ (congrArg (baseCurvature α β p.2 * ·) (k1 _ _ hF2)).symm)
    all_goals
      simp only [hcs, smul_mul_assoc, one_mul, map_smul, _root_.smul_apply, map_zero,
        _root_.zero_apply, smul_eq_mul, chartForm, _root_.add_apply, baseCurvature,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd']
      rw [hc]
      field_simp
      try ring
  · rw [B.extDeriv_contactForm_torus hβ i (p := (t, 0)) (by simp),
      B.contactCurvature_torus hβ i (p := (t, 0)) (by simp), zero_smul]

include hβ in
/-- The coefficient is smooth. -/
theorem contMDiff_contactCurvature : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ B.contactCurvature := by
  refine B.forall_blocks hβ (fun p hp => ?_) fun i t => ?_
  · obtain ⟨h0, h1⟩ : p.2 ≠ 0 ∧ p.2 ≠ 1 := by simpa using hp
    obtain ⟨S, hSp, hS, -, hev⟩ := exists_local_inverse (B.isLocalDiffeomorphAt_chart hβ hp)
    have hg : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × ℂ => baseCurvature α β q.2) p :=
      ((contDiffAt_baseCurvature hβ h0 h1).comp p contDiffAt_snd).contMDiffAt
    refine (hg.comp_of_eq hS hSp).congr_of_eventuallyEq ?_
    have ht : Tendsto S (𝓝 (B.chart p)) (𝓝 p) := by
      simpa [ContinuousAt, hSp] using hS.continuousAt
    filter_upwards [hev, ht.eventually (((toFinite _).isClosed.isOpen_compl.preimage
      continuous_snd).mem_nhds hp)] with y hy hq
    rw [comp_apply, ← B.contactCurvature_chart hβ hq, hy.1]
  · obtain ⟨S, hSp, hS, -, hev⟩ := exists_local_inverse (B.isLocalDiffeomorph_torus i (t, 0))
    refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have ht : Tendsto S (𝓝 (B.torus i (t, 0))) (𝓝 (t, 0)) := by
      simpa [ContinuousAt, hSp] using hS.continuousAt
    filter_upwards [hev, ht.eventually (eventually_norm_lt t)] with y hy hq
    rw [← hy.1, B.contactCurvature_torus hβ i hq]

/-- **The fibre data of Seifert blocks.** -/
def fibreData : Gauge.FibreData (B.contactMetric hβ one_ne_zero) o where
  field := B.circleField
  form := B.contactForm
  curvature := B.contactCurvature
  form_apply x v := by
    rw [contactMetric_inner, B.contactBilin_circleField hβ]
    simp
  inner_field x := by
    rw [contactMetric_inner, B.contactBilin_circleField hβ, B.contactForm_circleField hβ]
    norm_num
  isSmoothForm_form := B.isSmoothForm_contactForm hβ
  extDeriv_form := B.extDeriv_contactForm hβ
  contMDiff_curvature := B.contMDiff_contactCurvature hβ

end Manifold3.SeifertBlocks
