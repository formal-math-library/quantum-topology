/-
The admitted sections and forms along the translates of the hyperboloid plane.
-/
import Canon.Lemmas.FloerApplications.Taubes.PlaneChart
import Canon.Lemmas.FloerApplications.Taubes.PlanePullback

/-!
# Sections and forms along the plane

In the coordinate of a translate of the plane the admitted normal sections are the smooth functions
on `ℂ` that decay like a negative power of `√(1 + |w|²)`, the admitted forms those that decay one
power faster, and the deformed operator is the plane equation with the antilinear part scaled.

## Main results

* `FarFloer.Taubes.HyperboloidPlane.PlaneChart.mem_normalSections_iff`, `mem_normalTargets_iff`.
* `FarFloer.Taubes.HyperboloidPlane.PlaneChart.normalOperator_sectionOf`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter EmbeddedContact EmbeddedContact.Hyperboloid
open Manifold3.RadialForm (Space3)

noncomputable section

namespace FarFloer.Taubes.HyperboloidPlane

/-! ### The frame -/

/-- The coefficient of the normal part of a vector in the frame. -/
def coefficient (w : ℂ) (e : ℝ × Space3) : ℂ :=
  ⟨normalCoord₁ w e / (normalScale w * normalSq w), e.2 2 / (normalScale w * normalSq w)⟩

theorem coefficient_planeVector (w ζ : ℂ) : coefficient w (planeVector w ζ) = ζ := by
  obtain ⟨a, b⟩ := normalCoord_planeVector w ζ
  have h := (mul_pos (normalScale_pos w) (normalSq_pos w)).ne'
  rw [coefficient, a, b, mul_div_cancel_left₀ _ h, mul_div_cancel_left₀ _ h]

theorem planeVector_injective (w : ℂ) : Function.Injective (planeVector w) :=
  Function.LeftInverse.injective (coefficient_planeVector w)

theorem IsPlaneCoordinate.normalPart_eq_planeVector {v : Parametrisation Space3}
    {K : v.Domain → ℂ} {z : v.Domain} {c : ℂ} (H : IsPlaneCoordinate v K z c) (e : ℝ × Space3) :
    normalPart form adaptedStructure v z e = planeVector (K z) (coefficient (K z) e) := by
  rw [H.normalPart_apply, planeVector, coefficient, smul_add, smul_smul, smul_smul]
  have h0 := (normalScale_pos (K z)).ne'
  congr 2 <;> field_simp

theorem metricLength_planeVector (w ζ : ℂ) :
    metricLength form adaptedStructure (discMap w) (planeVector w ζ) =
      normalScale w * Real.sqrt (normalSq w) * ‖ζ‖ := by
  obtain ⟨a, b⟩ := normalCoord_planeVector w ζ
  have e : metricForm form adaptedStructure (discMap w) (planeVector w ζ) (planeVector w ζ) =
      normalScale w ^ 2 * normalSq w * ‖ζ‖ ^ 2 := by
    conv_lhs =>
      arg 2
      rw [planeVector]
    rw [map_smul, map_add, map_smul, map_smul, metricForm_comm _ _ (normal₁ w),
      metricForm_comm _ _ (normal₂ w), (metricForm_normal w _).1, (metricForm_normal w _).2, a, b,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [smul_eq_mul]
    ring
  rw [metricLength, e, Real.sqrt_mul (by have := normalSq_pos w; positivity),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (normalScale_pos w).le, Real.sqrt_sq (norm_nonneg _)]

/-- The frame has a length between `1 / 4` and `2`. -/
theorem norm_le_metricLength_planeVector (w ζ : ℂ) :
    ‖ζ‖ / 4 ≤ metricLength form adaptedStructure (discMap w) (planeVector w ζ) ∧
      metricLength form adaptedStructure (discMap w) (planeVector w ζ) ≤ 2 * ‖ζ‖ := by
  have hu := Complex.normSq_nonneg w
  have hS := one_le_size w
  have hN : 1 / 2 ≤ normalSq w ∧ normalSq w ≤ 1 := by
    have h0 : 0 < 2 * size w ^ 2 := by positivity
    rw [normalSq, le_div_iff₀ h0, div_le_iff₀ h0]
    constructor <;> nlinarith
  have hs0 : 1 / 2 ≤ Real.sqrt (normalSq w) := Real.le_sqrt_of_sq_le (by linarith [hN.1])
  have hs1 : Real.sqrt (normalSq w) ≤ 1 := Real.sqrt_le_one.2 hN.2
  set u := Complex.normSq w with hu'
  have hf : 1 / 2 ≤ (1 + u) / (2 + u) ∧ (1 + u) / (2 + u) ≤ 1 := by
    rw [le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]
    constructor <;> linarith
  have he : 1 ≤ Real.exp (1 / (2 * (1 + u))) ∧ Real.exp (1 / (2 * (1 + u))) ≤ 2 := by
    refine ⟨Real.one_le_exp (by positivity), ?_⟩
    set x := 1 / (2 * (1 + u))
    have hx : x ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith)
    have h1 := Real.add_one_le_exp (-x)
    have h2 : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.exp_pos x, mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le]
  have hg : 1 / 2 ≤ normalScale w ∧ normalScale w ≤ 2 := by
    rw [normalScale, scaleProfile, ← hu']
    constructor <;> nlinarith [hf.1, hf.2, he.1, he.2]
  rw [metricLength_planeVector]
  refine ⟨?_, mul_le_mul_of_nonneg_right (by nlinarith [hg.1, hg.2]) (norm_nonneg _)⟩
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith [hg.1, hg.2]) (norm_nonneg _)

theorem frameCoord_fderiv (w v : ℂ) :
    frameCoord₁ (discMap w) (fderiv ℝ planeFun w v).2 = -v.re / size w ^ 2 ∧
      frameCoord₂ (discMap w) (fderiv ℝ planeFun w v).2 = -v.im / size w ^ 2 := by
  have hS := size_pos w
  have h2 := sq_size w
  constructor <;>
    simp [frameCoord₁, frameCoord₂, density, triple, fderiv_planeFun, adaptedFrame₁,
      adaptedFrame₂, liftVector, level₃_discMap, discMap_two, root_zero,
      one_add_radiusSq_discMap, reeb, zetaRe, zetaIm, stretch] <;>
    simp [discMap, radiusSq] <;> field_simp <;> grobner

theorem metricLength_fderiv_planeFun (w v : ℂ) :
    metricLength form adaptedStructure (discMap w) (fderiv ℝ planeFun w v) =
      Real.sqrt (size w ^ 2 + 1) / size w ^ 2 * ‖v‖ := by
  have hS := size_pos w
  obtain ⟨f1, f2⟩ := frameCoord_fderiv w v
  have hα : form (discMap w) (fun _ => (fderiv ℝ planeFun w v).2) =
      (w.re * v.im - w.im * v.re) / size w ^ 2 := by
    rw [form_discMap, fderiv_planeFun]
    simp
    field_simp
    ring
  have e : metricForm form adaptedStructure (discMap w) (fderiv ℝ planeFun w v)
      (fderiv ℝ planeFun w v) = (size w ^ 2 + 1) / (size w ^ 2) ^ 2 * ‖v‖ ^ 2 := by
    rw [metricForm_apply, f1, f2, hα, stretch_discMap, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, show (fderiv ℝ planeFun w v).1 =
        (w.re * v.re + w.im * v.im) / size w ^ 2 by rw [fderiv_planeFun]]
    have := sq_size w
    field_simp
    grobner
  rw [metricLength, e, Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
    Real.sqrt_sq (by positivity), Real.sqrt_sq (norm_nonneg _)]

/-- The plane gives tangent vectors a length between `1 / √(1 + |w|²)` and twice that. -/
theorem norm_le_metricLength_fderiv (w v : ℂ) :
    ‖v‖ / size w ≤ metricLength form adaptedStructure (discMap w) (fderiv ℝ planeFun w v) ∧
      metricLength form adaptedStructure (discMap w) (fderiv ℝ planeFun w v) ≤
        2 / size w * ‖v‖ := by
  have hS := size_pos w
  have h1 := one_le_size w
  rw [metricLength_fderiv_planeFun]
  have hlo : size w ≤ Real.sqrt (size w ^ 2 + 1) := Real.le_sqrt_of_sq_le (by linarith)
  have hhi : Real.sqrt (size w ^ 2 + 1) ≤ 2 * size w :=
    (Real.sqrt_le_left (by positivity)).2 (by nlinarith)
  constructor
  · rw [div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [inv_eq_one_div, div_le_div_iff₀ hS (by positivity)]
    nlinarith
  · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [div_le_div_iff₀ (by positivity) hS]
    nlinarith

/-- Bounds in the height on both sides of zero give a bound in the coordinate. -/
theorem exists_bound_of_height {x : ℂ → ℝ} {a δ C D : ℝ} (hδ : 0 < δ)
    (hpos : ∀ w, 0 ≤ Real.log (size w) + a → x w ≤ C * Real.exp (-δ * (Real.log (size w) + a)))
    (hneg : ∀ w, Real.log (size w) + a ≤ 0 → x w ≤ D * Real.exp (-1 * (Real.log (size w) + a))) :
    ∃ E, 0 ≤ E ∧ ∀ w, x w ≤ E * Real.exp (-δ * Real.log (size w)) := by
  refine ⟨|C| * Real.exp (-δ * a) + |D| * Real.exp (-a) * Real.exp (δ * |a|), by positivity,
    fun w => ?_⟩
  have hL := log_size_nonneg w
  rw [add_mul]
  rcases le_total 0 (Real.log (size w) + a) with h | h
  · refine (hpos w h).trans (le_add_of_le_of_nonneg ?_ (by positivity))
    rw [mul_assoc, ← Real.exp_add, show -δ * a + -δ * Real.log (size w) =
      -δ * (Real.log (size w) + a) by ring]
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
  · refine (hneg w h).trans (le_add_of_nonneg_of_le (by positivity) ?_)
    refine (mul_le_mul_of_nonneg_right (le_abs_self D) (Real.exp_pos _).le).trans ?_
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg D)
    nlinarith [neg_abs_le a]

theorem contDiff_coefficient : ContDiff ℝ ∞ fun q : ℂ × (ℝ × Space3) => coefficient q.1 q.2 := by
  have hS : ContDiff ℝ ∞ fun q : ℂ × (ℝ × Space3) => size q.1 := contDiff_size.comp contDiff_fst
  have hS0 : ∀ q : ℂ × (ℝ × Space3), size q.1 ≠ 0 := fun q => (size_pos _).ne'
  have hd : ContDiff ℝ ∞ fun q : ℂ × (ℝ × Space3) => normalScale q.1 * normalSq q.1 :=
    (contDiff_normalScale.comp contDiff_fst).mul (((hS.pow 2).add contDiff_const).div
      (contDiff_const.mul (hS.pow 2)) fun q => by have := size_pos q.1; positivity)
  have hd0 : ∀ q : ℂ × (ℝ × Space3), normalScale q.1 * normalSq q.1 ≠ 0 := fun q =>
    (mul_pos (normalScale_pos _) (normalSq_pos _)).ne'
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : ℂ × (ℝ × Space3) => q.2.2 i := fun i =>
    (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).contDiff.comp (contDiff_snd.comp contDiff_snd)
  have hn : ContDiff ℝ ∞ fun q : ℂ × (ℝ × Space3) => normalCoord₁ q.1 q.2 :=
    ((contDiff_fst.comp contDiff_snd).div hS hS0).sub
      (((contDiff_const.add hS).div (hS.pow 2) fun q => pow_ne_zero 2 (hS0 q)).mul
        (((Complex.reCLM.contDiff.comp contDiff_fst).mul (hp 0)).add
          ((Complex.imCLM.contDiff.comp contDiff_fst).mul (hp 1))))
  have h := Complex.equivRealProdCLM.symm.contDiff.comp
    ((hn.div hd hd0).prodMk ((hp 2).div hd hd0))
  convert h using 1
  funext q
  simp [coefficient, Complex.ext_iff]

/-- A map to a bundle over the model space with smooth base and vector is smooth. -/
theorem contMDiffAt_tangentBundle {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {a b : S → Space3} {z : S} (ha : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3) ∞ a z)
    (hb : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Space3) ∞ b z) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 3).tangent ∞
      (fun y => (⟨a y, b y⟩ : TangentBundle (𝓡 3) Space3)) z := by
  refine Bundle.contMDiffAt_totalSpace.2 ⟨ha, ?_⟩
  convert! hb with y
  simp

namespace PlaneChart

variable {v : Parametrisation Space3} (Q : PlaneChart v)

theorem map_eq {z : v.Domain} (hz : z ∈ v.interior) :
    v.map z = ((planeFun (Q.coord z)).1 + Q.height, discMap (Q.coord z)) := by
  conv_lhs => rw [← Q.point_coord z hz]
  exact Q.map_point _

theorem map_fst {z : v.Domain} (hz : z ∈ v.interior) :
    (v.map z).1 = Real.log (size (Q.coord z)) + Q.height := by
  rw [Q.map_eq hz]
  rfl

theorem map_snd {z : v.Domain} (hz : z ∈ v.interior) : (v.map z).2 = discMap (Q.coord z) := by
  rw [Q.map_eq hz]

/-- The derivative of the coordinate as a map of `ℂ`. -/
def coordDeriv (z : v.Domain) : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Q.coord z

theorem coordDeriv_eq {z : v.Domain} {c : ℂ} (H : IsPlaneCoordinate v Q.coord z c) (x : ℂ) :
    Q.coordDeriv z x = c * x := by
  rw [coordDeriv, H.hasMFDerivAt.mfderiv]
  rfl

/-- The chart at a point of the coordinate is smooth. -/
theorem contDiffAt_chart_point (w : ℂ) :
    ContDiffAt ℝ ∞ (fun r => chartAt ℂ (Q.point w) (Q.point r)) w := by
  have h := (contMDiffAt_iff.1 (Q.contMDiff_point w)).2
  simp only [mfld_simps, contDiffWithinAt_univ] at h
  exact h

variable [T2Space v.Domain]

theorem contMDiffAt_coord {z : v.Domain} (hz : z ∈ v.interior) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Q.coord z :=
  Q.contMDiffOn_coord.contMDiffAt (v.punctures.finite_toSet.isClosed.isOpen_compl.mem_nhds hz)

/-- The coordinate in the chart at a point is smooth with a nonzero derivative along `1`. -/
theorem chart_transition [IsManifold 𝓘(ℂ) ω v.Domain] {z₀ : v.Domain} {y : ℂ}
    (hy : y ∈ chartDomain v z₀) :
    ContDiffAt ℝ ∞ (fun r => Q.coord ((chartAt ℂ z₀).symm r)) y ∧
      Q.coordDeriv ((chartAt ℂ z₀).symm y)
          (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ z₀).symm y (1 : ℂ)) =
        fderiv ℝ (fun r => Q.coord ((chartAt ℂ z₀).symm r)) y 1 := by
  set φ := chartAt ℂ z₀
  set z := φ.symm y
  set χ := chartAt ℂ z
  have hz : z ∈ χ.source := mem_chart_source ℂ z
  have hsrc : (φ.symm ≫ₕ χ).source ∈ 𝓝 y :=
    (φ.symm ≫ₕ χ).open_source.mem_nhds ⟨hy.1, hz⟩
  have hT : ContDiffAt ℝ ∞ (χ ∘ φ.symm) y :=
    (((contDiffOn_transition z₀ z).contDiffAt hsrc).restrict_scalars ℝ).of_le le_top
  have hK := Q.contMDiffAt_coord hy.2
  have hg : ContDiffAt ℝ ∞ (Q.coord ∘ χ.symm) (χ z) := by
    have h := (contMDiffAt_iff.1 hK).2
    simp only [mfld_simps, contDiffWithinAt_univ] at h
    exact h
  have heq : (fun r => Q.coord (φ.symm r)) =ᶠ[𝓝 y] (Q.coord ∘ χ.symm) ∘ (χ ∘ φ.symm) := by
    filter_upwards [hsrc] with r hr
    exact congrArg Q.coord (χ.left_inv hr.2).symm
  have hsym : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm y := by
    rw [mdifferentiableAt_iff]
    refine ⟨φ.continuousAt_symm hy.1, ?_⟩
    simp only [mfld_simps, differentiableWithinAt_univ]
    exact hT.differentiableAt (by simp)
  refine ⟨(hg.comp y hT).congr_of_eventuallyEq heq, ?_⟩
  have h := mfderiv_comp y (hK.mdifferentiableAt (by simp)) hsym
  rw [mfderiv_eq_fderiv] at h
  exact (congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) h).symm

/-- The derivative of the coordinate in the chart at a point does not vanish along `1`. -/
theorem fderiv_chart_ne_zero [IsManifold 𝓘(ℂ) ω v.Domain] (w : ℂ) :
    fderiv ℝ (fun r => Q.coord ((chartAt ℂ (Q.point w)).symm r))
      (chartAt ℂ (Q.point w) (Q.point w)) 1 ≠ 0 := by
  set φ := chartAt ℂ (Q.point w)
  have hs : Q.point w ∈ φ.source := mem_chart_source ℂ _
  have hy : φ (Q.point w) ∈ chartDomain v (Q.point w) :=
    ⟨φ.map_source hs, by rw [mem_preimage, φ.left_inv hs]; exact Q.point_mem w⟩
  have hσ := (Q.contDiffAt_chart_point w).differentiableAt (by simp)
  have hφ := (Q.chart_transition hy).1.differentiableAt (by simp)
  have hid : (fun r => Q.coord (φ.symm (φ (Q.point r)))) =ᶠ[𝓝 w] id := by
    filter_upwards [(Q.contMDiff_point w).continuousAt.preimage_mem_nhds
      (φ.open_source.mem_nhds hs)] with r hr
    simp [φ.left_inv hr, Q.coord_point]
  have h : (fderiv ℝ (fun r => Q.coord (φ.symm r)) (φ (Q.point w))).comp
      (fderiv ℝ (fun r => φ (Q.point r)) w) = ContinuousLinearMap.id ℝ ℂ := by
    rw [← fderiv_comp w hφ hσ]
    exact hid.fderiv_eq.trans fderiv_id
  have hsurj : Function.Surjective
      (fderiv ℝ (fun r => Q.coord (φ.symm r)) (φ (Q.point w)) : ℂ →ₗ[ℝ] ℂ) := fun x =>
    ⟨_, congrArg (fun L : ℂ →L[ℝ] ℂ => L x) h⟩
  have hinj := LinearMap.injective_iff_surjective.2 hsurj
  exact fun h0 => one_ne_zero (hinj (h0.trans (map_zero _).symm))

/-! ### The family -/

variable {ι : Type*} {u : ι → Parametrisation Space3} (P : ∀ k, PlaneChart (u k))

theorem sectionOf_of_mem (h : ℂ → ℂ) {k : ι} {z : (u k).Domain} (hz : z ∈ (u k).interior) :
    sectionOf P h k z = planeVector ((P k).coord z) (h ((P k).coord z)) :=
  if_neg hz

theorem sectionOf_of_mem_punctures (h : ℂ → ℂ) {k : ι} {z : (u k).Domain}
    (hz : z ∈ (u k).punctures) : sectionOf P h k z = 0 :=
  if_pos hz

theorem formOf_of_mem (f : ℂ → ℂ) {k : ι} {z : (u k).Domain} (hz : z ∈ (u k).interior) (x : ℂ) :
    formOf P f k z x =
      planeVector ((P k).coord z) (f ((P k).coord z) * conj ((P k).coordDeriv z x)) := by
  rw [formOf, if_neg (show z ∉ (u k).punctures from hz)]
  rfl

theorem formOf_of_mem_punctures (f : ℂ → ℂ) {k : ι} {z : (u k).Domain}
    (hz : z ∈ (u k).punctures) : formOf P f k z = 0 :=
  if_pos hz

theorem formOf_point (f : ℂ → ℂ) (k : ι) (w : ℂ) {c : ℂ}
    (H : IsPlaneCoordinate (u k) (P k).coord ((P k).point w) c) :
    formOf P f k ((P k).point w) c⁻¹ = planeVector w (f w) := by
  rw [formOf_of_mem P f ((P k).point_mem w), coordDeriv_eq _ H, mul_inv_cancel₀ H.ne_zero,
    map_one, mul_one, (P k).coord_point]

theorem sectionOf_add (h₁ h₂ : ℂ → ℂ) :
    sectionOf P (fun w => h₁ w + h₂ w) = sectionOf P h₁ + sectionOf P h₂ := by
  funext k z
  by_cases hz : z ∈ (u k).punctures
  · simp [sectionOf_of_mem_punctures P _ hz]
  · simp [sectionOf_of_mem P _ hz, planeVector_add]

theorem sectionOf_smul (r : ℝ) (h : ℂ → ℂ) :
    sectionOf P (fun w => (r : ℂ) * h w) = r • sectionOf P h := by
  funext k z
  by_cases hz : z ∈ (u k).punctures
  · simp [sectionOf_of_mem_punctures P _ hz]
  · simp [sectionOf_of_mem P _ hz, ← planeVector_smul]

theorem formOf_add (f₁ f₂ : ℂ → ℂ) :
    formOf P (fun w => f₁ w + f₂ w) = formOf P f₁ + formOf P f₂ := by
  funext k z
  by_cases hz : z ∈ (u k).punctures
  · simp [formOf_of_mem_punctures P _ hz]
  · refine ContinuousLinearMap.ext fun x => ?_
    simp [formOf_of_mem P _ hz, add_mul, planeVector_add]

theorem formOf_smul (r : ℝ) (f : ℂ → ℂ) :
    formOf P (fun w => (r : ℂ) * f w) = r • formOf P f := by
  funext k z
  refine ContinuousLinearMap.ext fun x => ?_
  by_cases hz : z ∈ (u k).punctures
  · rw [formOf_of_mem_punctures P _ hz]
    show (0 : ℝ × Space3) = r • formOf P f k z x
    rw [formOf_of_mem_punctures P _ hz]
    simp
  · simp [formOf_of_mem P _ hz, ← planeVector_smul, mul_assoc]

variable [Unique ι]

theorem sectionOf_injective : Function.Injective (sectionOf P) := fun h₁ h₂ he => by
  funext w
  have h := congrFun (congrFun he default) ((P default).point w)
  rw [sectionOf_of_mem P _ ((P default).point_mem w), sectionOf_of_mem P _
    ((P default).point_mem w), (P default).coord_point] at h
  exact planeVector_injective w h

theorem formOf_injective : Function.Injective (formOf P) := fun f₁ f₂ he => by
  funext w
  obtain ⟨c, H⟩ := (P default).isPlaneCoordinate _ ((P default).point_mem w)
  have h := congrArg (fun g : FormAlong u => g default ((P default).point w) c⁻¹) he
  simp only [formOf_point P _ default w H] at h
  exact planeVector_injective w h

omit [Unique ι] in
theorem rotateSection_sectionOf (h : ℂ → ℂ) :
    rotateSection form adaptedStructure u (sectionOf P h) =
      sectionOf P fun w => Complex.I * h w := by
  funext k z
  show complexStructure form adaptedStructure ((u k).map z).2 (sectionOf P h k z) = _
  by_cases hz : z ∈ (u k).punctures
  · simp [sectionOf_of_mem_punctures P _ hz]
  · rw [sectionOf_of_mem P _ hz, sectionOf_of_mem P _ hz, (P k).map_snd hz,
      complexStructure_planeVector]

omit [Unique ι] in
theorem rotateForm_formOf (f : ℂ → ℂ) :
    rotateForm form adaptedStructure u (formOf P f) = formOf P fun w => Complex.I * f w := by
  funext k z
  refine ContinuousLinearMap.ext fun x => ?_
  show complexStructure form adaptedStructure ((u k).map z).2 (formOf P f k z x) = _
  by_cases hz : z ∈ (u k).punctures
  · simp [formOf_of_mem_punctures P _ hz]
  · rw [formOf_of_mem P _ hz, formOf_of_mem P _ hz, (P k).map_snd hz,
      complexStructure_planeVector, mul_assoc]

variable [∀ k, T2Space (u k).Domain]

omit [Unique ι] in
theorem sectionOf_eventuallyEq (h : ℂ → ℂ) {k : ι} {z : (u k).Domain} (hz : z ∈ (u k).interior) :
    sectionOf P h k =ᶠ[𝓝 z] fun y => planeVector ((P k).coord y) (h ((P k).coord y)) :=
  Filter.eventually_of_mem ((u k).punctures.finite_toSet.isClosed.isOpen_compl.mem_nhds hz)
    fun _ hy => sectionOf_of_mem P h hy

/-- **The deformed operator.** -/
theorem normalOperator_sectionOf (β : (k : ι) → (u k).Domain → ℝ) {h : ℂ → ℂ}
    (hh : Differentiable ℝ h) :
    normalOperator form adaptedStructure u β (sectionOf P h) =
      formOf P fun w => planeEquation h w -
        (β default ((P default).point w) : ℂ) * (coupling w * conj (h w)) := by
  funext k z
  obtain rfl := Unique.eq_default k
  refine ContinuousLinearMap.ext fun x => ?_
  by_cases hz : z ∈ (u default).punctures
  · simp [normalOperator, normalEquation, rotateForm, hz, formOf_of_mem_punctures P _ hz]
  · obtain ⟨c, H⟩ := (P default).isPlaneCoordinate z hz
    rw [normalOperator_eq β hz H (hh _) (sectionOf_eventuallyEq P h hz) x, formOf_of_mem P _ hz,
      coordDeriv_eq _ H, (P default).point_coord z hz, mul_comm]

/-- **The admitted sections.** -/
theorem mem_normalSections_iff (η : SectionAlong u) :
    η ∈ normalSections form adaptedStructure u ↔ ∃ h, IsPlaneSection h ∧ η = sectionOf P h := by
  constructor
  · intro hη
    obtain ⟨hz, hs1, hs2, hn, ⟨δ, hδ, C, hC⟩, hb⟩ := hη default
    obtain ⟨D, hD⟩ := hb 1 one_pos
    set Q := P default
    set h := fun w => coefficient w (η default (Q.point w))
    have hval : ∀ w, η default (Q.point w) = planeVector w (h w) := fun w => by
      obtain ⟨c, H⟩ := Q.isPlaneCoordinate _ (Q.point_mem w)
      refine (hn _ (Q.point_mem w)).symm.trans ?_
      rw [H.normalPart_eq_planeVector, Q.coord_point]
    have hsm : ContDiff ℝ ∞ h := by
      have h1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ fun w => (η default (Q.point w)).1 := fun w =>
        (hs1.contMDiffAt ((u default).punctures.finite_toSet.isClosed.isOpen_compl.mem_nhds
          (Q.point_mem w))).comp w (Q.contMDiff_point w)
      have h2 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, Space3) ∞ fun w => (η default (Q.point w)).2 := fun w =>
        ((contMDiff_snd_tangentBundle_modelSpace Space3 (𝓡 3)).contMDiffAt.comp _
          (hs2.contMDiffAt ((u default).punctures.finite_toSet.isClosed.isOpen_compl.mem_nhds
            (Q.point_mem w)))).comp w (Q.contMDiff_point w)
      exact contDiff_coefficient.comp (contDiff_id.prodMk
        (h1.contDiff.prodMk h2.contDiff))
    have e1 : ∀ w, ((u default).map (Q.point w)).1 = Real.log (size w) + Q.height := fun w => by
      rw [Q.map_fst (Q.point_mem w), Q.coord_point]
    have e2 : ∀ w, ‖h w‖ ≤ 4 * metricLength form adaptedStructure
        ((u default).map (Q.point w)).2 (η default (Q.point w)) := fun w => by
      rw [hval, Q.map_snd (Q.point_mem w), Q.coord_point]
      linarith [(norm_le_metricLength_planeVector w (h w)).1]
    obtain ⟨E, hE0, hE⟩ := exists_bound_of_height (x := fun w => ‖h w‖) (a := Q.height)
      (C := 4 * C) (D := 4 * D) hδ
      (fun w hw => by
        have h1 := hC _ (Q.point_mem w) ((e1 w).symm ▸ hw)
        rw [e1] at h1
        linarith [e2 w])
      (fun w hw => by
        have h1 := hD _ (Q.point_mem w) ((e1 w).symm ▸ hw)
        rw [e1] at h1
        linarith [e2 w])
    refine ⟨h, ⟨hsm, δ, hδ, E, hE⟩, funext fun k => funext fun z => ?_⟩
    obtain rfl := Unique.eq_default k
    by_cases hp : z ∈ (u default).punctures
    · rw [hz z hp, sectionOf_of_mem_punctures P _ hp]
    · rw [sectionOf_of_mem P _ hp, ← hval, Q.point_coord z hp]
  · rintro ⟨h, ⟨hsm, δ, hδ, C, hC⟩, rfl⟩ k
    obtain rfl := Unique.eq_default k
    set Q := P default
    have hC0 : 0 ≤ C := by
      have := (norm_nonneg _).trans (hC 0)
      simpa [size_zero] using this
    have hpv : ContDiff ℝ ∞ fun w => planeVector w (h w) := contDiff_planeVector le_rfl hsm
    have hlen : ∀ z ∈ (u default).interior, metricLength form adaptedStructure
        ((u default).map z).2 (sectionOf P h default z) ≤
          2 * C * Real.exp (-δ * Real.log (size (Q.coord z))) := fun z hz => by
      rw [sectionOf_of_mem P _ hz, Q.map_snd hz, mul_assoc]
      exact (norm_le_metricLength_planeVector _ _).2.trans
        (mul_le_mul_of_nonneg_left (hC _) two_pos.le)
    refine ⟨fun z hz => sectionOf_of_mem_punctures P _ hz, fun z hz => ?_, fun z hz => ?_,
      fun z hz => ?_, ⟨δ, hδ, 2 * C * Real.exp (δ * Q.height), fun z hz _ => ?_⟩,
      fun ε hε => ⟨2 * C, fun z hz hh => ?_⟩⟩
    · refine (((hpv.fst.contMDiff.contMDiffAt).comp z
        (Q.contMDiffAt_coord hz)).congr_of_eventuallyEq
        ((sectionOf_eventuallyEq P h hz).fun_comp Prod.fst)).contMDiffWithinAt
    · refine (contMDiffAt_tangentBundle ?_ ?_).contMDiffWithinAt
      · refine ((contDiff_planeFun.snd.contMDiff.contMDiffAt).comp z
          (Q.contMDiffAt_coord hz)).congr_of_eventuallyEq ?_
        filter_upwards [(u default).punctures.finite_toSet.isClosed.isOpen_compl.mem_nhds hz]
          with y hy
        exact Q.map_snd hy
      · exact ((hpv.snd.contMDiff.contMDiffAt).comp z
          (Q.contMDiffAt_coord hz)).congr_of_eventuallyEq
            ((sectionOf_eventuallyEq P h hz).fun_comp Prod.snd)
    · obtain ⟨c, H⟩ := Q.isPlaneCoordinate z hz
      rw [sectionOf_of_mem P _ hz, H.normalPart_planeVector]
    · refine (hlen z hz).trans_eq ?_
      rw [Q.map_fst hz, mul_assoc (2 * C), ← Real.exp_add]
      ring_nf
    · refine (hlen z hz).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
      nlinarith [log_size_nonneg (Q.coord z)]

variable [∀ k, IsManifold 𝓘(ℂ) ω (u k).Domain]

omit [Unique ι] in
theorem chartValue_formOf (f : ℂ → ℂ) {k : ι} {z₀ : (u k).Domain} {y : ℂ}
    (hy : y ∈ chartDomain (u k) z₀) :
    chartValue u (formOf P f k) z₀ y =
      planeVector ((P k).coord ((chartAt ℂ z₀).symm y))
        (f ((P k).coord ((chartAt ℂ z₀).symm y)) *
          conj (fderiv ℝ (fun r => (P k).coord ((chartAt ℂ z₀).symm r)) y 1)) := by
  rw [chartValue, formOf_of_mem P _ hy.2, ((P k).chart_transition hy).2]

/-- An antilinear normal form is the form of its values at the unit coordinate vectors. -/
theorem eq_planeVector_conj {v : Parametrisation Space3} {K : v.Domain → ℂ} {z : v.Domain}
    {c : ℂ} (H : IsPlaneCoordinate v K z c) {L : ℂ →L[ℝ] ℝ × Space3}
    (hn : ∀ h, normalPart form adaptedStructure v z (L h) = L h ∧
      L (Complex.I * h) = -complexStructure form adaptedStructure (v.map z).2 (L h)) (x : ℂ) :
    L x = planeVector (K z) (coefficient (K z) (L c⁻¹) * conj (c * x)) := by
  set A := coefficient (K z) (L c⁻¹)
  have hA : L c⁻¹ = planeVector (K z) A := (hn _).1.symm.trans (H.normalPart_eq_planeVector _)
  have hI : L (Complex.I * c⁻¹) = planeVector (K z) (A * -Complex.I) := by
    rw [(hn _).2, hA, H.map_two, complexStructure_planeVector, ← neg_one_smul ℝ,
      ← planeVector_smul]
    congr 1
    simp
    ring
  have hx : x = (c * x).re • c⁻¹ + (c * x).im • (Complex.I * c⁻¹) := by
    rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, ← add_mul, Complex.re_add_im,
      mul_comm c, mul_inv_cancel_right₀ H.ne_zero]
  conv_lhs => rw [hx, map_add, map_smul, map_smul, hA, hI, ← planeVector_smul, ← planeVector_smul,
    ← planeVector_add]
  congr 1
  rw [Complex.real_smul, Complex.real_smul]
  conv_rhs => rw [← Complex.re_add_im (c * x)]
  simp
  ring

/-- **The admitted forms.** -/
theorem mem_normalTargets_iff (g : FormAlong u) :
    g ∈ normalTargets form adaptedStructure u ↔ ∃ f, IsPlaneTarget f ∧ g = formOf P f := by
  constructor
  · intro hg
    obtain ⟨hz, hs, hn, ⟨δ, hδ, C, hC⟩, hb⟩ := hg default
    obtain ⟨D, hD⟩ := hb 1 one_pos
    set Q := P default
    choose c hc using fun w => Q.isPlaneCoordinate _ (Q.point_mem w)
    set f := fun w => coefficient w (g default (Q.point w) (c w)⁻¹)
    have hgf : g = formOf P f := funext fun k => funext fun z => by
      obtain rfl := Unique.eq_default k
      by_cases hp : z ∈ (u default).punctures
      · rw [hz z hp, formOf_of_mem_punctures P _ hp]
      · obtain ⟨w, rfl⟩ : ∃ w, Q.point w = z := ⟨_, Q.point_coord z hp⟩
        refine ContinuousLinearMap.ext fun x => ?_
        rw [eq_planeVector_conj (hc w) (hn _ (Q.point_mem w)) x,
          formOf_of_mem P _ (Q.point_mem w), coordDeriv_eq _ (hc w), Q.coord_point]
    have hsm : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.2 fun w₀ => by
      set φ := chartAt ℂ (Q.point w₀)
      set K := fun r => Q.coord (φ.symm r)
      have hsrc : Q.point w₀ ∈ φ.source := mem_chart_source ℂ _
      have hy : φ (Q.point w₀) ∈ chartDomain (u default) (Q.point w₀) :=
        ⟨φ.map_source hsrc, by rw [mem_preimage, φ.left_inv hsrc]; exact Q.point_mem w₀⟩
      have hnh := (isOpen_chartDomain (u default) (Q.point w₀)).mem_nhds hy
      obtain ⟨s1, s2⟩ := hs _ (Q.point_mem w₀)
      have hval : ContDiffAt ℝ ∞ (fun r => chartValue u (g default) (Q.point w₀) r)
          (φ (Q.point w₀)) := by
        have h2 := (contMDiff_snd_tangentBundle_modelSpace Space3 (𝓡 3)).contMDiffAt.comp _
          (s2.contMDiffAt hnh)
        exact (s1.contMDiffAt hnh).contDiffAt.prodMk h2.contDiffAt
      have hK : ContDiffAt ℝ ∞ K (φ (Q.point w₀)) := (Q.chart_transition hy).1
      have hd : ContDiffAt ℝ ∞ (fun r => conj (fderiv ℝ K r 1)) (φ (Q.point w₀)) :=
        Complex.conjCLE.contDiff.contDiffAt.comp _
          ((hK.fderiv_right (by simp)).clm_apply contDiffAt_const)
      have hne : conj (fderiv ℝ K (φ (Q.point w₀)) 1) ≠ 0 :=
        (map_ne_zero _).2 (Q.fderiv_chart_ne_zero w₀)
      have hfK : ContDiffAt ℝ ∞ (fun r => f (K r)) (φ (Q.point w₀)) := by
        refine ((contDiff_coefficient.contDiffAt.comp _ (hK.prodMk hval)).mul
          (hd.inv hne)).congr_of_eventuallyEq ?_
        filter_upwards [hnh, hd.continuousAt.eventually_ne hne] with r hr hr0
        simp only [Function.comp_apply, Pi.inv_apply, K, φ] at hr0 ⊢
        rw [hgf, chartValue_formOf P f hr, coefficient_planeVector, mul_assoc,
          mul_inv_cancel₀ hr0, mul_one]
      refine (hfK.comp w₀ (Q.contDiffAt_chart_point w₀)).congr_of_eventuallyEq ?_
      filter_upwards [(Q.contMDiff_point w₀).continuousAt.preimage_mem_nhds
        (φ.open_source.mem_nhds hsrc)] with r hr
      show f r = f (Q.coord (φ.symm (φ (Q.point r))))
      rw [φ.left_inv hr, Q.coord_point]
    have e1 : ∀ w, ((u default).map (Q.point w)).1 = Real.log (size w) + Q.height := fun w => by
      rw [Q.map_fst (Q.point_mem w), Q.coord_point]
    -- at the unit vector of the coordinate the curve has a length at most `2 / size`
    have e2 : ∀ w (B : ℝ), metricLength form adaptedStructure ((u default).map (Q.point w)).2
          (g default (Q.point w) (c w)⁻¹) ≤ B * metricLength form adaptedStructure
            ((u default).map (Q.point w)).2 (curveDeriv (u default) (Q.point w) (c w)⁻¹) →
        ‖f w‖ * size w ≤ 8 * |B| := fun w B hB => by
      rw [hgf, formOf_point P f default w (hc w), (hc w).curveDeriv_eq, Q.map_snd (Q.point_mem w),
        Q.coord_point, mul_inv_cancel₀ (hc w).ne_zero] at hB
      have h2 := (norm_le_metricLength_planeVector w (f w)).1
      have h3 := hB.trans ((mul_le_mul_of_nonneg_right (le_abs_self B) (Real.sqrt_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (norm_le_metricLength_fderiv w 1).2 (abs_nonneg B)))
      rw [norm_one, mul_one, ← mul_div_assoc, le_div_iff₀ (size_pos w)] at h3
      nlinarith [size_pos w]
    obtain ⟨E, hE0, hE⟩ := exists_bound_of_height (x := fun w => ‖f w‖ * size w) (a := Q.height)
      (C := 8 * |C|) (D := 8 * |D|) hδ
      (fun w hw => by
        have h1 := hC _ (Q.point_mem w) (c w)⁻¹ ((e1 w).symm ▸ hw)
        rw [e1] at h1
        refine (e2 w _ h1).trans_eq ?_
        rw [abs_mul, Real.abs_exp, mul_assoc])
      (fun w hw => by
        have h1 := hD _ (Q.point_mem w) (c w)⁻¹ ((e1 w).symm ▸ hw)
        rw [e1] at h1
        refine (e2 w _ h1).trans_eq ?_
        rw [abs_mul, Real.abs_exp, mul_assoc])
    refine ⟨f, ⟨hsm, δ, hδ, E, fun w => ?_⟩, hgf⟩
    rw [le_div_iff₀ (size_pos w)]
    exact hE w
  · rintro ⟨f, ⟨hsm, δ, hδ, C, hC⟩, rfl⟩ k
    obtain rfl := Unique.eq_default k
    set Q := P default
    have hC0 : 0 ≤ C := by
      have := (norm_nonneg _).trans (hC 0)
      simpa [size_zero] using this
    have hlen : ∀ z ∈ (u default).interior, ∀ x, metricLength form adaptedStructure
        ((u default).map z).2 (formOf P f default z x) ≤
          2 * C * Real.exp (-δ * Real.log (size (Q.coord z))) *
            metricLength form adaptedStructure ((u default).map z).2
              (curveDeriv (u default) z x) := fun z hz x => by
      obtain ⟨c, H⟩ := Q.isPlaneCoordinate z hz
      rw [formOf_of_mem P _ hz, coordDeriv_eq _ H, H.curveDeriv_eq, Q.map_snd hz]
      refine (norm_le_metricLength_planeVector _ _).2.trans ?_
      rw [norm_mul, Complex.norm_conj]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (norm_le_metricLength_fderiv _ _).1
        (by positivity))
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
        two_pos.le).trans_eq ?_
      ring
    refine ⟨fun z hz => formOf_of_mem_punctures P _ hz, fun z₀ _ => ?_, fun z hz x => ?_,
      ⟨δ, hδ, 2 * C * Real.exp (δ * Q.height), fun z hz x _ => ?_⟩,
      fun ε hε => ⟨2 * C, fun z hz x hh => ?_⟩⟩
    · have hK : ∀ y ∈ chartDomain (u default) z₀,
          ContDiffAt ℝ ∞ (fun r => Q.coord ((chartAt ℂ z₀).symm r)) y := fun y hy =>
        (Q.chart_transition hy).1
      have hv : ∀ y ∈ chartDomain (u default) z₀,
          ContDiffAt ℝ ∞ (fun r => chartValue u (formOf P f default) z₀ r) y := fun y hy => by
        have h : ContDiffAt ℝ ∞ (fun r => planeVector (Q.coord ((chartAt ℂ z₀).symm r))
            (f (Q.coord ((chartAt ℂ z₀).symm r)) *
              conj (fderiv ℝ (fun r => Q.coord ((chartAt ℂ z₀).symm r)) r 1))) y := by
          have hl : ∀ w ζ : ℂ, planeVector w ζ =
              ζ.re • planeVector w 1 + ζ.im • planeVector w Complex.I := fun w ζ => by
            rw [← planeVector_smul, ← planeVector_smul, ← planeVector_add]
            congr 1
            simp [Complex.real_smul]
          have hζ : ContDiffAt ℝ ∞ (fun r => f (Q.coord ((chartAt ℂ z₀).symm r)) *
              conj (fderiv ℝ (fun r => Q.coord ((chartAt ℂ z₀).symm r)) r 1)) y :=
            (hsm.contDiffAt.comp y (hK y hy)).mul (Complex.conjCLE.contDiff.contDiffAt.comp y
              (((hK y hy).fderiv_right (by simp)).clm_apply contDiffAt_const))
          refine ContDiffAt.congr_of_eventuallyEq ?_ (Eventually.of_forall fun r => hl _ _)
          exact ((Complex.reCLM.contDiff.contDiffAt.comp y hζ).smul
            ((contDiff_planeVector le_rfl (contDiff_const (c := (1 : ℂ)))).contDiffAt.comp y
              (hK y hy))).add ((Complex.imCLM.contDiff.contDiffAt.comp y hζ).smul
            ((contDiff_planeVector le_rfl (contDiff_const (c := Complex.I))).contDiffAt.comp y
              (hK y hy)))
        refine h.congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_chartDomain (u default) z₀).mem_nhds hy] with r hr
        exact chartValue_formOf P f hr
      refine ⟨fun y hy => (hv y hy).fst.contMDiffAt.contMDiffWithinAt, fun y hy => ?_⟩
      refine (contMDiffAt_tangentBundle ?_ (hv y hy).snd.contMDiffAt).contMDiffWithinAt
      refine ((contDiff_planeFun.snd.contDiffAt).comp y
        (hK y hy)).contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_chartDomain (u default) z₀).mem_nhds hy] with r hr
      exact Q.map_snd hr.2
    · obtain ⟨c, H⟩ := Q.isPlaneCoordinate z hz
      rw [formOf_of_mem P _ hz, formOf_of_mem P _ hz, H.normalPart_planeVector,
        coordDeriv_eq _ H, coordDeriv_eq _ H, Q.map_snd hz, complexStructure_planeVector,
        ← neg_one_smul ℝ, ← planeVector_smul]
      refine ⟨rfl, congrArg _ ?_⟩
      simp [mul_left_comm]
    · refine (hlen z hz x).trans_eq ?_
      rw [Q.map_fst hz, mul_assoc (2 * C) (Real.exp _) (Real.exp _), ← Real.exp_add]
      ring_nf
    · refine (hlen z hz x).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 ?_) (by positivity)) (Real.sqrt_nonneg _))
      nlinarith [log_size_nonneg (Q.coord z)]

end PlaneChart

end FarFloer.Taubes.HyperboloidPlane

end
