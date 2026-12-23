/-
The stability of the standard connection on the projective plane.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.Cokernel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.Energy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.OneForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.Pairs
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.Potential
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.Resolvent
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.SelfDualForms

/-!
# The stability of the standard connection on the projective plane

Let `A` and `B` be two connections on the projective plane whose self-dual curvatures are small.
Then there is a section of the bundle of homomorphisms from `B` to `A` whose derivatives are bounded
by its failure to intertwine the self-dual curvatures.  If this failure is small, then the section
has almost constant length, and its normalisation is a gauge transformation which carries `A` close
to `B`.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.norm_sq_le_of_laplacian`: the oscillation of the
  length of a section.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_integral_laplacian_le`: the section.
* `FurtherProofs.InstantonKnot.QuaternionBundle.norm_gaugeTransform_inv_norm_smul_le`: the gauge
  transformation of a section.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_gaugeTransform_near`: the stability.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.MonopoleKnot (laplacian isSmoothAt_laplacian laplacian_norm_sq)
open FurtherProofs.PropertyP (selfDualForm)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace MetricBundle

variable {n : ℕ} {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] (F : MetricBundle T V) {f : M → V}

theorem isSmooth_laplacian (hf : F.IsSmooth f) : F.IsSmooth (laplacian F f) :=
  isSmooth_iff.2 fun x => isSmoothAt_laplacian (hf.isSmoothAt x)

variable [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [SigmaCompactSpace M]

/-- The energy of the image of a section under the operator `1 - Δ`. -/
theorem integral_norm_gradient_sub_laplacian_sq (hf : F.IsSmooth f) :
    ∫ x, ‖F.gradient (fun y => f y - laplacian F f y) x‖ ^ 2 ∂T.volume =
      ∫ x, ‖F.gradient f x‖ ^ 2 ∂T.volume + 2 * ∫ x, ‖laplacian F f x‖ ^ 2 ∂T.volume +
        ∫ x, ‖F.gradient (laplacian F f) x‖ ^ 2 ∂T.volume := by
  have hg := F.isSmooth_laplacian hf
  have h1 := isSmooth_gradient hf
  have h2 := isSmooth_gradient hg
  have hi {φ : M → ℝ} (hφ : Continuous φ) : Integrable φ T.volume :=
    hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace φ)
  have h3 := F.integral_inner_divergence hg h1 (.inl (HasCompactSupport.of_compactSpace _))
  have i1 := hi h1.contMDiff_norm_sq.continuous
  have i2 := hi h2.contMDiff_norm_sq.continuous
  have i3 := (hi (h2.contMDiff_inner h1).continuous).const_mul 2
  have h4 : ∫ x, ⟪laplacian F f x, F.divergence (F.gradient f) x⟫ ∂T.volume =
      ∫ x, ‖laplacian F f x‖ ^ 2 ∂T.volume :=
    integral_congr_ae (ae_of_all _ fun x => real_inner_self_eq_norm_sq _)
  have h5 (x : M) : ‖F.gradient (fun y => f y - laplacian F f y) x‖ ^ 2 = ‖F.gradient f x‖ ^ 2 -
      2 * ⟪F.gradient (laplacian F f) x, F.gradient f x⟫ +
        ‖F.gradient (laplacian F f) x‖ ^ 2 := by
    have h6 : F.gradient (fun y => f y - laplacian F f y) x =
        F.gradient f x - F.gradient (laplacian F f) x := by
      ext i : 1
      exact deriv_sub (hf.isDiffAt x) (hg.isDiffAt x)
    rw [h6, norm_sub_sq_real, real_inner_comm]
  have i4 : Integrable (fun x => ‖F.gradient f x‖ ^ 2 -
      2 * ⟪F.gradient (laplacian F f) x, F.gradient f x⟫) T.volume := i1.sub i3
  simp only [h5]
  rw [integral_add i4 i2, integral_sub i1 i3, integral_const_mul]
  linarith

end MetricBundle

variable [BoundarylessManifold I M] {T : MetricFrame I M 4}

namespace QuaternionBundle

variable {F : QuaternionBundle T} {A B : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {f : M → ℍ[ℝ]}
  (hA : F.IsConnection A) (hB : F.IsConnection B)

include hA in
/-- The length of the self-dual curvature is continuous. -/
theorem continuous_sum_norm_selfDualCurvature_sq :
    Continuous fun x => ∑ i, ‖F.selfDualCurvature A i x‖ ^ 2 := by
  have h (x : M) : ∑ i, ‖F.selfDualCurvature A i x‖ ^ 2 =
      F.energyDensity A x - 2 * F.chargeDensity A x := by linarith [F.energyDensity_eq A x]
  simp only [h]
  exact (continuous_energyDensity hA).sub ((continuous_chargeDensity hA).const_mul 2)

/-- The deformation operator on the covariant derivative of a section. -/
theorem sum_valueSymbol_deriv_defect (hf : F.IsSmooth f) (x : M) :
    ∑ i, valueSymbol ℍ[ℝ] i ((F.between hA hB).forms.deriv i (F.defect A B f) x) =
      WithLp.toLp 2 (Pi.single 0 (laplacian (F.between hA hB) f x)) + selfDualForm (fun i x =>
        F.selfDualCurvature A i x * f x - f x * F.selfDualCurvature B i x) x := by
  have hf' : (F.between hA hB).IsSmooth f := hf
  rw [← gradient_between hA hB]
  ext i : 1
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [MetricBundle.sum_valueSymbol_deriv_zero]
    simp [selfDualForm, laplacian]
  · have h := selfDual_curvatureMap_between hA hB x (f x) i
    rw [PropertyP.selfDual, ← MetricBundle.extDeriv_gradient (hf'.isSmoothAt x),
      ← MetricBundle.extDeriv_gradient (hf'.isSmoothAt x)] at h
    rw [MetricBundle.sum_valueSymbol_deriv_succ, h]
    simp [selfDualForm]

/-- The failure of a section to intertwine the self-dual parts of the curvatures is smooth. -/
theorem isSmooth_selfDualForm_mul_sub_mul (hf : F.IsSmooth f) :
    (F.between hA hB).values.IsSmooth (selfDualForm fun i x =>
      F.selfDualCurvature A i x * f x - f x * F.selfDualCurvature B i x) := by
  have hf' : (F.between hA hB).IsSmooth f := hf
  have h1 := MetricBundle.isSmooth_sub_single
    ((isParallelSymbol_iff.1 (F.between hA hB).isParallelSymbol_valueSymbol).isSmooth
      (MetricBundle.isSmooth_gradient (MetricBundle.isSmooth_gradient hf')))
  refine (congrArg _ (funext fun x => ?_)).mp h1
  have h2 := sum_valueSymbol_deriv_defect hA hB hf x
  rw [← gradient_between hA hB] at h2
  rw [ContinuousLinearMap.coe_coe, symbolMap_apply]
  simp only [MetricBundle.gradient_apply, h2]
  simp [selfDualForm]

end QuaternionBundle

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [CompactSpace M] [SigmaCompactSpace M]

/-- **The oscillation of the norm** of a section with a small Laplacian. -/
theorem MetricBundle.norm_sq_le_of_laplacian (hr : ∀ p, ∃ r, T.IsCosineSq p r) {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (F : MetricBundle T V)
    {f : M → V} (hf : F.IsSmooth f) {s : ℝ} (hs : ∀ x, ‖f x‖ ≤ s)
    (h1 : ∫ x, (‖F.gradient f x‖ ^ 2 + ‖F.forms.gradient (F.gradient f) x‖ ^ 2) ∂T.volume ≤
      T.volume.real univ / 64 * s ^ 2)
    (h2 : ∫ x, (‖laplacian F f x‖ ^ 2 + ‖F.gradient (laplacian F f) x‖ ^ 2) ∂T.volume ≤
      T.volume.real univ / 64 * s ^ 2) (p q : M) : ‖f p‖ ^ 2 ≤ ‖f q‖ ^ 2 + 3 / 4 * s ^ 2 := by
  have hvol : 0 < T.volume.real univ :=
    ENNReal.toReal_pos (isOpen_univ.measure_pos _ ⟨p, ⟨⟩⟩).ne' (measure_ne_top _ _)
  set v := T.volume.real univ
  have hs0 : 0 ≤ s := (norm_nonneg _).trans (hs p)
  have hg := F.isSmooth_laplacian hf
  have hh := isSmooth_gradient hf
  have hi {φ : M → ℝ} (hφ : Continuous φ) : Integrable φ T.volume :=
    hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace φ)
  have key (p : M) : |‖f p‖ ^ 2 - ⨍ x, ‖f x‖ ^ 2 ∂T.volume| ≤ 9 / 32 * s ^ 2 := by
    obtain ⟨r, hr⟩ := hr p
    refine (hr.abs_sub_average_le_of_le hf.contMDiff_norm_sq (hh.const_smul √2)
      (hg.const_smul (2 * s)) fun x => ?_).trans ?_
    · rw [laplacian_norm_sq (hf.isSmoothAt x), norm_smul, norm_smul, mul_pow, Real.norm_eq_abs,
        sq_abs, Real.sq_sqrt zero_le_two, Real.norm_of_nonneg (by positivity)]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_two, abs_of_nonneg (by positivity : 0 ≤ 2 * ‖F.gradient f x‖ ^ 2), add_comm]
      have h3 := (abs_real_inner_le_norm (laplacian F f x) (f x)).trans
        (mul_le_mul_of_nonneg_left (hs x) (norm_nonneg _))
      linarith
    · have h3 : ∫ x, (4 * ‖√2 • F.gradient f x‖ ^ 2 +
          ‖F.forms.gradient (fun y => √2 • F.gradient f y) x‖ ^ 2) ∂T.volume ≤ v / 8 * s ^ 2 := by
        refine (integral_mono (hi ?_) (hh.integrable_norm_sq_add.const_mul 8) fun x => ?_).trans ?_
        · exact ((hh.const_smul √2).contMDiff_norm_sq.continuous.const_mul 4).add
            (isSmooth_gradient (hh.const_smul √2)).contMDiff_norm_sq.continuous
        · simp only [gradient_const_smul (hh.isDiffAt x), norm_smul, mul_pow, Real.norm_eq_abs,
            sq_abs, Real.sq_sqrt zero_le_two]
          nlinarith [sq_nonneg ‖F.forms.gradient (F.gradient f) x‖]
        · rw [integral_const_mul]
          linarith
      have h4 : ∫ x, (4 * ‖(2 * s) • laplacian F f x‖ ^ 2 +
          ‖F.gradient (fun y => (2 * s) • laplacian F f y) x‖ ^ 2) ∂T.volume ≤
            (√v * s ^ 2 / 2) ^ 2 := by
        refine (integral_mono (hi ?_) ((hg.integrable_norm_sq_add).const_mul (16 * s ^ 2))
          fun x => ?_).trans ?_
        · exact ((hg.const_smul (2 * s)).contMDiff_norm_sq.continuous.const_mul 4).add
            (isSmooth_gradient (hg.const_smul (2 * s))).contMDiff_norm_sq.continuous
        · simp only [gradient_const_smul (hg.isDiffAt x), norm_smul, mul_pow, Real.norm_eq_abs,
            sq_abs]
          nlinarith [mul_nonneg (sq_nonneg s) (sq_nonneg ‖F.gradient (laplacian F f) x‖)]
        · rw [integral_const_mul, div_pow, mul_pow, Real.sq_sqrt hvol.le]
          refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
          ring
      have h5 := Real.sqrt_le_sqrt h4
      rw [Real.sqrt_sq (by positivity)] at h5
      rw [div_le_iff₀ (by positivity)]
      refine (add_le_add h3 (mul_le_mul_of_nonneg_left h5 (by positivity))).trans_eq ?_
      have h6 := Real.mul_self_sqrt hvol.le
      linear_combination s ^ 2 * h6
  have h3 := abs_le.1 (key p)
  have h4 := abs_le.1 (key q)
  nlinarith [sq_nonneg s]

namespace QuaternionBundle

variable {F : QuaternionBundle T}

/-- **A section with a small covariant derivative**, up to its failure to intertwine the self-dual
parts of the curvatures. -/
theorem exists_integral_laplacian_le [Nonempty M] (hT : T.IsFubiniStudy) (hF : F.IsKaehler) :
    ∃ η > 0, ∃ C > 0, ∀ {A B} (hA : F.IsConnection A) (hB : F.IsConnection B),
      ∫ x, ∑ i, (‖F.selfDualCurvature A i x‖ ^ 2 + ‖F.selfDualCurvature B i x‖ ^ 2) ∂T.volume ≤ η →
      ∃ f, F.IsSmooth f ∧ f ≠ 0 ∧ ∫ x, ‖F.defect A B f x‖ ^ 2 ∂T.volume +
        ∫ x, (‖laplacian (F.between hA hB) f x‖ ^ 2 +
          ‖(F.between hA hB).gradient (laplacian (F.between hA hB) f) x‖ ^ 2) ∂T.volume ≤
        C * ∫ x, ‖selfDualForm (fun i x => F.selfDualCurvature A i x * f x -
          f x * F.selfDualCurvature B i x) x‖ ^ 2 ∂T.volume := by
  obtain ⟨η₁, hη₁, C₁, hC₁⟩ := exists_integral_selfDual_le hT
  obtain ⟨S, hS⟩ := T.exists_integral_mul_norm_sq_le
  set c := |C₁| + 1
  have hc : 0 < c := by positivity
  refine ⟨min η₁ ((4 * (S + 1) * (c + 1))⁻¹ ^ 2), by positivity, 2 * c, by positivity,
    fun {A B} hA hB hη => ?_⟩
  have hi {φ : M → ℝ} (hφ : Continuous φ) : Integrable φ T.volume :=
    hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace φ)
  set V := F.between hA hB
  set P : (M → ℍ[ℝ]) → M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ] := fun u => selfDualForm fun i x =>
    F.selfDualCurvature A i x * u x - u x * F.selfDualCurvature B i x with hP
  -- the pair in the cokernel
  obtain ⟨w, hw, hw0, hDw⟩ := exists_sum_adjoint_eq_zero hT hF hA hB
  have hf₁ : V.IsSmooth fun x => w x 0 := V.isParallel_values_proj.isSmooth hw
  set φ : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ] := fun y => w y - WithLp.toLp 2 (Pi.single 0 (w y 0))
  have hφ : V.values.IsSmooth φ := MetricBundle.isSmooth_sub_single hw
  have hφ0 (x : M) : φ x 0 = 0 := by simp [φ]
  -- the section
  obtain ⟨f, hf, hff⟩ := V.exists_sub_laplacian_eq hf₁
  have hg := V.isSmooth_laplacian hf
  set g := laplacian V f
  have hfg : (fun y => w y 0) = fun y => f y - g y := funext fun y => (hff y).symm
  have hPf := isSmooth_selfDualForm_mul_sub_mul hA hB hf
  have hPg := isSmooth_selfDualForm_mul_sub_mul hA hB hg
  have hN := V.integral_norm_gradient_sub_laplacian_sq hf
  rw [← hfg] at hN
  set N := ∫ x, ‖V.gradient (fun y => w y 0) x‖ ^ 2 ∂T.volume with hN'
  have hN0 : 0 ≤ N := integral_nonneg fun x => by positivity
  have n1 : 0 ≤ ∫ x, ‖V.gradient f x‖ ^ 2 ∂T.volume := integral_nonneg fun x => by positivity
  have n2 : 0 ≤ ∫ x, ‖g x‖ ^ 2 ∂T.volume := integral_nonneg fun x => by positivity
  have n3 : 0 ≤ ∫ x, ‖V.gradient g x‖ ^ 2 ∂T.volume := integral_nonneg fun x => by positivity
  have ig : ∫ x, (‖g x‖ ^ 2 + ‖V.gradient g x‖ ^ 2) ∂T.volume =
      ∫ x, ‖g x‖ ^ 2 ∂T.volume + ∫ x, ‖V.gradient g x‖ ^ 2 ∂T.volume :=
    integral_add (hi hg.contMDiff_norm_sq.continuous)
      (hi (MetricBundle.isSmooth_gradient hg).contMDiff_norm_sq.continuous)
  -- the bounds of the form
  have h1 : ∫ x, (‖φ x‖ ^ 2 + ‖V.values.gradient φ x‖ ^ 2) ∂T.volume ≤ c * N := by
    refine (hC₁ F hA hB (hη.trans (min_le_left _ _)) φ hφ hφ0).trans
      (mul_le_mul ((le_abs_self C₁).trans (le_add_of_nonneg_right zero_le_one))
        (integral_congr_ae (ae_of_all _ fun x => ?_)).le (by positivity) hc.le)
    have h2 := eq_neg_of_add_eq_zero_right
      ((MetricBundle.gradient_add_sum_adjoint_eq hw x).trans (hDw x))
    simp only [φ, V, h2, norm_neg]
  have h2 : ∫ x, ‖φ x‖ ^ 2 ∂T.volume ≤ c * N :=
    (integral_mono (hi hφ.contMDiff_norm_sq.continuous) hφ.integrable_norm_sq_add fun x =>
      le_add_of_nonneg_right (by positivity)).trans h1
  have h3 : N = ∫ x, ⟪P f x, φ x⟫ ∂T.volume - ∫ x, ⟪P g x, φ x⟫ ∂T.volume := by
    rw [← integral_sub (hi (hPf.contMDiff_inner hφ).continuous)
      (hi (hPg.contMDiff_inner hφ).continuous), hN',
      MetricBundle.integral_norm_sq_gradient_eq hw hDw]
    refine integral_congr_ae (ae_of_all _ fun x => Eq.symm ?_)
    beta_reduce
    rw [← inner_sub_left, PiLp.inner_apply, Fin.sum_univ_succ, hφ0, inner_zero_right, zero_add]
    refine Finset.sum_congr rfl fun m _ => congrArg₂ _ ?_ (by simp [φ])
    rw [selfDual_curvatureMap_between, show w x 0 = f x - g x from congrFun hfg x]
    simp only [selfDualForm, PiLp.sub_apply, Fin.cons_succ]
    noncomm_ring
  have h4 : ∫ x, ⟪P f x, φ x⟫ ∂T.volume ≤ c * ∫ x, ‖P f x‖ ^ 2 ∂T.volume + N / 4 := by
    have i1 := (hi hPf.contMDiff_norm_sq.continuous).const_mul c
    have i2 := (hi hφ.contMDiff_norm_sq.continuous).const_mul (4 * c)⁻¹
    refine (integral_mono (hi (hPf.contMDiff_inner hφ).continuous) (i1.add i2) fun x => ?_).trans ?_
    · refine (real_inner_le_norm _ _).trans (sub_nonneg.1 ?_)
      refine (mul_nonneg hc.le (sq_nonneg (‖P f x‖ - (2 * c)⁻¹ * ‖φ x‖))).trans_eq ?_
      simp only [Pi.add_apply]
      field_simp
      ring
    · rw [integral_add' i1 i2, integral_const_mul, integral_const_mul]
      refine add_le_add_right ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_) _
      field_simp
  have h5 : -∫ x, ⟪P g x, φ x⟫ ∂T.volume ≤ N / 4 := by
    set e : M → ℝ := fun x =>
      √(∑ i, (‖F.selfDualCurvature A i x‖ ^ 2 + ‖F.selfDualCurvature B i x‖ ^ 2)) with he
    have he0 (x : M) : 0 ≤ e x := Real.sqrt_nonneg _
    have he2 (x : M) : e x ^ 2 = ∑ i, (‖F.selfDualCurvature A i x‖ ^ 2 +
      ‖F.selfDualCurvature B i x‖ ^ 2) := Real.sq_sqrt (by positivity)
    have hec : Continuous e := by
      simp only [he, Finset.sum_add_distrib]
      exact ((continuous_sum_norm_selfDualCurvature_sq hA).add
        (continuous_sum_norm_selfDualCurvature_sq hB)).sqrt
    have i1 := hi (hec.mul hφ.contMDiff_norm_sq.continuous)
    have i2 := hi (hec.mul hg.contMDiff_norm_sq.continuous)
    have h6 (x : M) : ‖P g x‖ ≤ 2 * e x * ‖g x‖ := by
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ, mul_pow, mul_pow, he2]
      simp only [hP, selfDualForm, Fin.cons_zero, Fin.cons_succ, norm_zero, Finset.mul_sum,
        Finset.sum_mul]
      rw [zero_pow two_ne_zero, zero_add]
      refine Finset.sum_le_sum fun i _ => (pow_le_pow_left₀ (norm_nonneg _)
        (norm_sub_le _ _) 2).trans ?_
      rw [norm_mul, norm_mul]
      nlinarith [sq_nonneg (‖F.selfDualCurvature A i x‖ * ‖g x‖ -
        ‖g x‖ * ‖F.selfDualCurvature B i x‖)]
    have h7 : √(∫ x, e x ^ 2 ∂T.volume) ≤ (4 * (S + 1) * (c + 1))⁻¹ := by
      simp only [he2]
      exact Real.sqrt_le_iff.2 ⟨by positivity, hη.trans (min_le_right _ _)⟩
    have h8 : 0 ≤ S * √(∫ x, e x ^ 2 ∂T.volume) := by positivity
    have h9 : S * √(∫ x, e x ^ 2 ∂T.volume) * (c + 1) ≤ 1 / 4 := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h7 S.coe_nonneg)
        (by positivity)).trans ?_
      field_simp
      linarith
    rw [← integral_neg]
    refine (integral_mono (hi (hPg.contMDiff_inner hφ).continuous.neg) (i1.add i2)
      fun x => ?_).trans ?_
    · refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_right (h6 x) (norm_nonneg _)).trans ?_))
      simp only [Pi.add_apply, Pi.mul_apply]
      nlinarith [mul_nonneg (he0 x) (sq_nonneg (‖g x‖ - ‖φ x‖))]
    · rw [integral_add' i1 i2]
      refine (add_le_add ((hS V.values hφ hec).trans (mul_le_mul_of_nonneg_left h1 h8))
        ((hS V hg hec).trans (mul_le_mul_of_nonneg_left (ig.trans_le (?_ : _ ≤ N)) h8))).trans ?_
      · linarith
      · linarith [mul_le_mul_of_nonneg_right h9 hN0]
  have h6 : N ≤ 2 * c * ∫ x, ‖P f x‖ ^ 2 ∂T.volume := by linarith
  refine ⟨f, hf, fun h => hw0 ?_, ?_⟩
  · have h7 : ∫ x, ‖P f x‖ ^ 2 ∂T.volume = 0 := by
      have h8 (x : M) : P f x = 0 := by
        ext i : 1
        refine Fin.cases ?_ (fun i => ?_) i <;> simp [hP, h, selfDualForm]
      simp [h8]
    rw [h7, mul_zero] at h6
    have hz {ψ : M → ℝ} (hψ : Continuous fun x => ψ x ^ 2) (h0 : ∫ x, ψ x ^ 2 ∂T.volume ≤ 0)
        (x : M) : ψ x = 0 := by
      by_contra h8
      exact h0.not_gt (hψ.integral_pos_of_hasCompactSupport_nonneg_nonzero
        (HasCompactSupport.of_compactSpace _) (fun x => sq_nonneg _) (pow_ne_zero 2 h8))
    have h8 (x : M) := norm_eq_zero.1 (hz hφ.contMDiff_norm_sq.continuous
      (h2.trans (mul_nonpos_of_nonneg_of_nonpos hc.le h6)) x)
    have h9 (x : M) := norm_eq_zero.1 (hz hg.contMDiff_norm_sq.continuous (by linarith) x)
    funext x
    have h10 := h8 x
    simp only [φ] at h10
    rw [← hff, h9, h] at h10
    simpa using h10
  · rw [← gradient_between hA hB]
    linarith

/-- **The second covariant derivative of a section**, if the self-dual parts of the curvatures are
small. -/
theorem exists_integral_gradient_defect_le [PreconnectedSpace M] (hT : T.IsFubiniStudy)
    (hF : F.IsKaehler) : ∃ η > 0, ∃ C > 0, ∀ {A B} (hA : F.IsConnection A) (hB : F.IsConnection B),
      ∫ x, ∑ i, (‖F.selfDualCurvature A i x‖ ^ 2 + ‖F.selfDualCurvature B i x‖ ^ 2) ∂T.volume ≤ η →
      ∀ f, F.IsSmooth f →
        ∫ x, ‖(F.between hA hB).forms.gradient (F.defect A B f) x‖ ^ 2 ∂T.volume ≤
          C * (∫ x, ‖laplacian (F.between hA hB) f x‖ ^ 2 ∂T.volume +
            ∫ x, ‖selfDualForm (fun i x => F.selfDualCurvature A i x * f x -
              f x * F.selfDualCurvature B i x) x‖ ^ 2 ∂T.volume +
            ∫ x, ‖F.defect A B f x‖ ^ 2 ∂T.volume) := by
  obtain ⟨δ, hδ, C, hC⟩ := exists_integral_gradient_le T 8
  obtain ⟨η, hη, hE⟩ := exists_integral_energyDensity_le hT hF (half_pos hδ)
  refine ⟨η, hη, |C| + 1, by positivity, fun {A B} hA hB h f hf => ?_⟩
  have hi {φ : M → ℝ} (hφ : Continuous φ) : Integrable φ T.volume :=
    hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace φ)
  set V := F.between hA hB
  have cA := continuous_sum_norm_selfDualCurvature_sq hA
  have cB := continuous_sum_norm_selfDualCurvature_sq hB
  have iA := hi (((continuous_energyDensity hA).sub (continuous_const (y := 4))).max
    (continuous_const (y := 0)))
  have iB := hi (((continuous_energyDensity hB).sub (continuous_const (y := 4))).max
    (continuous_const (y := 0)))
  simp only [Finset.sum_add_distrib] at h
  have h1 : ∫ x, max (F.energyDensity A x + F.energyDensity B x - 8) 0 ∂T.volume ≤ δ := by
    have hA' := hE A hA ((integral_mono (hi cA) (hi (cA.add cB)) fun x =>
      le_add_of_nonneg_right (by positivity)).trans h)
    have hB' := hE B hB ((integral_mono (hi cB) (hi (cA.add cB)) fun x =>
      le_add_of_nonneg_left (by positivity)).trans h)
    refine (integral_mono_of_nonneg (ae_of_all _ fun x => le_max_right _ _) (iA.add iB)
      (ae_of_all _ fun x => ?_)).trans ((integral_add' iA iB).trans_le ?_)
    · simp only [Pi.add_apply, Pi.sub_apply]
      refine max_le ?_ (by positivity)
      linarith [le_max_left (F.energyDensity A x - 4) 0, le_max_left (F.energyDensity B x - 4) 0]
    · simp only [Pi.sub_apply]
      linarith
  have h2 := hC F hA hB h1 _ (MetricBundle.isSmooth_gradient hf)
  have i1 := hi (V.isSmooth_laplacian hf).contMDiff_norm_sq.continuous
  have i2 := hi (isSmooth_selfDualForm_mul_sub_mul hA hB hf).contMDiff_norm_sq.continuous
  have i3 := hi (MetricBundle.isSmooth_gradient (F := V) hf).contMDiff_norm_sq.continuous
  have h3 (x : M) (p : ℍ[ℝ]) (q : Fin 3 → M → ℍ[ℝ]) :
      ‖WithLp.toLp 2 (Pi.single (M := fun _ : Fin 4 => ℍ[ℝ]) 0 p) + selfDualForm q x‖ ^ 2 =
        ‖p‖ ^ 2 + ‖selfDualForm q x‖ ^ 2 := by
    simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ (n := 3), selfDualForm]
  rw [gradient_between] at h2 i3
  simp only [sum_valueSymbol_deriv_defect hA hB hf, h3] at h2
  have h4 := (integral_add' (i1.add i2) i3).trans (congrArg (· + _) (integral_add' i1 i2))
  refine (h2.trans_eq (congrArg (C * ·) h4)).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact (le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [CompactSpace M] [SigmaCompactSpace M] in
/-- **Gauge transformations from sections.**  A section without zeros, divided by its norm, carries
`A` close to `B` if its covariant derivatives are small. -/
theorem norm_gaugeTransform_inv_norm_smul_le {A B : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {f : M → ℍ[ℝ]}
    (hA : F.IsConnection A) (hB : F.IsConnection B) (hf : F.IsSmooth f) {s : ℝ} (hs : 0 < s) {x : M}
    (hx : s ≤ ‖f x‖) :
    ‖F.gaugeTransform (fun y => ‖f y‖⁻¹ • f y) A x - B x‖ ≤ s⁻¹ * ‖F.defect A B f x‖ ∧
    ∑ i, ∑ j, ‖F.curvature (F.gaugeTransform (fun y => ‖f y‖⁻¹ • f y) A) i j x -
      F.curvature B i j x‖ ^ 2 ≤
        4 * s⁻¹ ^ 2 * ‖(F.between hA hB).forms.gradient (F.defect A B f) x‖ ^ 2 := by
  have h0 : f x ≠ 0 := norm_ne_zero_iff.1 (hs.trans_le hx).ne'
  have h1 : ‖f x‖⁻¹ ≤ s⁻¹ := inv_anti₀ hs hx
  set u : M → ℍ[ℝ] := fun y => ‖f y‖⁻¹ • f y with hu
  have h2 : ‖u x‖ = 1 := by
    rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
  have h3 : u x ≠ 0 := norm_ne_zero_iff.1 (by simp [h2])
  constructor
  · rw [norm_gaugeTransform_sub h2]
    exact (norm_defect_inv_norm_smul_le (hf.isSmoothAt x) h0 (hA.2 x) (hB.2 x)).trans
      (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  · set V := F.between hA hB
    have h4 (i j : Fin 4) : ‖F.curvature (F.gaugeTransform u A) i j x - F.curvature B i j x‖ ^ 2 ≤
        2 * s⁻¹ ^ 2 * (‖V.forms.deriv i (F.defect A B f) x j‖ ^ 2 +
          ‖V.forms.deriv j (F.defect A B f) x i‖ ^ 2) := by
      have h5 := MetricBundle.extDeriv_gradient (F := V) (hf.isSmoothAt x) i j
      rw [gradient_between, curvatureMap_between, MetricBundle.extDeriv] at h5
      have h6 : F.curvature (F.gaugeTransform u A) i j x - F.curvature B i j x =
          (u x)⁻¹ * ‖f x‖⁻¹ • (V.forms.deriv i (F.defect A B f) x j -
            V.forms.deriv j (F.defect A B f) x i) := by
        rw [h5, curvature_gaugeTransform (hA.1.isDiffAt x)
          (isSmoothAt_inv_norm_smul (hf.isSmoothAt x) h0).2 h3, smul_sub, ← mul_smul_comm,
          ← smul_mul_assoc, mul_sub, inv_mul_cancel_left₀ h3, mul_assoc]
      rw [h6, norm_mul, norm_inv, h2, inv_one, one_mul, norm_smul, norm_inv, norm_norm, mul_pow]
      refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h1 2)
        ((pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans add_sq_le)
        (by positivity) (by positivity)).trans_eq ?_
      ring
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h4 i j).trans_eq ?_
    have h5 : ‖V.forms.gradient (F.defect A B f) x‖ ^ 2 =
        ∑ i, ∑ j, ‖V.forms.deriv i (F.defect A B f) x j‖ ^ 2 :=
      (PiLp.norm_sq_eq_of_L2 _ _).trans
        (Finset.sum_congr rfl fun i _ => PiLp.norm_sq_eq_of_L2 _ _)
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, h5]
    rw [Finset.sum_comm (f := fun i j => ‖V.forms.deriv j (F.defect A B f) x i‖ ^ 2)]
    ring

/-- **The stability of the standard connection on the projective plane.** -/
theorem exists_gaugeTransform_near [PreconnectedSpace M] (hT : T.IsFubiniStudy)
    (hr : ∀ p, ∃ r, T.IsCosineSq p r) (hF : F.IsKaehler) :
    ∃ η > 0, ∃ C : ℝ, ∀ {A B} (hA : F.IsConnection A) (hB : F.IsConnection B),
      ∫ x, ∑ i, (‖F.selfDualCurvature A i x‖ ^ 2 + ‖F.selfDualCurvature B i x‖ ^ 2) ∂T.volume ≤ η →
      ∀ ε, 0 ≤ ε → (∀ f s, F.IsSmooth f → (∀ x, ‖f x‖ ≤ s) →
        ∫ x, ∑ i, ‖F.selfDualCurvature A i x * f x - f x * F.selfDualCurvature B i x‖ ^ 2
            ∂T.volume ≤
          ε * s ^ 2 + η * ∫ x, (‖F.defect A B f x‖ ^ 2 +
            ‖(F.between hA hB).forms.gradient (F.defect A B f) x‖ ^ 2) ∂T.volume) →
      ∃ u ∈ F.gaugeGroup,
        ∫ x, ∑ i, ∑ j, ‖F.curvature (F.gaugeTransform u A) i j x - F.curvature B i j x‖ ^ 2
          ∂T.volume ≤ C * ε ∧
        ∫ x, ‖F.gaugeTransform u A x - B x‖ ^ 2 ∂T.volume ≤ C * ε ∧
        ∫ x, ‖F.gaugeTransform u A x - B x‖ ^ 4 ∂T.volume ≤ C * ε ^ 2 := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨1, one_pos, 0, fun _ _ _ _ _ _ => ⟨1, one_mem _, by
      simp [Measure.eq_zero_of_isEmpty T.volume]⟩⟩
  obtain ⟨η₁, hη₁, C₁, hC₁, h₁⟩ := exists_integral_laplacian_le hT hF
  obtain ⟨η₂, hη₂, C₂, hC₂, h₂⟩ := exists_integral_gradient_defect_le hT hF
  obtain ⟨S, hS⟩ := T.exists_integral_norm_pow_four_le.{_, _, _, 0}
  have hv : 0 < T.volume.real univ :=
    ENNReal.toReal_pos (isOpen_univ.measure_pos _ univ_nonempty).ne' (measure_ne_top _ _)
  set v := T.volume.real univ
  set C₃ := C₁ + C₂ * (C₁ + 1)
  have hC₃ : 0 < C₃ := by positivity
  refine ⟨min (min η₁ η₂) (min (2 * C₃)⁻¹ (v / (128 * C₃))), by positivity,
    32 * C₃ + 64 * S * C₃ ^ 2, fun {A B} hA hB hη ε hε hAB => ?_⟩
  have hi {φ : M → ℝ} (hφ : Continuous φ) : Integrable φ T.volume :=
    hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace φ)
  obtain ⟨f, hf, hf0, h3⟩ := h₁ hA hB (hη.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have h4 := h₂ hA hB (hη.trans ((min_le_left _ _).trans (min_le_right _ _))) f hf
  obtain ⟨p, hp⟩ : ∃ p, ∀ x, ‖f x‖ ≤ ‖f p‖ := by
    obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.continuous_norm.continuousOn
    exact ⟨p, fun x => hp (mem_univ x)⟩
  set s := ‖f p‖
  have hs : 0 < s := norm_pos_iff.2 fun h => hf0 (funext fun x =>
    norm_le_zero_iff.1 ((hp x).trans_eq (norm_eq_zero.2 h)))
  set V := F.between hA hB
  set Q := ∫ x, ‖selfDualForm (fun i x => F.selfDualCurvature A i x * f x -
    f x * F.selfDualCurvature B i x) x‖ ^ 2 ∂T.volume
  have hQ0 : 0 ≤ Q := integral_nonneg fun x => by positivity
  have hQ : Q = ∫ x, ∑ i, ‖F.selfDualCurvature A i x * f x - f x * F.selfDualCurvature B i x‖ ^ 2
      ∂T.volume := integral_congr_ae (ae_of_all _ fun x => by
    simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ (n := 3), selfDualForm])
  have hh : V.forms.IsSmooth (F.defect A B f) := by
    rw [← gradient_between hA hB]
    exact MetricBundle.isSmooth_gradient hf
  have ih : ∫ x, (‖F.defect A B f x‖ ^ 2 + ‖V.forms.gradient (F.defect A B f) x‖ ^ 2) ∂T.volume =
      ∫ x, ‖F.defect A B f x‖ ^ 2 ∂T.volume +
        ∫ x, ‖V.forms.gradient (F.defect A B f) x‖ ^ 2 ∂T.volume :=
    integral_add (hi hh.contMDiff_norm_sq.continuous)
      (hi (MetricBundle.isSmooth_gradient hh).contMDiff_norm_sq.continuous)
  -- the bounds of the derivatives
  have n1 : 0 ≤ ∫ x, ‖F.defect A B f x‖ ^ 2 ∂T.volume := integral_nonneg fun x => by positivity
  have n2 : 0 ≤ ∫ x, ‖laplacian V f x‖ ^ 2 ∂T.volume := integral_nonneg fun x => by positivity
  have h5 : ∫ x, ‖laplacian V f x‖ ^ 2 ∂T.volume ≤
      ∫ x, (‖laplacian V f x‖ ^ 2 + ‖V.gradient (laplacian V f) x‖ ^ 2) ∂T.volume :=
    integral_mono (hi (V.isSmooth_laplacian hf).contMDiff_norm_sq.continuous)
      (V.isSmooth_laplacian hf).integrable_norm_sq_add fun x =>
        le_add_of_nonneg_right (by positivity)
  have h6 : ∫ x, (‖F.defect A B f x‖ ^ 2 + ‖V.forms.gradient (F.defect A B f) x‖ ^ 2) ∂T.volume ≤
      C₃ * Q := by
    have h7 := h4.trans (mul_le_mul_of_nonneg_left (c := C₁ * Q + Q) (by linarith) hC₂.le)
    have h8 : C₃ * Q = C₁ * Q + C₂ * (C₁ * Q + Q) := by
      simp only [C₃]
      ring
    linarith
  have h7 : ∫ x, (‖laplacian V f x‖ ^ 2 + ‖V.gradient (laplacian V f) x‖ ^ 2) ∂T.volume ≤
      C₃ * Q := by
    refine (le_add_of_nonneg_left n1).trans (h3.trans (mul_le_mul_of_nonneg_right ?_ hQ0))
    exact le_add_of_nonneg_right (by positivity)
  have h8 : Q ≤ 2 * ε * s ^ 2 := by
    have h9 := (hAB f s hf hp).trans (add_le_add_right (mul_le_mul ((min_le_right _ _).trans
      (min_le_left _ _)) h6 (by positivity) (by positivity)) _)
    rw [← hQ, mul_inv, mul_assoc, inv_mul_cancel_left₀ (by positivity)] at h9
    linarith
  have h9 : C₃ * Q ≤ v / 64 * s ^ 2 := by
    have h10 : Q ≤ 2 * s ^ 2 * (v / (128 * C₃)) := by
      rw [hQ]
      refine (integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) (hi ?_)
        (ae_of_all _ fun x => ?_)).trans ((integral_const_mul (2 * s ^ 2) _).trans_le
          (mul_le_mul_of_nonneg_left (hη.trans ((min_le_right _ _).trans (min_le_right _ _)))
            (by positivity)))
      · simp only [Finset.sum_add_distrib]
        exact ((continuous_sum_norm_selfDualCurvature_sq hA).add
          (continuous_sum_norm_selfDualCurvature_sq hB)).const_mul _
      · rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => (pow_le_pow_left₀ (norm_nonneg _)
          (norm_sub_le _ _) 2).trans (add_sq_le.trans ?_)
        rw [norm_mul, norm_mul, mul_pow, mul_pow]
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hp x) 2, sq_nonneg ‖F.selfDualCurvature A i x‖,
          sq_nonneg ‖F.selfDualCurvature B i x‖]
    refine (mul_le_mul_of_nonneg_left h10 (by positivity)).trans_eq ?_
    field_simp
    norm_num
  have h10 := V.norm_sq_le_of_laplacian hr hf hp (by
    rw [gradient_between hA hB]
    exact h6.trans h9) (h7.trans h9) p
  have h11 (x : M) : s / 2 ≤ ‖f x‖ := by
    refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
    linarith [h10 x]
  have h12 (x : M) := norm_gaugeTransform_inv_norm_smul_le hA hB hf (half_pos hs) (h11 x)
  have h13 := h6.trans (mul_le_mul_of_nonneg_left h8 hC₃.le)
  have n3 : 0 ≤ ∫ x, ‖V.forms.gradient (F.defect A B f) x‖ ^ 2 ∂T.volume :=
    integral_nonneg fun x => by positivity
  have n4 : 0 ≤ S * C₃ ^ 2 * ε := by positivity
  refine ⟨fun y => ‖f y‖⁻¹ • f y, ⟨MetricBundle.isSmooth_iff.2 fun x =>
    (isSmoothAt_inv_norm_smul (hf.isSmoothAt x) ?_).2, fun x => ?_⟩, ?_, ?_, ?_⟩
  · exact norm_ne_zero_iff.1 ((half_pos hs).trans_le (h11 x)).ne'
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ((half_pos hs).trans_le (h11 x)).ne']
  · refine (integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) (hi
      (MetricBundle.isSmooth_gradient hh).contMDiff_norm_sq.continuous |>.const_mul _)
        (ae_of_all _ fun x => (h12 x).2)).trans ?_
    rw [integral_const_mul]
    have h14 := mul_le_mul_of_nonneg_left (c := C₃ * (2 * ε * s ^ 2))
      (b := ∫ x, ‖V.forms.gradient (F.defect A B f) x‖ ^ 2 ∂T.volume) (by linarith)
      (by positivity : 0 ≤ 4 * (s / 2)⁻¹ ^ 2)
    have h15 : 4 * (s / 2)⁻¹ ^ 2 * (C₃ * (2 * ε * s ^ 2)) = 32 * C₃ * ε := by
      field_simp
      ring
    linarith
  · refine (integral_mono_of_nonneg (ae_of_all _ fun x => by positivity)
      ((hi hh.contMDiff_norm_sq.continuous).const_mul ((s / 2)⁻¹ ^ 2)) (ae_of_all _ fun x =>
        (pow_le_pow_left₀ (norm_nonneg _) (h12 x).1 2).trans_eq (mul_pow _ _ _))).trans ?_
    rw [integral_const_mul]
    have h14 := mul_le_mul_of_nonneg_left (c := C₃ * (2 * ε * s ^ 2))
      (b := ∫ x, ‖F.defect A B f x‖ ^ 2 ∂T.volume) (by linarith)
      (by positivity : 0 ≤ (s / 2)⁻¹ ^ 2)
    have h15 : (s / 2)⁻¹ ^ 2 * (C₃ * (2 * ε * s ^ 2)) = 8 * C₃ * ε := by
      field_simp
      ring
    have h16 : 0 ≤ C₃ * ε := by positivity
    linarith
  · refine (integral_mono_of_nonneg (ae_of_all _ fun x => by positivity)
      ((hi (φ := fun x => ‖F.defect A B f x‖ ^ 4) (hh.continuous_norm.pow 4)).const_mul
        ((s / 2)⁻¹ ^ 4)) (ae_of_all _ fun x =>
        (pow_le_pow_left₀ (norm_nonneg _) (h12 x).1 4).trans_eq (mul_pow _ _ _))).trans ?_
    rw [integral_const_mul]
    have h14 := mul_le_mul_of_nonneg_left ((hS V.forms hh).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) h13 2) S.coe_nonneg)) (by positivity : 0 ≤ (s / 2)⁻¹ ^ 4)
    have h15 : (s / 2)⁻¹ ^ 4 * (S * (C₃ * (2 * ε * s ^ 2)) ^ 2) = 64 * S * C₃ ^ 2 * ε ^ 2 := by
      field_simp
      ring
    have h16 : 0 ≤ C₃ * ε ^ 2 := by positivity
    linarith

end QuaternionBundle

end FurtherProofs.InstantonKnot
