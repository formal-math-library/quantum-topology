/-
Harmonic one-forms on the product of a surface and a plane.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Deformation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ParallelCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Trivial
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ValuesParallel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Resolvent
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.ParallelMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.AdjointBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.Equality

/-!
# Harmonic one-forms on the product of a surface and a plane

On a closed four-manifold which is locally the product of a surface of constant positive curvature
and a flat plane, the harmonic one-forms are the constant combinations of the last two forms of the
frame, and the harmonic self-dual forms are the multiples of the Kähler form.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.exists_norm_sq_le_jetGradient`: the inequality of
  Poincaré.
* `FurtherProofs.InstantonKnot.MetricFrame.IsSurfaceTimesPlane.mem_range_formDeformation`: the
  values of the operator.
* `FurtherProofs.InstantonKnot.MetricFrame.IsSurfaceTimesPlane.norm_sq_le_formDeformation`: its
  lower bound.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.InstantonKnot.MetricBundle
open FurtherProofs.PropertyP (norm_sq_eq_integral)

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame

section Components

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem norm_sq_eq_sum {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {n : ℕ} {L : Fin n → V →L[ℝ] W}
    (hL : ∀ v, ‖v‖ ^ 2 = ∑ m, ‖L m v‖ ^ 2) (f : Lp V 2 μ) :
    ‖f‖ ^ 2 = ∑ m, ‖(L m).compLpL 2 μ f‖ ^ 2 := by
  simp only [fun m => norm_sq_eq_integral ((L m).coeFn_compLpL f),
    norm_sq_eq_integral (ae_eq_refl f), hL]
  exact integral_finsetSum _ fun m _ => ((L m).comp_memLp f).integrable_norm_pow two_ne_zero

/-- A component of the square integrable one-forms. -/
private def part (μ : Measure X) (m : Fin 4) : Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (PiLp.projₗ 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) m).toContinuousLinearMap.compLpL 2 μ

variable (f : Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 μ)

private theorem coeFn_part (m : Fin 4) : part μ m f =ᵐ[μ] fun x => f x m :=
  (PiLp.projₗ 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) m).toContinuousLinearMap.coeFn_compLpL f

private theorem integral_sq_add_sq (i j : Fin 4) :
    ∫ x, (f x i ^ 2 + f x j ^ 2) ∂μ = ‖part μ i f‖ ^ 2 + ‖part μ j f‖ ^ 2 := by
  have h (m : Fin 4) : Integrable (fun x => ‖f x m‖ ^ 2) μ := by
    refine ((Lp.memLp (part μ m f)).integrable_norm_pow two_ne_zero).congr ?_
    filter_upwards [coeFn_part f m] with x hx
    rw [hx]
  rw [norm_sq_eq_integral (coeFn_part f i), norm_sq_eq_integral (coeFn_part f j),
    ← integral_add (h i) (h j)]
  simp

end Components

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

section Curvature

variable {T : MetricFrame I M 4} {κ : ℝ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

namespace IsSurfaceTimesPlane

variable (hT : T.IsSurfaceTimesPlane κ) (F : MetricBundle T V)
include hT

/-- The last two components of one-forms are sections. -/
theorem isParallel_forms_proj {j : Fin 4} (hj : 2 ≤ j) :
    IsParallel F.forms F (PiLp.projₗ 2 (fun _ : Fin 4 => V) j) where
  turn {k x} hk p := by
    obtain ⟨a, b, -, h⟩ := hT.exists_turn_eq hk
    show F.turn k x (p j) = F.forms.turn k x p j
    rw [F.forms_turn_apply, h]
    obtain rfl | rfl : j = 2 ∨ j = 3 := by lia
    all_goals simp [Fin.sum_univ_four]
  form {k x} hk i p := by
    show F.form k i x (p j) = F.forms.form k i x p j
    simp [F.forms_form_apply, hT.connection hk i _ hj]

/-- The first two components of the values are sections. -/
theorem isParallel_values_proj {j : Fin 4} (hj : j < 2) :
    IsParallel F.values F (PiLp.projₗ 2 (fun _ : Fin 4 => V) j) := by
  obtain rfl | rfl : j = 0 ∨ j = 1 := by lia
  · exact F.isParallel_values_proj
  exact {
    turn := fun {k x} hk p => by
      obtain ⟨a, b, hab, h⟩ := hT.exists_turn_eq hk
      have h1 := valueTurn_eq_sum (T.turn_mem k x)
      show F.turn k x (p 1) = F.values.turn k x p 1
      rw [F.values_turn_apply, h1, h]
      simp [Fin.sum_univ_four, symbolMatrix]
      linear_combination (norm := module) -hab • F.turn k x (p 1)
    form := fun {k x} hk i p => by
      have h1 (m : Fin 4) {j : Fin 4} (hj : 2 ≤ j) : T.connection k i x m j = 0 := by
        rw [T.connection_swap, hT.connection hk i m hj, neg_zero]
      have h2 (m : Fin 4) : T.connection k i x m m = 0 := self_eq_neg.1 (T.connection_swap ..)
      show F.form k i x (p 1) = F.values.form k i x p 1
      simp [F.values_form_apply, valueForm, Fin.sum_univ_four, symbolMatrix, h1, h2,
        T.connection_swap k i 1 0] }

omit F

variable [BoundarylessManifold I M] {k : T.Index} {x : M} (hk : x ∈ T.source k)
include hk

/-- The curvature of the bundle of one-forms. -/
theorem forms_gaugeCurvature (i j : Fin 4) (a : PiLp 2 fun _ : Fin 4 => ℝ) :
    (trivial T ℝ).forms.gaugeCurvature k i j x a =
      (κ * planeForm 0 1 i j) • WithLp.toLp 2 ![a 1, -a 0, 0, 0] := by
  have h (p : ℝ) : (trivial T ℝ).gaugeCurvature k i j x p = 0 :=
    gaugeCurvature_eq_zero (isSmooth_trivial.2 (contMDiff_const (c := p))) (funext fun y =>
      PiLp.ext fun i => (deriv_trivial i _ y).trans (frameDeriv_fun_const ..)) hk i j
  ext m
  rw [forms_gaugeCurvature_apply _ hk, h, hT.riemann hk]
  fin_cases m <;> simp [planeForm, Matrix.single_apply]

/-- The curvature of the bundle of the values. -/
theorem values_gaugeCurvature (i j : Fin 4) (a : PiLp 2 fun _ : Fin 4 => ℝ) :
    (trivial T ℝ).values.gaugeCurvature k i j x a =
      (κ * planeForm 0 1 i j) • WithLp.toLp 2 ![0, 0, a 3, -a 2] := by
  have h := (trivial T ℝ).isParallelSymbol_valueSymbol.gaugeCurvature hk i j 0 a
  rw [valueSymbol_zero] at h
  refine h.trans ?_
  rw [ContinuousLinearMap.id_apply, hT.forms_gaugeCurvature hk, hT.riemann hk]
  ext m
  fin_cases m <;>
    simp [planeForm, Fin.sum_univ_four, Matrix.single_apply, valueSymbol_apply, symbolMatrix]

/-- The curvature term in the formula of Weitzenböck for the operator. -/
private theorem sum_inner_curvatureMap (a : PiLp 2 fun _ : Fin 4 => ℝ) :
    ∑ j, ∑ i, ⟪valueSymbol ℝ j a, valueSymbol ℝ i ((trivial T ℝ).forms.curvatureMap j i x a)⟫ =
      -(κ * (a 0 ^ 2 + a 1 ^ 2)) * 2 := by
  obtain ⟨c, s, hcs, h⟩ := hT.exists_turn_eq hk
  rw [(trivial T ℝ).isParallelSymbol_valueSymbol.sum_inner_curvatureMap hk]
  have h0 : (trivial T ℝ).forms.turn k x a 0 = c * a 0 - s * a 1 := by
    simp [forms_turn_apply, h, Fin.sum_univ_four, sub_eq_add_neg]
  have h1 : (trivial T ℝ).forms.turn k x a 1 = s * a 0 + c * a 1 := by
    simp [forms_turn_apply, h, Fin.sum_univ_four]
  simp only [hT.forms_gaugeCurvature hk]
  simp [Fin.sum_univ_four, planeForm, Matrix.single_apply, valueSymbol_apply, symbolMatrix,
    PiLp.inner_apply, h0, h1]
  linear_combination (-2 * κ * (a 0 ^ 2 + a 1 ^ 2)) * hcs

omit hk in
/-- The curvature term in the formula of Weitzenböck for the adjoint operator is not negative. -/
theorem isNonneg_values (hκ : 0 ≤ κ) : (trivial T ℝ).values.IsNonneg fun i =>
    -ContinuousLinearMap.adjoint (valueSymbol ℝ i) := fun x =>
  ⟨T.index x, T.mem_source_index x, fun a => by
    have h : ∑ j, ∑ i, ⟪(-ContinuousLinearMap.adjoint (valueSymbol ℝ j)) a,
        (-ContinuousLinearMap.adjoint (valueSymbol ℝ i))
          ((trivial T ℝ).values.gaugeCurvature (T.index x) j i x a)⟫ =
        -(2 * κ * (a 2 ^ 2 + a 3 ^ 2)) := by
      simp only [hT.values_gaugeCurvature (T.mem_source_index x)]
      simp [Fin.sum_univ_succ, adjoint_valueSymbol_succ, ContinuousLinearMap.adjoint_id, planeForm,
        Matrix.single_apply, valueSymbol_apply, symbolMatrix, PiLp.inner_apply]
      ring
    rw [h]
    exact neg_nonpos.2 (by positivity)⟩

omit hk in
/-- The parallel sections of the bundle of the values. -/
theorem exists_eq_of_mem_parallelSections [ConnectedSpace M] (hκ : κ ≠ 0)
    {w : M → PiLp 2 fun _ : Fin 4 => ℝ} (hw : w ∈ (trivial T ℝ).values.parallelSections) :
    ∃ a b : ℝ, w = fun _ => WithLp.toLp 2 ![a, b, 0, 0] := by
  have h1 {j : Fin 4} (hj : j < 2) : ∃ r, (fun x => w x j) = fun _ => r := by
    have h := (hT.isParallel_values_proj (trivial T ℝ) hj).mem_parallelSections hw
    exact exists_eq_const (isSmooth_trivial.1 h.1) h.2
  obtain ⟨a, ha⟩ := h1 (j := 0) (by decide)
  obtain ⟨b, hb⟩ := h1 (j := 1) (by decide)
  refine ⟨a, b, funext fun x => ?_⟩
  have hk := T.mem_source_index x
  set q := (trivial T ℝ).values.turn (T.index x) x (w x) with hq
  have h2 := gaugeCurvature_eq_zero hw.1 hw.2 hk 0 1
  rw [hT.values_gaugeCurvature hk] at h2
  have h3 (j : Fin 4) (hj : j < 2) : w x j = q j :=
    (hT.isParallel_values_proj (trivial T ℝ) hj).turn hk (w x)
  have h4 : ‖w x‖ ^ 2 = ‖q‖ ^ 2 := by rw [hq, LinearIsometryEquiv.norm_map]
  have h5 : q 3 = 0 ∧ q 2 = 0 := by
    simpa [planeForm, hκ] using congrArg (fun a : PiLp 2 fun _ : Fin 4 => ℝ => (a 2, a 3)) h2
  have h6 : w x 2 * w x 2 + w x 3 * w x 3 = 0 := by
    simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four, h3, h5] at h4
    linarith
  obtain ⟨h7, h8⟩ := mul_self_add_mul_self_eq_zero.1 h6
  ext j
  fin_cases j
  exacts [congrFun ha x, congrFun hb x, h7, h8]

end IsSurfaceTimesPlane

end Curvature

variable [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M]

/-- **The inequality of Poincaré.** -/
theorem exists_norm_sq_le_jetGradient [ConnectedSpace M] {n : ℕ} (T : MetricFrame I M n) :
    ∃ C, 0 ≤ C ∧ ∀ J : (trivial T ℝ).jets, ∫ x, (trivial T ℝ).jetValue J x ∂T.volume = 0 →
      ‖(trivial T ℝ).jetValue J‖ ^ 2 ≤ C * ‖(trivial T ℝ).jetGradient J‖ ^ 2 := by
  set F := trivial T ℝ
  have : IsFiniteMeasure T.volume := CompactSpace.isFiniteMeasure
  let m : F.jets →L[ℝ] ℝ := innerSL ℝ (indicatorConstLp 2 MeasurableSet.univ
    (measure_ne_top T.volume univ) (1 : ℝ)) ∘L F.jetValue
  have hm (J : F.jets) : m J = ∫ x, F.jetValue J x ∂T.volume := by
    refine (L2.inner_indicatorConstLp_one _ _ _).trans ?_
    rw [Measure.restrict_univ]
    rfl
  have hJ (J : F.jets) : ‖J‖ ^ 2 = ‖F.jetValue J‖ ^ 2 + ‖F.jetGradient J‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 J.1
  let D := F.jetGradient.prod m
  have h1 (J : F.jets) : ‖J‖ ≤ 1 * (‖D J‖ + ‖F.jetValue J‖) := by
    have h2 : ‖F.jetGradient J‖ ≤ ‖D J‖ := norm_fst_le (D J)
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [hJ]
    nlinarith [norm_nonneg (F.jetGradient J), norm_nonneg (F.jetValue J)]
  obtain ⟨-, h2⟩ :=
    FloerAnalysis.semiFredholm_of_norm_le D F.jetValue F.isCompactOperator_jetValue h1
  have h3 : Function.Injective D := by
    refine (injective_iff_map_eq_zero D).2 fun J h => ?_
    have h4 : F.jetGradient J = 0 := congrArg Prod.fst h
    obtain ⟨w, hw, hJw, h0⟩ := ((isLocalJet_jet J).congr (ae_eq_refl _)
      (show _ =ᵐ[T.volume] 0 by rw [h4]; exact Lp.coeFn_zero _ _ _)).exists_parallel
    obtain ⟨r, rfl⟩ := exists_eq_const (isSmooth_trivial.1 hw) h0
    have h5 : ∫ x, F.jetValue J x ∂T.volume = 0 := (hm J).symm.trans (congrArg Prod.snd h)
    rw [integral_congr_ae hJw, integral_const, smul_eq_mul, mul_eq_zero, or_iff_right
      ((measureReal_ne_zero_iff).2 (isOpen_univ.measure_ne_zero _ univ_nonempty))] at h5
    refine F.injective_jetValue (Lp.ext ?_)
    rw [h5] at hJw
    rw [map_zero]
    exact hJw.trans (Lp.coeFn_zero _ _ _).symm
  obtain ⟨K, hK⟩ := D.antilipschitz_of_injective_of_isClosed_range h3 h2
  refine ⟨K ^ 2, by positivity, fun J h => ?_⟩
  have h4 : D J = (F.jetGradient J, 0) := Prod.ext rfl ((hm J).trans h)
  have h5 := hK.le_mul_norm (map_zero D) J
  rw [h4, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)] at h5
  rw [← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) (le_trans ?_ h5) 2
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [hJ]
  exact le_add_of_nonneg_right (by positivity)

namespace IsSurfaceTimesPlane

variable {T : MetricFrame I M 4} {κ : ℝ} (hT : T.IsSurfaceTimesPlane κ)
include hT

/-- **The formula of Weitzenböck.** -/
theorem norm_sq_formDeformation (J : (trivial T ℝ).forms.jets) :
    ‖(trivial T ℝ).formDeformation J‖ ^ 2 = ‖(trivial T ℝ).forms.jetGradient J‖ ^ 2 +
      κ * ∫ x, ((trivial T ℝ).forms.jetValue J x 0 ^ 2 +
        (trivial T ℝ).forms.jetValue J x 1 ^ 2) ∂T.volume := by
  have c1 : Continuous fun J => ‖(trivial T ℝ).formDeformation J‖ ^ 2 :=
    (trivial T ℝ).formDeformation.continuous.norm.pow 2
  have c2 : Continuous fun J => ‖(trivial T ℝ).forms.jetGradient J‖ ^ 2 +
      κ * ∫ x, ((trivial T ℝ).forms.jetValue J x 0 ^ 2 +
        (trivial T ℝ).forms.jetValue J x 1 ^ 2) ∂T.volume := by
    simp only [integral_sq_add_sq]
    fun_prop
  refine jets_induction (isClosed_eq c1 c2) (fun J u hc hJ => ?_) J
  have hu := hJ.isSmooth
  have e1 : (trivial T ℝ).forms.jetValue J =ᵐ[T.volume] u := hJ.fst_ae_eq
  have e2 : (trivial T ℝ).forms.jetGradient J =ᵐ[T.volume] (trivial T ℝ).forms.gradient u :=
    hJ.snd_ae_eq
  rw [formDeformation, norm_sq_eq_integral (hJ.coeFn_diracOperator _), norm_sq_eq_integral e2,
    (trivial T ℝ).isParallelSymbol_valueSymbol.integral_norm_sq isDiracSymbol_valueSymbol hu hc,
    sub_eq_add_neg, add_right_inj, ← integral_const_mul, neg_eq_iff_eq_neg, ← integral_neg,
    div_eq_iff two_ne_zero, ← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [e1] with x hx
  have h := hT.sum_inner_curvatureMap (T.mem_source_index x) (u x)
  rw [hx, ← h]
  simp only [inner_sum, ContinuousLinearMap.adjoint_inner_right,
    extDeriv_gradient (hu.isSmoothAt x)]

/-- The values of the operator are orthogonal to the constants and to the Kähler form. -/
theorem integral_formDeformation (J : (trivial T ℝ).forms.jets) {j : Fin 4} (hj : j < 2) :
    ∫ x, (trivial T ℝ).formDeformation J x j ∂T.volume = 0 := by
  set L := (PiLp.projₗ 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) j).toContinuousLinearMap
  have hL : IsParallel (trivial T ℝ).values (trivial T ℝ) L := hT.isParallel_values_proj _ hj
  obtain ⟨K, hK⟩ := (isSmooth_trivial (T := T).2 (contMDiff_const (c := (1 : ℝ)))).exists_isJet
    (.of_compactSpace _)
  have h1 : (trivial T ℝ).formalAdjoint (fun i => L ∘L valueSymbol ℝ i) 0 K = 0 := by
    rw [formalAdjoint, map_zero]
    refine Lp.ext ?_
    filter_upwards [hK.coeFn_diracOperator fun i =>
      -ContinuousLinearMap.adjoint (L ∘L valueSymbol ℝ i),
      Lp.coeFn_zero (PiLp 2 fun _ : Fin 4 => ℝ) 2 T.volume] with x h1 h2
    rw [h1, h2]
    exact Finset.sum_eq_zero fun i _ => by rw [deriv_trivial, frameDeriv_fun_const, map_zero]
  have h2 := (hL.comp_symbol (trivial T ℝ).isParallelSymbol_valueSymbol).inner_diracOperator
    (B := 0) J K
  rw [h1, inner_zero_right, L2.inner_def] at h2
  refine (integral_congr_ae ?_).trans h2
  filter_upwards [hK.fst_ae_eq, coeFn_diracOperator_zero (γ := fun i => L ∘L valueSymbol ℝ i) J,
    coeFn_diracOperator_zero (γ := valueSymbol ℝ) J] with x h1 h2 h3
  show (trivial T ℝ).forms.diracOperator (valueSymbol ℝ) 0 J x j = ⟪_, K.1.fst x⟫
  rw [h1, h2, h3]
  simp [L]

/-- **The values of the operator** are the pairs orthogonal to the constants and to the Kähler
form. -/
theorem mem_range_formDeformation [ConnectedSpace M] (hκ : 0 < κ)
    (v : Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 T.volume) : v ∈ (trivial T ℝ).formDeformation.range ↔
      ∫ x, v x 0 ∂T.volume = 0 ∧ ∫ x, v x 1 ∂T.volume = 0 := by
  set F := trivial T ℝ
  have h := F.isParallelSymbol_valueSymbol
  refine ⟨?_, fun ⟨h0, h1⟩ => ?_⟩
  · rintro ⟨J, rfl⟩
    exact ⟨hT.integral_formDeformation J (by decide), hT.integral_formDeformation J (by decide)⟩
  have hcl := (h.isFredholm_of_compactSpace isDiracSymbol_valueSymbol 0).1.isClosed_range
  have : CompleteSpace F.formDeformation.range := hcl.completeSpace_coe
  have : IsFiniteMeasure T.volume := CompactSpace.isFiniteMeasure
  obtain ⟨N, hN⟩ := F.values.exists_isCurvatureBound
  rw [← Submodule.orthogonal_orthogonal F.formDeformation.range]
  refine (Submodule.mem_orthogonal' _ _).2 fun q hq => ?_
  obtain ⟨K, rfl, hK⟩ := (h.isAdjointPair isDiracSymbol_valueSymbol T.isExhaustion_zero hN
      0).exists_eq q 0 fun J => by
    rw [inner_zero_left, real_inner_comm]
    exact hq _ ⟨J, rfl⟩
  have h2 : K ∈ F.values.jetGradient.ker := by
    rw [← h.adjoint.ker_diracOperator isDiracSymbol_valueSymbol.adjoint
      (hT.isNonneg_values hκ.le)]
    simpa [formalAdjoint] using hK
  have h3 : F.values.jetGradient K = 0 := h2
  obtain ⟨w, hw, hKw, hw0⟩ := ((isLocalJet_jet K).congr (ae_eq_refl _)
    (show _ =ᵐ[T.volume] 0 by rw [h3]; exact Lp.coeFn_zero _ _ _)).exists_parallel
  obtain ⟨a, b, hab⟩ := hT.exists_eq_of_mem_parallelSections hκ.ne'
    (mem_parallelSections.2 ⟨hw, hw0⟩)
  have hi (j : Fin 4) : Integrable (fun x => v x j) T.volume :=
    ((Lp.memLp (part T.volume j v)).integrable one_le_two).congr (coeFn_part v j)
  have h4 : ⟪v, F.values.jetValue K⟫ = ∫ x, (a * v x 0 + b * v x 1) ∂T.volume := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hKw] with x hx
    rw [hx, hab]
    simp [PiLp.inner_apply, Fin.sum_univ_four]
  rw [h4, integral_add ((hi 0).const_mul a) ((hi 1).const_mul b), integral_const_mul,
    integral_const_mul, h0, h1, mul_zero, mul_zero, add_zero]

/-- **The lower bound** on the forms which are orthogonal to the harmonic ones, from that for
functions. -/
theorem norm_sq_le_formDeformation (hκ : 0 < κ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ J : (trivial T ℝ).jets, ∫ x, (trivial T ℝ).jetValue J x ∂T.volume = 0 →
      ‖(trivial T ℝ).jetValue J‖ ^ 2 ≤ C * ‖(trivial T ℝ).jetGradient J‖ ^ 2)
    {J : (trivial T ℝ).forms.jets} (h2 : ∫ x, (trivial T ℝ).forms.jetValue J x 2 ∂T.volume = 0)
    (h3 : ∫ x, (trivial T ℝ).forms.jetValue J x 3 ∂T.volume = 0) :
    ‖J‖ ^ 2 ≤ (1 + C + κ⁻¹) * ‖(trivial T ℝ).formDeformation J‖ ^ 2 := by
  set f := (trivial T ℝ).forms.jetValue J
  set g := (trivial T ℝ).forms.jetGradient J
  let L (m : Fin 4) :=
    (mapForm 4 (PiLp.projₗ 2 (𝕜 := ℝ) (fun _ : Fin 4 => ℝ) m)).toContinuousLinearMap
  have h0 : ‖J‖ ^ 2 = ‖f‖ ^ 2 + ‖g‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 J.1
  have hf : ‖f‖ ^ 2 = ∑ m, ‖part T.volume m f‖ ^ 2 :=
    norm_sq_eq_sum (fun v => PiLp.norm_sq_eq_of_L2 _ v) f
  have hg : ‖g‖ ^ 2 = ∑ m, ‖(L m).compLpL 2 T.volume g‖ ^ 2 := by
    refine norm_sq_eq_sum (L := L) (fun v => ?_) g
    simp only [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_comm
  have h4 {j : Fin 4} (hj : 2 ≤ j) (h : ∫ x, f x j ∂T.volume = 0) :
      ‖part T.volume j f‖ ^ 2 ≤ C * ‖(L j).compLpL 2 T.volume g‖ ^ 2 :=
    hC (mapJets (hT.isParallel_forms_proj _ hj) J) ((integral_congr_ae (coeFn_part f j)).trans h)
  have h5 := hT.norm_sq_formDeformation J
  rw [integral_sq_add_sq] at h5
  have h6 := h4 le_rfl h2
  have h7 := h4 (j := 3) (by decide) h3
  rw [Fin.sum_univ_four] at hf hg
  have h8 : C * (‖(L 2).compLpL 2 T.volume g‖ ^ 2 + ‖(L 3).compLpL 2 T.volume g‖ ^ 2) ≤
      C * ‖g‖ ^ 2 := mul_le_mul_of_nonneg_left (by
    rw [hg]
    linarith [sq_nonneg ‖(L 0).compLpL 2 T.volume g‖, sq_nonneg ‖(L 1).compLpL 2 T.volume g‖]) hC0
  rw [h0, hf, h5]
  set P := ‖part T.volume 0 f‖ ^ 2 + ‖part T.volume 1 f‖ ^ 2
  have h9 : 0 ≤ κ * P + C * (κ * P) + κ⁻¹ * ‖g‖ ^ 2 := by positivity
  linear_combination h6 + h7 + h8 + h9 - P * inv_mul_cancel₀ hκ.ne'

end IsSurfaceTimesPlane

end FurtherProofs.InstantonKnot.MetricFrame
