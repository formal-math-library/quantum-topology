/-
Small solutions of the equation of anti-self-duality near the connection of a line bundle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.Bifurcation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.LineKernel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.LineSystem
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.RealKernel

/-!
# Small solutions near the connection of a line bundle

Over the product of a round sphere and a flat torus let the curvature of a line bundle be constant.
If the self-dual part of the curvature is a small positive multiple of the Kähler form, the small
solutions of the equation of anti-self-duality near the connection of the line bundle which are
orthogonal to the harmonic forms are a sphere in the kernel of the linearised equation.

## Main definitions

* `FurtherProofs.InstantonKnot.LineBundle.IsLineZero`: the solutions of class `L²_1`.
* `FurtherProofs.InstantonKnot.LineBundle.zeroBound`: the constant which determines how small they
  have to be.

## Main result

* `FurtherProofs.InstantonKnot.LineBundle.exists_isLineZero`: the solutions are a sphere.
-/

open scoped Manifold ContDiff Quaternion NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Metric Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Inner products with the second summand. -/
private theorem inner_apply_of_eq {X Y G : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {e : WithLp 2 (X × Y) ≃ₗᵢ[ℝ] G} {A : X →L[ℝ] G} {B : Y →L[ℝ] G}
    (he : ∀ v, e v = A v.fst + B v.snd) (v : WithLp 2 (X × Y)) (y : Y) :
    ⟪e v, B y⟫ = ⟪v.snd, y⟫ := by
  have h : B y = e (WithLp.toLp 2 (0, y)) := by simp [he]
  rw [h, e.inner_map_map, WithLp.prod_inner_apply]
  simp

section Constants

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- A constant one-form. -/
private def constForm (j : Fin 4) : Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 μ :=
  Lp.const 2 μ (EuclideanSpace.single j 1)

/-- Inner products with constant forms. -/
private theorem inner_constForm (j : Fin 4) (v : Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 μ) :
    ⟪v, constForm μ j⟫ = ∫ x, v x j ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const 2 μ (EuclideanSpace.single j (1 : ℝ))] with x hx
  rw [constForm, hx]
  exact (EuclideanSpace.inner_single_right j 1 (v x)).trans (one_mul _)

/-- The norm of constant forms. -/
private theorem norm_constForm (j : Fin 4) : ‖constForm μ j‖ = √(μ.real univ) := by
  refine (Lp.norm_const' 2 μ _ two_ne_zero ENNReal.ofNat_ne_top).trans ?_
  rw [sqrt_eq_rpow]
  simp

/-- Constant forms are orthogonal. -/
private theorem inner_constForm_constForm {i j : Fin 4} (h : i ≠ j) :
    ⟪constForm μ i, constForm μ j⟫ = 0 := by
  rw [inner_constForm]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_const 2 μ (EuclideanSpace.single i (1 : ℝ))] with x hx
  rw [constForm, hx]
  simp [h.symm]

end Constants

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}

namespace LineBundle

variable {L : LineBundle T} {N : ℝ≥0}

/-- The curvature of the bundle of forms with values in the line bundle. -/
private theorem isCurvatureBound_forms [BoundarylessManifold I M]
    (hN : L.toQuaternionBundle.imaginaryForms.IsCurvatureBound N) :
    L.toMetricBundle.forms.IsCurvatureBound N where
  nonneg := hN.nonneg
  norm_extDeriv_le u hu i j x := by
    have h := hN.norm_extDeriv_le _ (L.isParallel_lineForm.isSmooth hu) i j x
    rw [MetricBundle.extDeriv_gradient (L.isParallel_lineForm.isSmooth hu |>.isSmoothAt x),
      L.isParallel_lineForm.curvatureMap] at h
    rw [MetricBundle.extDeriv_gradient (hu.isSmoothAt x)]
    simpa using h

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  (hC : L.toQuaternionBundle.imaginaryForms.IsEmbedded N)

/-- The form of class `L²_1` solves the equation near the connection of the line bundle with a
constant right side and is orthogonal to the harmonic forms. -/
structure IsLineZero (t : ℝ) (J : L.toQuaternionBundle.imaginaryForms.jets) : Prop where
  sliceMap_ae_eq : (0 : Perturbation L.toQuaternionBundle).sliceMap
    L.toQuaternionBundle.isConnection_zero ⟨0, fun _ => norm_zero.le⟩ hC J =ᵐ[T.volume]
      fun _ => realForm (t • EuclideanSpace.single 1 1)
  integral_eq_zero (j : Fin 4) (hj : 2 ≤ j) :
    ∫ x, (toForm (L.toQuaternionBundle.imaginaryForms.jetValue J x) j).imI ∂T.volume = 0

section Products

variable [IsFiniteMeasure T.volume]

/-- The quadratic term is orthogonal to the first constant form. -/
private theorem inner_realProduct_zero (φ : L.toMetricBundle.forms.jets) :
    ⟪L.realProduct hC φ φ, constForm T.volume 0⟫ = 0 := by
  rw [inner_constForm]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [L.coeFn_realProduct hC φ] with x hx
  rw [hx]
  exact realBracket_self_zero _

/-- The quadratic term is positive in the direction of the second constant form. -/
private theorem inner_realProduct_one {φ : L.toMetricBundle.forms.jets}
    (hφ : ∀ᵐ x ∂T.volume, L.toMetricBundle.forms.jetValue φ x 0 = 0 ∧
      L.toMetricBundle.forms.jetValue φ x 1 = 0 ∧ L.toMetricBundle.forms.jetValue φ x 3 =
        LinearMap.mulLeft ℝ Complex.I (L.toMetricBundle.forms.jetValue φ x 2)) :
    ⟪L.realProduct hC φ φ, constForm T.volume 1⟫ = ‖L.toMetricBundle.forms.jetValue φ‖ ^ 2 := by
  rw [inner_constForm, PropertyP.norm_sq_eq_integral (ae_eq_refl _)]
  refine integral_congr_ae ?_
  filter_upwards [L.coeFn_realProduct hC φ, hφ] with x hx h
  rw [hx, realBracket_self h.1 h.2.1 h.2.2]
  simp

end Products

/-- A bound for the constants of the equation near the connection of a line bundle, in terms of
those of the curvature and of the embedding in `L⁴`. -/
def zeroBound (N : ℝ≥0) : ℝ := (1 + 16 * N) ^ 2 * (4 + ‖realBracket‖ + ‖lineBracket‖)

/-- The constants below the bound. -/
private theorem le_zeroBound (N : ℝ≥0) : 4 * (1 + 16 * (N : ℝ)) ^ 2 ≤ zeroBound N ∧
    ‖realBracket‖ * N ^ 2 ≤ zeroBound N ∧ ‖lineBracket‖ * N ^ 2 ≤ zeroBound N := by
  have h1 := norm_nonneg realBracket
  have h2 := norm_nonneg lineBracket
  have h3 := N.coe_nonneg
  have h4 : (N : ℝ) ^ 2 ≤ (1 + 16 * (N : ℝ)) ^ 2 := by gcongr; linarith
  have h5 := mul_le_mul_of_nonneg_left h4 h1
  have h6 := mul_le_mul_of_nonneg_left h4 h2
  have h7 := mul_nonneg h1 (sq_nonneg (1 + 16 * (N : ℝ)))
  have h8 := mul_nonneg h2 (sq_nonneg (1 + 16 * (N : ℝ)))
  have h9 := sq_nonneg (1 + 16 * (N : ℝ))
  refine ⟨?_, ?_, ?_⟩ <;> unfold zeroBound <;> linarith

/-- The bound is not smaller than one. -/
theorem one_le_zeroBound (N : ℝ≥0) : 1 ≤ zeroBound N := by
  nlinarith [(le_zeroBound N).1, N.coe_nonneg]

variable [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

/-- The pair solves the system which is equivalent to the equation. -/
private def IsPairZero (t : ℝ)
    (v : WithLp 2 ((MetricBundle.trivial T ℝ).forms.jets × L.toMetricBundle.forms.jets)) : Prop :=
  v.fst ∈ (MetricBundle.trivial T ℝ).formDeformation.kerᗮ ∧
    (MetricBundle.trivial T ℝ).formDeformation v.fst + L.realProduct hC v.snd v.snd =
      t • constForm T.volume 1 ∧
    L.toMetricBundle.formDeformation v.snd + L.lineProduct hC v.fst v.snd = 0

/-- The equation as a system. -/
private theorem isLineZero_add_iff [ConnectedSpace M] (hT : T.IsSurfaceTimesPlane 4) {t : ℝ}
    {v : WithLp 2 ((MetricBundle.trivial T ℝ).forms.jets × L.toMetricBundle.forms.jets)} :
    IsLineZero hC t (MetricBundle.mapJets L.isParallel_realForm v.fst +
      MetricBundle.mapJets L.isParallel_lineForm v.snd) ↔ IsPairZero hC t v := by
  have h1 := L.sliceMap_add_ae_eq_iff hC v.fst v.snd ⟨0, fun _ => norm_zero.le⟩
    (c := t • EuclideanSpace.single 1 1)
  have h2 (j : Fin 4) : ∫ x, (toForm (L.toQuaternionBundle.imaginaryForms.jetValue
      (MetricBundle.mapJets L.isParallel_realForm v.fst +
        MetricBundle.mapJets L.isParallel_lineForm v.snd) x) j).imI ∂T.volume =
        ∫ x, (MetricBundle.trivial T ℝ).forms.jetValue v.fst x j ∂T.volume := by
    refine integral_congr_ae ?_
    filter_upwards [(Lp.coeFn_add _ _).trans
      ((MetricBundle.coeFn_jetValue_mapJets L.isParallel_realForm v.fst).add
        (MetricBundle.coeFn_jetValue_mapJets L.isParallel_lineForm v.snd))] with x hx
    exact (congrArg (fun v => realPart v j) hx).trans (congrArg (· j) (realPart_add _ _))
  exact ⟨fun h => ⟨(hT.mem_orthogonal_ker (by norm_num)).2 fun j hj =>
    (h2 j).symm.trans (h.integral_eq_zero j hj), h1.1 h.sliceMap_ae_eq⟩, fun h =>
      ⟨h1.2 h.2, fun j hj => (h2 j).trans ((hT.mem_orthogonal_ker (by norm_num)).1 h.1 j hj)⟩⟩

variable [ConnectedSpace M] {c₂ η t : ℝ} (hT : T.IsSurfaceTimesPlane 4)
  (hL : L.toMetricBundle.HasConstantCurvature (LinearMap.mulLeft ℝ Complex.I) 2 c₂) (h2 : 2 ≤ c₂)
  (hN : L.toQuaternionBundle.imaginaryForms.IsCurvatureBound N)
  (hP : ∀ J : (MetricBundle.trivial T ℝ).jets,
    ∫ x, (MetricBundle.trivial T ℝ).jetValue J x ∂T.volume = 0 →
    ‖(MetricBundle.trivial T ℝ).jetValue J‖ ^ 2 ≤
      N * ‖(MetricBundle.trivial T ℝ).jetGradient J‖ ^ 2)
  (hv : √(T.volume.real univ) ≤ 4) (hη0 : 0 < η) (hη : 48 * zeroBound N ^ 3 * η ≤ 1)
  (ht0 : 0 < t) (ht : 16 * zeroBound N * (t * √(T.volume.real univ)) < η ^ 2)
include hT hL h2 hN hP hv hη0 hη ht0 ht

/-- The solutions of the system. -/
private theorem exists_isPairZero :
    ∃ u : L.toMetricBundle.formDeformation.ker →
      WithLp 2 ((MetricBundle.trivial T ℝ).forms.jets × L.toMetricBundle.forms.jets),
      ContDiffOn ℝ ∞ u {0}ᶜ ∧
      (∀ ψ ≠ 0, ‖u ψ‖ < η ∧ IsPairZero hC t (u ψ) ∧ ∃ s > 0,
        ∀ χ : L.toMetricBundle.formDeformation.ker,
          ⟪(u ψ).snd, (χ : L.toMetricBundle.forms.jets)⟫ = s * ⟪ψ, χ⟫) ∧
      (∀ ψ (s : ℝ), 0 < s → u (s • ψ) = u ψ) ∧
      ∀ v, ‖v‖ < η → IsPairZero hC t v → ∃ ψ ≠ 0, u ψ = v := by
  have k1 := (le_zeroBound N).1
  have k2 := (le_zeroBound N).2.1
  have k3 := (le_zeroBound N).2.2
  have hN0 := N.coe_nonneg
  have hK := one_le_zeroBound N
  have hN' := L.isCurvatureBound_forms hN
  have e1 : Function.Surjective L.toMetricBundle.formDeformation :=
    hL.surjective hT two_pos (by norm_num) h2
  have e2 (φ) (hφ : φ ∈ L.toMetricBundle.formDeformation.kerᗮ) :
      ‖φ‖ ≤ zeroBound N * ‖L.toMetricBundle.formDeformation φ‖ := by
    refine (hL.norm_le_of_mem_orthogonal hT two_pos (by norm_num) h2 hN' hφ).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h1 : (1 + 16 * (N : ℝ)) / √2 ≤ 1 + 16 * N :=
      div_le_self (by positivity) (Real.one_le_sqrt.2 (by norm_num))
    nlinarith
  have e3 (a) (ha : a ∈ (MetricBundle.trivial T ℝ).formDeformation.kerᗮ) :
      ‖a‖ ≤ zeroBound N * ‖(MetricBundle.trivial T ℝ).formDeformation a‖ := by
    have h1 := (hT.mem_orthogonal_ker (by norm_num)).1 ha
    have h3 := hT.norm_sq_le_formDeformation (by norm_num) hN0 hP (h1 2 le_rfl)
      (h1 3 (by decide))
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (h3.trans ?_)
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith
  have e4 (ψ) (hψ : ψ ∈ L.toMetricBundle.formDeformation.ker) :
      ‖constForm T.volume 1‖ * ‖ψ‖ ^ 2 ≤
        zeroBound N * ⟪L.realProduct hC ψ ψ, constForm T.volume 1⟫ := by
    have h1 := MetricBundle.norm_le_of_mem_ker hN' hψ
    rw [L.inner_realProduct_one hC (hL.ae_eq_of_mem_ker hT two_pos (by norm_num) h2 hψ),
      norm_constForm]
    calc
      _ ≤ 4 * ((1 + 16 * N) * ‖L.toMetricBundle.forms.jetValue ψ‖) ^ 2 := by gcongr
      _ = 4 * (1 + 16 * (N : ℝ)) ^ 2 * ‖L.toMetricBundle.forms.jetValue ψ‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right k1 (sq_nonneg _)
  have e5 : constForm T.volume 1 ≠ 0 := by
    rw [← norm_pos_iff, norm_constForm]
    exact Real.sqrt_pos.2
      (ENNReal.toReal_pos (isOpen_univ.measure_ne_zero _ univ_nonempty) (measure_ne_top _ _))
  have e6 : ⟪constForm T.volume 1, constForm T.volume 0⟫ = 0 :=
    inner_constForm_constForm T.volume (by decide)
  have e7 (v : Lp (PiLp 2 fun _ : Fin 4 => ℝ) 2 T.volume) :
      v ∈ (MetricBundle.trivial T ℝ).formDeformation.range ↔
        ⟪v, constForm T.volume 0⟫ = 0 ∧ ⟪v, constForm T.volume 1⟫ = 0 := by
    rw [hT.mem_range_formDeformation (by norm_num), inner_constForm, inner_constForm]
  rw [← norm_constForm T.volume 1] at ht
  exact exists_sphere_of_ker e5 e6 e7 e3 e1 e2 (L.inner_realProduct_zero hC)
    ((L.norm_realProduct_le hC).trans k2) ((L.norm_lineProduct_le hC).trans k3) e4 hK hη0 hη ht0 ht

/-- **The small solutions near the connection of a line bundle.** -/
theorem exists_isLineZero :
    ∃ u : L.toMetricBundle.formDeformation.ker → L.toQuaternionBundle.imaginaryForms.jets,
      ContDiffOn ℝ ∞ u {0}ᶜ ∧
      (∀ ψ ≠ 0, ‖u ψ‖ < η ∧ IsLineZero hC t (u ψ) ∧ ∃ s > 0, ∀ χ,
        ⟪u ψ, MetricBundle.mapJets L.isParallel_lineForm χ.1⟫ = s * ⟪ψ, χ⟫) ∧
      (∀ ψ (s : ℝ), 0 < s → u (s • ψ) = u ψ) ∧
      ∀ J, ‖J‖ < η → IsLineZero hC t J → ∃ ψ ≠ 0, u ψ = J :=
  (exists_isPairZero hC hT hL h2 hN hP hv hη0 hη ht0 ht).elim fun u hu =>
    L.exists_sumJets.elim fun e he => by
    have hi (v) : IsLineZero hC t (e v) ↔ IsPairZero hC t v :=
      (iff_of_eq (congrArg _ (he v))).trans (isLineZero_add_iff hC hT)
    exact ⟨fun ψ => e (u ψ), e.toContinuousLinearEquiv.contDiff.comp_contDiffOn hu.1,
      fun ψ hψ => ⟨(e.norm_map _).trans_lt (hu.2.1 ψ hψ).1, (hi _).2 (hu.2.1 ψ hψ).2.1,
        (hu.2.1 ψ hψ).2.2.imp fun s hs => ⟨hs.1, fun χ =>
          (inner_apply_of_eq he _ _).trans (hs.2 χ)⟩⟩,
      fun ψ s hs => congrArg e (hu.2.2.1 ψ s hs), fun J hJ hz => (e.surjective J).elim fun v hv =>
        (hu.2.2.2 v ((e.norm_map v).symm.trans_lt (hv ▸ hJ)) ((hi v).1 (hv ▸ hz))).imp
          fun ψ hψ => ⟨hψ.1, (congrArg e hψ.2).trans hv⟩⟩

end LineBundle

end FurtherProofs.InstantonKnot
