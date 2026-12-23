/-
One-forms at a point of an orbifold for another Riemannian metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Spaces
import Canon.Lemmas.FurtherProofs.Orbifold.CompactSets
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Basic

/-!
# The change of the components of one-forms on orbifolds

The components of one-forms for two Riemannian metrics on an orbifold are carried to each other by a
measurable field of linear maps, which is bounded on compact sets.

## Main definitions

* `FurtherProofs.Orbifold.MetricFrame.Stretch.componentMap`: the change of the components of
  one-forms, at a point.
* `FurtherProofs.Orbifold.MetricFrame.Stretch.componentEquiv`: the same as an equivalence.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.Stretch.volume_le_smul`: the volumes, if the determinants
  are bounded.
* `FurtherProofs.Orbifold.MetricFrame.Stretch.exists_volume_le`: the volumes, if the metrics are
  equal off a compact set.
* `FurtherProofs.Orbifold.MetricBundle.gradient_components`: the covariant derivative of a
  one-form where the metrics agree.
-/

open scoped Manifold ContDiff ENNReal NNReal Matrix
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} (G : T.Stretch)

namespace MetricFrame.Stretch

/-- The matrices of another metric are bounded on compact sets. -/
theorem exists_abs_le {K : Set X} (hK : IsCompact K) :
    ∃ C : ℝ, ∀ x ∈ K, ∀ i j, |G.toFun x i j| ≤ C := by
  obtain ⟨L, hL, -, hKL⟩ := exists_isCompact_cover (I := I) hK isOpen_univ (subset_univ K)
  refine (G.cover.exists_abs_le hL).imp fun C hC x hx => ?_
  obtain ⟨y, hy, rfl⟩ := hKL hx
  exact hC y (interior_subset hy)

/-- The matrices of another metric are measurable. -/
theorem stronglyMeasurable_apply [MeasurableSpace X] [BorelSpace X] (i j : Fin n) :
    StronglyMeasurable fun x => G.toFun x i j := by
  have h := (G.cover.stronglyMeasurable_apply i j).comp_measurable (measurable_lift (X := X))
  simpa only [Function.comp_def, G.cover_toFun, proj_lift] using h

section Components

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable (V) in
/-- The change of the components of one-forms at a point. -/
def componentMap (x : X) : (PiLp 2 fun _ : Fin n => V) →L[ℝ] PiLp 2 fun _ : Fin n => V :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => V).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun i => ∑ j, G.toFun x i j • PiLp.proj 2 (fun _ : Fin n => V) j

/-- The value of the change of the components. -/
theorem componentMap_apply (a : X → PiLp 2 fun _ : Fin n => V) (x : X) :
    G.componentMap V x (a x) = G.components a x := by
  ext i : 1
  simp [componentMap, components_apply]

/-- The norm of the change of the components at a point. -/
theorem norm_componentMap_le {x : X} {C : ℝ} (hC : 0 ≤ C) (h : ∀ i j, |G.toFun x i j| ≤ C) :
    ‖G.componentMap V x‖ ≤ √n * (n * C) := by
  obtain ⟨y, rfl⟩ : ∃ y : Cover I X, proj y = x := ⟨lift x, proj_lift x⟩
  exact G.cover.norm_componentMap_le hC h

variable [I.Boundaryless]

variable (V) in
/-- The change of the components of one-forms at a point and the way back. -/
def componentEquiv (x : X) : (PiLp 2 fun _ : Fin n => V) ≃L[ℝ] PiLp 2 fun _ : Fin n => V :=
  .equivOfInverse (G.componentMap V x) (G.inv.componentMap V x)
    (fun a => by
      rw [G.inv.componentMap_apply fun y => G.componentMap V y a]
      simp only [G.componentMap_apply fun _ => a]
      exact congrFun (G.components_inv _) x)
    fun a => by
      rw [G.componentMap_apply fun y => G.inv.componentMap V y a]
      simp only [G.inv.componentMap_apply fun _ => a]
      exact congrFun (G.components_components_inv _) x

/-- The values of the change of the components. -/
theorem componentEquiv_apply (a : X → PiLp 2 fun _ : Fin n => V) (x : X) :
    G.componentEquiv V x (a x) = G.components a x := G.componentMap_apply a x

end Components

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X] [I.Boundaryless]

variable {G} in
/-- The volumes of two metrics are bounded by each other if the determinants are bounded. -/
theorem volume_le_smul {C : ℝ≥0} (hC : ∀ x, (G.toFun x).det ≤ C ∧ (G.toFun x).det⁻¹ ≤ C) :
    (T.stretch G).volume ≤ (C : ℝ≥0∞) • T.volume ∧
      T.volume ≤ (C : ℝ≥0∞) • (T.stretch G).volume := by
  constructor
  · rw [volume_stretch, ← withDensity_const]
    exact withDensity_mono (ae_of_all _ fun x => ENNReal.ofReal_le_of_le_toReal (hC x).2)
  · refine Measure.le_iff.2 fun s hs => ?_
    rw [Measure.smul_apply, volume_stretch, withDensity_apply _ hs, smul_eq_mul,
      ← lintegral_const_mul' _ _ ENNReal.coe_ne_top, ← setLIntegral_one]
    refine lintegral_mono fun x => ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← div_eq_mul_inv, one_le_div (G.det_pos x)]
    exact (hC x).1

/-- **The volumes of two metrics which are equal off a compact set** are bounded by each other. -/
theorem exists_volume_le {K : Set X} (hK : IsCompact K) (h : ∀ x ∉ K, G.toFun x = 1) :
    ∃ C : ℝ≥0, 1 ≤ C ∧ (T.stretch G).volume ≤ (C : ℝ≥0∞) • T.volume ∧
      T.volume ≤ (C : ℝ≥0∞) • (T.stretch G).volume := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn G.continuous_det.continuousOn
  obtain ⟨C', hC'⟩ := hK.exists_bound_of_continuousOn
    (G.continuous_det.inv₀ fun x => (G.det_pos x).ne').continuousOn
  set B : ℝ≥0 := 1 + C.toNNReal + C'.toNNReal with hBdef
  have hB : (B : ℝ) = 1 + max C 0 + max C' 0 := by simp [hBdef]
  refine ⟨B, (le_add_of_nonneg_right zero_le).trans (le_of_eq (add_assoc _ _ _).symm),
    volume_le_smul fun x => ?_⟩
  have h1 := le_max_left C 0
  have h2 := le_max_right C 0
  have h3 := le_max_left C' 0
  have h4 := le_max_right C' 0
  by_cases hx : x ∈ K
  · exact ⟨(le_abs_self _).trans ((hC x hx).trans (by linarith)),
      (le_abs_self _).trans ((hC' x hx).trans (by linarith))⟩
  · rw [h x hx, Matrix.det_one, inv_one]
    constructor <;> linarith

end MetricFrame.Stretch

variable {G} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The covariant derivative of a one-form is the same for two metrics where these agree. -/
theorem MetricBundle.gradient_components [I.Boundaryless] (F : MetricBundle T V) {U : Set X}
    (hU : IsOpen U) (h : ∀ x ∈ U, G.toFun x = 1) {a : X → PiLp 2 fun _ : Fin n => V} {x : X}
    (ha : F.forms.IsSmoothAt a x) (hx : x ∈ U) :
    (F.stretch G).forms.gradient (G.components a) x = F.forms.gradient a x :=
  F.cover.gradient_components (G := G.cover) (hU.preimage (continuous_proj (I := I)))
    (fun y hy => h (proj y) hy) ha (by rwa [mem_preimage, proj_lift])

end FurtherProofs.Orbifold
