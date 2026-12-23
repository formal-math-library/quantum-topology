/-
Coclosed forms near the reducible connections over the product of a sphere and a torus.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Coclosed
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.KernelForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.Primitives
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.Translates

/-!
# Coclosed forms near the reducible connections

The harmonic forms along the torus are coclosed.  Translations along the torus carry the forms in
the slice through a reducible connection to those in the slice through the translated connection.

## Main results

* `FurtherProofs.InstantonKnot.isCoclosed_wallForm`: the harmonic forms.
* `FurtherProofs.InstantonKnot.isCoclosed_shiftForm`: translates.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Metric Real
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open FlatTorus

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} (L : LineBundle T)

/-- **The constant rotations** of the line bundle. -/
theorem LineBundle.isParallel_lineTurn (c : Circle) : IsParallel L.toQuaternionBundle.toMetricBundle
    L.toQuaternionBundle.toMetricBundle (lineTurn c).toLinearEquiv.toLinearMap where
  turn {k x} _ p := by
    show lineTurn (L.phase k x) (lineTurn c p) = lineTurn c (lineTurn (L.phase k x) p)
    rw [lineTurn_lineTurn, lineTurn_lineTurn, mul_comm]
  form {k x} _ i p := by
    show L.rate k i x • timesJ (Complex.I * partJ (lineTurn c p)) =
      lineTurn c (L.rate k i x • timesJ (Complex.I * partJ p))
    rw [map_smul, lineTurn_timesJ, partJ_lineTurn, mul_left_comm]

end

/-- The harmonic forms are parallel. -/
private theorem deriv_wallForm (r : ℝ) (θ : ℝ × ℝ) (i : Fin 4)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) :
    (wallLine r).toQuaternionBundle.forms.deriv i (wallForm θ) x = 0 := by
  let F := (wallLine r).toQuaternionBundle.toMetricBundle
  have h1 (z : ℂ) : F.IsSmooth fun _ => (z : ℍ[ℝ]) :=
    (wallLine r).isParallel_ofComplex.isSmooth (MetricBundle.isSmooth_trivial.2 contMDiff_const)
  have h2 (z : ℂ) : F.deriv i (fun _ => (z : ℍ[ℝ])) x = 0 := by
    refine ((wallLine r).isParallel_ofComplex.deriv (MetricBundle.isDiffAt_trivial.2
      (mdifferentiableAt_const (c := z))) i).trans ?_
    rw [MetricBundle.deriv_trivial, frameDeriv_fun_const, map_zero]
  have h3 {n : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]} (hn : IsParallel F F n) (z : ℂ) :
      F.forms.IsDiffAt (fun _ => typeForm n (z : ℍ[ℝ])) x ∧
        F.forms.deriv i (fun _ => typeForm n (z : ℍ[ℝ])) x = 0 := by
    have h4 := (isSurfaceTimesPlane_wallMetric r).isParallel_typeForm hn
    refine ⟨h4.isDiffAt ((h1 z).isDiffAt x), (h4.deriv ((h1 z).isDiffAt x) i).trans ?_⟩
    rw [h2, map_zero]
  have h4 := h3 (n := LinearMap.id) ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩ (θ.2 * Complex.I)
  have h5 := h3 (n := 0) ⟨by simp, by simp⟩ ((θ.1 - θ.2) * Complex.I)
  have h6 : wallForm θ = fun _ => typeForm LinearMap.id ((θ.2 * Complex.I : ℂ) : ℍ[ℝ]) +
      typeForm 0 (((θ.1 - θ.2) * Complex.I : ℂ) : ℍ[ℝ]) := by
    funext x
    refine PiLp.ext fun i => ?_
    rw [wallForm_apply]
    fin_cases i <;> ext <;> simp [typeForm]
  rw [h6]
  exact (MetricBundle.deriv_add h4.1 h5.1).trans (by rw [h4.2, h5.2, add_zero])

/-- **The harmonic forms are coclosed.** -/
theorem isCoclosed_wallForm (r : ℝ) (θ : ℝ × ℝ) :
    (wallLine r).toQuaternionBundle.IsCoclosed 0 (wallForm θ) := by
  intro φ hφ
  have h := (wallLine r).toQuaternionBundle.toMetricBundle.integral_inner_divergence hφ.isSmooth
    (isConnection_wallForm r θ).1 (.inl (.of_compactSpace _))
  have h1 (x) : (wallLine r).toQuaternionBundle.divergence (wallForm θ) x = 0 :=
    Finset.sum_eq_zero fun i _ => congrArg (fun a : FormSpace => a i) (deriv_wallForm r θ i x)
  have h2 (x) : (wallLine r).toQuaternionBundle.covForm 0 φ x =
      (wallLine r).toQuaternionBundle.gradient φ x := by
    refine PiLp.ext fun i => ?_
    rw [QuaternionBundle.covForm_apply, MetricBundle.gradient_apply, add_eq_left]
    simp [Ring.lie_def]
  simp only [h1, inner_zero_right, integral_zero] at h
  simp only [h2, real_inner_comm (MetricBundle.gradient _ _ _)]
  linarith

/-- Each section is the translate of a section. -/
private theorem exists_section (r : ℝ) (τ : EuclideanSpace ℝ (Fin 2))
    {η : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → ℍ[ℝ]}
    (hη : (wallLine r).toQuaternionBundle.IsTest η) :
    ∃ φ, (wallLine r).toQuaternionBundle.IsTest φ ∧
      ∀ x, lineTurn (shiftPhase τ x.2) (φ (wallShift τ x)) = η x := by
  let c : Circle := Circle.exp (-(2 * π * (τ 0 * (-τ) 1)))
  have h1 : (wallLine r).toQuaternionBundle.IsSmooth
      fun x => lineTurn (shiftPhase (-τ) x.2) (η (wallShift (-τ) x)) :=
    MetricBundle.isSmooth_iff.2 fun x => (isBundleMap_wallShift r (-τ)).isSmoothAt_comp (mem_univ x)
      (hη.isSmooth.isSmoothAt _)
  refine ⟨fun x => lineTurn c⁻¹ (lineTurn (shiftPhase (-τ) x.2) (η (wallShift (-τ) x))),
    ⟨((wallLine r).isParallel_lineTurn c⁻¹).isSmooth h1, .of_compactSpace _, fun x => ?_⟩,
    fun x => ?_⟩
  · exact hη.re_eq_zero _
  · have h2 : wallShift (-τ) (wallShift τ x) = x := by
      refine Prod.ext rfl ?_
      show x.2 + proj τ + proj (-τ) = x.2
      rw [add_assoc, ← proj_add, add_neg_cancel, proj_zero, add_zero]
    have h3 : shiftPhase τ x.2 * shiftPhase (-τ) (x.2 + proj τ) = c := by
      rw [shiftPhase_mul, add_neg_cancel, shiftPhase_zero, mul_one]
    have h4 : shiftPhase τ x.2 * (c⁻¹ * shiftPhase (-τ) (wallShift τ x).2) = 1 := by
      rw [mul_left_comm]
      exact (congrArg (c⁻¹ * ·) h3).trans (inv_mul_cancel c)
    beta_reduce
    rw [h2, lineTurn_lineTurn, lineTurn_lineTurn, mul_assoc, h4]
    ext <;> simp [lineTurn_apply]

/-- **Translates of coclosed forms** are coclosed for the translate of the connection. -/
theorem isCoclosed_shiftForm (r : ℝ) (τ : EuclideanSpace ℝ (Fin 2))
    {a : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2 → FormSpace}
    (ha : (wallLine r).toQuaternionBundle.IsCoclosed 0 a) :
    (wallLine r).toQuaternionBundle.IsCoclosed
      (wallForm (exp r * √π * τ 1, -(exp r * √π * τ 0))) (shiftForm τ a) := by
  intro η hη
  obtain ⟨φ, hφ, h1⟩ := exists_section r τ hη
  have h2 (x) : inner ℝ (shiftForm τ a x) ((wallLine r).toQuaternionBundle.covForm
      (wallForm (exp r * √π * τ 1, -(exp r * √π * τ 0))) η x) =
        inner ℝ (a (wallShift τ x))
          ((wallLine r).toQuaternionBundle.covForm 0 φ (wallShift τ x)) := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h3 : (wallLine r).toQuaternionBundle.covForm
        (wallForm (exp r * √π * τ 1, -(exp r * √π * τ 0))) η x i = lineTurn (shiftPhase τ x.2)
          ((wallLine r).toQuaternionBundle.covForm 0 φ (wallShift τ x) i) := by
      have h4 := (isBundleMap_wallShift r τ).deriv_comp i (mem_univ x) (hφ.isSmooth.isDiffAt _)
      have h5 : (fun y => (lineTurn (shiftPhase τ y.2)).symm.symm
          (φ ((wallShift τ).toOpenPartialHomeomorph y))) = η := funext h1
      have h6 := congrFun h5 x
      rw [h5] at h4
      rw [QuaternionBundle.covForm_apply, h4, h6, sub_add_cancel, QuaternionBundle.covForm_apply]
      simp [Matrix.one_apply, ite_smul, Ring.lie_def]
    rw [h3]
    exact (lineTurn _).inner_map_map _ _
  simp_rw [h2]
  exact ((measurePreserving_wallShift r τ).integral_comp (wallShift τ).measurableEmbedding
    fun x => inner ℝ (a x) ((wallLine r).toQuaternionBundle.covForm 0 φ x)).trans (ha φ hφ)

end FurtherProofs.InstantonKnot
