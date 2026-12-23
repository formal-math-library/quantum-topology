/-
The form of a sum of surfaces.
-/
import Canon.Lemmas.Manifold.PeriodSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.OperatorForms

/-!
# Sums of surfaces

The form of a surface in a three-manifold, on the connections over the manifold, depends additively
on the class of the surface: the forms of products of maps to the circle are sums.

## Main result

* `FurtherProofs.InstantonKnot.SliceDatum.surfaceForm_mul`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The form of a surface is linear in the bivectors dual to it. -/
theorem QuaternionBundle.surfaceForm_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {n : ℕ} {T : MetricFrame I M n}
    (F : QuaternionBundle T) (β β' : M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ) :
    F.surfaceForm (β + β') = F.surfaceForm β + F.surfaceForm β' := by
  refine funext fun A => AlternatingMap.ext fun a => Eq.trans (congrArg (linearIntegral T.volume)
    (funext fun x => ?_)) (map_add (linearIntegral T.volume) _ _)
  let w (β : M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ) :=
    (F.curvaturePairing β A x).compAlternatingMap (F.horizontalCurvatureForm A) -
      alternate (∑ i, ∑ j, β x i j • (innerₗ ℍ[ℝ]).compl₁₂
        (componentAt x i ∘ₗ F.horizontalMap A) (componentAt x j ∘ₗ F.horizontalMap A))
  change w (β + β') a = w β a + w β' a
  have h : F.curvaturePairing (β + β') A x =
      F.curvaturePairing β A x + F.curvaturePairing β' A x := by
    simp only [curvaturePairing, Pi.add_apply, PiLp.add_apply, add_smul, Finset.sum_add_distrib,
      LinearMap.add_comp]
  simp only [w, AlternatingMap.sub_apply, LinearMap.compAlternatingMap_apply, h, alternate_apply,
    LinearMap.add_apply, Pi.add_apply, PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  ring

namespace SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  (N : SliceDatum J)

/-- **The form of a sum of surfaces** is the sum of their forms. -/
theorem surfaceForm_mul {f g : N.Slice → ℂ} (hf : ContMDiff J 𝓘(ℝ, ℂ) ∞ f) (hf' : ∀ y, ‖f y‖ = 1)
    (hg : ContMDiff J 𝓘(ℝ, ℂ) ∞ g) (hg' : ∀ y, ‖g y‖ = 1) :
    N.surfaceForm (fun y => f y * g y) = N.surfaceForm f + N.surfaceForm g := by
  refine Eq.trans (congrArg N.bundle.surfaceForm (funext fun y => ?_))
    (N.bundle.surfaceForm_add _ _)
  refine Eq.trans (congrArg dualForm (PiLp.ext fun i => ?_)) (map_add dualForm _ _)
  exact congrArg (fun η : TangentSpace J y [⋀^Fin 1]→L[ℝ] ℝ => η fun _ => N.frame.frame i y)
    (angularForm_mul J (hf.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))
      (hf' y) (hg' y))

/-- The empty surface. -/
theorem surfaceForm_one : N.surfaceForm (fun _ => 1) = 0 := by
  have h := N.surfaceForm_mul (f := fun _ => 1) (g := fun _ => 1) contMDiff_const (fun _ => by simp)
    contMDiff_const fun _ => by simp
  simpa using h

end SliceDatum

end FurtherProofs.InstantonKnot
