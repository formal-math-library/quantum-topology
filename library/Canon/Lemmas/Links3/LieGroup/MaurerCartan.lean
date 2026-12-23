/-
The Maurer–Cartan forms along a map to the invertible elements of an algebra.
-/
import Canon.Lemmas.Gauge.LieGaugeTransform
import Canon.Published3.LieGroup.MaurerCartan

/-!
# The Maurer–Cartan forms along a map to the invertible elements of an algebra

For a map `g` to the group of units of a complete normed algebra, a group of matrices for
instance, the one-forms `g⁻¹ dg` and `dg g⁻¹` are the products in the algebra of the inverse of
`g` and the derivative of `g`, and the three-form `Tr (g⁻¹ dg)³` is the alternating sum of the
traces of the products of three values of `g⁻¹ dg`.
-/

open scoped Manifold ContDiff

universe u

namespace Published3

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

variable {R : Type u} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- For a map to the units of an algebra `g⁻¹ dg` is the product of `g⁻¹` and `dg`. -/
theorem pullbackMaurerCartan_units_apply {g : M → Rˣ} {x : M}
    (hg : MDifferentiableAt J 𝓘(ℝ, R) g x) (v : TangentSpace J x) :
    pullbackMaurerCartan J 𝓘(ℝ, R) g x ![v] =
      (((g x)⁻¹ : Rˣ) : R) * mvfderiv J (fun y => (g y : R)) x v :=
  (Units.mfderiv_mul_left_apply (𝕜 := ℝ) (g x)⁻¹ (g x) (mfderiv J 𝓘(ℝ, R) g x v)).trans
    (congrArg (fun r : R => (((g x)⁻¹ : Rˣ) : R) * r) (Units.mfderiv_val_comp_apply hg v))

/-- For a map to the units of an algebra `dg g⁻¹` is the product of `dg` and `g⁻¹`. -/
theorem pullbackRightMaurerCartan_units_apply {g : M → Rˣ} {x : M}
    (hg : MDifferentiableAt J 𝓘(ℝ, R) g x) (v : TangentSpace J x) :
    pullbackRightMaurerCartan J 𝓘(ℝ, R) g x ![v] =
      mvfderiv J (fun y => (g y : R)) x v * (((g x)⁻¹ : Rˣ) : R) :=
  (Units.mfderiv_mul_right_apply (𝕜 := ℝ) (g x)⁻¹ (g x) (mfderiv J 𝓘(ℝ, R) g x v)).trans
    (congrArg (fun r : R => r * (((g x)⁻¹ : Rˣ) : R)) (Units.mfderiv_val_comp_apply hg v))

/-- The values of `Tr (g⁻¹ dg)³` are alternating sums of traces. -/
theorem traceCubeForm_apply (tr : R →L[ℝ] F) (g : M → Rˣ) (x : M) (u v w : TangentSpace J x) :
    traceCubeForm J tr g x ![u, v, w] =
      (let θ : TangentSpace J x → R := fun y => pullbackMaurerCartan J 𝓘(ℝ, R) g x ![y]
      tr (θ u * (θ v * θ w - θ w * θ v) - θ v * (θ u * θ w - θ w * θ u) +
        θ w * (θ u * θ v - θ v * θ u))) := by
  show tr (Manifold.wedgeOne J (ContinuousLinearMap.mul ℝ R) (pullbackMaurerCartan J 𝓘(ℝ, R) g)
      (Manifold.wedgeOne J (ContinuousLinearMap.mul ℝ R) (pullbackMaurerCartan J 𝓘(ℝ, R) g)
        (pullbackMaurerCartan J 𝓘(ℝ, R) g)) x ![u, v, w]) = _
  rw [Manifold.wedgeOne_apply_two, Manifold.wedgeOne_apply_one, Manifold.wedgeOne_apply_one,
    Manifold.wedgeOne_apply_one]
  rfl

/-- For a trace, `Tr (g⁻¹ dg)³` is three times the trace of the product of one value of `g⁻¹ dg`
and the commutator of the two others. -/
theorem traceCubeForm_apply_of_trace {tr : R →L[ℝ] F} (htr : ∀ a b, tr (a * b) = tr (b * a))
    (g : M → Rˣ) (x : M) (u v w : TangentSpace J x) :
    traceCubeForm J tr g x ![u, v, w] =
      (let θ : TangentSpace J x → R := fun y => pullbackMaurerCartan J 𝓘(ℝ, R) g x ![y]
      (3 : ℝ) • tr (θ u * (θ v * θ w - θ w * θ v))) := by
  rw [traceCubeForm_apply]
  set a : R := pullbackMaurerCartan J 𝓘(ℝ, R) g x ![u]
  set b : R := pullbackMaurerCartan J 𝓘(ℝ, R) g x ![v]
  set c : R := pullbackMaurerCartan J 𝓘(ℝ, R) g x ![w]
  show tr (a * (b * c - c * b) - b * (a * c - c * a) + c * (a * b - b * a)) =
    (3 : ℝ) • tr (a * (b * c - c * b))
  have r1 : tr (b * (a * c)) = tr (a * (c * b)) := by rw [htr, mul_assoc]
  have r2 : tr (b * (c * a)) = tr (a * (b * c)) := by rw [← mul_assoc, htr]
  have r3 : tr (c * (a * b)) = tr (a * (b * c)) := by rw [htr, mul_assoc]
  have r4 : tr (c * (b * a)) = tr (a * (c * b)) := by rw [← mul_assoc, htr]
  simp only [mul_sub, map_sub, map_add, r1, r2, r3, r4]
  module

end Published3
