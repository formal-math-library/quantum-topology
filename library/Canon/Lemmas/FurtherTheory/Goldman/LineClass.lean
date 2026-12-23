/-
First cohomology at the representations of the integers in the units of the reals.
-/
import Canon.Goldman.RepresentationSpace
import Canon.Lemmas.Goldman.LieGroup.UnitsCurve
import Canon.Lemmas.Goldman.Representation.LineQuotient
import Canon.Lemmas.Goldman.Representation.RealLine
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# First cohomology of `ℤ` at a character

The adjoint action of `ℝˣ` is trivial, so the first cohomology of `ℤ` at a representation in `ℝˣ` is
a line, by the value at the generator.  For a path of positive representations the value of the
velocity at the generator is the derivative of the logarithm.

## Main definitions

* `FurtherTheory.genClass φ`: the value of a class at the generator.

## Main results

* `FurtherTheory.hasDerivAt_logGen`, `FurtherTheory.hasMFDerivAt_logGen`: the derivative of the
  logarithm along a path.
-/

open Goldman Goldman.RealLine groupCohomology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

variable (φ : Multiplicative ℤ →* ℝˣ)

/-- The real line as coefficients at a representation in `ℝˣ`. -/
abbrev genRep : Rep.{0} ℝ (Multiplicative ℤ) :=
  Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, ℝ) ℝˣ).comp φ)

/-- The coefficients are trivial, as `ℝˣ` is commutative. -/
theorem isTrivial_genRep : (genRep φ).IsTrivial := ⟨fun γ => LinearMap.ext fun X => by
  refine (Units.mfderiv_conj_apply (R := ℝ) (φ γ) X).trans ?_
  show (φ γ : ℝ) * @id ℝ X * (↑(φ γ)⁻¹ : ℝ) = @id ℝ X
  rw [mul_comm (φ γ : ℝ), mul_assoc, Units.mul_inv, mul_one]⟩

/-- The value of a class at the generator. -/
def genClass : H1 (genRep φ) ≃ₗ[ℝ] ℝ :=
  haveI := isTrivial_genRep φ
  (H1IsoOfIsTrivial (genRep φ)).toLinearEquiv.trans (LinearEquiv.ofBijective
    { toFun := fun f : Additive (Multiplicative ℤ) →+ genRep φ => (show ℝ from f (.ofMul gen))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    ⟨fun _ _ h => AddMonoidHom.ext_int h, fun a => ⟨zmultiplesHom (genRep φ) a, one_smul ℤ a⟩⟩)

theorem genClass_H1π (z : cocycles₁ (genRep φ)) : genClass φ (H1π _ z) = @id ℝ (z gen) :=
  haveI := isTrivial_genRep φ
  H1IsoOfIsTrivial_H1π_apply_apply z (.ofMul gen)

/-- The logarithm of a path of positive representations has as derivative the value of the velocity
at the generator. -/
theorem hasDerivAt_logGen {c : ℝ → positiveReps}
    (hc : ∀ γ, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t => (c t).1 γ) 0) :
    HasDerivAt (logGen ∘ c) (@id ℝ (velocity 𝓘(ℝ, ℝ) (fun t => (c t).1) gen)) 0 := by
  have hd : HasDerivAt (fun t => ((c t).1 gen : ℝ)) (deriv (fun t => ((c t).1 gen : ℝ)) 0) 0 :=
    (mdifferentiableAt_iff_differentiableAt.1 (((Units.contMDiff_val (n := ∞)).contMDiffAt.comp 0
      (hc gen)).mdifferentiableAt (by simp))).hasDerivAt
  have hv : @id ℝ (velocity 𝓘(ℝ, ℝ) (fun t => (c t).1) gen) = _ :=
    Units.mfderiv_curve_apply_one (f := fun t => (c t).1 gen * ((c 0).1 gen)⁻¹) (hd.mul_const _)
  rw [hv, Units.val_inv_eq_inv_val, ← div_eq_mul_inv]
  exact hd.log ((c 0).1 gen).ne_zero

/-- The same as a derivative of maps of manifolds, by the class of the velocity. -/
theorem hasMFDerivAt_logGen {c : ℝ → positiveReps}
    (hc : ∀ γ, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t => (c t).1 γ) 0)
    {z : cocycles₁ (genRep (c 0).1)} (hz : ∀ γ, z γ = velocity 𝓘(ℝ, ℝ) (fun t => (c t).1) γ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (logGen ∘ c) 0
      (ContinuousLinearMap.toSpanSingleton ℝ (genClass (c 0).1 (H1π _ z))) := by
  rw [genClass_H1π, hz]
  exact (hasDerivAt_logGen hc).hasFDerivAt.hasMFDerivAt

end FurtherTheory

end
