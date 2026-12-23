/-
Derivatives of translates of points under an action of an algebraic group.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.ComoduleAction
import Canon.Lemmas.FurtherProofs.BundleQuotient.Charts
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Basic

/-!
# Derivatives of translates

An algebraic group acts on the spectrum of an algebra.  The translates of a smooth family of points
by a smooth family of group elements are smooth; at the unit, their derivative is that of the points
plus the tangent vector of the orbit.

## Main results

* `RightComodule.IsAlgebraCoaction.contDiffAt_translate`: translates are smooth.
* `RightComodule.IsAlgebraCoaction.fderiv_translate`: the derivative at the unit.
-/

noncomputable section

open Coalgebra HopfAlgebra TensorProduct

namespace RightComodule.IsAlgebraCoaction

variable {L B : Type} [CommRing L] [HopfAlgebra ℂ L] [CommRing B] [Algebra ℂ B]
  {P : RightComodule ℂ L B} (hP : P.IsAlgebraCoaction) {Q : Type*} [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] {x : Q → B →ₐ[ℂ] ℂ} {g : Q → L →ₐ[ℂ] ℂ} {q : Q}

/-- The unit acts trivially. -/
theorem translate_of_eq_counit {x : B →ₐ[ℂ] ℂ} {g : L →ₐ[ℂ] ℂ} (h₁ : ∀ f, g f = counit f) :
    hP.translate x g = x := by
  have h (z : B ⊗[ℂ] L) : Algebra.TensorProduct.lift x g (fun _ _ ↦ Commute.all _ _) z =
      x (TensorProduct.rid ℂ B ((counit (R := ℂ)).lTensor B z)) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b f => simp [h₁, mul_comm]
    | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]
  exact AlgHom.ext fun b ↦ (h _).trans (congrArg x (P.rid_lTensor_counit_coact b))

/-- Translates of a smooth family of points by a smooth family of group elements are smooth. -/
theorem contDiffAt_translate {n : WithTop ℕ∞} (hx : ∀ b, ContDiffAt ℝ n (fun p ↦ x p b) q)
    (hg : ∀ f, ContDiffAt ℝ n (fun p ↦ g p f) q) (b : B) :
    ContDiffAt ℝ n (fun p ↦ hP.translate (x p) (g p) b) q := by
  have h (z : B ⊗[ℂ] L) : ContDiffAt ℝ n (fun p ↦
      Algebra.TensorProduct.lift (x p) (g p) (fun _ _ ↦ Commute.all _ _) z) q := by
    induction z using TensorProduct.induction_on with
    | zero => simpa using contDiffAt_const
    | tmul b f => simpa using (hx b).mul (hg f)
    | add y z hy hz => simpa using hy.add hz
  exact h _

/-- The derivative of the translates at the unit. -/
theorem fderiv_translate (hx : ∀ b, DifferentiableAt ℝ (fun p ↦ x p b) q)
    (hg : ∀ f, DifferentiableAt ℝ (fun p ↦ g p f) q) (h₁ : ∀ f, g q f = counit f) {v : Q}
    {ξ : PointDerivation ℂ L}
    (hξ : ∀ f, fderiv ℝ (fun p ↦ g p f) q v = PointDerivation.toForm ℂ L ξ f) (b : B) :
    fderiv ℝ (fun p ↦ hP.translate (x p) (g p) b) q v =
      fderiv ℝ (fun p ↦ x p b) q v + x q (P.lieAction ξ b) := by
  let l (p : Q) := Algebra.TensorProduct.lift (x p) (g p) fun _ _ ↦ Commute.all _ _
  have h (z : B ⊗[ℂ] L) : DifferentiableAt ℝ (fun p ↦ l p z) q ∧ fderiv ℝ (fun p ↦ l p z) q v =
      fderiv ℝ (fun p ↦ x p (TensorProduct.rid ℂ B ((counit (R := ℂ)).lTensor B z))) q v +
        x q (TensorProduct.rid ℂ B ((PointDerivation.toForm ℂ L ξ).lTensor B z)) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b f =>
      have hl : (fun p ↦ l p (b ⊗ₜ f)) = fun p ↦ x p b * g p f := by
        funext p
        simp [l]
      rw [hl]
      refine ⟨(hx b).mul (hg f), ?_⟩
      rw [fderiv_fun_mul (hx b) (hg f), h₁]
      simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, ← hξ]
      rw [fderiv_fun_const_smul (hx b), smul_eq_mul, add_comm, mul_comm (fderiv _ _ _ _)]
      rfl
    | add y z hy hz =>
      have hd (z : B ⊗[ℂ] L) := hx (TensorProduct.rid ℂ B ((counit (R := ℂ)).lTensor B z))
      simp only [map_add]
      refine ⟨hy.1.add hz.1, ?_⟩
      rw [fderiv_fun_add hy.1 hz.1, fderiv_fun_add (hd y) (hd z), add_apply, add_apply, hy.2, hz.2]
      abel
  refine (h (P.coact b)).2.trans ?_
  rw [P.rid_lTensor_counit_coact]
  rfl

end RightComodule.IsAlgebraCoaction
