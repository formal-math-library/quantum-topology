import Canon.Lemmas.Links2.ProjectionConnection.Trivial
import Canon.Published2.ChernCharacter.IdempotentForm
import Mathlib.LinearAlgebra.Trace

/-!
# A line bundle with non-degenerate curvature

## Main definitions

* `Published2.ProjectionConnection.Summand.line`: the trivial line bundle over the four-space with
  the connection form `x₀ dx₁ + x₂ dx₃`.

## Main results

* `Published2.ProjectionConnection.idempotentForm_line`: the square of its curvature at the origin.
-/

open Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Published2.ProjectionConnection

/-- The vector which spans the line over a point. -/
private def lineVec (x : Fin 4 → ℝ) : Fin 3 → ℝ :=
  Pi.single 0 1 + (x 1 • Pi.single 1 1 + x 3 • Pi.single 2 1)

/-- The coordinate on the line over a point. -/
private def lineCoord (x : Fin 4 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  (1 - x 0 * x 1 - x 2 * x 3) • .proj 0 + (x 0 • .proj 1 + x 2 • .proj 2)

/-- The trivial line bundle over the four-space as the summand of a trivial bundle of rank three
which is spanned by `(1, x₁, x₃)`, with a projection for which the connection form is `x₀ dx₁ + x₂
dx₃`. -/
def Summand.line : Summand 𝓘(ℝ, Fin 4 → ℝ) ℝ (Trivial (Fin 4 → ℝ) ℝ) (Fin 3 → ℝ) :=
  .ofTrivial (fun x => (ContinuousLinearMap.id ℝ ℝ).smulRight (lineVec x)) lineCoord
    (fun x v => by
      simp [lineVec, lineCoord]
      ring)
    (ContDiff.contMDiff (by unfold lineVec; fun_prop))
    (ContDiff.contMDiff (by unfold lineCoord; fun_prop))

/-- The derivative at the origin of the vector which spans the line. -/
private def dVec : (Fin 4 → ℝ) →L[ℝ] Fin 3 → ℝ :=
  (ContinuousLinearMap.proj 1).smulRight (Pi.single 1 1) +
    (ContinuousLinearMap.proj 3).smulRight (Pi.single 2 1)

/-- The derivative at the origin of the coordinate on the line. -/
private def dCoord : (Fin 4 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj 0).smulRight (.proj 1) +
    (ContinuousLinearMap.proj 2).smulRight (.proj 2)

private theorem hasFDerivAt_lineVec : HasFDerivAt lineVec dVec 0 :=
  dVec.hasFDerivAt.const_add (Pi.single 0 1)

private theorem hasFDerivAt_lineCoord : HasFDerivAt lineCoord dCoord 0 := by
  have h : HasFDerivAt (fun x : Fin 4 → ℝ => 1 - x 0 * x 1 - x 2 * x 3)
      (0 : (Fin 4 → ℝ) →L[ℝ] ℝ) 0 := by
    have h1 := (((hasFDerivAt_apply 0 0).mul (hasFDerivAt_apply 1 0)).const_sub 1).sub
      ((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 2 0).mul (hasFDerivAt_apply 3 0))
    exact h1.congr_fderiv (by ext; simp)
  exact ((h.smul_const (ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ)).add
    dCoord.hasFDerivAt).congr_fderiv (by ext; simp)

/-- The derivative of the projections at the origin. -/
private theorem hasFDerivAt_line : HasFDerivAt
    (fun x => (Summand.line.incl x).comp (Summand.line.proj x))
    (ContinuousLinearMap.smulRightL ℝ (Fin 3 → ℝ) (Fin 3 → ℝ) (lineCoord 0) ∘L dVec +
      (ContinuousLinearMap.smulRightL ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)).flip (lineVec 0) ∘L dCoord)
    (0 : Fin 4 → ℝ) := by
  have h := (ContinuousLinearMap.smulRightL ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)).hasFDerivAt_of_bilinear
    hasFDerivAt_lineCoord hasFDerivAt_lineVec
  exact (h.congr_fderiv (by ext; simp)).congr_of_eventuallyEq (.of_forall fun x => by
    ext
    simp [Summand.line, Summand.ofTrivial])

/-- The derivative of the projections at the origin in the direction of a vector. -/
private def dProj (a : Fin 4 → ℝ) : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ :=
  (lineCoord 0).smulRight (dVec a) + (dCoord a).smulRight (lineVec 0)

private theorem trace_line (a b c d : Fin 4 → ℝ) : LinearMap.trace ℝ (Fin 3 → ℝ)
    ((lineCoord 0).smulRight (lineVec 0) * (dProj a * (dProj b * (dProj c * dProj d))) :
      (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) = (a 0 * b 1 + a 2 * b 3) * (c 0 * d 1 + c 2 * d 3) := by
  have h (X : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) : LinearMap.trace ℝ (Fin 3 → ℝ)
      ((lineCoord 0).smulRight (lineVec 0) * X : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) =
        lineCoord 0 (X (lineVec 0)) :=
    LinearMap.trace_smulRight ((lineCoord 0).toLinearMap ∘ₗ X.toLinearMap) (lineVec 0)
  rw [h]
  simp [dProj, lineCoord, lineVec, dVec, dCoord]
  ring

/-- The value of the form of degree four. -/
theorem idempotentForm_apply {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (T : A →L[ℝ] ℝ)
    (a : A) (h : Fin 4 → A) : ChernCharacter.idempotentForm T 2 a h =
      ∑ σ : Equiv.Perm (Fin 4), Equiv.Perm.sign σ •
        T (a * (h (σ 0) * (h (σ 1) * (h (σ 2) * h (σ 3))))) := by
  refine (ContinuousMultilinearMap.alternatization_apply_apply _ _).trans
    (Finset.sum_congr rfl fun σ _ => ?_)
  simp [List.ofFn_succ]

/-- The alternating sum of the trace of the product of the projection and its four partial
derivatives at the origin. -/
theorem idempotentForm_line :
    (ChernCharacter.idempotentForm
      (LinearMap.trace ℝ (Fin 3 → ℝ) ∘ₗ ContinuousLinearMap.coeLM ℝ).toContinuousLinearMap 2
      ((Summand.line.incl 0).comp (Summand.line.proj 0))).compContinuousLinearMap
        (mvfderiv 𝓘(ℝ, Fin 4 → ℝ) (fun x => (Summand.line.incl x).comp (Summand.line.proj x)) 0)
      (fun i => (Pi.single i 1 : Fin 4 → ℝ)) = 2 := by
  have hd (a : Fin 4 → ℝ) : mvfderiv 𝓘(ℝ, Fin 4 → ℝ)
      (fun x => (Summand.line.incl x).comp (Summand.line.proj x)) 0 a = dProj a := by
    have h := congrArg (fun L : (Fin 4 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ => L a)
      hasFDerivAt_line.hasMFDerivAt.mfderiv
    refine h.trans ?_
    ext
    simp [dProj]
  have hP : (Summand.line.incl 0).comp (Summand.line.proj 0) =
      (lineCoord 0).smulRight (lineVec 0) := by
    ext
    simp [Summand.line, Summand.ofTrivial]
  have hs (σ : Equiv.Perm (Fin 4)) : Equiv.Perm.sign σ • LinearMap.trace ℝ (Fin 3 → ℝ)
      ((lineCoord 0).smulRight (lineVec 0) * (dProj (Pi.single (σ 0) 1) *
        (dProj (Pi.single (σ 1) 1) * (dProj (Pi.single (σ 2) 1) * dProj (Pi.single (σ 3) 1)))) :
          (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) =
      ((Equiv.Perm.sign σ * (((if 0 = σ 0 then 1 else 0) * (if 1 = σ 1 then 1 else 0) +
          (if 2 = σ 0 then 1 else 0) * (if 3 = σ 1 then 1 else 0)) *
        ((if 0 = σ 2 then 1 else 0) * (if 1 = σ 3 then 1 else 0) +
          (if 2 = σ 2 then 1 else 0) * (if 3 = σ 3 then 1 else 0))) : ℤ) : ℝ) := by
    rw [trace_line, Units.smul_def, zsmul_eq_mul]
    simp only [Pi.single_apply]
    push_cast
    rfl
  have hv : (fun i => mvfderiv 𝓘(ℝ, Fin 4 → ℝ)
      (fun x => (Summand.line.incl x).comp (Summand.line.proj x)) 0 (Pi.single i 1 : Fin 4 → ℝ)) =
      fun i => dProj (Pi.single i 1) := funext fun i => hd _
  calc
    _ = ChernCharacter.idempotentForm
      (LinearMap.trace ℝ (Fin 3 → ℝ) ∘ₗ ContinuousLinearMap.coeLM ℝ).toContinuousLinearMap 2
      ((lineCoord 0).smulRight (lineVec 0)) fun i => dProj (Pi.single i 1) := by
        rw [← hv, ← hP]
        rfl
    _ = 2 := by
      rw [idempotentForm_apply]
      refine (Finset.sum_congr rfl fun σ _ => hs σ).trans ?_
      rw [← Int.cast_sum]
      exact_mod_cast (by decide)

end Published2.ProjectionConnection
