/-
The cotangent lift of a diffeomorphism of three-space.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Data
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Cotangent lifts

The cotangent lift of a diffeomorphism is a diffeomorphism of pairs of points and covectors that
commutes with the scalings of the covectors and preserves `dp ∧ dq`.

## Main results

* `KnotContact.contDiff_cotangentLift`
* `KnotContact.liouvillePairing_fderiv_cotangentLift`: it is symplectic.
* `KnotContact.isInvertible_fderiv_cotangentLift`: its derivatives are invertible.
-/

open scoped RealInnerProductSpace ContDiff Manifold

noncomputable section

namespace KnotContact

variable (φ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space)

theorem contDiff_diffeomorph : ContDiff ℝ ∞ φ := contMDiff_iff_contDiff.1 φ.contMDiff

theorem fderiv_symm_comp_fderiv (q : Space) :
    (fderiv ℝ φ.symm (φ q)).comp (fderiv ℝ φ q) = ContinuousLinearMap.id ℝ Space := by
  rw [← fderiv_comp q ((contDiff_diffeomorph φ.symm).differentiable (by simp) _)
    ((contDiff_diffeomorph φ).differentiable (by simp) q),
    show (φ.symm : Space → Space) ∘ φ = id from funext φ.symm_apply_apply, fderiv_id]

/-- The derivative of a diffeomorphism of space is invertible. -/
theorem isInvertible_fderiv (q : Space) : (fderiv ℝ φ q).IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := fderiv ℝ φ.symm (φ q)) ?_
    (fderiv_symm_comp_fderiv φ q)
  have h := fderiv_symm_comp_fderiv φ.symm (φ q)
  rwa [φ.symm_apply_apply] at h

theorem adjoint_fderiv_comp (q : Space) :
    (ContinuousLinearMap.adjoint (fderiv ℝ φ q)).comp
      (ContinuousLinearMap.adjoint (fderiv ℝ φ.symm (φ q))) = ContinuousLinearMap.id ℝ Space := by
  rw [← ContinuousLinearMap.adjoint_comp, fderiv_symm_comp_fderiv]
  exact ContinuousLinearMap.adjoint_id

theorem isInvertible_adjoint_fderiv (q : Space) :
    (ContinuousLinearMap.adjoint (fderiv ℝ φ q)).IsInvertible := by
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := ContinuousLinearMap.adjoint (fderiv ℝ φ.symm (φ q))) (adjoint_fderiv_comp φ q) ?_
  have h := adjoint_fderiv_comp φ.symm (φ q)
  rwa [φ.symm_apply_apply] at h

/-- The adjoint as a continuous linear map. -/
def adjointMap : (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => ContinuousLinearMap.adjoint A
      map_add' := fun A B => map_add _ A B
      map_smul' := fun c A => by simp }

/-- The cotangent lift is smooth. -/
theorem contDiff_cotangentLift : ContDiff ℝ ∞ (cotangentLift φ) := by
  have h1 : ContDiff ℝ ∞ fun x : Phase => adjointMap (fderiv ℝ φ x.1) :=
    adjointMap.contDiff.comp (((contDiff_diffeomorph φ).fderiv_right (by simp)).comp contDiff_fst)
  refine ((contDiff_diffeomorph φ).comp contDiff_fst).prodMk (ContDiff.clm_apply ?_ contDiff_snd)
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨e, he⟩ := isInvertible_adjoint_fderiv φ x.1
  have h2 := contDiffAt_map_inverse (𝕜 := ℝ) (n := ∞) e
  rw [he] at h2
  exact h2.comp x h1.contDiffAt

/-- The cotangent lift preserves the form `p dq`. -/
theorem inner_cotangentLift (x v : Phase) :
    ⟪(cotangentLift φ x).2, (fderiv ℝ (cotangentLift φ) x v).1⟫ = ⟪x.2, v.1⟫ := by
  have h1 : (fderiv ℝ (cotangentLift φ) x v).1 = fderiv ℝ φ x.1 v.1 := by
    have h2 : HasFDerivAt (fun y => (cotangentLift φ y).1)
        ((ContinuousLinearMap.fst ℝ Space Space).comp (fderiv ℝ (cotangentLift φ) x)) x :=
      ((contDiff_cotangentLift φ).differentiable (by simp) x).hasFDerivAt.fst
    have h3 : HasFDerivAt (fun y : Phase => φ y.1)
        ((fderiv ℝ φ x.1).comp (ContinuousLinearMap.fst ℝ Space Space)) x :=
      ((contDiff_diffeomorph φ).differentiable (by simp) x.1).hasFDerivAt.comp x hasFDerivAt_fst
    exact DFunLike.congr_fun (h2.unique h3) v
  rw [h1]
  change ⟪(ContinuousLinearMap.adjoint (fderiv ℝ φ x.1)).inverse x.2, _⟫ = _
  rw [← ContinuousLinearMap.adjoint_inner_left,
    (isInvertible_adjoint_fderiv φ x.1).self_apply_inverse]

/-- The derivative of the identity `inner_cotangentLift`. -/
theorem inner_fderiv_cotangentLift (x v w : Phase) :
    ⟪(fderiv ℝ (cotangentLift φ) x w).2, (fderiv ℝ (cotangentLift φ) x v).1⟫ +
      ⟪(cotangentLift φ x).2, (fderiv ℝ (fderiv ℝ (cotangentLift φ)) x w v).1⟫ = ⟪w.2, v.1⟫ := by
  have h0 := contDiff_cotangentLift φ
  have h1 : HasFDerivAt (fun y => (cotangentLift φ y).2)
      ((ContinuousLinearMap.snd ℝ Space Space).comp (fderiv ℝ (cotangentLift φ) x)) x :=
    (h0.differentiable (by simp) x).hasFDerivAt.snd
  have h2 : HasFDerivAt (fun y => (fderiv ℝ (cotangentLift φ) y v).1)
      ((ContinuousLinearMap.fst ℝ Space Space).comp
        ((fderiv ℝ (fderiv ℝ (cotangentLift φ)) x).flip v)) x := by
    have h3 := ((h0.fderiv_right (m := 1) (by norm_cast)).differentiable (by simp) x).hasFDerivAt
    exact ((ContinuousLinearMap.apply ℝ Phase v).hasFDerivAt.comp x h3).fst
  have h4 := h1.inner ℝ h2
  have h5 : HasFDerivAt (fun y : Phase => ⟪y.2, v.1⟫)
      ((innerSL ℝ v.1).comp (ContinuousLinearMap.snd ℝ Space Space)) x := by
    have h6 := (innerSL ℝ v.1).hasFDerivAt.comp x (hasFDerivAt_snd (𝕜 := ℝ) (p := x))
    refine h6.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    simp [real_inner_comm]
  have h7 := DFunLike.congr_fun
    (h4.unique (h5.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => inner_cotangentLift φ y v))) w
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', ContinuousLinearMap.flip_apply,
    innerSL_apply_apply] at h7
  rw [real_inner_comm v.1 w.2, ← h7, add_comm]

/-- The cotangent lift preserves `dp ∧ dq`. -/
theorem liouvillePairing_fderiv_cotangentLift (x v w : Phase) :
    liouvillePairing (fderiv ℝ (cotangentLift φ) x v) (fderiv ℝ (cotangentLift φ) x w) =
      liouvillePairing v w := by
  have h1 := inner_fderiv_cotangentLift φ x v w
  have h2 := inner_fderiv_cotangentLift φ x w v
  have h3 : fderiv ℝ (fderiv ℝ (cotangentLift φ)) x w v =
      fderiv ℝ (fderiv ℝ (cotangentLift φ)) x v w :=
    ((contDiff_cotangentLift φ).contDiffAt.isSymmSndFDerivAt (by simp; norm_cast)) w v
  rw [h3] at h1
  simp only [liouvillePairing]
  linarith

/-- The derivatives of the cotangent lift are invertible. -/
theorem isInvertible_fderiv_cotangentLift (x : Phase) :
    (fderiv ℝ (cotangentLift φ) x).IsInvertible := by
  have h1 : Function.Injective (fderiv ℝ (cotangentLift φ) x) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h2 := liouvillePairing_fderiv_cotangentLift φ x v (v.2, -v.1)
    rw [hv] at h2
    simp only [liouvillePairing, Prod.fst_zero, Prod.snd_zero, inner_zero_left, inner_zero_right,
      sub_zero, inner_neg_left, sub_neg_eq_add] at h2
    have h3 : ⟪v.2, v.2⟫ = 0 := by
      linarith [real_inner_self_nonneg (x := v.1), real_inner_self_nonneg (x := v.2)]
    have h4 : ⟪v.1, v.1⟫ = 0 := by linarith
    exact Prod.ext (inner_self_eq_zero.1 h4) (inner_self_eq_zero.1 h3)
  exact ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℝ (cotangentLift φ) x : Phase →ₗ[ℝ] Phase)
    h1).toContinuousLinearEquiv, by ext v <;> rfl⟩

/-- The cotangent lift keeps the zero section and its complement. -/
theorem cotangentLift_snd_ne_zero {x : Phase} (hx : x.2 ≠ 0) : (cotangentLift φ x).2 ≠ 0 := by
  intro h
  apply hx
  have h1 := (isInvertible_adjoint_fderiv φ x.1).self_apply_inverse x.2
  change (ContinuousLinearMap.adjoint (fderiv ℝ φ x.1)).inverse x.2 = 0 at h
  rw [← h1, h, map_zero]

end KnotContact
