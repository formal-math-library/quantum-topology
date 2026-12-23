/-
The direction of the time in a twist box as a smooth field.
-/
import Canon.Lemmas.Manifold.PartialDiffeomorphInjOn
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.Box
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# The direction of the time in a twist box

## Main results

* `HalfTwist.IsTwistBox.exists_timeField`: the direction of the first coordinate of a twist box is a
  smooth field on the image of the box.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass.HalfTwist

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {s : M → ℂ} {Φ : ℝ × ℂ → M} {ε : ℝ}

/-- **The direction of the time.** -/
theorem IsTwistBox.exists_timeField (h : IsTwistBox o s Φ ε) :
    IsOpen (Φ '' box ε) ∧ ∃ E : (x : M) → TangentSpace (𝓡 3) x,
      (∀ x ∈ Φ '' box ε, ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
        (fun x => (⟨x, E x⟩ : TangentBundle (𝓡 3) M)) x) ∧
      ∀ p ∈ box ε, E (Φ p) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ p ((1 : ℝ), (0 : ℂ)) := by
  obtain ⟨P, hs, ht, hP⟩ := Manifold.exists_partialDiffeomorph_of_injOn h.isLocalDiffeomorphAt
    h.injOn (isOpen_box ε)
  have hopen : IsOpen (Φ '' box ε) := ht ▸ P.open_target
  have hPp : ∀ p ∈ box ε, P.symm (Φ p) = p := fun p hp => by
    rw [← hP]
    exact P.left_inv' (hs.ge hp)
  have hsm : ∀ x ∈ Φ '' box ε, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ P.symm x := fun x hx =>
    P.contMDiffOn_invFun.contMDiffAt (P.open_target.mem_nhds (ht.ge hx))
  have h1 : ∀ p ∈ box ε, (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) P.symm (Φ p)).comp
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ p) = ContinuousLinearMap.id ℝ (ℝ × ℂ) := fun p hp => by
    have h2 := (((hsm _ ⟨p, hp, rfl⟩).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      ((h.isLocalDiffeomorphAt p hp).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    rw [← h2, EventuallyEq.mfderiv_eq (f₁ := P.symm ∘ Φ) (f := id)
      (eventually_of_mem ((isOpen_box ε).mem_nhds hp) hPp), mfderiv_id]
    rfl
  have hinv : ∀ x ∈ Φ '' box ε, ∃ A : TangentSpace (𝓡 3) x ≃L[ℝ] ℝ × ℂ,
      (A : TangentSpace (𝓡 3) x →L[ℝ] ℝ × ℂ) = mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) P.symm x := fun x hx => by
    have h2 : IsLocalDiffeomorphAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ P.symm x :=
      ⟨P.symm, ht.ge hx, fun _ _ => rfl⟩
    exact ⟨h2.mfderivToContinuousLinearEquiv (by simp), rfl⟩
  refine ⟨hopen, VectorField.mpullback (𝓡 3) 𝓘(ℝ, ℝ × ℂ) P.symm fun _ => ((1 : ℝ), (0 : ℂ)),
    fun x hx => ?_, fun p hp => ?_⟩
  · refine ContMDiffAt.mpullback_vectorField_preimage (n := ∞) ?_ (hsm x hx) (hinv x hx) (by simp)
    exact ((contMDiff_vectorSpace_iff_contDiff (V := fun _ : ℝ × ℂ => ((1 : ℝ), (0 : ℂ)))).2
      contDiff_const).contMDiffAt
  · obtain ⟨A, hA⟩ := hinv _ ⟨p, hp, rfl⟩
    have h2 := DFunLike.congr_fun (h1 p hp) ((1 : ℝ), (0 : ℂ))
    have h3 : A (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ p ((1 : ℝ), (0 : ℂ))) = ((1 : ℝ), (0 : ℂ)) :=
      (DFunLike.congr_fun hA _).trans h2
    have h4 : (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) P.symm (Φ p)).inverse ((1 : ℝ), (0 : ℂ)) =
        A.symm ((1 : ℝ), (0 : ℂ)) :=
      (congrArg (fun D : TangentSpace (𝓡 3) (Φ p) →L[ℝ] ℝ × ℂ => D.inverse ((1 : ℝ), (0 : ℂ)))
        hA.symm).trans (DFunLike.congr_fun (ContinuousLinearMap.inverse_equiv A) _)
    exact h4.trans (A.symm_apply_eq.2 h3.symm)

end FurtherProofs.ContactClass.HalfTwist
