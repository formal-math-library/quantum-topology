/-
Bases of oriented kernels.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.KernelSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SeveralEquations

/-!
# Bases of oriented kernels

If an operator has a sign for an orientation of its kernel, then the vectors which orient the kernel
are a basis of it.  If no further vectors are needed to complete the image, then conditions make the
operator invertible, and its sign is the one of the operator with these conditions, up to the
orientation.

## Main results

* `FurtherProofs.InstantonKnot.HasKernelSign.exists_withForms`: the conditions.
* `FurtherProofs.InstantonKnot.HasKernelSign.exists_matrix`: other vectors of the kernel.
* `FurtherProofs.InstantonKnot.HasKernelSign.of_neg`: the opposite orientation of a line.
-/

noncomputable section

namespace FurtherProofs.InstantonKnot.HasKernelSign

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {m k : ℕ} {σ : BorderFunction E F} {L : E →L[ℝ] F} {w : Fin k → E} {s : ℤ}

/-- Conditions which make an operator invertible. -/
theorem exists_withForms {ψ : Fin 0 → F} (h : HasKernelSign σ L ψ w s) :
    ∃ ℓ : E →L[ℝ] Fin k → ℝ, (withForms L ℓ).IsInvertible ∧
      0 < (Matrix.of fun i j => ℓ (w j) i).det ∧ σ (withForms L ℓ) = s := by
  obtain ⟨R, hR, hψ, hd, hs⟩ := h
  have h1 : withForms L (.snd ℝ F _ ∘L R ∘L .inl ℝ E _) = R :=
    ContinuousLinearMap.ext fun ⟨x, p⟩ => by
      obtain rfl : p = 0 := Subsingleton.elim _ _
      exact Prod.ext ((hψ x 0).trans (by simp [withForms])).symm rfl
  exact ⟨_, h1 ▸ hR, hd, h1 ▸ hs⟩

/-- **The vectors which orient the kernel** are a basis of it. -/
theorem exists_matrix {ψ : Fin m → F} (h : HasKernelSign σ L ψ w s) (hw : ∀ j, L (w j) = 0)
    {v : Fin k → E} (hv : ∀ j, L (v j) = 0) :
    ∃ B : Matrix (Fin k) (Fin k) ℝ, ∀ j, v j = ∑ i, B i j • w i := by
  obtain ⟨R, hR, hψ, hd, -⟩ := h
  let ℓ : E →L[ℝ] Fin k → ℝ := .snd ℝ F _ ∘L R ∘L .inl ℝ E _
  set A : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => ℓ (w j) i
  set V : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => ℓ (v j) i
  refine ⟨A⁻¹ * V, fun j => congrArg Prod.fst (hR.injective (Prod.ext ?_ (funext fun i => ?_)) :
    (v j, (0 : Fin m → ℝ)) = (∑ i, (A⁻¹ * V) i j • w i, 0))⟩
  · rw [hψ, hψ, hv, map_sum]
    simp [hw]
  · have h1 : A * (A⁻¹ * V) = V := Matrix.mul_nonsing_inv_cancel_left A V hd.ne'.isUnit
    have h2 : ℓ (∑ i, (A⁻¹ * V) i j • w i) i = (A * (A⁻¹ * V)) i j := by
      rw [map_sum, Finset.sum_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun l _ => by
        rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
        rfl
    exact (h2.trans (congrFun (congrFun h1 i) j)).symm

/-- **The opposite orientation** of a line has the opposite sign. -/
theorem of_neg [CompleteSpace E] [CompleteSpace F] {𝒟 : Set (E →L[ℝ] F)} (hσ : Orients 𝒟 σ)
    (h𝒟 : IsOperatorClass 𝒟) (hL : L ∈ 𝒟) {ℓ : E →L[ℝ] Fin 1 → ℝ}
    (hi : (withForms L ℓ).IsInvertible) {v : E} (hv : L v = 0) (h : ℓ v 0 < 0) :
    HasKernelSign σ L (![] : Fin 0 → F) ![v] (-σ (withForms L ℓ)) := by
  have h1 : (withForms L (-ℓ)).IsInvertible := by
    have h2 : withForms L (-ℓ) = ((ContinuousLinearEquiv.refl ℝ F).prodCongr
        (ContinuousLinearEquiv.neg ℝ)).toContinuousLinearMap ∘L withForms L ℓ := rfl
    rw [h2]
    exact ContinuousLinearMap.isInvertible_equiv_comp.2 hi
  have h3 := (hσ.orientation h𝒟).sign_eq_sign_det_mul (z := ⟨L, hL⟩) (S := withForms L (-ℓ))
    (S' := withForms L ℓ) (x := ![v]) rfl rfl (corner_withForms L _) h1 (corner_withForms L ℓ) hi
    (by simpa using hv) (by simpa [withForms] using h)
  have h4 : σ (withForms L ℓ) = -σ (withForms L (-ℓ)) := by
    refine h3.trans ((congrArg (· * _) ?_).trans (neg_one_mul _))
    simp [withForms, h]
  refine ⟨_, h1, fun x p => by simp [withForms], ?_, by rw [h4, neg_neg]⟩
  simpa [withForms] using h

end FurtherProofs.InstantonKnot.HasKernelSign
