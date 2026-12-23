/-
The pairing of a kernel with a form as a form of top degree in the second point, and under linear
maps.
-/
import Canon.Gauge.AdjointForm
import Canon.Lemmas.Manifold3.KKT.Universality.RegionForm
import Mathlib.LinearAlgebra.Multilinear.TensorProduct

/-!
# The pairing as a form of top degree

As a function of the frame at the second point `Gauge.kernelPairing` is alternating and
trilinear, so linear maps of that frame multiply it by their determinant; and linear maps of both
points carry the pairing of pulled back data to the pairing of the data.

## Main results

* `Gauge.AxelrodSinger.kernelPairing_map_frame`;
* `Gauge.AxelrodSinger.kernelPairing_map`.

This file contains lemmas and auxiliary definitions only.
-/

open Module
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace Gauge.AxelrodSinger

/-- The model space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [TopologicalSpace G] [Group G] {M : Type*} [TopologicalSpace M]
  {P : PrincipalBundle G M} {k : ℕ}
  (L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ))
  (ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E) (p q : P.E) (ξ : E)

/-- The product of the kernel and the form on vectors of both points. -/
private def pairingTerm : MultilinearMap ℝ (fun _ : Fin (2 + (k + 1)) => E₃ × E₃) ℝ :=
  ((TensorProduct.lift (ContinuousLinearMap.coeLM ℝ : (E →L[ℝ] ℝ) →ₗ[ℝ] E →ₗ[ℝ] ℝ)).compMultilinearMap
    (MultilinearMap.domCoprod
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) ξ).compContinuousAlternatingMap
        (L p q)).toMultilinearMap
      ((ψ q).toMultilinearMap.compLinearMap fun _ => LinearMap.snd ℝ E₃ E₃))).domDomCongr
    finSumFinEquiv

/-- The frame at the second point followed by the vectors at the first. -/
private def pairingVectors (v : Fin k → E₃) (w : Fin 3 → E₃) (i : Fin (2 + (k + 1))) : E₃ × E₃ :=
  Fin.append (fun j => (0, w j)) (fun j => (v j, 0)) (Fin.cast (by omega) i)

private theorem kernelPairing_eq (v : Fin k → E₃) (w : Fin 3 → E₃) :
    kernelPairing L ψ p q ξ v w = ((2 * (k + 1).factorial : ℕ) : ℝ)⁻¹ *
      MultilinearMap.alternatization (pairingTerm L ψ p q ξ) (pairingVectors v w) := by
  rw [MultilinearMap.alternatization_apply, kernelPairing]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => ?_)
  rw [Units.smul_def, zsmul_eq_mul]
  refine congrArg _ (Eq.symm ?_)
  have e : (fun i : Fin 2 => pairingVectors v w (σ (Fin.castAdd (k + 1) i))) =
      ![pairingVectors v w (σ (Fin.castAdd (k + 1) 0)),
        pairingVectors v w (σ (Fin.castAdd (k + 1) 1))] := by
    funext i; fin_cases i <;> rfl
  show L p q (fun i => pairingVectors v w (σ (finSumFinEquiv (Sum.inl i)))) ξ
    (ψ q fun j => (pairingVectors v w (σ (finSumFinEquiv (Sum.inr j)))).2) = _
  simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  rw [e]
  rfl

private theorem pairingVectors_update (v : Fin k → E₃) (w : Fin 3 → E₃) (i : Fin 3) (y : E₃) :
    pairingVectors v (Function.update w i y) = Function.update (pairingVectors v w)
      (Fin.cast (by omega) (Fin.castAdd k i)) (0, y) := by
  funext l
  rcases eq_or_ne l (Fin.cast (show 3 + k = 2 + (k + 1) by omega) (Fin.castAdd k i)) with rfl | hl
  · simp [pairingVectors]
  · rw [Function.update_of_ne hl]
    simp only [pairingVectors]
    induction hc : Fin.cast (show 2 + (k + 1) = 3 + k by omega) l using Fin.addCases with
    | left j =>
      have hj : j ≠ i := fun h => hl (Fin.ext (by
        simpa [Fin.ext_iff, h] using hc))
      simp [Function.update_of_ne hj]
    | right j => simp

/-- The pairing as an alternating map in the frame at the second point. -/
private def pairingMap (v : Fin k → E₃) : E₃ [⋀^Fin 3]→ₗ[ℝ] ℝ where
  toFun w := MultilinearMap.alternatization (pairingTerm L ψ p q ξ) (pairingVectors v w)
  map_update_add' := by
    intro inst w i y z
    obtain rfl := Subsingleton.elim inst (instDecidableEqFin 3)
    simp only [pairingVectors_update]
    rw [← AlternatingMap.map_update_add]
    congr 2
    exact Prod.ext (by simp) rfl
  map_update_smul' := by
    intro inst w i c y
    obtain rfl := Subsingleton.elim inst (instDecidableEqFin 3)
    simp only [pairingVectors_update]
    rw [← AlternatingMap.map_update_smul]
    congr 2
    exact Prod.ext (by simp) rfl
  map_eq_zero_of_eq' := by
    intro w i j hw hij
    refine AlternatingMap.map_eq_zero_of_eq _ _
      (i := Fin.cast (by omega) (Fin.castAdd k i)) (j := Fin.cast (by omega) (Fin.castAdd k j)) ?_ ?_
    · simp [pairingVectors, hw]
    · simpa [Fin.ext_iff] using fun h => hij (Fin.ext h)

/-- **A linear map of the frame at the second point multiplies the pairing by its determinant.** -/
theorem kernelPairing_map_frame (v : Fin k → EuclideanSpace ℝ (Fin 3))
    (w : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    kernelPairing L ψ p q ξ v (fun i => T (w i)) =
      LinearMap.det T * kernelPairing L ψ p q ξ v w := by
  set b : Basis (Fin 3) ℝ E₃ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have h : pairingMap L ψ p q ξ v (⇑T ∘ w) = LinearMap.det T * pairingMap L ψ p q ξ v w := by
    rw [Manifold.alternatingMap_eq_det_smul b, Manifold.alternatingMap_eq_det_smul b
      (pairingMap L ψ p q ξ v) w, Basis.det_comp, smul_eq_mul, smul_eq_mul, mul_assoc]
  rw [kernelPairing_eq, kernelPairing_eq, mul_left_comm]
  exact congrArg _ h

variable {N : Type*} [TopologicalSpace N] {Q : PrincipalBundle G N}

/-- Linear maps of the two points carry the pairing of pulled back data to that of the data. -/
theorem kernelPairing_map
    (L' : Q.E → Q.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ))
    (ψ' : Q.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E) (p' q' : Q.E)
    (A C : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (hL : ∀ a : Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
      L p q a = L' p' q' fun i => (A (a i).1, C (a i).2))
    (hψ : ∀ a : Fin (k + 1) → EuclideanSpace ℝ (Fin 3), ψ q a = ψ' q' fun j => C (a j))
    (v : Fin k → EuclideanSpace ℝ (Fin 3)) (w : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    kernelPairing L' ψ' p' q' ξ (fun j => A (v j)) (fun j => C (w j)) =
      kernelPairing L ψ p q ξ v w := by
  have e : ∀ i, pairingVectors (fun j => A (v j)) (fun j => C (w j)) i =
      (A (pairingVectors v w i).1, C (pairingVectors v w i).2) := fun i => by
    simp only [pairingVectors]
    induction Fin.cast (show 2 + (k + 1) = 3 + k by omega) i using Fin.addCases with
    | left j => simp
    | right j => simp
  rw [kernelPairing, kernelPairing]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _ ?_)
  rw [hL, hψ]
  show L' p' q' ![pairingVectors _ _ _, pairingVectors _ _ _] ξ
    (ψ' q' fun j => (pairingVectors _ _ _).2) = _
  simp only [e]
  congr 3
  funext i; fin_cases i <;> rfl

end Gauge.AxelrodSinger

end
