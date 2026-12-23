/-
The second universal R-matrix of a topological coproduct: the inverse of the flip.
-/
import Canon.Hadic.Quasitriangular
import Canon.Lemmas.Hadic.Transport

/-!
# The inverse of the flipped universal R-matrix

Let `R` be a universal R-matrix for a coproduct `Δ : A → A ⊗̂ A` of an algebra over `k⟦X⟧`, and
let `R₂₁` be its image under the flip of the completed tensor square.  Then `(R₂₁)⁻¹` is a
universal R-matrix for `Δ` as well.

## Main results

* `Hadic.IsUniversalRMatrix.inverse_completedTensorComm`: `(R₂₁)⁻¹` is a universal R-matrix for
  `Δ` when `R` is one.
-/

open PowerSeries

namespace Hadic

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- If ring maps `φ`, `ψ₁`, `ψ₂` satisfy `φ S = ψ₁ S * ψ₂ S` at an element `S` with two-sided
inverse `T`, then `φ T = ψ₂ T * ψ₁ T`. -/
theorem map_eq_mul_of_map_eq_mul_of_mul_eq_one {B C F₁ F₂ F₃ : Type*} [Ring B] [Ring C]
    [FunLike F₁ B C] [RingHomClass F₁ B C] [FunLike F₂ B C] [RingHomClass F₂ B C]
    [FunLike F₃ B C] [RingHomClass F₃ B C] (φ : F₁) (ψ₁ : F₂) (ψ₂ : F₃) {S T : B}
    (hTS : T * S = 1) (hST : S * T = 1) (h : φ S = ψ₁ S * ψ₂ S) : φ T = ψ₂ T * ψ₁ T := by
  have h1 : ψ₁ S * ψ₂ S * (ψ₂ T * ψ₁ T) = 1 := by
    rw [mul_assoc, ← mul_assoc (ψ₂ S), ← map_mul, hST, map_one, one_mul, ← map_mul, hST, map_one]
  calc φ T = φ T * (ψ₁ S * ψ₂ S * (ψ₂ T * ψ₁ T)) := by rw [h1, mul_one]
    _ = φ T * φ S * (ψ₂ T * ψ₁ T) := by rw [← h, mul_assoc]
    _ = ψ₂ T * ψ₁ T := by rw [← map_mul, hTS, map_one, one_mul]

/-- **The second universal R-matrix.**  If `R` is a universal R-matrix for the coproduct `Δ`,
then so is `(R₂₁)⁻¹`, the inverse of its image under the flip of the completed tensor square. -/
theorem IsUniversalRMatrix.inverse_completedTensorComm
    {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {R : completedTensor k A A}
    (hR : IsUniversalRMatrix k Δ R) :
    IsUniversalRMatrix k Δ (Ring.inverse (completedTensorComm k A A R)) := by
  have hS : IsUnit (completedTensorComm k A A R) := hR.isUnit.map _
  have hTS := Ring.inverse_mul_cancel _ hS
  have hST := Ring.mul_inverse_cancel _ hS
  have e₁ := fun f : A →ₐ[k⟦X⟧] completedTensor k A A => AlgHom.congr_fun
    (completedTensorComm_comp_completedTensorMap k (AlgHom.id k⟦X⟧ A) f) R
  have e₂ := fun f : A →ₐ[k⟦X⟧] completedTensor k A A => AlgHom.congr_fun
    (completedTensorComm_comp_completedTensorMap k f (AlgHom.id k⟦X⟧ A)) R
  have hmul : ∀ x : A, Ring.inverse (completedTensorComm k A A R) * Δ x =
      completedTensorComm k A A (Δ x) * Ring.inverse (completedTensorComm k A A R) := fun x => by
    have h := congrArg (completedTensorComm k A A) (hR.mul_comul x)
    rw [map_mul, map_mul, completedTensorComm_completedTensorComm] at h
    calc Ring.inverse (completedTensorComm k A A R) * Δ x
        = Ring.inverse (completedTensorComm k A A R) * (Δ x * completedTensorComm k A A R) *
            Ring.inverse (completedTensorComm k A A R) := by
          rw [mul_assoc, mul_assoc, hST, mul_one]
      _ = completedTensorComm k A A (Δ x) * Ring.inverse (completedTensorComm k A A R) := by
          rw [← h, ← mul_assoc, hTS, one_mul]
  exact ⟨hS.ringInverse, hmul,
    map_eq_mul_of_map_eq_mul_of_mul_eq_one (completedTensorMap k Δ (AlgHom.id k⟦X⟧ A))
      (completedTensorMap k (inr k A A) (AlgHom.id k⟦X⟧ A))
      (completedTensorMap k (inl k A A) (AlgHom.id k⟦X⟧ A)) hTS hST <|
      (e₁ Δ).symm.trans <|
      (congrArg (completedTensorComm k A (completedTensor k A A)) hR.comul_snd).trans <|
      (map_mul (completedTensorComm k A (completedTensor k A A)) _ _).trans <|
      congrArg₂ (· * ·) (e₁ (inr k A A)) (e₁ (inl k A A)),
    map_eq_mul_of_map_eq_mul_of_mul_eq_one (completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ)
      (completedTensorMap k (AlgHom.id k⟦X⟧ A) (inl k A A))
      (completedTensorMap k (AlgHom.id k⟦X⟧ A) (inr k A A)) hTS hST <|
      (e₂ Δ).symm.trans <|
      (congrArg (completedTensorComm k (completedTensor k A A) A) hR.comul_fst).trans <|
      (map_mul (completedTensorComm k (completedTensor k A A) A) _ _).trans <|
      congrArg₂ (· * ·) (e₂ (inl k A A)) (e₂ (inr k A A))⟩

end Hadic
