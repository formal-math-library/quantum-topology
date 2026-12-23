/-
Reduction of a universal R-matrix of a topological Hopf algebra modulo a power of `h`.
-/
import Canon.Lemmas.Hadic.Truncation.Hopf
import Canon.Hadic.Quasitriangular
import Canon.Hopf.Quasitriangular
import Canon.Lemmas.Hopf.RMatrix

/-!
# Reduction of a universal R-matrix modulo `hⁿ`

Let `A` be a topological Hopf algebra over `k⟦X⟧` with a universal R-matrix `R` in the completed
tensor square `A ⊗̂ A`.  Its reduction modulo `hⁿ` is a universal R-matrix, in the algebraic
sense, of the Hopf algebra `A / hⁿ A` over the truncated power series
(`Hadic.Truncation.isUniversalRMatrix_tensorMk`).  So the identities that hold in every
quasitriangular Hopf algebra hold in `A` modulo every power of `h`, hence in `A`.
-/

open PowerSeries TensorProduct


namespace Hadic

namespace Truncation

variable (k : Type*) [CommRing k] (n : ℕ) {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

attribute [local instance] isAdicComplete_tensorProduct_truncatedSeries

/-- The class of `a ⊗̂ 1`. -/
theorem tensorMk_inl (a : A) :
    tensorMk k n A A (inl k A A a) =
      mk k A n a ⊗ₜ[TruncatedSeries k n] (1 : Truncation k A n) :=
  (congrArg (tensorMk k n A A) (inl_apply k a)).trans
    ((tensorMk_tmul k n a 1).trans
      (congrArg (fun t => mk k A n a ⊗ₜ[TruncatedSeries k n] t) (map_one (mk k A n))))

/-- The class of `1 ⊗̂ b`. -/
theorem tensorMk_inr (b : A) :
    tensorMk k n A A (inr k A A b) =
      (1 : Truncation k A n) ⊗ₜ[TruncatedSeries k n] mk k A n b :=
  (congrArg (tensorMk k n A A) (inr_apply k b)).trans
    ((tensorMk_tmul k n 1 b).trans
      (congrArg (fun t => t ⊗ₜ[TruncatedSeries k n] mk k A n b) (map_one (mk k A n))))

/-- The reduction of `R₁₃` in `(A ⊗̂ A) ⊗̂ A`, the image of `R` under `a ⊗̂ b ↦ (a ⊗̂ 1) ⊗̂ b`. -/
theorem tensorHom_completedTensorMap_inl_id (R : completedTensor k A A) :
    tensorHom k n (tensorMk k n A A) (mk k A n)
        (completedTensorMap k (inl k A A) (AlgHom.id k⟦X⟧ A) R) =
      TensorProduct.map
        (Algebra.TensorProduct.includeLeft : Truncation k A n →ₐ[TruncatedSeries k n]
          Truncation k A n ⊗[TruncatedSeries k n] Truncation k A n).toLinearMap
        LinearMap.id (tensorMk k n A A R) :=
  (tensorHom_completedTensorMap k n (tensorMk k n A A) (mk k A n) (inl k A A)
      (AlgHom.id k⟦X⟧ A) R).trans
    (map_tensorHom k n _ _ (mk k A n) (mk k A n) _ _
      (fun a => (tensorMk_inl k n a).symm) (fun _ => rfl) R).symm

/-- The reduction of `R₂₃` in `(A ⊗̂ A) ⊗̂ A`, the image of `R` under `a ⊗̂ b ↦ (1 ⊗̂ a) ⊗̂ b`. -/
theorem tensorHom_completedTensorMap_inr_id (R : completedTensor k A A) :
    tensorHom k n (tensorMk k n A A) (mk k A n)
        (completedTensorMap k (inr k A A) (AlgHom.id k⟦X⟧ A) R) =
      TensorProduct.map
        (Algebra.TensorProduct.includeRight : Truncation k A n →ₐ[TruncatedSeries k n]
          Truncation k A n ⊗[TruncatedSeries k n] Truncation k A n).toLinearMap
        LinearMap.id (tensorMk k n A A R) :=
  (tensorHom_completedTensorMap k n (tensorMk k n A A) (mk k A n) (inr k A A)
      (AlgHom.id k⟦X⟧ A) R).trans
    (map_tensorHom k n _ _ (mk k A n) (mk k A n) _ _
      (fun a => (tensorMk_inr k n a).symm) (fun _ => rfl) R).symm

/-- The reduction of `R₁₃` in `A ⊗̂ (A ⊗̂ A)`, the image of `R` under `a ⊗̂ b ↦ a ⊗̂ (1 ⊗̂ b)`. -/
theorem tensorHom_completedTensorMap_id_inr (R : completedTensor k A A) :
    tensorHom k n (mk k A n) (tensorMk k n A A)
        (completedTensorMap k (AlgHom.id k⟦X⟧ A) (inr k A A) R) =
      TensorProduct.map LinearMap.id
        (Algebra.TensorProduct.includeRight : Truncation k A n →ₐ[TruncatedSeries k n]
          Truncation k A n ⊗[TruncatedSeries k n] Truncation k A n).toLinearMap
        (tensorMk k n A A R) :=
  (tensorHom_completedTensorMap k n (mk k A n) (tensorMk k n A A) (AlgHom.id k⟦X⟧ A)
      (inr k A A) R).trans
    (map_tensorHom k n _ _ (mk k A n) (mk k A n) _ _
      (fun _ => rfl) (fun b => (tensorMk_inr k n b).symm) R).symm

/-- The reduction of `R₁₂` in `A ⊗̂ (A ⊗̂ A)`, the image of `R` under `a ⊗̂ b ↦ a ⊗̂ (b ⊗̂ 1)`. -/
theorem tensorHom_completedTensorMap_id_inl (R : completedTensor k A A) :
    tensorHom k n (mk k A n) (tensorMk k n A A)
        (completedTensorMap k (AlgHom.id k⟦X⟧ A) (inl k A A) R) =
      TensorProduct.map LinearMap.id
        (Algebra.TensorProduct.includeLeft : Truncation k A n →ₐ[TruncatedSeries k n]
          Truncation k A n ⊗[TruncatedSeries k n] Truncation k A n).toLinearMap
        (tensorMk k n A A R) :=
  (tensorHom_completedTensorMap k n (mk k A n) (tensorMk k n A A) (AlgHom.id k⟦X⟧ A)
      (inl k A A) R).trans
    (map_tensorHom k n _ _ (mk k A n) (mk k A n) _ _
      (fun _ => rfl) (fun b => (tensorMk_inl k n b).symm) R).symm

variable [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
  {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A}

/-- The reduction modulo `hⁿ` of a universal R-matrix of a topological Hopf algebra is a
universal R-matrix of the truncation `A / hⁿ A`, a Hopf algebra over the truncated power
series. -/
theorem isUniversalRMatrix_tensorMk (h : IsAntipode k Δ ε S) {R : completedTensor k A A}
    (hR : IsUniversalRMatrix k Δ R) :
    letI := hopfAlgebra k n h
    Hopf.IsUniversalRMatrix (TruncatedSeries k n) (tensorMk k n A A R) :=
  letI := hopfAlgebra k n h
  { isUnit := hR.isUnit.map (tensorMk k n A A)
    mul_comul := fun x => by
      obtain ⟨a, rfl⟩ := mk_surjective k A n x
      exact (map_mul (tensorMk k n A A) R (Δ a)).symm.trans
        ((congrArg (tensorMk k n A A) (hR.mul_comul a)).trans
          ((map_mul (tensorMk k n A A) _ R).trans
            (congrArg (fun t => t * tensorMk k n A A R)
              (tensorHom_completedTensorComm k n (mk k A n) (mk k A n) (Δ a)))))
    comul_fst := (comul_rTensor_tensorMk k n Δ R).trans
      ((congrArg (tensorHom k n (tensorMk k n A A) (mk k A n)) hR.comul_fst).trans
        ((map_mul (tensorHom k n (tensorMk k n A A) (mk k A n)) _ _).trans
          (congrArg₂ (fun s t => s * t) (tensorHom_completedTensorMap_inl_id k n R)
            (tensorHom_completedTensorMap_inr_id k n R))))
    comul_snd := by
      have e : (comul k n Δ).toLinearMap.lTensor (Truncation k A n) (tensorMk k n A A R) =
          Algebra.TensorProduct.assoc (TruncatedSeries k n) (TruncatedSeries k n)
            (TruncatedSeries k n) (Truncation k A n) (Truncation k A n) (Truncation k A n)
            (Hopf.leg13 (TruncatedSeries k n) (tensorMk k n A A R) *
              Hopf.leg12 (TruncatedSeries k n) (tensorMk k n A A R)) :=
        (comul_lTensor_tensorMk k n Δ R).trans
          ((congrArg (tensorHom k n (mk k A n) (tensorMk k n A A)) hR.comul_snd).trans
            ((map_mul (tensorHom k n (mk k A n) (tensorMk k n A A)) _ _).trans
              ((congrArg₂ (fun s t => s * t)
                ((tensorHom_completedTensorMap_id_inr k n R).trans
                  (Hopf.assoc_leg13 (tensorMk k n A A R)).symm)
                ((tensorHom_completedTensorMap_id_inl k n R).trans
                  (Hopf.assoc_leg12 (tensorMk k n A A R)).symm)).trans
                (map_mul _ _ _).symm)))
      exact (congrArg (TensorProduct.assoc (TruncatedSeries k n) (Truncation k A n)
        (Truncation k A n) (Truncation k A n)).symm e).trans
          ((Algebra.TensorProduct.assoc (TruncatedSeries k n) (TruncatedSeries k n)
            (TruncatedSeries k n) (Truncation k A n) (Truncation k A n)
            (Truncation k A n)).symm_apply_apply _) }

end Truncation

end Hadic
