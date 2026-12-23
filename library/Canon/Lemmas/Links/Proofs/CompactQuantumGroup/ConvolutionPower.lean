import Canon.Lemmas.Links.Proofs.CompactQuantumGroup.Convolution
import Canon.Lemmas.QuantumGroup.FinitePoints
import Canon.Lemmas.QuantumGroup.Haar.Existence
import Canon.StandardForms.CompactQuantumGroup

/-!
# Convolution powers, defined twice

`QuantumHaar.convPow` multiplies a bounded functional from the left to form its convolution powers,
and `Published.CompactQuantumGroup.convPow` multiplies it from the right.  For a coassociative
comultiplication convolution is associative, and the two sequences are equal.  A matrix on which the
comultiplication is the product of matrices forces coassociativity on its entries, so the sequences
are also equal when such entries span a dense subspace.  For a comultiplication that is not
coassociative they can differ from the third power on.

## Main results

* `Published.Links.ConvolutionPower.convPow_eq`: the sequences for a coassociative comultiplication.
* `Published.Links.ConvolutionPower.convPow_eq_of_dense`: the sequences when the coefficients are
  dense.
* `Published.Links.ConvolutionPower.exists_convPow_ne`: coassociativity cannot be dropped.
-/

open CStarMinTensor StandardForms.CompactQuantumGroup

universe u

namespace Published.Links.ConvolutionPower

open Published.CompactQuantumGroup

variable {A : Type u} [CStarAlgebra A] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}

/-- Three functionals can be multiplied in either order along the re-bracketing. -/
theorem prodDual_assoc_tmul (φ ψ χ : StrongDual ℂ A) (d : CStarMinTensor A A) (c : A) :
    prodDual φ (prodDual ψ χ) (assoc A A A (tmul d c)) = prodDual φ ψ d * χ c := by
  let m : CStarMinTensor A A →L[ℂ] CStarMinTensor (CStarMinTensor A A) A :=
    ((ContinuousLinearMap.mul ℂ _).flip (tmul 1 c)).comp (homCLM (inl _ A))
  have hm (d) : m d = tmul d c := by
    change tmul d 1 * tmul 1 c = _
    rw [tmul_mul_tmul, mul_one, one_mul]
  rw [← hm]
  refine DFunLike.congr_fun (clm_ext
    (S := (prodDual φ (prodDual ψ χ)).comp ((homCLM (assocHom A A A)).comp m))
    (T := χ c • prodDual φ ψ) fun a b => ?_) d |>.trans (mul_comm _ _)
  simp only [ContinuousLinearMap.comp_apply, hm, homCLM_apply, assocHom_tmul, prodDual_tmul,
    smul_apply, smul_eq_mul]
  ring

/-- Convolution along a coassociative comultiplication is associative. -/
theorem conv_assoc (hΔ : ∀ a, assoc A A A (mapLeft Δ A (Δ a)) = mapRight A Δ (Δ a))
    (φ ψ χ : StrongDual ℂ A) : conv Δ (conv Δ φ ψ) χ = conv Δ φ (conv Δ ψ χ) := by
  ext a
  have hl : prodDual (conv Δ φ ψ) χ =
      (prodDual φ (prodDual ψ χ)).comp (homCLM ((assocHom A A A).comp (mapLeft Δ A))) :=
    clm_ext fun a b => by
      rw [prodDual_tmul, ContinuousLinearMap.comp_apply, homCLM_apply, StarAlgHom.comp_apply,
        mapLeft_tmul]
      exact (prodDual_assoc_tmul φ ψ χ (Δ a) b).symm
  have hr : prodDual φ (conv Δ ψ χ) =
      (prodDual φ (prodDual ψ χ)).comp (homCLM (mapRight A Δ)) :=
    clm_ext fun a b => by
      rw [prodDual_tmul, ContinuousLinearMap.comp_apply, homCLM_apply, mapRight_tmul, prodDual_tmul]
      rfl
  change prodDual (conv Δ φ ψ) χ (Δ a) = prodDual φ (conv Δ ψ χ) (Δ a)
  rw [hl, hr]
  exact congrArg (prodDual φ (prodDual ψ χ)) (hΔ a)

/-- **The convolution powers** of a bounded functional along a coassociative comultiplication are
the same in `QuantumHaar.convPow` and in `Published.CompactQuantumGroup.convPow`. -/
theorem convPow_eq (hΔ : ∀ a, assoc A A A (mapLeft Δ A (Δ a)) = mapRight A Δ (Δ a))
    (φ : StrongDual ℂ A) (n : ℕ) : QuantumHaar.convPow Δ φ n = convPow Δ φ n := by
  have h (n) : conv Δ φ (convPow Δ φ n) = convPow Δ φ (n + 1) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [convPow, ← conv_assoc hΔ, ih, ← convPow]
  induction n with
  | zero => rfl
  | succ n ih => rw [QuantumHaar.convPow, CompactQuantumGroup.conv_eq, ih, h]

/-- A comultiplication with dense coefficients is coassociative. -/
theorem coassoc_of_dense (hd : Dense (QuantumHaar.coeffSpan Δ : Set A)) (a : A) :
    assoc A A A (mapLeft Δ A (Δ a)) = mapRight A Δ (Δ a) := by
  refine DFunLike.congr_fun (QuantumHaar.clm_ext_coeff hd
    (S := homCLM ((assocHom A A A).comp ((mapLeft Δ A).comp Δ)))
    (T := homCLM ((mapRight A Δ).comp Δ)) fun m v hv i j => ?_) a
  have h (k) : assocHom A A A (tmul (Δ (v i k)) (v k j)) =
      ∑ l, tmul (v i l) (tmul (v l k) (v k j)) := by
    simp only [← assocHom_tmul, hv i k, ← map_sum]
    simp only [tmul, TensorProduct.sum_tmul, map_sum]
  simp only [homCLM_apply, StarAlgHom.comp_apply, hv i j, map_sum, mapLeft_tmul, mapRight_tmul, h]
  rw [Finset.sum_comm]
  simp only [hv _ j, tmul, TensorProduct.tmul_sum, map_sum]

/-- **The convolution powers** of a bounded functional are the same in `QuantumHaar.convPow` and in
`Published.CompactQuantumGroup.convPow` when the comultiplication has dense coefficients. -/
theorem convPow_eq_of_dense (hd : Dense (QuantumHaar.coeffSpan Δ : Set A)) (φ : StrongDual ℂ A)
    (n : ℕ) : QuantumHaar.convPow Δ φ n = convPow Δ φ n :=
  convPow_eq (coassoc_of_dense hd) φ n

open FinitePoints in
/-- Along a comultiplication that is not coassociative the third powers of a functional in
`QuantumHaar.convPow` and in `Published.CompactQuantumGroup.convPow` can differ. -/
theorem exists_convPow_ne : ∃ (Δ : (Bool → ℂ) →⋆ₐ[ℂ] CStarMinTensor (Bool → ℂ) (Bool → ℂ))
    (φ : StrongDual ℂ (Bool → ℂ)), QuantumHaar.convPow Δ φ 2 ≠ convPow Δ φ 2 := by
  have hc (a b : Bool) :
      conv (comul fun x _ => !x) (.proj a) (.proj b) = ContinuousLinearMap.proj (!a) := by
    ext f
    change prodDual (.proj a) (.proj b) (∑ x : Bool, ∑ y : Bool, f (!x) • tmul (e x) (e y)) = _
    cases a <;> cases b <;> simp [e]
  refine ⟨comul fun x _ => !x, .proj true, fun h => ?_⟩
  simp only [QuantumHaar.convPow, CompactQuantumGroup.conv_eq, convPow, hc] at h
  simpa [e] using DFunLike.congr_fun h (e true)

end Published.Links.ConvolutionPower
