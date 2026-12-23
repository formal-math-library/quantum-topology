import Canon.Lemmas.SmallIndexSubfactors.Composite.TensorSpace
import Canon.FieldTheoryResults.ConformalNets.Tensor

/-!
# Tensor products of Hilbert spaces and of operators

The library on subfactors of small index writes the Hilbert space tensor product as a completion
and constructs the tensor product of two operators. The library on conformal nets names the same
completion, and describes the tensor product of two operators by its values on pure vectors.

## Main statements

* `Published2.Links.HilbertTensor.tensorSpace_eq`: both spaces are the same.
* `Published2.Links.HilbertTensor.isTensorOperator_iff`: an operator is the tensor product of two
  operators, in the sense of the second definition, exactly if it is the one that the first
  constructs.
-/

open VonNeumannAlgebra SmallIndexSubfactors FieldTheoryResults.ConformalNets

namespace Published2.Links.HilbertTensor

section Spaces

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F]

/-- Both Hilbert space tensor products are the same. -/
theorem tensorSpace_eq : TensorSpace E F = HilbertTensor E F := rfl

/-- The pure vectors are the same. -/
theorem tensorVec_eq (x : E) (y : F) : tensorVec x y = tensorVector x y := rfl

/-- The tensor product of two operators is the product of the two amplified operators. -/
theorem opTensor_eq (a : E →L[ℂ] E) (b : F →L[ℂ] F) : opTensor a b = leftAmp a * rightAmp b :=
  ext_tensorVec fun x y => (opTensor_apply a b x y).trans <| Eq.symm <|
    (congrArg (leftAmp a) (rightAmp_tensorVector b x y)).trans (leftAmp_tensorVector a x (b y))

end Spaces

section Operators

variable {H K L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] [NormedAddCommGroup L] [InnerProductSpace ℂ L]

/-- An operator on a space identified with the tensor product is the tensor product of two
operators exactly if the identification carries it to the operator constructed from the two. -/
theorem isTensorOperator_iff (u : L ≃ₗᵢ[ℂ] HilbertTensor H K) (a : H →L[ℂ] H) (b : K →L[ℂ] K)
    (c : L →L[ℂ] L) :
    IsTensorOperator u u a b c ↔ ∀ ζ, u (c ζ) = opTensor a b (u ζ) := by
  constructor
  · intro h ζ
    have key : (u.toContinuousLinearEquiv : L →L[ℂ] HilbertTensor H K) ∘L c ∘L
        (u.symm.toContinuousLinearEquiv : HilbertTensor H K →L[ℂ] L) = opTensor a b :=
      ext_tensorVec fun x y => (h x y).trans (opTensor_apply a b x y).symm
    have := congrArg (fun f => f (u ζ)) key
    simpa using this
  · intro h x y
    rw [h, u.apply_symm_apply]
    exact opTensor_apply a b x y

/-- On the tensor product itself, the tensor product of two operators is the constructed one. -/
theorem isTensorOperator_refl_iff (a : H →L[ℂ] H) (b : K →L[ℂ] K)
    (c : HilbertTensor H K →L[ℂ] HilbertTensor H K) :
    IsTensorOperator (.refl ℂ _) (.refl ℂ _) a b c ↔ c = opTensor a b :=
  (isTensorOperator_iff _ a b c).trans ⟨fun h => ContinuousLinearMap.ext h, fun h => by simp [h]⟩

end Operators

end Published2.Links.HilbertTensor
