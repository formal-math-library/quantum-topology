/-
The map `id ⊗ g` of minimal tensor products of C*-algebras in its two constructions.
-/
import Canon.Lemmas.StandardForms.CompactQuantumGroup.Haar.Coassociative
import Canon.Published.CStarAlgebra.TensorMap

/-!
# The tensor product of an identity and a `*`-homomorphism

For a `*`-homomorphism `g : B → C` of unital C*-algebras,
`StandardForms.CompactQuantumGroup.mapRightCLM g` is the continuous linear map `id ⊗ g` of the
minimal tensor products `A ⊗ B` and `A ⊗ C`. It is the tensor product of the identity of `A` and
`g` in the sense of `Published.CStarAlgebra.tensorMap`.

* `Published.Links.TensorMap.mapRightCLM_eq`: the equality.
-/

universe u

open CStarAlgebra CStarMinTensor StandardForms.CompactQuantumGroup Published.CStarAlgebra

namespace Published.Links.TensorMap

variable {A B C : Type u} [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra C]

/-- **The map `id ⊗ g`.** The continuous linear map
`StandardForms.CompactQuantumGroup.mapRightCLM g` is `Published.CStarAlgebra.tensorMap` of the
identity and `g`. -/
theorem mapRightCLM_eq (g : B →⋆ₐ[ℂ] C) (x : CStarMinTensor A B) :
    mapRightCLM (A := A) g x = tensorMap (StarAlgHom.id ℂ A) g x := by
  let T : CStarMinTensor A B →L[ℂ] CStarMinTensor A C :=
    ⟨(tensorMap (StarAlgHom.id ℂ A) g).toAlgHom.toLinearMap,
      map_continuous (tensorMap (StarAlgHom.id ℂ A) g)⟩
  refine DFunLike.congr_fun (clm_ext fun a b => ?_ : mapRightCLM g = T) x
  change mapRight A g (tmul a b) = swap C A (mapRight C (StarAlgHom.id ℂ A)
    (swap A C (mapRight A g (tmul a b))))
  rw [mapRight_tmul, swap_tmul, mapRight_tmul, swap_tmul]
  rfl

end Published.Links.TensorMap
