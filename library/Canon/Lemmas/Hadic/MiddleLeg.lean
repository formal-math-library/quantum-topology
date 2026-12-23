/-
The legs of a triple completed tensor product: elements of the outer legs commute with the
middle leg.
-/
import Canon.Lemmas.Hadic.Completion

/-!
# The middle leg of a triple completed tensor product

For `z` in `A ⊗̂ B`, the element `z₁₃` of `(A ⊗̂ M) ⊗̂ B`, the image of `z` under
`a ⊗̂ b ↦ (a ⊗̂ 1) ⊗̂ b`, commutes with the elements `(1 ⊗̂ m) ⊗̂ 1` of the middle leg
(`Hadic.commute_completedTensorMap_inl_id`), and the same holds in `A ⊗̂ (M ⊗̂ B)`
(`Hadic.commute_completedTensorMap_id_inr`).  An identity `z (a ⊗̂ b) = (a' ⊗̂ b') z` of `A ⊗̂ B`
passes to the legs `1`, `3` of both triple products
(`Hadic.completedTensorMap_inl_id_mul_tmul`, `Hadic.completedTensorMap_id_inr_mul_tmul`).
-/

namespace Hadic

open PowerSeries

variable (k : Type*) [CommRing k] {A B M : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B]
  [Algebra k⟦X⟧ B] [Ring M] [Algebra k⟦X⟧ M]

/-- In the triple product `(A ⊗̂ M) ⊗̂ B`, the image `z₁₃` of an element `z` of `A ⊗̂ B` in the
legs `1`, `3` commutes with the elements `(1 ⊗̂ m) ⊗̂ 1` of the middle leg. -/
theorem commute_completedTensorMap_inl_id (z : completedTensor k A B) (m : M) :
    Commute (completedTensorMap k (inl k A M) (AlgHom.id k⟦X⟧ B) z)
      (tmul k (tmul k (1 : A) m) (1 : B)) := by
  have h : (LinearMap.mulRight k⟦X⟧ (tmul k (tmul k (1 : A) m) (1 : B))).comp
        (completedTensorMap k (inl k A M) (AlgHom.id k⟦X⟧ B)).toLinearMap =
      (LinearMap.mulLeft k⟦X⟧ (tmul k (tmul k (1 : A) m) (1 : B))).comp
        (completedTensorMap k (inl k A M) (AlgHom.id k⟦X⟧ B)).toLinearMap :=
    completedTensor_linearMap_ext k fun a b => by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply,
        LinearMap.mulLeft_apply, completedTensorMap_tmul, inl_apply, AlgHom.id_apply,
        tmul_mul_tmul, mul_one, one_mul]
  exact LinearMap.congr_fun h z

/-- In the triple product `A ⊗̂ (M ⊗̂ B)`, the image `z₁₃` of an element `z` of `A ⊗̂ B` in the
legs `1`, `3` commutes with the elements `1 ⊗̂ (m ⊗̂ 1)` of the middle leg. -/
theorem commute_completedTensorMap_id_inr (z : completedTensor k A B) (m : M) :
    Commute (completedTensorMap k (AlgHom.id k⟦X⟧ A) (inr k M B) z)
      (tmul k (1 : A) (tmul k m (1 : B))) := by
  have h : (LinearMap.mulRight k⟦X⟧ (tmul k (1 : A) (tmul k m (1 : B)))).comp
        (completedTensorMap k (AlgHom.id k⟦X⟧ A) (inr k M B)).toLinearMap =
      (LinearMap.mulLeft k⟦X⟧ (tmul k (1 : A) (tmul k m (1 : B)))).comp
        (completedTensorMap k (AlgHom.id k⟦X⟧ A) (inr k M B)).toLinearMap :=
    completedTensor_linearMap_ext k fun a b => by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulRight_apply,
        LinearMap.mulLeft_apply, completedTensorMap_tmul, inr_apply, AlgHom.id_apply,
        tmul_mul_tmul, mul_one, one_mul]
  exact LinearMap.congr_fun h z

/-- In the triple product `(A ⊗̂ M) ⊗̂ B`, an identity `z (a ⊗̂ b) = (a' ⊗̂ b') z` of `A ⊗̂ B`
gives `z₁₃ ((a ⊗̂ 1) ⊗̂ b) = ((a' ⊗̂ 1) ⊗̂ b') z₁₃` for the image `z₁₃` of `z` in the legs `1`,
`3`. -/
theorem completedTensorMap_inl_id_mul_tmul {z : completedTensor k A B} {a a' : A} {b b' : B}
    (h : z * tmul k a b = tmul k a' b' * z) :
    completedTensorMap k (inl k A M) (AlgHom.id k⟦X⟧ B) z * tmul k (tmul k a (1 : M)) b =
      tmul k (tmul k a' (1 : M)) b' * completedTensorMap k (inl k A M) (AlgHom.id k⟦X⟧ B) z := by
  have h' := congrArg (completedTensorMap k (inl k A M) (AlgHom.id k⟦X⟧ B)) h
  simpa only [map_mul, completedTensorMap_tmul, inl_apply, AlgHom.id_apply] using h'

/-- In the triple product `A ⊗̂ (M ⊗̂ B)`, an identity `z (a ⊗̂ b) = (a' ⊗̂ b') z` of `A ⊗̂ B`
gives `z₁₃ (a ⊗̂ (1 ⊗̂ b)) = (a' ⊗̂ (1 ⊗̂ b')) z₁₃` for the image `z₁₃` of `z` in the legs `1`,
`3`. -/
theorem completedTensorMap_id_inr_mul_tmul {z : completedTensor k A B} {a a' : A} {b b' : B}
    (h : z * tmul k a b = tmul k a' b' * z) :
    completedTensorMap k (AlgHom.id k⟦X⟧ A) (inr k M B) z * tmul k a (tmul k (1 : M) b) =
      tmul k a' (tmul k (1 : M) b') * completedTensorMap k (AlgHom.id k⟦X⟧ A) (inr k M B) z := by
  have h' := congrArg (completedTensorMap k (AlgHom.id k⟦X⟧ A) (inr k M B)) h
  simpa only [map_mul, completedTensorMap_tmul, inr_apply, AlgHom.id_apply] using h'

end Hadic
