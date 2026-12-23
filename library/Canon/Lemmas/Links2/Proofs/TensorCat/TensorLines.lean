import Canon.Lemmas.TensorCat.VecG.Lines
import Canon.Published.VecG.SingleTensorIso

/-!
# Splitting a one-dimensional graded vector space into two

In the category `Vec_G^ω` of graded vector spaces with associator twisted by a 3-cocycle `ω`, the
morphism `TensorCat.VecG.fusionHom x y` sends the basis vector of the one-dimensional object
`δ_{xy}` to the tensor product of the basis vectors of `δ_x` and `δ_y`. It is the inverse of the
isomorphism `Published.VecG.singleTensorIso` from `δ_x ⊗ δ_y` to `δ_{xy}`.

## Main results

* `Published2.Links.TensorCat.singleTensorIso_inv`: `fusionHom x y` is the inverse of the
  isomorphism `δ_x ⊗ δ_y ≅ δ_{xy}`.
-/

namespace Published2.Links.TensorCat

open CategoryTheory MonoidalCategory
open _root_.TensorCat (VecG)

universe u v

variable {k : Type u} [CommRing k] {G : Type v} [Group G] {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- The inverse of the isomorphism `δ_x ⊗ δ_y ≅ δ_{xy}` of `Vec_G^ω` is the morphism that sends the
basis vector of `δ_{xy}` to the tensor product of the basis vectors of `δ_x` and `δ_y`. -/
theorem singleTensorIso_inv (x y : G) :
    (Published.VecG.singleTensorIso (k := k) (ω := ω) (rfl : x * y = x * y)).inv =
      _root_.TensorCat.VecG.fusionHom x y :=
  _root_.TensorCat.VecG.mono_congr (he := fun _ => rfl) (fun _ => rfl) fun _ => by simp

end Published2.Links.TensorCat
