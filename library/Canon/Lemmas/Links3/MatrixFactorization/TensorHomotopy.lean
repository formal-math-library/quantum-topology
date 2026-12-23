/-
The values of the tensor product of factorizations on homotopy classes.
-/
import Canon.Published3.MatrixFactorization.TensorHomotopy

/-!
# The tensor product of homotopy classes

## Main results

* `Published3.Factorization.tensorHomotopy_map`: the tensor product of two homotopy classes.
-/

universe v u

open CategoryTheory

namespace Published3.Factorization

variable {R : Type u} [CommRing R] {w₁ w₂ w : R}

/-- The functor sends the classes of `f` and `g` to the class of `f ⊗ g`. -/
theorem tensorHomotopy_map (hw : w₁ + w₂ = w) {M M' : Duplex.{v} R w₁} {N N' : Duplex.{v} R w₂}
    (f : M ⟶ M') (g : N ⟶ N') :
    (tensorHomotopy hw).map (Prod.mkHom ((Quotient.functor Duplex.homotopic).map f)
      ((Quotient.functor Duplex.homotopic).map g)) =
        (Quotient.functor Duplex.homotopic).map ((tensorFunctor hw).map (Prod.mkHom f g)) := by
  have e : (Prod.mkHom f g : (M, N) ⟶ (M', N')) = Prod.mkHom f (𝟙 N) ≫ Prod.mkHom (𝟙 M') g := by
    rw [prod_comp, Category.comp_id, Category.id_comp]
  rw [e, Functor.map_comp, Functor.map_comp]
  rfl

end Published3.Factorization
