/-
Naturality of the map from the completed tensor square of `S[[h]]` to `(S ⊗ S)[[h]]`.
-/
import Canon.Hadic.TensorSquare
import Canon.Lemmas.Hadic.FormalSeries

/-!
# Naturality of `Hadic.FormalSeries.tensorSquare`

An algebra map `f : S → T` acts on the coefficients of formal series, and on the tensor squares
through any algebra map `f₂ : S ⊗ S → T ⊗ T` that is `f` in each factor.  The canonical map from
the completed tensor square of `S[[h]]` to `(S ⊗ S)[[h]]` intertwines the two actions
(`Hadic.FormalSeries.tensorSquare_completedTensorMap_map`).
-/

open PowerSeries
open scoped TensorProduct

namespace Hadic

namespace FormalSeries

variable {k : Type*} [CommRing k] {S T : Type*} [Ring S] [Algebra k S] [Ring T] [Algebra k T]

/-- **Naturality of the map to the series over the tensor square.**  Let `f : S → T` be an
algebra map and `f₂` an algebra map between the tensor squares that carries an element `a`
placed in a factor to `f a` placed in the same factor.  Then the canonical map from the
completed tensor square of `S[[h]]` to `(S ⊗ S)[[h]]` carries the map induced by `f` on the
completed tensor square to the map that `f₂` induces on coefficients. -/
theorem tensorSquare_completedTensorMap_map (f : S →ₐ[k] T)
    (f₂ : (⨂[k] (_ : Fin 2), S) →ₐ[k] ⨂[k] (_ : Fin 2), T)
    (h₂ : ∀ (i : Fin 2) (a : S),
      f₂ (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => S) i a) =
        PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => T) i (f a))
    (z : completedTensor k (FormalSeries S) (FormalSeries S)) :
    tensorSquare k T (completedTensorMap k (map f) (map f) z) = map f₂ (tensorSquare k S z) := by
  have hm : ∀ (i : Fin 2) (a : FormalSeries S),
      map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => T) i) (map f a) =
        map f₂ (map (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 => S) i) a) := by
    intro i a
    apply toPowerSeries.injective
    rw [toPowerSeries_map, toPowerSeries_map, toPowerSeries_map, toPowerSeries_map]
    ext n
    rw [coeff_map, coeff_map, coeff_map, coeff_map]
    exact (h₂ i _).symm
  have key : (tensorSquare k T).comp (completedTensorMap k (map f) (map f)) =
      (map f₂).comp (tensorSquare k S) := by
    refine completedTensor_algHom_ext k (A := FormalSeries S) (B := FormalSeries S)
      (D := FormalSeries (⨂[k] (_ : Fin 2), T)) (fun a => ?_) fun b => ?_
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, inl_apply, completedTensorMap_tmul, map_one,
        tensorSquare, tensorLift_tmul, tensorSquare, tensorLift_tmul, map_one, map_one, mul_one,
        mul_one, hm 0]
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, inr_apply, completedTensorMap_tmul, map_one,
        tensorSquare, tensorLift_tmul, tensorSquare, tensorLift_tmul, map_one, map_one, one_mul,
        one_mul, hm 1]
  exact AlgHom.congr_fun key z

end FormalSeries

end Hadic
