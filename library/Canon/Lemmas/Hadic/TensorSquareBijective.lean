import Canon.Hadic.TensorSquare
import Canon.Lemmas.Hadic.TensorLiftBijective
import Canon.Lemmas.PiTensorProduct.LiftCommute
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The completed tensor square of an algebra of formal series

For an algebra `S` over `k`, the map `Hadic.FormalSeries.tensorSquare k S` from the completed
tensor square of `S[[h]]` over `k⟦X⟧` to the series over the tensor square of `S` is bijective.
The tensor square is the tensor power indexed by `Fin 2`, so the first step identifies it with
the tensor product `S ⊗[k] S`.
-/

open scoped TensorProduct

namespace PiTensorProduct

variable (k : Type*) [CommRing k] (S : Type*) [Ring S] [Algebra k S]

/-- The two inclusions of `S` into `S ⊗[k] S` have commuting values. -/
theorem pairwise_commute_include :
    Pairwise fun i j : Fin 2 => ∀ x y : S,
      Commute ((![Algebra.TensorProduct.includeLeft, Algebra.TensorProduct.includeRight] :
          Fin 2 → (S →ₐ[k] S ⊗[k] S)) i x)
        ((![Algebra.TensorProduct.includeLeft, Algebra.TensorProduct.includeRight] :
          Fin 2 → (S →ₐ[k] S ⊗[k] S)) j y) := by
  have h : ∀ x y : S, Commute (x ⊗ₜ[k] (1 : S)) ((1 : S) ⊗ₜ[k] y) := fun x y => by
    rw [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, mul_one, one_mul]
  intro i j hij x y
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact h x y
  · exact (h y x).symm
  · exact absurd rfl hij

/-- The algebra map `S ⊗[k] S → ⨂[k] (_ : Fin 2), S` that sends `a ⊗ b` to the product of `a`
in the first factor and `b` in the second is bijective. -/
theorem bijective_lift_single_fin_two
    (h : ∀ a b : S, Commute (singleAlgHom (R := k) (A := fun _ : Fin 2 => S) 0 a)
      (singleAlgHom (R := k) (A := fun _ : Fin 2 => S) 1 b)) :
    Function.Bijective (Algebra.TensorProduct.lift
      (singleAlgHom (R := k) (A := fun _ : Fin 2 => S) 0)
      (singleAlgHom (R := k) (A := fun _ : Fin 2 => S) 1) h) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨liftCommute (ι := Fin 2) (A := fun _ => S) _ (pairwise_commute_include k S), ?_, ?_⟩
  · intro x
    have e : (liftCommute (ι := Fin 2) (A := fun _ => S) _ (pairwise_commute_include k S)).comp
        (Algebra.TensorProduct.lift (singleAlgHom (R := k) (A := fun _ : Fin 2 => S) 0)
          (singleAlgHom (R := k) (A := fun _ : Fin 2 => S) 1) h) = AlgHom.id k _ :=
      Algebra.TensorProduct.ext' fun a b => by
        rw [AlgHom.comp_apply, Algebra.TensorProduct.lift_tmul, map_mul, liftCommute_single,
          liftCommute_single, AlgHom.id_apply]
        change (a ⊗ₜ[k] (1 : S)) * ((1 : S) ⊗ₜ[k] b) = _
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    exact AlgHom.congr_fun e x
  · intro y
    have e : (Algebra.TensorProduct.lift (singleAlgHom (R := k) (A := fun _ : Fin 2 => S) 0)
          (singleAlgHom (R := k) (A := fun _ : Fin 2 => S) 1) h).comp
        (liftCommute (ι := Fin 2) (A := fun _ => S) _ (pairwise_commute_include k S)) =
          AlgHom.id k _ :=
      algHom_ext fun i => AlgHom.ext fun a => by
        rw [AlgHom.comp_apply, AlgHom.comp_apply, liftCommute_single, AlgHom.comp_apply,
          AlgHom.id_apply]
        fin_cases i
        · change Algebra.TensorProduct.lift _ _ h (a ⊗ₜ[k] (1 : S)) = _
          rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
          rfl
        · change Algebra.TensorProduct.lift _ _ h ((1 : S) ⊗ₜ[k] a) = _
          rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
          rfl
    exact AlgHom.congr_fun e y

end PiTensorProduct

namespace Hadic.FormalSeries

variable (k : Type*) [CommRing k] (S : Type*) [Ring S] [Algebra k S]

/-- The completed tensor square of `S[[h]]` is the algebra of series over the tensor square of
`S`: the comparison map is bijective. -/
theorem tensorSquare_bijective : Function.Bijective (tensorSquare k S) :=
  tensorLift_bijective _ _ _ (PiTensorProduct.bijective_lift_single_fin_two k S _)

end Hadic.FormalSeries
