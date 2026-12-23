/-
Kuperberg's contraction for one lower and one upper circle with one or two crossings.
-/
import Canon.Kuperberg.Contraction
import Canon.Lemmas.Kuperberg.BasisContraction

/-!
# The contraction of the smallest codes

The contraction `Kuperberg.contraction` of a code with one lower circle, with vector `v`, and
one upper circle, with form `φ`, which cross once or twice, for arbitrary endomorphisms at the
crossings.

## Main results

* `Kuperberg.contraction_singleton`: one crossing, `φ (f₀ v)`.
* `Kuperberg.contraction_pair`: two crossings met in the same order, `∑ φ (f₀ v₁ * f₁ v₂)`.
* `Kuperberg.contraction_pair_swap`: two crossings met in opposite orders,
  `∑ φ (f₁ v₂ * f₀ v₁)`.
-/

namespace Kuperberg

open WithConv Module Coalgebra TensorProduct

variable {k H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]
variable {ι : Type*} [Fintype ι]

/-- One lower circle with vector `v` and one upper circle with form `φ`, crossing once: the form
applied to the image of the vector under the endomorphism of the crossing. -/
theorem contraction_singleton (b : Basis ι k H) (v : H) (φ : H →ₗ[k] k)
    (f : Fin 1 → H →ₗ[k] H) :
    contraction b [(v, [0])] [(φ, [0])] f = φ (f 0 v) := by
  simp only [contraction, circleWeight, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  rw [sum_fin_one_arrow (fun i => (toConv (b.coord i)) v * φ (f 0 (b i)))]
  exact sum_coord_mul_apply b v (φ ∘ₗ f 0)

/-- One lower circle with vector `v` and one upper circle with form `φ`, crossing twice, the
upper circle meeting the two crossings in the order of the list of the lower circle: in
Sweedler notation `∑ φ (f₀ v₁ * f₁ v₂)`. -/
theorem contraction_pair (b : Basis ι k H) (v : H) (φ : H →ₗ[k] k) (f : Fin 2 → H →ₗ[k] H) :
    contraction b [(v, [0, 1])] [(φ, [0, 1])] f =
      φ (LinearMap.mul' k H (TensorProduct.map (f 0) (f 1) (comul v))) := by
  simp only [contraction, circleWeight, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  rw [sum_fin_two_arrow (fun i j => (toConv (b.coord i) * toConv (b.coord j)) v *
    φ (f 0 (b i) * f 1 (b j)))]
  have h := sum_coord_coord_mul_apply b (comul (R := k) v)
    ((LinearMap.mul k H).compl₁₂ (f 0) (f 1) |>.compr₂ φ)
  rw [show TensorProduct.lift ((LinearMap.mul k H).compl₁₂ (f 0) (f 1) |>.compr₂ φ) =
    φ ∘ₗ LinearMap.mul' k H ∘ₗ TensorProduct.map (f 0) (f 1) from
      TensorProduct.ext' fun x y => by simp] at h
  exact h

/-- One lower circle with vector `v` and one upper circle with form `φ`, crossing twice, the
upper circle meeting the two crossings in the order opposite to that of the list of the lower
circle: in Sweedler notation `∑ φ (f₁ v₂ * f₀ v₁)`. -/
theorem contraction_pair_swap (b : Basis ι k H) (v : H) (φ : H →ₗ[k] k)
    (f : Fin 2 → H →ₗ[k] H) :
    contraction b [(v, [0, 1])] [(φ, [1, 0])] f =
      φ (LinearMap.mul' k H (TensorProduct.map (f 1) (f 0)
        (TensorProduct.comm k H H (comul v)))) := by
  simp only [contraction, circleWeight, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  rw [sum_fin_two_arrow (fun i j => (toConv (b.coord i) * toConv (b.coord j)) v *
    φ (f 1 (b j) * f 0 (b i)))]
  have h := sum_coord_coord_mul_apply b (comul (R := k) v)
    (((LinearMap.mul k H).compl₁₂ (f 1) (f 0) |>.compr₂ φ).flip)
  rw [show TensorProduct.lift (((LinearMap.mul k H).compl₁₂ (f 1) (f 0) |>.compr₂ φ).flip) =
    φ ∘ₗ LinearMap.mul' k H ∘ₗ TensorProduct.map (f 1) (f 0) ∘ₗ
        (TensorProduct.comm k H H).toLinearMap from
      TensorProduct.ext' fun x y => by simp] at h
  exact h

end Kuperberg
