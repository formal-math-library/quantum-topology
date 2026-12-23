/-
The value of the code of two crossings of equal sign is the trace of the antipode.
-/
import Canon.Lemmas.Kuperberg.Contraction
import Canon.Lemmas.Kuperberg.Rotation

/-!
# The code of two crossings of equal sign

One lower and one upper circle that cross twice, in the same order along both circles and with
equal signs, form the code of the standard Heegaard diagram of genus one of real projective
three-space. For a normalised pair of integrals of a finite-dimensional involutory Hopf algebra
whose dimension is not zero in the field, its value is the trace of the antipode, whichever the
common sign of the two crossings is.

## Main results

* `Kuperberg.codeValue_singleton_one`: one crossing of sign `1` has the value `μ Λ`.
* `Kuperberg.codeValue_pair_one`: with both signs `1` the value is `∑ μ(Λ₁ Λ₂)`.
* `Kuperberg.codeValue_pair_neg_one`: with both signs `-1` the value is `∑ μ(S(Λ₁) S(Λ₂))`.
* `Kuperberg.codeValue_pair_eq_trace_antipode`: for integrals, the value is the trace of the
  antipode.
-/

open WithConv Module

namespace Kuperberg

open IsValue (codeValue)

section Semiring

variable {k H : Type*} [CommSemiring k] [Semiring H] [HopfAlgebra k H]
variable {ι : Type*} [Fintype ι]

/-- The code with one lower and one upper circle crossing once, with sign `1`, has the value
`μ Λ`. -/
theorem codeValue_singleton_one (b : Basis ι k H) (Λ : H) (μ : H →ₗ[k] k) :
    codeValue b Λ μ [[0]] [[0]] (fun _ : Fin 1 => 1) = μ Λ := by
  simp only [codeValue, contraction, circleWeight, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, if_true]
  rw [sum_fin_one_arrow (fun i => (toConv (b.coord i)) Λ * μ (LinearMap.id (b i)))]
  exact sum_coord_mul_apply b Λ μ

/-- The code with one lower and one upper circle crossing twice, met in the same order by both
circles, with both signs `1`, has the value `∑ μ(Λ₁ Λ₂)`, the form `μ` on the product of the two
legs of the coproduct of `Λ`. -/
theorem codeValue_pair_one (b : Basis ι k H) (Λ : H) (μ : H →ₗ[k] k) :
    codeValue b Λ μ [[0, 1]] [[0, 1]] (fun _ : Fin 2 => 1) =
      μ (LinearMap.mul' k H (Coalgebra.comul Λ)) := by
  simp only [codeValue, contraction, circleWeight, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, if_true]
  rw [sum_fin_two_arrow (fun i j => (toConv (b.coord i) * toConv (b.coord j)) Λ *
    μ (LinearMap.id (b i) * LinearMap.id (b j)))]
  have h := sum_coord_coord_mul_apply b (Coalgebra.comul (R := k) Λ)
    ((LinearMap.mul k H).compr₂ μ)
  rw [show TensorProduct.lift ((LinearMap.mul k H).compr₂ μ) = μ ∘ₗ LinearMap.mul' k H from
    TensorProduct.ext' fun x y => by simp] at h
  exact h

/-- The code with one lower and one upper circle crossing twice, met in the same order by both
circles, with both signs `-1`, has the value `∑ μ(S(Λ₁) S(Λ₂))`. -/
theorem codeValue_pair_neg_one (b : Basis ι k H) (Λ : H) (μ : H →ₗ[k] k) :
    codeValue b Λ μ [[0, 1]] [[0, 1]] (fun _ : Fin 2 => -1) =
      μ (LinearMap.mul' k H (TensorProduct.map (HopfAlgebra.antipode k)
        (HopfAlgebra.antipode k) (Coalgebra.comul Λ))) := by
  have hne : ¬ ((-1 : ℤˣ) = 1) := by decide
  simp only [codeValue, contraction, circleWeight, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, if_neg hne]
  rw [sum_fin_two_arrow (fun i j => (toConv (b.coord i) * toConv (b.coord j)) Λ *
    μ (HopfAlgebra.antipode k (b i) * HopfAlgebra.antipode k (b j)))]
  have h := sum_coord_coord_mul_apply b (Coalgebra.comul (R := k) Λ)
    (((LinearMap.mul k H).compl₁₂ (HopfAlgebra.antipode k) (HopfAlgebra.antipode k)).compr₂ μ)
  rw [show TensorProduct.lift (((LinearMap.mul k H).compl₁₂ (HopfAlgebra.antipode k)
      (HopfAlgebra.antipode k)).compr₂ μ) =
      μ ∘ₗ LinearMap.mul' k H ∘ₗ TensorProduct.map (HopfAlgebra.antipode k)
        (HopfAlgebra.antipode k) from
    TensorProduct.ext' fun x y => by simp] at h
  exact h

end Semiring

section Integral

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
variable {ι : Type*} [Fintype ι]

/-- For a left integral `Λ` in a finite-dimensional involutory Hopf algebra whose dimension is
not zero in the field and a left integral `μ` on it with `μ Λ = 1`, the code with one lower and
one upper circle crossing twice, met in the same order by both circles and with equal signs,
has as value the trace of the antipode. -/
theorem codeValue_pair_eq_trace_antipode (hS : Hopf.IsInvolutory k A)
    (hd : (Module.finrank k A : k) ≠ 0) (b : Basis ι k A) {Λ : A} {μ : A →ₗ[k] k}
    (hΛ : Hopf.IsLeftIntegral k Λ) (hμ : Hopf.IsLeftIntegralOn k μ) (h1 : μ Λ = 1) (e : ℤˣ) :
    codeValue b Λ μ [[0, 1]] [[0, 1]] (fun _ : Fin 2 => e) =
      LinearMap.trace k A (HopfAlgebra.antipode k) := by
  rw [← Hopf.apply_mul'_comul_eq_trace_antipode hS hd hΛ hμ h1]
  rcases Int.units_eq_one_or e with rfl | rfl
  · exact codeValue_pair_one b Λ μ
  · rw [codeValue_pair_neg_one]
    have hμS := hμ.comp_antipode_eq_of_isInvolutory hS hd hΛ h1
    have h : μ ∘ₗ LinearMap.mul' k A ∘ₗ TensorProduct.map (HopfAlgebra.antipode k)
        (HopfAlgebra.antipode k) = μ ∘ₗ LinearMap.mul' k A :=
      TensorProduct.ext' fun x y => by
        have h2 : μ (HopfAlgebra.antipode k (y * x)) = μ (y * x) :=
          LinearMap.congr_fun hμS (y * x)
        simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply]
        rw [← HopfAlgebra.antipode_mul_antidistrib]
        exact h2.trans (hμ.mul_comm_of_isInvolutory hS hd y x)
    exact LinearMap.congr_fun h (Coalgebra.comul Λ)

end Integral

end Kuperberg
