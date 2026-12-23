import Canon.Lemmas.BorderedKnot.Euler.Knot
import Canon.Lemmas.BorderedKnot.KauffmanBasis.Basis
import Canon.Published2.KauffmanStateSum

/-!
# Kauffman's state sum and the basis of the Kauffman-state complex

The basis of the Kauffman-state complex of a decorated diagram corresponds to the Kauffman states,
so the state sum of the diagram is the signed count of this basis.

## Main results

* `Published2.kauffmanStateSum_eq_sum`: the signed count.
* `Published2.halvingHom_kauffmanStateSum`: the same with halved exponents.
-/

namespace Published2

open BorderedKnot LaurentPolynomial MarkedSlicedDiagram

/-- The contribution of a corner to the Alexander grading is half an integer. -/
theorem num_two_mul_alexander (S : Finset ℕ) (i : ℕ) (q : Corner) :
    ((2 * q.alexander S i).num : ℚ) = 2 * q.alexander S i := by
  cases q <;> by_cases h : i ∈ S <;> by_cases h' : i + 1 ∈ S <;>
    norm_num [Corner.alexander, Corner.grading, h, h']

/-- The Alexander grading of a Kauffman state is half an integer. -/
theorem num_two_mul_stateAlexander (D : MarkedSlicedDiagram) (q : List Corner) :
    ((2 * D.stateAlexander q).num : ℚ) = 2 * D.stateAlexander q := by
  obtain ⟨z, hz⟩ : ∃ z : ℤ, 2 * D.stateAlexander q = z := by
    rw [stateAlexander, Finset.mul_sum]
    refine Finset.sum_induction _ (fun x : ℚ => ∃ z : ℤ, x = z) ?_ ⟨0, by simp⟩ fun k _ => ?_
    · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨a + b, (Int.cast_add a b).symm⟩
    · dsimp only
      split_ifs
      · exact ⟨-_, by rw [mul_neg, ← num_two_mul_alexander, Int.cast_neg]⟩
      · exact ⟨_, (num_two_mul_alexander _ _ _).symm⟩
  rw [hz, Rat.num_intCast]

/-- **The state sum is the signed count of the basis** of the Kauffman-state complex. -/
theorem kauffmanStateSum_eq_sum (D : MarkedSlicedDiagram) :
    kauffmanStateSum D = ∑ g : D.complex.Gen,
      (D.complex.maslov g).negOnePow • T (2 * D.complex.alexander g).num := by
  rw [kauffmanStateSum, ← finsum_mem_eq_of_bijOn _ D.bijOn_stateOfGen fun _ _ => rfl,
    finsum_mem_univ, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [(D.maslov_alexander_stateOfGen g).1, (D.maslov_alexander_stateOfGen g).2]

/-- The state sum with halved exponents. -/
theorem halvingHom_kauffmanStateSum (D : MarkedSlicedDiagram) :
    halvingHom (kauffmanStateSum D) =
      ∑ g : D.complex.Gen, signedMonomial (D.complex.maslov g) (D.complex.alexander g) := by
  rw [kauffmanStateSum_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Units.smul_def, map_zsmul]
  change _ • AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single _ _) = _
  rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.smul_single, zsmul_one]
  change AddMonoidAlgebra.single (((2 * D.complex.alexander g).num : ℚ) * (1 / 2)) _ = _
  rw [(D.maslov_alexander_stateOfGen g).2, num_two_mul_stateAlexander, mul_one_div,
    mul_div_cancel_left₀ _ two_ne_zero]
  rfl

/-- Halving the exponents is injective. -/
theorem halvingHom_injective : Function.Injective halvingHom :=
  AddMonoidAlgebra.mapDomain_injective (f := fun j : ℤ => (j : ℚ) * (1 / 2)) fun _ _ h => by
    simpa using h

end Published2
