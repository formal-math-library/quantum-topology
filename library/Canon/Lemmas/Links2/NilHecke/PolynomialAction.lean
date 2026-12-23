import Canon.Lemmas.NilHecke.StrandRep

/-!
# Values of the polynomial representation of the nilHecke algebra
-/

namespace NilHecke

open MvPolynomial

/-- In the polynomial representation a dot multiplies by its variable, and the crossing of two
strands takes `1` to `0` and the variable of its left strand to `1`. -/
theorem exists_polynomialAction (k : Type*) [CommRing k] [IsDomain k] (n : ℕ) :
    ∃ ρ : StrandAlgebra k n →ₐ[k] Module.End k (MvPolynomial (Fin n) k), Function.Injective ρ ∧
      (∀ i P, ρ (dot k i) P = X i * P) ∧ (∀ j, ρ (crossing k j) 1 = 0) ∧
        ∀ j, ρ (crossing k j) (X (leftStrand j)) = 1 := by
  obtain ⟨ρ, hinj, hdot, hcr⟩ := exists_strandRep k n
  have hne (j : Fin (n - 1)) : (X (leftStrand j) - X (rightStrand j) : MvPolynomial (Fin n) k) ≠ 0 :=
    sub_ne_zero.2 (X_injective.ne (by simp [leftStrand, rightStrand, Fin.ext_iff]))
  refine ⟨ρ, hinj, fun i P => by rw [hdot]; rfl, fun j => ?_, fun j => mul_left_cancel₀ (hne j) ?_⟩
  · simpa [hne j] using hcr j 1
  · rw [hcr, rename_X, Equiv.swap_apply_left, mul_one]

end NilHecke
