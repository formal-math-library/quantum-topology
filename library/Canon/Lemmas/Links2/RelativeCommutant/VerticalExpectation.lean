import Canon.Published.Subfactor.CommutantExpectation
import Canon.Published2.RelativeCommutant.VerticalExpectation

/-!
# Vertical expectations and the expectation between the commutants

The commutants of the levels of a Jones tower decrease, and a basis of `T (i + 1)` over `T i` gives
the conditional expectation of the commutant of `T i` onto the commutant of `T (i + 1)`
(`Published.Subfactor.commutantExpectation`).  The vertical expectations of the higher relative
commutants are its restrictions.

## Main result

* `Published2.RelativeCommutant.isVerticalExpectation_iff_commutantExpectation`
-/

namespace Published2.RelativeCommutant

open Subfactor Published.Subfactor

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- The inverse of the index of a Jones tower is the trace of its first Jones projection. -/
theorem inv_jonesIndex_eq (h : IsJonesTower N M T e tr) :
    ((VonNeumannAlgebra.jonesIndex N M).toReal⁻¹ : ℂ) = tr (e 1) := by
  obtain ⟨r, hr, hr'⟩ := h.isAlgebraic.exists_tau_pos
  rw [h.jonesIndex_eq, hr', Complex.ofReal_re, ENNReal.toReal_ofReal (inv_nonneg.2 hr.le),
    Complex.ofReal_inv, inv_inv]

/-- A map restricts to the vertical expectation of `(T i)' ∩ T j` onto `(T (i + 1))' ∩ T j` exactly
when it agrees there with the conditional expectation of the commutant of `T i` onto the commutant
of `T (i + 1)`. -/
theorem isVerticalExpectation_iff_commutantExpectation (h : IsJonesTower N M T e tr) {i j : ℕ}
    (hij : i < j) {ι : Type*} [Fintype ι] {b : ι → T (i + 1)}
    (hb : ∑ k, (b k : B) * e (i + 1) * star (b k : B) = 1) {E : B → B} :
    IsVerticalExpectation N M T e tr i j E ↔ ∀ x (hx : x ∈ relativeCommutant (T i) (T j)),
      E x = commutantExpectation h i hb ⟨x, hx.1⟩ := by
  have key {x : B} (hx : x ∈ relativeCommutant (T i) (T j)) :
      (commutantExpectation h i hb ⟨x, hx.1⟩ : B) =
        tr (e 1) • ∑ k, (b k : B) * x * star (b k : B) := by
    rw [← inv_jonesIndex_eq h]
    rfl
  constructor
  · rintro ⟨-, -, n, a, c, ha, hc, hac, hE⟩ x hx
    rw [hE x hx, key hx, sum_mul_mul_eq_sum_mul_mul h.isAlgebraic i ha hc (fun k => (b k).2)
      (fun k => star_mem (b k).2) hac hb hx.1]
  · intro hE
    let f := (Fintype.equivFin ι).symm
    refine ⟨h, hij, Fintype.card ι, fun k => b (f k), fun k => star (b (f k) : B),
      fun k => (b (f k)).2, fun k => star_mem (b (f k)).2, ?_, fun x hx => ?_⟩
    · rw [← hb]
      exact f.sum_comp fun k => (b k : B) * e (i + 1) * star (b k : B)
    · rw [hE x hx, key hx]
      exact congrArg _ (f.sum_comp fun k => (b k : B) * x * star (b k : B)).symm

end Published2.RelativeCommutant
