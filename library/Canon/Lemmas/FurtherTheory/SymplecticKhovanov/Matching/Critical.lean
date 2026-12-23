import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Matching.Family

/-!
# The critical points of a collision

When two eigenvalues collide, the matrices with two eigenvectors for the double eigenvalue are
critical points of the adjoint quotient.

## Main result

* `FurtherTheory.SymplecticKhovanov.not_surjective_slope_collision`
-/

open Set Function SymplecticKhovanov FurtherProofs.SeidelSmith SeidelSmith.Transport Polynomial

namespace FurtherTheory.SymplecticKhovanov

variable {n : ℕ} {δ : Fin (n + 1) → ℝ → ℂ} {y : Slice (n + 1)}

/-- The points of the fibre over the end of the collision. -/
theorem mem_fibre_collision_one_iff (h : IsCrossinglessMatching δ) :
    y ∈ fibre (n + 1) (collision δ 1) ↔ (sliceMatrix y).charpoly =
      (X - C (lociParameter δ 1).1) ^ 2 * ∏ k, (X - C ((lociParameter δ 1).2 k)) := by
  obtain ⟨ε, hε⟩ := exists_isMatchingFamily h
  obtain ⟨v, hv⟩ := hε.straight 0 (left_mem_Icc.2 zero_le_one) 0
  have h1 := prod_collisionPoints (collisionData δ) 1
  rw [← centred_collision hε.pos hv (by simpa using hε.pos), Complex.ofReal_one, sub_self,
    mul_zero, zero_pow two_ne_zero, C_0, sub_zero] at h1
  exact ⟨fun hy => hy.trans h1, fun hy => hy.trans h1.symm⟩

/-- The last locus lies in the fibre over the end of the collision. -/
theorem mem_fibre_collision_one (h : IsCrossinglessMatching δ) (hy : y ∈ lociPath δ 1) :
    y ∈ fibre (n + 1) (collision δ 1) :=
  (mem_fibre_collision_one_iff h).2 hy.1

/-- **The points of the last locus are critical** for the adjoint quotient. -/
theorem not_surjective_slope_collision (hy : y ∈ lociPath δ 1) :
    ¬ Surjective (slope (fibreEquation (n + 1)) (collision δ 1, y)) := fun h1 => by
  obtain ⟨Q, -, hQ, -⟩ := (mem_doubleLocus_iff y _ _).1 hy
  have h2 : (fun y => fibreEquation (n + 1) (collision δ 1, y)) = fun y =>
      adjointQuotient (n + 1) y - fun k : Fin (2 * (n + 1) - 1) =>
        (∏ j, (X - C (centred (collision δ 1) j))).coeff k := rfl
  rw [SeidelSmith.Transport.slope, h2, fderiv_sub_const] at h1
  obtain ⟨a, b, hab⟩ := (surjective_fderiv_adjointQuotient_iff (Nat.le_add_left 1 n) y).1 h1 _
  rw [hQ, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul] at hab
  exact hab rfl

end FurtherTheory.SymplecticKhovanov
