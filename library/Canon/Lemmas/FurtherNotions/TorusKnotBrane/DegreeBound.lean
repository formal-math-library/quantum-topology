/-
The degrees of the open invariants of the brane for given windings.
-/
import Canon.Lemmas.FurtherTheory.TorusKnotBrane.Disc

/-!
# The degrees for given windings

The open invariants of fixed windings `μ` are, in the degree, the coefficients of a polynomial of
degree at most `Q ∑ μ_j`.

## Main results

* `FurtherNotions.TorusKnotBrane.openInvariant_eq_zero`: there are none above that degree.
-/

noncomputable section

open Finset GromovWitten.TorusKnotBrane Homfly.TorusKnot

namespace FurtherNotions.TorusKnotBrane

/-- **Above the degree `Q ∑ μ_j` there are no open invariants** of windings `μ`. -/
theorem openInvariant_eq_zero {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) (hPQ : P.Coprime Q) {g : ℕ}
    (H : GromovWitten.HasHodgeNumbers g) {n : ℕ} {μ : Fin (n + 1) → ℕ} (hμ : ∀ j, 0 < μ j) {d : ℕ}
    (hd : Q * ∑ j, μ j < d) :
    openInvariant P Q g d μ = 0 := by
  obtain ⟨w, rfl⟩ : ∃ w : Fin (n + 1) → ℕ+, (fun i => (w i : ℕ)) = μ :=
    ⟨fun i => ⟨μ i, hμ i⟩, rfl⟩
  set K := List.ofFn fun i => Q.toPNat hQ * w i.succ with hK
  have hsum : ((Q.toPNat hQ * w 0 : ℕ+) : ℕ) + (K.map PNat.val).sum = Q * ∑ j, (w j : ℕ) := by
    rw [Fin.sum_univ_succ, Nat.mul_add, mul_sum, hK, List.map_ofFn, List.sum_ofFn]
    exact congrArg₂ (· + ·) (PNat.mul_coe _ _) (sum_congr rfl fun i _ => PNat.mul_coe _ _)
  have h := congrArg (PowerSeries.coeff d) (isGlued H hP hQ hPQ n w)
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, ← hK,
    show (2 * (g : ℤ) - 1 + n) = 2 * (g : ℤ) - 1 + K.length by rw [hK, List.length_ofFn],
    FurtherTheory.TorusKnotBrane.coeff_evalSigma_cumulant, Polynomial.coeff_eq_zero_of_natDegree_lt
      ((natDegree_gluedPoly_le _ g _ K).trans_lt (hsum ▸ hd)), mul_zero] at h
  exact_mod_cast h

end FurtherNotions.TorusKnotBrane
