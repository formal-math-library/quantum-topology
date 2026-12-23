/-
Triangular matrices in a cyclic product are determined by their neighbours.
-/
import Canon.Lemmas.FurtherTheorems.SLnNaturality.FlagMinors
import Canon.Lemmas.QuantumMatrix.Inverse

/-!
# Uniqueness of triangular factors

Let `N`, `V` and `P` be square matrices over a ring such that `V` is strictly upper triangular and
`N * V * P` is upper triangular.  If the corner blocks of `N` and `P` are regular, then `V = 0`.

## Main results

* `FurtherTheorems.SLnNaturality.eq_zero_of_upper`: this uniqueness.
-/

noncomputable section

namespace FurtherTheorems.SLnNaturality

open Matrix QuantumGroup

variable {B : Type*} [Ring B] {n : ℕ}

/-- A strictly upper triangular matrix `V` vanishes if `N * V * P` is upper triangular and the
corner blocks of `N` and `P` are regular. -/
theorem eq_zero_of_upper {N V P : Matrix (Fin n) (Fin n) B} (hV : ∀ c d, d ≤ c → V c d = 0)
    (hW : ∀ a b, b < a → (N * V * P) a b = 0)
    (hN : ∀ d : ℕ, 0 < d → d < n → ∀ v : Fin n → B, (∀ c : Fin n, d ≤ (c : ℕ) → v c = 0) →
      (∀ a : Fin n, n ≤ a + d → ∑ c, N a c * v c = 0) → v = 0)
    (hP : ∀ d : ℕ, 0 < d → d < n → ∀ v : Fin n → B, (∀ c : Fin n, (c : ℕ) < d → v c = 0) →
      (∀ b : Fin n, (b : ℕ) + d < n → ∑ c, v c * P c b = 0) → v = 0) : V = 0 := by
  have key : ∀ d : Fin n, ∀ c, V c d = 0 := by
    intro d
    induction d using WellFoundedLT.induction with
    | _ d ih =>
    rcases Nat.eq_zero_or_pos (d : ℕ) with hd | hd
    · exact fun c => hV c d (Fin.le_def.2 (by omega))
    · have hu : ∀ a : Fin n, n ≤ a + d → (fun e => (N * V) a e) = 0 := fun a ha =>
        hP d hd d.2 _ (fun e he => by
          rw [Matrix.mul_apply]
          exact Finset.sum_eq_zero fun c _ => by rw [ih e he, mul_zero]) fun b hb => by
          rw [← Matrix.mul_apply]
          exact hW a b (Fin.lt_def.2 (by omega))
      exact congrFun (hN d hd d.2 (fun c => V c d) (fun c hc => hV c d hc) fun a ha => by
        rw [← Matrix.mul_apply]
        exact congrFun (hu a ha) d)
  exact Matrix.ext fun c d => key d c

end FurtherTheorems.SLnNaturality
