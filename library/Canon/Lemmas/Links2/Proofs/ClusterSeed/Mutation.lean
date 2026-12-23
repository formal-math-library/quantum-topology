import Canon.Bridge.Proofs.Cluster.ThetaBases.Step
import Canon.Cluster.CoordinateSequence
import Canon.Cluster.DonaldsonThomas
import Canon.Lemmas.Cluster.Bipartite.Expansion

/-!
# Mutations of exchange matrices and of exponents

The proofs mutate a rectangular integer matrix, whose columns are labelled by the exchangeable
indices, along a list of these indices.  The official `Cluster.mutatedExchange` mutates a square
rational matrix.  The two agree on every square matrix that extends the rectangular one.

The proofs move an exponent to the mutated seed by a formula for either side of the hyperplane of
the mutated index.  For both sides it is the official tropical mutation
`Cluster.tropicalXMutation`.

## Main results

* `Published2.Links.ClusterSeed.mutatedExchange_eq_matrixAlong`: the matrices.
* `Published2.Links.ClusterSeed.exchangePoint_eq_tropicalXMutation`: the exponents.
-/

namespace Published2.Links.ClusterSeed

open Cluster

section Matrix

variable {m : ℕ} {ex : Finset (Fin m)}

/-- One mutation of a square matrix, on the columns of a rectangular matrix that it extends. -/
theorem mutateExchange_eq_matrixMutation {B : Matrix (Fin m) ex ℤ} {ε : Fin m → Fin m → ℚ}
    (h : ∀ i (j : ex), ε i j = B i j) (k : ex) (i : Fin m) (j : ex) :
    CoordinateSeed.mutateExchange ε k i j =
      matrixMutation (fun j : ex => (j : Fin m)) B k i j := by
  have key : ∀ a c : ℤ, (|a| * c + a * |c|) / 2 = if 0 < a * c then |a| * c else 0 := by
    intro a c
    have h2 : ∀ x : ℤ, (x + x) / 2 = x := fun x => by omega
    split_ifs with hac
    · rcases (mul_pos_iff.1 hac) with ⟨ha, hc⟩ | ⟨ha, hc⟩
      · rw [abs_of_pos ha, abs_of_pos hc, h2]
      · rw [abs_of_neg ha, abs_of_neg hc, neg_mul, mul_neg, ← neg_mul, h2]
    · rcases le_total 0 a with ha | ha <;> rcases le_total 0 c with hc | hc
      · have h0 : a * c = 0 := le_antisymm (not_lt.1 hac) (mul_nonneg ha hc)
        simp [abs_of_nonneg ha, abs_of_nonneg hc, h0]
      · simp [abs_of_nonneg ha, abs_of_nonpos hc]
      · simp [abs_of_nonpos ha, abs_of_nonneg hc]
      · have h0 : a * c = 0 := le_antisymm (not_lt.1 hac) (mul_nonneg_of_nonpos_of_nonpos ha hc)
        simp [abs_of_nonpos ha, abs_of_nonpos hc, h0]
  simp only [CoordinateSeed.mutateExchange, matrixMutation, Matrix.of_apply, h, key,
    Subtype.coe_inj]
  split_ifs with h1 h2 h3 h3
  · simp
  · simp
  · exact absurd (by exact_mod_cast h2) h3
  · exact absurd (by exact_mod_cast h3) h2
  · simp

/-- The official matrix after the mutations of a list of exchangeable indices is, on the columns of
these indices, the matrix of the proofs, for every rectangular matrix and every square matrix that
extends it. -/
theorem mutatedExchange_eq_matrixAlong {B : Matrix (Fin m) ex ℤ} {ε : Fin m → Fin m → ℚ}
    (h : ∀ i (j : ex), ε i j = B i j) (ks : List ex) (i : Fin m) (j : ex) :
    mutatedExchange ε (ks.map (↑)) i j = matrixAlong ks B i j := by
  induction ks generalizing B ε with
  | nil => exact h i j
  | cons k ks ih => exact ih fun i j => mutateExchange_eq_matrixMutation h k i j

end Matrix

section Point

variable {ι : Type*} [DecidableEq ι] {ex : Finset ι}

/-- The mutation of an exponent in the proofs, computed on the side `f = 1` or `f = -1`, is the
official tropical mutation for every square matrix with the same column of the mutated index.  The
diagonal entry there has to be zero, as it is for the matrix of a seed. -/
theorem exchangePoint_eq_tropicalXMutation {B : Matrix ι ex ℤ} {ε : Matrix ι ι ℤ} {k : ex}
    (h : ∀ i, ε i k = B i k) (hk : B k k = 0) {f : ℤ} (hf : f = 1 ∨ f = -1) (g : ι → ℤ) :
    exchangePoint B k f g = tropicalXMutation ε k g := by
  funext i
  rw [exchangePoint, Pi.add_apply, tropicalXMutation]
  split_ifs with hi
  · rw [hi, shearPoint_self, hk, mul_zero, add_zero]
  · rw [shearPoint_of_ne hi, exchangeShift, h, Int.toNat_eq_max, Int.toNat_eq_max]
    rcases lt_trichotomy (B i k) 0 with hb | hb | hb <;> rcases le_total 0 (g k) with hx | hx <;>
      rcases hf with rfl | rfl <;>
      simp [hb, hb.le, hx, Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, mul_comm,
        sub_eq_add_neg]

end Point

end Published2.Links.ClusterSeed
