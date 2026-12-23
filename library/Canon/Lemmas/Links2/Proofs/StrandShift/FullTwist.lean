/-
The full twist of a row of strands in an algebra with a strand shift.
-/
import Canon.Lemmas.Links2.Proofs.StrandShift.Projection
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.FullTwist
import Canon.Published2.TemperleyLieb.FullTwist

/-!
# The full twist in an algebra with a strand shift

The official full twist of `n` strands is the braid `(σ₁ ⋯ σₙ₋₁)ⁿ` in the Temperley–Lieb algebra
with a full turn of the framing of each strand.  The proofs twist the strands one after the other
(`Canon.StrandShift.fullTwist`): the last strand runs once round the others.  The Temperley–Lieb
algebra maps to every algebra with a strand shift of the same loop value, and the official full
twist goes to the full twist of the proofs.
-/

namespace Published2.Links.StrandShift

open TemperleyLiebB

universe u v

variable {K : Type u} [Field K] {a : Kˣ} {A : Type v} [Ring A] [Algebra K A]
  (S : Canon.StrandShift (bracketLoop a) A)

/-- The official crossing of two neighbouring strands goes to the crossing of the proofs. -/
theorem tlHom_crossing {n i : ℕ} (h : i + 1 < n) :
    tlHom S n (TemperleyLieb.crossing a i h) = S.crossing a i := by
  rw [TemperleyLieb.crossing, bracketCrossing]
  simp only [map_add, map_smul, map_one, tlHom_gen]
  rfl

/-- The loop value of the Kauffman bracket is minus the quantum integer two. -/
private theorem bracketLoop_eq (a : Kˣ) : bracketLoop a = -Canon.qInt (a ^ 2) 2 := by
  simp [bracketLoop, Canon.qInt, Canon.qNat, Finset.sum_range_succ]
  ring

/-- A strand carried across `n` strands moves the crossings before it one place on. -/
private theorem crossing_succ_mul_strandBack {i n : ℕ} (h : i + 1 < n) :
    S.crossing a (i + 1) * S.strandBack a 0 n = S.strandBack a 0 n * S.crossing a i := by
  obtain ⟨j, rfl⟩ : ∃ j, n = i + 2 + j := ⟨n - (i + 2), by omega⟩
  have h1 := (S.isTurn_crossing a).blockBack_mul_sh (bracketLoop_eq a) 0 1 i j
  simpa [Canon.StrandShift.blockBack_succ, ← Canon.StrandShift.crossing_eq_sh, add_comm 1 i]
    using h1.symm

/-- The powers of a strand carried across all others. -/
private theorem strandBack_pow {k n : ℕ} (h : k ≤ n + 1) :
    S.strandBack a 0 (n + 1) ^ k = S.strandBack a 0 n ^ k * S.strandOver a (n + 1 - k) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hO : ∀ l ≤ k, S.strandOver a (n + 1 - k) l * S.strandBack a 0 (n + 1) =
        S.strandBack a 0 (n + 1) * S.strandOver a (n - k) l := by
      intro l hl
      induction l with
      | zero => simp
      | succ l ihl =>
        rw [Canon.StrandShift.strandOver_succ, Canon.StrandShift.strandOver_succ, mul_assoc,
          ihl (by omega), ← mul_assoc, show n + 1 - k + l = n - k + l + 1 by omega,
          crossing_succ_mul_strandBack S (by omega), mul_assoc]
    rw [pow_succ, ih (by omega), mul_assoc, hO k le_rfl, Canon.StrandShift.strandBack_succ,
      pow_succ, show n + 1 - (k + 1) = n - k by omega, Canon.StrandShift.strandOver_succ,
      show n - k + k = 0 + n by omega]
    simp only [mul_assoc]

/-- The full twist of the proofs as a power. -/
private theorem fullTwist_eq_pow (n : ℕ) :
    S.fullTwist a (n + 1) = (-(a : K) ^ 3) ^ (n + 1) • S.strandBack a 0 n ^ (n + 1) := by
  induction n with
  | zero => simp [Canon.StrandShift.fullTwist_succ, Canon.StrandShift.blockOver_eq_blockBack]
  | succ n ih =>
    obtain ⟨f, hf⟩ := S.exists_isTurn_fullTwist a (n + 1)
    rw [Canon.StrandShift.fullTwist_succ, hf.monodromy_mul (bracketLoop_eq a) 1, ih,
      Canon.StrandShift.blockOver_eq_blockBack, Canon.StrandShift.blockBack_one_right,
      pow_succ (S.strandBack a 0 (n + 1)) (n + 1), strandBack_pow S le_rfl, smul_mul_assoc,
      smul_smul, ← pow_succ', mul_assoc, Nat.sub_self]
    simp [Canon.StrandShift.blockBack_succ]

/-- **The official full twist of `n` strands goes to the full twist of the proofs.** -/
theorem tlHom_fullTwist (n : ℕ) :
    tlHom S n (TemperleyLieb.fullTwist a n) = S.fullTwist a n := by
  rcases n with _ | n
  · simp [TemperleyLieb.fullTwist]
  have h (m : ℕ) :
      ((List.finRange m).map fun i : Fin m => S.crossing a i).prod = S.strandBack a 0 m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.finRange_succ_last, List.map_append, List.prod_append, List.map_map,
        Canon.StrandShift.strandBack_succ, ← ih, zero_add]
      simp [Function.comp_def]
  rw [fullTwist_eq_pow, TemperleyLieb.fullTwist, map_smul, map_pow, map_list_prod, List.map_map,
    ← h]
  simp [Function.comp_def, tlHom_crossing]

end Published2.Links.StrandShift
