import Canon.Lemmas.JonesApproximation.Reduction
import Canon.Lemmas.UnitaryApprox.Algebraic
import Canon.Lemmas.Braid.PlatOrientation
import Canon.Lemmas.Complexity.PolyTime.NatDiv

/-!
# The alternating word of a braid word

A braid word is a list of letters `(i, b)`: the generator `σ i` for `b = true`, its inverse for
`b = false`. In the alternating word `JonesCounting.altWord r w` every letter whose sign is not
the one asked by the parity of its index (`true` at the even indices, `false` at the odd ones) is
replaced by `4 r - 1` letters of the other sign at the same index. The new word has the signs of
the parities (`JonesCounting.snd_eq_of_mem_altWord`), the permutation of the word
(`JonesCounting.platPerm_altWord`) and, since the braid matrices of the path model at the
`4 r`-th root of unity have order dividing `4 r`, the matrix of the word
(`JonesCounting.wordMatrix_altWord`). On letters written as numbers it is
`JonesCounting.altWordNat` (`JonesCounting.natWord_altWord`), which is computed in polynomial
time on numbers in unary (`JonesCounting.polyTime_unaryWord_altWordNat`).
-/

namespace JonesCounting

open Complexity JonesApproximation JonesRep

/-- The alternating word, letters as numbers. -/
def altWordNat (r : ℕ) (W : List (ℕ × Bool)) : List (ℕ × Bool) :=
  W.flatMap fun x => if x.2 = decide (x.1 % 2 = 0) then [x]
    else List.replicate (4 * r - 1) (x.1, !x.2)

/-- The alternating word. -/
def altWord (r : ℕ) {m : ℕ} (w : List (Fin m × Bool)) : List (Fin m × Bool) :=
  w.flatMap fun x => if x.2 = decide (x.1.val % 2 = 0) then [x]
    else List.replicate (4 * r - 1) (x.1, !x.2)

/-- The alternating word of a word that begins with a letter. -/
theorem altWord_cons (r : ℕ) {m : ℕ} (x : Fin m × Bool) (w : List (Fin m × Bool)) :
    altWord r (x :: w) = (if x.2 = decide (x.1.val % 2 = 0) then [x]
      else List.replicate (4 * r - 1) (x.1, !x.2)) ++ altWord r w :=
  List.flatMap_cons

/-- The numbers of the letters of the alternating word are the alternating word of the numbers
of the letters. -/
theorem natWord_altWord (r : ℕ) {m : ℕ} (w : List (Fin m × Bool)) :
    natWord (altWord r w) = altWordNat r (natWord w) := by
  unfold natWord altWord altWordNat
  rw [List.map_flatMap, List.flatMap_map]
  refine List.flatMap_congr fun x _ => ?_
  split_ifs <;> simp

/-- The signs of the alternating word follow the parity of the index. -/
theorem snd_eq_of_mem_altWord (r : ℕ) {m : ℕ} (w : List (Fin m × Bool)) :
    ∀ x ∈ altWord r w, x.2 = decide (x.1.val % 2 = 0) := by
  intro x hx
  obtain ⟨y, -, hxy⟩ := List.mem_flatMap.1 hx
  split_ifs at hxy with h
  · rw [List.mem_singleton.1 hxy]
    exact h
  · rw [List.eq_of_mem_replicate hxy]
    cases hy : y.2 <;> simp_all

/-- The permutation of a word that repeats one letter is a power of a transposition. -/
theorem platPerm_replicate (k i : ℕ) :
    Braid.platPerm (List.replicate k i) = Equiv.swap i (i + 1) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, Braid.platPerm_cons, ih, pow_succ']

/-- The alternating word has the permutation of the word: an odd power of a transposition is
the transposition. -/
theorem platPerm_altWord {r : ℕ} (hr : 0 < r) {m : ℕ} (w : List (Fin m × Bool)) :
    Braid.platPerm ((altWord r w).map fun x => x.1.val) =
      Braid.platPerm (w.map fun x => x.1.val) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [altWord_cons, List.map_append, Braid.platPerm_append, ih, List.map_cons,
      Braid.platPerm_cons]
    congr 1
    split_ifs
    · rw [List.map_singleton, Braid.platPerm_cons, Braid.platPerm_nil, mul_one]
    · rw [List.map_replicate, platPerm_replicate]
      have e : 4 * r - 1 = 2 * (2 * r - 1) + 1 := by omega
      rw [e, pow_succ, pow_mul, pow_two, Equiv.swap_mul_self, one_pow, one_mul]

/-- The matrix of a word that repeats one letter is a power of the matrix of the letter. -/
theorem wordMatrix_replicate {r n ℓ : ℕ} (k : ℕ) (x : Fin (n - 1) × Bool) :
    wordMatrix r n ℓ (List.replicate k x) = wordMatrix r n ℓ [x] ^ k := by
  induction k with
  | zero => rw [List.replicate_zero, wordMatrix_nil, pow_zero]
  | succ k ih =>
    rw [List.replicate_succ, ← List.singleton_append, wordMatrix_append, ih, pow_succ']

/-- The matrices of the generators in the path model have order dividing `4 r`, so the
alternating word has the matrix of the word. -/
theorem wordMatrix_altWord {r : ℕ} (hr : 3 ≤ r) {n ℓ : ℕ} (w : List (Fin (n - 1) × Bool)) :
    wordMatrix r n ℓ (altWord r w) = wordMatrix r n ℓ w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [altWord_cons, wordMatrix_append, ih, ← List.singleton_append (l := w),
      wordMatrix_append]
    congr 1
    split_ifs with h
    · rfl
    · obtain ⟨i, b⟩ := x
      have e : 4 * r - 1 + 1 = 4 * r := by omega
      have h1 := braidMatrix_mul_star (r := r) (n := n) (ℓ := ℓ) i
      have h2 := mul_eq_one_comm.1 h1
      have h4 := braidMatrix_pow_four_mul (r := r) (n := n) (ℓ := ℓ) i
      rw [wordMatrix_replicate]
      cases b with
      | false =>
        rw [Bool.not_false, wordMatrix_singleton_true, wordMatrix_singleton_false]
        calc braidMatrix r n ℓ i ^ (4 * r - 1)
            = braidMatrix r n ℓ i ^ (4 * r - 1) *
                (braidMatrix r n ℓ i * star (braidMatrix r n ℓ i)) := by rw [h1, mul_one]
          _ = braidMatrix r n ℓ i ^ (4 * r - 1 + 1) * star (braidMatrix r n ℓ i) := by
              rw [pow_succ, mul_assoc]
          _ = star (braidMatrix r n ℓ i) := by rw [e, h4, one_mul]
      | true =>
        rw [Bool.not_true, wordMatrix_singleton_true, wordMatrix_singleton_false]
        have hc : Commute (braidMatrix r n ℓ i) (star (braidMatrix r n ℓ i)) := h1.trans h2.symm
        calc star (braidMatrix r n ℓ i) ^ (4 * r - 1)
            = braidMatrix r n ℓ i ^ (4 * r - 1 + 1) * star (braidMatrix r n ℓ i) ^ (4 * r - 1) := by
              rw [e, h4, one_mul]
          _ = braidMatrix r n ℓ i *
                (braidMatrix r n ℓ i * star (braidMatrix r n ℓ i)) ^ (4 * r - 1) := by
              rw [pow_succ', mul_assoc, hc.mul_pow]
          _ = braidMatrix r n ℓ i := by rw [h1, one_pow, mul_one]

/-- The alternating word on letters whose numbers are written in unary. -/
theorem unaryWord_altWordNat (r : ℕ) (W : List (ℕ × Bool)) :
    unaryWord (altWordNat r W) = (unaryWord W).flatMap fun a =>
      if a.2 = decide (a.1.length % 2 = 0) then [a]
        else List.replicate (4 * r - 1) (a.1, !a.2) := by
  unfold unaryWord altWordNat
  rw [List.map_flatMap, List.flatMap_map]
  refine List.flatMap_congr fun x _ => ?_
  split_ifs <;> simp_all

/-- The alternating word is computed in polynomial time on letters in unary. -/
theorem polyTime_unaryWord_altWordNat (r : ℕ) {γ : Type} [PCode γ] {W : γ → List (ℕ × Bool)}
    (hW : PolyTime fun x => unaryWord (W x)) :
    PolyTime fun x => unaryWord (altWordNat r (W x)) := by
  have hp : PolyTime fun a : List Unit × Bool => decide (a.2 = decide (a.1.length % 2 = 0)) :=
    (PolyTime.bool₃ (fun b c _ => decide (b = c)) (f := fun a : List Unit × Bool => a.2)
      (g := fun a => decide (a.1.length % 2 = 0)) (h := fun _ => true)
      (by fun_prop) (by fun_prop) (by fun_prop))
  have hg : PolyTime fun a : List Unit × Bool =>
      if a.2 = decide (a.1.length % 2 = 0) then [a]
        else List.replicate (4 * r - 1) (a.1, !a.2) :=
    PolyTime.ite hp (by fun_prop) (by fun_prop)
  have h := PolyTime.flatMap (g := fun (_ : γ) (a : List Unit × Bool) =>
      if a.2 = decide (a.1.length % 2 = 0) then [a]
        else List.replicate (4 * r - 1) (a.1, !a.2)) (hg.comp PolyTime.snd') hW
  exact h.congr fun x => (unaryWord_altWordNat r (W x)).symm

end JonesCounting
