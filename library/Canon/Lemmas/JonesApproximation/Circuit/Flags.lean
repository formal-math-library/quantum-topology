import Canon.JonesApproximation
import Canon.Lemmas.Complexity.Words
import Canon.Lemmas.Quantum.Wire.Layered

/-!
# The flags of an instance of the Jones approximation problems

A circuit for the Jones polynomial of a plat closure finds its instance, the string
`instanceCode n w o N`, on its first wires. A first reversible program, the tokenizer, writes the
token table of the numbers that the string writes in unary: a wire `tok τ a` for each place `τ`
and each value `a`, which tells whether the number at the place `τ` is `a`. This file has the
second program. It reads the token table and writes the flags that control the gates of the
quantum part of the circuit:

* a letter flag for each place `j`, generator `a` and sign `b`: the word has a letter at the
  place `j`, and this letter is the generator `a` with the sign `b`;
* a crossing flag for each place `c`, sign `b` and bit `q`: the word has a letter at the place
  `c` with the sign `b`, and the two directions of the orientation at the ends `0` and `1` of
  its crossing agree (`q = true`) or differ (`q = false`), which gives the sign of the crossing;
* the parity flag: the half `n` of the number of strands is even.

The program is that of a list of assignments in the sense of `Quantum.Wire.assignOps`: every
wire of its region is written once, by controlled negations that read the token table and wires
written before.

## Main definitions

* `JonesApproximation.flagAssign L tok base`, `JonesApproximation.flagOps L tok base`: the
  assignments and the program, for codes of length `L`, a token table at the wires `tok τ a` and
  the region of `flagSize L` wires that starts at `base`.
* `JonesApproximation.letterFlag`, `JonesApproximation.crossFlag`,
  `JonesApproximation.parityFlag`: the wires of the flags.
* `JonesApproximation.instanceNumbers n w o N`: the numbers that the code of an instance writes.

## Main statements

* `JonesApproximation.forall_mem_flagOps`: the controlled negations of the program have at most
  three wires, all distinct, and write in the region.
* `JonesApproximation.runOps_flagOps_of_not_mem`: the program changes no wire outside the region.
* `JonesApproximation.runOps_flagOps_letterFlag`, `JonesApproximation.runOps_flagOps_crossFlag`,
  `JonesApproximation.runOps_flagOps_parityFlag`: the values of the flags after the program.
-/

namespace JonesApproximation

open Quantum.Wire

namespace Flags

/-- The wire that tells whether the word has more than `j` letters. -/
def validWire (base j : ℕ) : ℕ :=
  base + j

/-- The wire that tells whether the word has more than `c` letters and the sign of its letter
`c` is written by the number `e`. -/
def signWire (L base c e : ℕ) : ℕ :=
  base + L + (2 * c + e)

/-- The wire that tells whether the word has more than `j` letters and its letter `j` is the
generator `a` with the sign written by the number `e`. -/
def letterWire (L base j a e : ℕ) : ℕ :=
  base + 3 * L + ((j * (2 * L) + a) * 2 + e)

/-- The wire that holds the direction of the orientation at the end `e` of the crossing `c`. -/
def orientWire (L base c e : ℕ) : ℕ :=
  base + (3 * L + 4 * (L * L)) + (2 * c + e)

/-- The wire that tells, for `e = 1`, whether the two directions at the crossing `c` agree and,
for `e = 0`, whether they differ. -/
def eqWire (L base c e : ℕ) : ℕ :=
  base + (5 * L + 4 * (L * L)) + (2 * c + e)

/-- The wire that tells whether the word has more than `c` letters, the sign of its letter `c`
is written by `e`, and the two directions at the crossing `c` agree, for `e' = 1`, or differ,
for `e' = 0`. -/
def crossWire (L base c e e' : ℕ) : ℕ :=
  base + (7 * L + 4 * (L * L)) + (4 * c + 2 * e + e')

/-- The wire that tells whether the number of strands is a multiple of four, that is whether the
second number of the instance is even. -/
def parityWire (L base : ℕ) : ℕ :=
  base + (11 * L + 4 * (L * L))

/-- The assignments that write, for `j < L`, whether the third number of the list is greater than
`j`: one negation for each value `a > j` of that number, read in the token table. -/
def validAssign (L : ℕ) (tok : ℕ → ℕ → ℕ) (base : ℕ) : List (ℕ × List (List ℕ)) :=
  (List.range L).map fun j =>
    (validWire base j, (List.range (L + 1)).flatMap fun a => if j < a then [[tok 2 a]] else [])

/-- The assignments that write, for `c < L` and `e < 2`, whether the word has more than `c` letters
and the number at the place `4 + 2 * c` of the list is `e`. -/
def signAssign (L : ℕ) (tok : ℕ → ℕ → ℕ) (base : ℕ) : List (ℕ × List (List ℕ)) :=
  (List.range L).flatMap fun c => (List.range 2).map fun e =>
    (signWire L base c e,
      if 4 + 2 * c ≤ L then [[validWire base c, tok (4 + 2 * c) e]] else [])

/-- The assignments that write, for `j < L`, `a < 2 * L` and `e < 2`, whether the word has more than
`j` letters, the number at the place `4 + 2 * j` of the list is `e` and the number at the place
`3 + 2 * j` is `a`; nothing is written for `a > L`, a value that no number of the list takes. -/
def letterAssign (L : ℕ) (tok : ℕ → ℕ → ℕ) (base : ℕ) : List (ℕ × List (List ℕ)) :=
  (List.range L).flatMap fun j => (List.range (2 * L)).flatMap fun a =>
    (List.range 2).map fun e =>
      (letterWire L base j a e,
        if a ≤ L ∧ 4 + 2 * j ≤ L then [[signWire L base j e, tok (3 + 2 * j) a]] else [])

/-- The assignments that write, for `c < L` and `e < 2`, whether the number at the place
`3 + 2 * m + 2 * c + e` of the list is `1`, where `m` is the third number of the list: one
negation for each value of `m`. -/
def orientAssign (L : ℕ) (tok : ℕ → ℕ → ℕ) (base : ℕ) : List (ℕ × List (List ℕ)) :=
  (List.range L).flatMap fun c => (List.range 2).map fun e =>
    (orientWire L base c e, (List.range (L + 1)).flatMap fun m =>
      if 3 + 2 * m + 2 * c + e ≤ L then [[tok 2 m, tok (3 + 2 * m + 2 * c + e) 1]] else [])

/-- The assignments that write, for `c < L`, the sum modulo two of the two directions at the
crossing `c`, for `e = 0`, and its negation, for `e = 1`. -/
def eqAssign (L base : ℕ) : List (ℕ × List (List ℕ)) :=
  (List.range L).flatMap fun c => (List.range 2).map fun e =>
    (eqWire L base c e,
      (if e = 1 then [[]] else []) ++ [[orientWire L base c 0], [orientWire L base c 1]])

/-- The assignments that write, for `c < L` and `e, e' < 2`, the conjunction of the wires
`signWire L base c e` and `eqWire L base c e'`. -/
def crossAssign (L base : ℕ) : List (ℕ × List (List ℕ)) :=
  (List.range L).flatMap fun c => (List.range 2).flatMap fun e => (List.range 2).map fun e' =>
    (crossWire L base c e e', [[signWire L base c e, eqWire L base c e']])

/-- The assignment that writes whether the second number of the list is even: one negation for each
even value of that number. -/
def parityAssign (L : ℕ) (tok : ℕ → ℕ → ℕ) (base : ℕ) : List (ℕ × List (List ℕ)) :=
  [(parityWire L base,
    (List.range (L + 1)).flatMap fun i => if 2 * i ≤ L then [[tok 1 (2 * i)]] else [])]

end Flags

/-- The assignments of the flags, in the order in which they act, for codes of length `L`, a
token table at the wires `tok τ a` and a region of wires that starts at `base`. -/
def flagAssign (L : ℕ) (tok : ℕ → ℕ → ℕ) (base : ℕ) : List (ℕ × List (List ℕ)) :=
  Flags.validAssign L tok base ++ Flags.signAssign L tok base ++ Flags.letterAssign L tok base ++
    Flags.orientAssign L tok base ++ Flags.eqAssign L base ++ Flags.crossAssign L base ++
    Flags.parityAssign L tok base

/-- The number of wires that the program of the flags writes. -/
def flagSize (L : ℕ) : ℕ :=
  11 * L + 4 * (L * L) + 1

/-- The program of the flags: the controlled negations of its assignments. -/
def flagOps (L : ℕ) (tok : ℕ → ℕ → ℕ) (base : ℕ) : List (List ℕ) :=
  (flagAssign L tok base).flatMap assignOps

section Program

variable {L base : ℕ} {tok : ℕ → ℕ → ℕ}

namespace Flags

/-- Two numbers written with a quotient and a remainder by the same divisor are equal only if
the quotients and the remainders are. -/
theorem mul_add_inj {m j a j' a' : ℕ} (ha : a < m) (ha' : a' < m)
    (h : j * m + a = j' * m + a') : j = j' ∧ a = a' := by
  have h1 : (j * m + a) / m = j := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ha, Nat.add_zero]
  have h2 : (j' * m + a') / m = j' := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ha', Nat.add_zero]
  have hj : j = j' := by rw [← h1, h, h2]
  subst hj
  exact ⟨rfl, Nat.add_left_cancel h⟩

/-- The pair index of a letter wire is below the number of these indices. -/
theorem mul_add_lt {m j a n : ℕ} (hj : j < n) (ha : a < m) : j * m + a < n * m := by
  calc j * m + a < j * m + m := by omega
    _ = (j + 1) * m := by ring
    _ ≤ n * m := Nat.mul_le_mul_right m hj

/-- The assignments of the wires `validWire` form a block. -/
theorem isBlock_validAssign (hL : 2 ≤ L) (htok : ∀ τ ≤ L, ∀ a ≤ L, tok τ a < base) :
    IsBlock base (base + L) (validAssign L tok base) := by
  constructor
  · simp only [validAssign, List.map_map]
    exact List.Nodup.map_on (fun j _ j' _ e => by simpa [validWire] using e) List.nodup_range
  · intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hg
    rw [List.mem_range] at hj
    refine ⟨by simp [validWire], by simpa [validWire] using hj, fun ctl hctl => ?_⟩
    obtain ⟨a, ha, hctl⟩ := List.mem_flatMap.1 hctl
    rw [List.mem_range] at ha
    split_ifs at hctl with h
    · rw [List.mem_singleton] at hctl
      subst hctl
      refine ⟨fun x hx => ?_, List.nodup_singleton _, by simp⟩
      rw [List.mem_singleton] at hx
      subst hx
      exact htok 2 hL a (by omega)
    · simp at hctl

/-- The assignments of the wires `signWire` form a block. -/
theorem isBlock_signAssign (htok : ∀ τ ≤ L, ∀ a ≤ L, tok τ a < base) :
    IsBlock (base + L) (base + 3 * L) (signAssign L tok base) := by
  constructor
  · simp only [signAssign, List.map_flatMap, List.map_map]
    exact nodup_flatMap_map_range fun c _ e he c' _ e' he' h => by
      simp only [Function.comp, signWire] at h
      omega
  · intro g hg
    obtain ⟨c, hc, hg⟩ := List.mem_flatMap.1 hg
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hg
    rw [List.mem_range] at hc he
    refine ⟨by simp [signWire], by simp only [signWire]; omega, fun ctl hctl => ?_⟩
    dsimp only at hctl
    split_ifs at hctl with h
    · rw [List.mem_singleton] at hctl
      subst hctl
      have h1 := htok (4 + 2 * c) h e (by omega)
      refine ⟨fun x hx => ?_, ?_, by simp⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · simp only [validWire]; omega
        · omega
      · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
          List.nodup_nil, and_true, validWire]
        omega
    · simp at hctl

/-- The assignments of the wires `letterWire` form a block. -/
theorem isBlock_letterAssign (htok : ∀ τ ≤ L, ∀ a ≤ L, tok τ a < base) :
    IsBlock (base + 3 * L) (base + (3 * L + 4 * (L * L))) (letterAssign L tok base) := by
  constructor
  · simp only [letterAssign, List.map_flatMap, List.map_map]
    refine nodup_flatMap_flatMap_map_range fun j hj a ha e he j' hj' a' ha' e' he' h => ?_
    simp only [Function.comp, letterWire] at h
    have h1 : j * (2 * L) + a = j' * (2 * L) + a' := by omega
    have h2 := mul_add_inj ha ha' h1
    omega
  · intro g hg
    obtain ⟨j, hj, hg⟩ := List.mem_flatMap.1 hg
    obtain ⟨a, ha, hg⟩ := List.mem_flatMap.1 hg
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hg
    rw [List.mem_range] at hj ha he
    have h1 : j * (2 * L) + a < L * (2 * L) := mul_add_lt hj ha
    have h2 : L * (2 * L) = 2 * (L * L) := by ring
    refine ⟨by simp [letterWire], by simp only [letterWire]; omega, fun ctl hctl => ?_⟩
    dsimp only at hctl
    split_ifs at hctl with h
    · rw [List.mem_singleton] at hctl
      subst hctl
      have h3 := htok (3 + 2 * j) (by omega) a h.1
      refine ⟨fun x hx => ?_, ?_, by simp⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · simp only [signWire]; omega
        · omega
      · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
          List.nodup_nil, and_true, signWire]
        omega
    · simp at hctl

/-- The assignments of the wires `orientWire` form a block. -/
theorem isBlock_orientAssign (htok : ∀ τ ≤ L, ∀ a ≤ L, tok τ a < base)
    (hne : ∀ τ ≤ L, ∀ a ≤ L, ∀ τ' ≤ L, ∀ a' ≤ L, tok τ a = tok τ' a' → τ = τ') :
    IsBlock (base + (3 * L + 4 * (L * L))) (base + (5 * L + 4 * (L * L)))
      (orientAssign L tok base) := by
  constructor
  · simp only [orientAssign, List.map_flatMap, List.map_map]
    exact nodup_flatMap_map_range fun c _ e he c' _ e' he' h => by
      simp only [Function.comp, orientWire] at h
      omega
  · intro g hg
    obtain ⟨c, hc, hg⟩ := List.mem_flatMap.1 hg
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hg
    rw [List.mem_range] at hc he
    refine ⟨by simp [orientWire], by simp only [orientWire]; omega, fun ctl hctl => ?_⟩
    obtain ⟨m, hm, hctl⟩ := List.mem_flatMap.1 hctl
    rw [List.mem_range] at hm
    split_ifs at hctl with h
    · rw [List.mem_singleton] at hctl
      subst hctl
      have h1 := htok 2 (by omega) m (by omega)
      have h2 := htok (3 + 2 * m + 2 * c + e) h 1 (by omega)
      refine ⟨fun x hx => ?_, ?_, by simp⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> omega
      · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
          List.nodup_nil, and_true]
        intro h3
        have := hne 2 (by omega) m (by omega) (3 + 2 * m + 2 * c + e) h 1 (by omega) h3
        omega
    · simp at hctl

/-- The assignments of the wires `eqWire` form a block. -/
theorem isBlock_eqAssign :
    IsBlock (base + (5 * L + 4 * (L * L))) (base + (7 * L + 4 * (L * L))) (eqAssign L base) := by
  constructor
  · simp only [eqAssign, List.map_flatMap, List.map_map]
    exact nodup_flatMap_map_range fun c _ e he c' _ e' he' h => by
      simp only [Function.comp, eqWire] at h
      omega
  · intro g hg
    obtain ⟨c, hc, hg⟩ := List.mem_flatMap.1 hg
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hg
    rw [List.mem_range] at hc he
    refine ⟨by simp [eqWire], by simp only [eqWire]; omega, fun ctl hctl => ?_⟩
    dsimp only at hctl
    have hctl' : ctl = [] ∨ ctl = [orientWire L base c 0] ∨ ctl = [orientWire L base c 1] := by
      split_ifs at hctl <;> simp at hctl <;> tauto
    rcases hctl' with rfl | rfl | rfl
    · simp
    · refine ⟨fun x hx => ?_, List.nodup_singleton _, by simp⟩
      rw [List.mem_singleton] at hx
      subst hx
      simp only [orientWire]
      omega
    · refine ⟨fun x hx => ?_, List.nodup_singleton _, by simp⟩
      rw [List.mem_singleton] at hx
      subst hx
      simp only [orientWire]
      omega

/-- The assignments of the wires `crossWire` form a block. -/
theorem isBlock_crossAssign :
    IsBlock (base + (7 * L + 4 * (L * L))) (base + (11 * L + 4 * (L * L)))
      (crossAssign L base) := by
  constructor
  · simp only [crossAssign, List.map_flatMap, List.map_map]
    exact nodup_flatMap_flatMap_map_range fun c _ e he e' he' c' _ e₁ he₁ e₁' he₁' h => by
      simp only [Function.comp, crossWire] at h
      omega
  · intro g hg
    obtain ⟨c, hc, hg⟩ := List.mem_flatMap.1 hg
    obtain ⟨e, he, hg⟩ := List.mem_flatMap.1 hg
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 hg
    rw [List.mem_range] at hc he he'
    refine ⟨by simp [crossWire], by simp only [crossWire]; omega, fun ctl hctl => ?_⟩
    rw [List.mem_singleton] at hctl
    subst hctl
    refine ⟨fun x hx => ?_, ?_, by simp⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · simp only [signWire]; omega
      · simp only [eqWire]; omega
    · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true, signWire, eqWire]
      omega

/-- The assignment of the wire `parityWire` forms a block. -/
theorem isBlock_parityAssign (hL : 2 ≤ L) (htok : ∀ τ ≤ L, ∀ a ≤ L, tok τ a < base) :
    IsBlock (base + (11 * L + 4 * (L * L))) (base + flagSize L) (parityAssign L tok base) := by
  constructor
  · simp [parityAssign]
  · intro g hg
    rw [parityAssign, List.mem_singleton] at hg
    subst hg
    refine ⟨by simp [parityWire], by simp only [parityWire, flagSize]; omega, fun ctl hctl => ?_⟩
    obtain ⟨i, hi, hctl⟩ := List.mem_flatMap.1 hctl
    split_ifs at hctl with h
    · rw [List.mem_singleton] at hctl
      subst hctl
      refine ⟨fun x hx => ?_, List.nodup_singleton _, by simp⟩
      rw [List.mem_singleton] at hx
      subst hx
      have := htok 1 (by omega) (2 * i) h
      omega
    · simp at hctl

/-- The assignments of the flags are layered: each reads the token table and wires written by
the assignments before it. -/
theorem isLayered_flagAssign (hL : 2 ≤ L) (htok : ∀ τ ≤ L, ∀ a ≤ L, tok τ a < base)
    (hne : ∀ τ ≤ L, ∀ a ≤ L, ∀ τ' ≤ L, ∀ a' ≤ L, tok τ a = tok τ' a' → τ = τ') :
    IsLayered base (base + flagSize L) (flagAssign L tok base) := by
  unfold flagAssign
  refine ((((((isBlock_validAssign hL htok).isLayered.append
    (isBlock_signAssign htok).isLayered ?_ ?_).append
    (isBlock_letterAssign htok).isLayered ?_ ?_).append
    (isBlock_orientAssign htok hne).isLayered ?_ ?_).append
    isBlock_eqAssign.isLayered ?_ ?_).append
    isBlock_crossAssign.isLayered ?_ ?_).append
    (isBlock_parityAssign hL htok).isLayered ?_ ?_
  all_goals first | omega | (simp only [flagSize]; omega)

/-- The assignments of the flags are those of the seven kinds. -/
theorem mem_flagAssign {g : ℕ × List (List ℕ)} :
    g ∈ flagAssign L tok base ↔ g ∈ validAssign L tok base ∨ g ∈ signAssign L tok base ∨
      g ∈ letterAssign L tok base ∨ g ∈ orientAssign L tok base ∨ g ∈ eqAssign L base ∨
      g ∈ crossAssign L base ∨ g ∈ parityAssign L tok base := by
  simp only [flagAssign, List.mem_append, or_assoc]

end Flags

/-- The controlled negations of the program of the flags have at least one and at most three
wires, all distinct and below the end of the region of the flags, and each writes a wire of that
region. -/
theorem forall_mem_flagOps (hL : 2 ≤ L) (htok : ∀ τ ≤ L, ∀ a ≤ L, tok τ a < base)
    (hne : ∀ τ ≤ L, ∀ a ≤ L, ∀ τ' ≤ L, ∀ a' ≤ L, tok τ a = tok τ' a' → τ = τ') :
    ∀ op ∈ flagOps L tok base, op ≠ [] ∧ op.length ≤ 3 ∧ op.Nodup ∧
      (∀ a ∈ op, a < base + flagSize L) ∧ ∀ c ∈ op.getLast?, base ≤ c := by
  refine (Flags.isLayered_flagAssign hL htok hne).forall_mem_flatMap_assignOps
    fun g hg ctl hctl => ?_
  rcases Flags.mem_flagAssign.1 hg with h | h | h | h | h | h | h
  · exact (((Flags.isBlock_validAssign hL htok).2 g h).2.2 ctl hctl).2
  · exact (((Flags.isBlock_signAssign htok).2 g h).2.2 ctl hctl).2
  · exact (((Flags.isBlock_letterAssign htok).2 g h).2.2 ctl hctl).2
  · exact (((Flags.isBlock_orientAssign htok hne).2 g h).2.2 ctl hctl).2
  · exact ((Flags.isBlock_eqAssign.2 g h).2.2 ctl hctl).2
  · exact ((Flags.isBlock_crossAssign.2 g h).2.2 ctl hctl).2
  · exact (((Flags.isBlock_parityAssign hL htok).2 g h).2.2 ctl hctl).2

/-- The program of the flags changes no wire outside the region of the flags. -/
theorem runOps_flagOps_of_not_mem (hL : 2 ≤ L) (htok : ∀ τ ≤ L, ∀ a ≤ L, tok τ a < base)
    (hne : ∀ τ ≤ L, ∀ a ≤ L, ∀ τ' ≤ L, ∀ a' ≤ L, tok τ a = tok τ' a' → τ = τ')
    (s : ℕ → Bool) {i : ℕ} (hi : i < base ∨ base + flagSize L ≤ i) :
    runOps (flagOps L tok base) s i = s i :=
  runOps_flatMap_assignOps_of_not_mem (Flags.isLayered_flagAssign hL htok hne) s hi

namespace Flags

section Values

variable (hL : 2 ≤ L) (htok : ∀ τ ≤ L, ∀ a ≤ L, tok τ a < base)
  (hne : ∀ τ ≤ L, ∀ a ≤ L, ∀ τ' ≤ L, ∀ a' ≤ L, tok τ a = tok τ' a' → τ = τ')
  {l : List ℕ} {n len : ℕ} {s : ℕ → Bool} (hlen : l.length ≤ L) (hmem : ∀ k ∈ l, k ≤ L)
  (h1 : l[1]? = some n) (h2 : l[2]? = some len)
  (htab : ∀ τ ≤ L, ∀ a ≤ L, s (tok τ a) = decide (l[τ]? = some a))
  (hfresh : ∀ i, base ≤ i → i < base + flagSize L → s i = false)

include hL htok hne htab in
/-- The program of the flags keeps the token table. -/
theorem runOps_flagOps_tok {τ a : ℕ} (hτ : τ ≤ L) (ha : a ≤ L) :
    runOps (flagOps L tok base) s (tok τ a) = decide (l[τ]? = some a) := by
  rw [runOps_flagOps_of_not_mem hL htok hne s (Or.inl (htok τ hτ a ha)), htab τ hτ a ha]

include hL htok hne hfresh in
/-- After the program of the flags, run on a region that held `false`, the target of an
assignment holds the value of its terms on the final values of the wires. -/
theorem runOps_flagOps_eq_termsVal {g : ℕ × List (List ℕ)} (hg : g ∈ flagAssign L tok base) :
    runOps (flagOps L tok base) s g.1 = termsVal g.2 (runOps (flagOps L tok base) s) := by
  have h := isLayered_flagAssign hL htok hne
  rw [flagOps, (runOps_flatMap_assignOps_of_isLayered h s).1 g hg,
    hfresh g.1 (h.2 g hg).1 (h.2 g hg).2.1, Bool.false_xor]

include hL htok hne hmem h2 htab hfresh in
/-- The value of the wire `validWire`: whether the third number of the list is greater than
`j`. -/
theorem runOps_flagOps_validWire {j : ℕ} (hj : j < L) :
    runOps (flagOps L tok base) s (validWire base j) = decide (j < len) := by
  have hg : (validWire base j,
      (List.range (L + 1)).flatMap fun a => if j < a then [[tok 2 a]] else []) ∈
      flagAssign L tok base :=
    mem_flagAssign.2 (Or.inl (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))
  have hlenL : len ≤ L := hmem len (List.mem_of_getElem? h2)
  have hall : ∀ a, [tok 2 a].all (runOps (flagOps L tok base) s) =
      runOps (flagOps L tok base) s (tok 2 a) := fun a => by simp
  rw [runOps_flagOps_eq_termsVal hL htok hne hfresh hg]
  dsimp only
  rw [termsVal_flatMap_range_ite (L + 1) (fun a => j < a) (fun a => [tok 2 a]) _ len]
  · rw [hall, runOps_flagOps_tok hL htok hne htab hL hlenL, h2]
    simp only [decide_true, and_true]
    exact decide_eq_decide.2 ⟨fun h => h.2, fun h => ⟨Nat.lt_succ_of_le hlenL, h⟩⟩
  · intro k hk _ hf
    rw [hall, runOps_flagOps_tok hL htok hne htab hL (Nat.le_of_lt_succ hk), h2] at hf
    simpa using (of_decide_eq_true hf).symm

include hL htok hne hlen hmem h2 htab hfresh in
/-- The value of the wire `signWire`: whether the third number of the list is greater than `c`
and the number at the place `4 + 2 * c` is `e`. -/
theorem runOps_flagOps_signWire {c e : ℕ} (hc : c < L) (he : e < 2) :
    runOps (flagOps L tok base) s (signWire L base c e) =
      decide (c < len ∧ l[4 + 2 * c]? = some e) := by
  have hg : (signWire L base c e,
      if 4 + 2 * c ≤ L then [[validWire base c, tok (4 + 2 * c) e]] else []) ∈
      flagAssign L tok base :=
    mem_flagAssign.2 (Or.inr (Or.inl (List.mem_flatMap.2 ⟨c, List.mem_range.2 hc,
      List.mem_map.2 ⟨e, List.mem_range.2 he, rfl⟩⟩)))
  rw [runOps_flagOps_eq_termsVal hL htok hne hfresh hg]
  dsimp only
  split_ifs with h
  · simp only [termsVal_cons, termsVal_nil, List.all_cons, List.all_nil, Bool.and_true,
      Bool.xor_false]
    rw [runOps_flagOps_validWire hL htok hne hmem h2 htab hfresh hc,
      runOps_flagOps_tok hL htok hne htab h (by omega), Bool.decide_and]
  · have : l[4 + 2 * c]? = none := List.getElem?_eq_none (by omega)
    simp [this]

include hL htok hne hlen hmem h2 htab hfresh in
/-- The value of the wire `letterWire`: whether the third number of the list is greater than
`j`, the number at the place `4 + 2 * j` is `e` and the number at the place `3 + 2 * j` is
`a`. -/
theorem runOps_flagOps_letterWire {j a e : ℕ} (hj : j < L) (ha : a < 2 * L) (he : e < 2) :
    runOps (flagOps L tok base) s (letterWire L base j a e) =
      decide (j < len ∧ l[4 + 2 * j]? = some e ∧ l[3 + 2 * j]? = some a) := by
  have hg : (letterWire L base j a e,
      if a ≤ L ∧ 4 + 2 * j ≤ L then [[signWire L base j e, tok (3 + 2 * j) a]] else []) ∈
      flagAssign L tok base :=
    mem_flagAssign.2 (Or.inr (Or.inr (Or.inl (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj,
      List.mem_flatMap.2 ⟨a, List.mem_range.2 ha,
        List.mem_map.2 ⟨e, List.mem_range.2 he, rfl⟩⟩⟩))))
  rw [runOps_flagOps_eq_termsVal hL htok hne hfresh hg]
  dsimp only
  split_ifs with h
  · simp only [termsVal_cons, termsVal_nil, List.all_cons, List.all_nil, Bool.and_true,
      Bool.xor_false]
    rw [runOps_flagOps_signWire hL htok hne hlen hmem h2 htab hfresh hj he,
      runOps_flagOps_tok hL htok hne htab (by omega) h.1, ← Bool.decide_and]
    exact decide_eq_decide.2 and_assoc
  · rw [termsVal_nil]
    symm
    rw [decide_eq_false_iff_not]
    rintro ⟨-, h4, h3⟩
    have h5 : 4 + 2 * j < l.length := (List.getElem?_eq_some_iff.1 h4).1
    exact h ⟨hmem a (List.mem_of_getElem? h3), by omega⟩

include hL htok hne hlen hmem h2 htab hfresh in
/-- The value of the wire `orientWire`: whether the number at the place `3 + 2 * m + 2 * c + e`
of the list is `1`, where `m` is the third number of the list. -/
theorem runOps_flagOps_orientWire {c e : ℕ} (hc : c < L) (he : e < 2) :
    runOps (flagOps L tok base) s (orientWire L base c e) =
      decide (l[3 + 2 * len + 2 * c + e]? = some 1) := by
  have hg : (orientWire L base c e, (List.range (L + 1)).flatMap fun m =>
      if 3 + 2 * m + 2 * c + e ≤ L then [[tok 2 m, tok (3 + 2 * m + 2 * c + e) 1]] else []) ∈
      flagAssign L tok base :=
    mem_flagAssign.2 (Or.inr (Or.inr (Or.inr (Or.inl (List.mem_flatMap.2
      ⟨c, List.mem_range.2 hc, List.mem_map.2 ⟨e, List.mem_range.2 he, rfl⟩⟩)))))
  have hlenL : len ≤ L := hmem len (List.mem_of_getElem? h2)
  have hall : ∀ m, [tok 2 m, tok (3 + 2 * m + 2 * c + e) 1].all (runOps (flagOps L tok base) s) =
      (runOps (flagOps L tok base) s (tok 2 m) &&
        runOps (flagOps L tok base) s (tok (3 + 2 * m + 2 * c + e) 1)) := fun m => by simp
  rw [runOps_flagOps_eq_termsVal hL htok hne hfresh hg]
  dsimp only
  rw [termsVal_flatMap_range_ite (L + 1) (fun m => 3 + 2 * m + 2 * c + e ≤ L)
    (fun m => [tok 2 m, tok (3 + 2 * m + 2 * c + e) 1]) _ len]
  · by_cases h : 3 + 2 * len + 2 * c + e ≤ L
    · rw [hall, runOps_flagOps_tok hL htok hne htab hL hlenL,
        runOps_flagOps_tok hL htok hne htab h (by omega), h2]
      simp only [decide_true, Bool.true_and, decide_eq_true_eq]
      exact decide_eq_decide.2 ⟨fun h' => h'.2.2, fun h' => ⟨Nat.lt_succ_of_le hlenL, h, h'⟩⟩
    · have : l[3 + 2 * len + 2 * c + e]? = none := List.getElem?_eq_none (by omega)
      simp [this, h]
  · intro k hk _ hf
    rw [hall, Bool.and_eq_true, runOps_flagOps_tok hL htok hne htab hL (Nat.le_of_lt_succ hk),
      h2] at hf
    simpa using (of_decide_eq_true hf.1).symm

include hL htok hne hfresh in
/-- The value of the wire `eqWire`: the sum modulo two of the two wires `orientWire` of the
crossing, negated for `e = 1`. -/
theorem runOps_flagOps_eqWire {c e : ℕ} (hc : c < L) (he : e < 2) :
    runOps (flagOps L tok base) s (eqWire L base c e) =
      xor (decide (e = 1)) (xor (runOps (flagOps L tok base) s (orientWire L base c 0))
        (runOps (flagOps L tok base) s (orientWire L base c 1))) := by
  have hg : (eqWire L base c e,
      (if e = 1 then [[]] else []) ++ [[orientWire L base c 0], [orientWire L base c 1]]) ∈
      flagAssign L tok base :=
    mem_flagAssign.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (List.mem_flatMap.2
      ⟨c, List.mem_range.2 hc, List.mem_map.2 ⟨e, List.mem_range.2 he, rfl⟩⟩))))))
  rw [runOps_flagOps_eq_termsVal hL htok hne hfresh hg]
  dsimp only
  split_ifs with h <;> simp [h]

include hL htok hne hfresh in
/-- The value of the wire `crossWire`: the conjunction of a wire `signWire` and a wire
`eqWire`. -/
theorem runOps_flagOps_crossWire {c e e' : ℕ} (hc : c < L) (he : e < 2) (he' : e' < 2) :
    runOps (flagOps L tok base) s (crossWire L base c e e') =
      (runOps (flagOps L tok base) s (signWire L base c e) &&
        runOps (flagOps L tok base) s (eqWire L base c e')) := by
  have hg : (crossWire L base c e e', [[signWire L base c e, eqWire L base c e']]) ∈
      flagAssign L tok base :=
    mem_flagAssign.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (List.mem_flatMap.2
      ⟨c, List.mem_range.2 hc, List.mem_flatMap.2 ⟨e, List.mem_range.2 he,
        List.mem_map.2 ⟨e', List.mem_range.2 he', rfl⟩⟩⟩)))))))
  rw [runOps_flagOps_eq_termsVal hL htok hne hfresh hg]
  simp

include hL htok hne hmem h1 htab hfresh in
/-- The value of the wire `parityWire`: whether the second number of the list is even. -/
theorem runOps_flagOps_parityWire :
    runOps (flagOps L tok base) s (parityWire L base) = decide (n % 2 = 0) := by
  have hg : (parityWire L base,
      (List.range (L + 1)).flatMap fun i => if 2 * i ≤ L then [[tok 1 (2 * i)]] else []) ∈
      flagAssign L tok base :=
    mem_flagAssign.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr List.mem_cons_self))))))
  have hnL : n ≤ L := hmem n (List.mem_of_getElem? h1)
  have hall : ∀ i, [tok 1 (2 * i)].all (runOps (flagOps L tok base) s) =
      runOps (flagOps L tok base) s (tok 1 (2 * i)) := fun i => by simp
  rw [runOps_flagOps_eq_termsVal hL htok hne hfresh hg]
  dsimp only
  rw [termsVal_flatMap_range_ite (L + 1) (fun i => 2 * i ≤ L) (fun i => [tok 1 (2 * i)]) _
    (n / 2)]
  · rw [hall, runOps_flagOps_tok hL htok hne htab (by omega) (by omega), h1]
    simp only [Option.some.injEq, decide_eq_true_eq]
    exact decide_eq_decide.2 ⟨fun h => by omega, fun h => ⟨by omega, by omega, by omega⟩⟩
  · intro k _ hk hf
    rw [hall, runOps_flagOps_tok hL htok hne htab (by omega) hk, h1] at hf
    have := of_decide_eq_true hf
    simp only [Option.some.injEq] at this
    omega

end Values

end Flags

end Program

/-- The length of the unary code of a list of numbers: their sum plus the length of the list. -/
theorem wordCode.length_unaryCode (l : List ℕ) :
    (wordCode.unaryCode l).length = l.sum + l.length := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    simp only [wordCode.unaryCode, List.flatMap_cons, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil, List.sum_cons] at ih ⊢
    omega

/-- The numbers that the code of an instance writes in unary: the accuracy, the half of the
number of strands, the number of letters, two numbers for each letter and the numbers of the
orientation. -/
def instanceNumbers (n : ℕ) (w : List (Fin (2 * n - 1) × Bool))
    (o : (Braid.platClosure n w).Orientation) (N : ℕ) : List ℕ :=
  N :: n :: w.length :: (wordCode.wordNumbers w ++ instanceCode.orientationNumbers o)

/-- The code of an instance is the unary code of its numbers. -/
theorem instanceCode_eq_unaryCode (n : ℕ) (w : List (Fin (2 * n - 1) × Bool))
    (o : (Braid.platClosure n w).Orientation) (N : ℕ) :
    instanceCode n w o N = wordCode.unaryCode (instanceNumbers n w o N) := by
  simp [instanceCode, wordCode, instanceNumbers, wordCode.unaryCode]

/-- The second number of an instance is the half of the number of strands. -/
theorem instanceNumbers_getElem?_one (n : ℕ) (w : List (Fin (2 * n - 1) × Bool))
    (o : (Braid.platClosure n w).Orientation) (N : ℕ) :
    (instanceNumbers n w o N)[1]? = some n :=
  rfl

/-- The third number of an instance is the number of letters of the word. -/
theorem instanceNumbers_getElem?_two (n : ℕ) (w : List (Fin (2 * n - 1) × Bool))
    (o : (Braid.platClosure n w).Orientation) (N : ℕ) :
    (instanceNumbers n w o N)[2]? = some w.length :=
  rfl

/-- The numbers of the letter `j` of an instance: the index of its generator at the place
`3 + 2 * j` and its sign at the place `4 + 2 * j`. -/
theorem instanceNumbers_getElem?_letter (n : ℕ) (w : List (Fin (2 * n - 1) × Bool))
    (o : (Braid.platClosure n w).Orientation) (N : ℕ) {j : ℕ} (hj : j < w.length) :
    (instanceNumbers n w o N)[3 + 2 * j]? = some (w[j]).1.val ∧
      (instanceNumbers n w o N)[4 + 2 * j]? = some (w[j]).2.toNat := by
  have hlen : (wordCode.wordNumbers w).length = 2 * w.length := by
    simp only [wordCode.wordNumbers, List.length_flatMap, List.length_cons, List.length_nil,
      List.map_const', List.sum_replicate, smul_eq_mul]
    omega
  have h := List.getElem?_flatMap_pair (fun x : Fin (2 * n - 1) × Bool => x.1.val)
    (fun x => x.2.toNat) w j
  rw [List.getElem?_eq_getElem hj] at h
  have e1 : 3 + 2 * j = 2 * j + 1 + 1 + 1 := by ring
  have e2 : 4 + 2 * j = 2 * j + 1 + 1 + 1 + 1 := by ring
  rw [e1, e2]
  simp only [instanceNumbers, List.getElem?_cons_succ]
  rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
  exact h

/-- The numbers of the crossing `c` of an instance: the two directions of the orientation at the
ends `0` and `1` of the crossing, at the places `3 + 2 * w.length + 2 * c` and the next. -/
theorem instanceNumbers_getElem?_crossing (n : ℕ) (w : List (Fin (2 * n - 1) × Bool))
    (o : (Braid.platClosure n w).Orientation) (N : ℕ) {c : ℕ} (hc : c < w.length) :
    (instanceNumbers n w o N)[3 + 2 * w.length + 2 * c + 0]? = some (o.out (⟨c, hc⟩, 0)).toNat ∧
      (instanceNumbers n w o N)[3 + 2 * w.length + 2 * c + 1]? =
        some (o.out (⟨c, hc⟩, 1)).toNat := by
  have hlen : (wordCode.wordNumbers w).length = 2 * w.length := by
    simp only [wordCode.wordNumbers, List.length_flatMap, List.length_cons, List.length_nil,
      List.map_const', List.sum_replicate, smul_eq_mul]
    omega
  have hnum : (Braid.platClosure n w).numCrossings = w.length := rfl
  have hB : ((List.finRange (Braid.platClosure n w).numCrossings).flatMap
      fun c => [(o.out (c, 0)).toNat, (o.out (c, 1)).toNat]).length = 2 * w.length := by
    simp only [List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
      List.length_finRange, List.sum_replicate, smul_eq_mul, hnum]
    omega
  have key : ∀ k, k < 2 * w.length → (instanceNumbers n w o N)[3 + 2 * w.length + k]? =
      ((List.finRange (Braid.platClosure n w).numCrossings).flatMap
        fun c => [(o.out (c, 0)).toNat, (o.out (c, 1)).toNat])[k]? := by
    intro k hk
    have e : 3 + 2 * w.length + k = (wordCode.wordNumbers w).length + k + 1 + 1 + 1 := by
      omega
    rw [e]
    simp only [instanceNumbers, List.getElem?_cons_succ]
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      instanceCode.orientationNumbers, List.getElem?_append_left (by omega)]
  have hc' : c < (List.finRange (Braid.platClosure n w).numCrossings).length := by
    rw [List.length_finRange]
    exact hc
  have h := List.getElem?_flatMap_pair
    (fun c : Fin (Braid.platClosure n w).numCrossings => (o.out (c, 0)).toNat)
    (fun c => (o.out (c, 1)).toNat) (List.finRange (Braid.platClosure n w).numCrossings) c
  rw [List.getElem?_eq_getElem hc', List.getElem_finRange] at h
  rw [Nat.add_zero, Nat.add_assoc (3 + 2 * w.length), key _ (by omega), key _ (by omega)]
  exact h

/-- The length `L` of the code of an instance is at least two, and it bounds the number of the
numbers of the instance and each of them. -/
theorem instanceNumbers_le {n : ℕ} {w : List (Fin (2 * n - 1) × Bool)}
    {o : (Braid.platClosure n w).Orientation} {N L : ℕ}
    (hx : (instanceCode n w o N).length = L) :
    2 ≤ L ∧ (instanceNumbers n w o N).length ≤ L ∧ ∀ k ∈ instanceNumbers n w o N, k ≤ L := by
  rw [instanceCode_eq_unaryCode, wordCode.length_unaryCode] at hx
  have h3 : 3 ≤ (instanceNumbers n w o N).length := by
    simp [instanceNumbers]
  refine ⟨by omega, by omega, fun k hk => ?_⟩
  have := List.le_sum_of_mem hk
  omega

/-- The wire of the flag that tells whether the word has more than `j` letters and its letter
`j` is the generator `a`, for `b = true`, or its inverse, for `b = false`. -/
def letterFlag (L base j a : ℕ) (b : Bool) : ℕ :=
  Flags.letterWire L base j a b.toNat

/-- The wire of the flag that tells whether the word has more than `c` letters, its letter `c`
is a generator, for `b = true`, or an inverse, for `b = false`, and the two directions of the
orientation at the ends `0` and `1` of the crossing `c` agree, for `q = true`, or differ, for
`q = false`. -/
def crossFlag (L base c : ℕ) (b q : Bool) : ℕ :=
  Flags.crossWire L base c b.toNat q.toNat

/-- The wire of the flag that tells whether the half of the number of strands is even. -/
def parityFlag (L base : ℕ) : ℕ :=
  Flags.parityWire L base

/-- The letter flags lie in the region of the flags. -/
theorem letterFlag_mem {L j a : ℕ} (base : ℕ) (hj : j < L) (ha : a < 2 * L) (b : Bool) :
    base ≤ letterFlag L base j a b ∧ letterFlag L base j a b < base + flagSize L := by
  have h1 : j * (2 * L) + a < L * (2 * L) := Flags.mul_add_lt hj ha
  have h2 : L * (2 * L) = 2 * (L * L) := by ring
  have h3 := Bool.toNat_lt b
  simp only [letterFlag, Flags.letterWire, flagSize]
  omega

/-- The crossing flags lie in the region of the flags. -/
theorem crossFlag_mem {L c : ℕ} (base : ℕ) (hc : c < L) (b q : Bool) :
    base ≤ crossFlag L base c b q ∧ crossFlag L base c b q < base + flagSize L := by
  have h3 := Bool.toNat_lt b
  have h4 := Bool.toNat_lt q
  simp only [crossFlag, Flags.crossWire, flagSize]
  omega

/-- The parity flag lies in the region of the flags. -/
theorem parityFlag_mem (L base : ℕ) :
    base ≤ parityFlag L base ∧ parityFlag L base < base + flagSize L := by
  simp only [parityFlag, Flags.parityWire, flagSize]
  omega

section Instance

variable {L base : ℕ} {tok : ℕ → ℕ → ℕ} {n : ℕ} {w : List (Fin (2 * n - 1) × Bool)}
  {o : (Braid.platClosure n w).Orientation} {N : ℕ} {s : ℕ → Bool}
  (hx : (instanceCode n w o N).length = L) (htok : ∀ τ ≤ L, ∀ a ≤ L, tok τ a < base)
  (hne : ∀ τ ≤ L, ∀ a ≤ L, ∀ τ' ≤ L, ∀ a' ≤ L, tok τ a = tok τ' a' → τ = τ')
  (htab : ∀ τ ≤ L, ∀ a ≤ L,
    s (tok τ a) = decide ((instanceNumbers n w o N)[τ]? = some a))
  (hfresh : ∀ i, base ≤ i → i < base + flagSize L → s i = false)

include hx htok hne htab hfresh in
/-- The letter flags of an instance. If the wires `tok τ a`, below `base`, hold the token table
of the numbers of the instance (whether the number at the place `τ` is `a`) and the region of
the flags holds `false`, then after the program of the flags the letter flag of `j`, `a`, `b`
tells whether the word has a letter at the place `j` and this letter is the generator `a` with
the sign `b`. -/
theorem runOps_flagOps_letterFlag {j a : ℕ} (hj : j < L) (ha : a < 2 * L) (b : Bool) :
    runOps (flagOps L tok base) s (letterFlag L base j a b) =
      decide (∃ h : j < w.length, (w[j]).1.val = a ∧ (w[j]).2 = b) := by
  obtain ⟨hL, hlen, hmem⟩ := instanceNumbers_le hx
  rw [letterFlag, Flags.runOps_flagOps_letterWire hL htok hne hlen hmem
    (instanceNumbers_getElem?_two n w o N) htab hfresh hj ha (Bool.toNat_lt b)]
  by_cases h : j < w.length
  · obtain ⟨h3, h4⟩ := instanceNumbers_getElem?_letter n w o N h
    rw [h3, h4]
    refine decide_eq_decide.2 ⟨fun h' => ⟨h, ?_, ?_⟩, fun ⟨_, h1, h2⟩ => ⟨h, ?_, ?_⟩⟩
    · simpa using h'.2.2
    · have := h'.2.1
      simp only [Option.some.injEq] at this
      revert this
      cases (w[j]).2 <;> cases b <;> simp
    · rw [h2]
    · rw [h1]
  · exact decide_eq_decide.2 ⟨fun h' => absurd h'.1 h, fun ⟨h', _⟩ => absurd h' h⟩

include hx htok hne htab hfresh in
/-- The crossing flags of an instance. Under the hypotheses of `runOps_flagOps_letterFlag`, after
the program of the flags the crossing flag of `c`, `b`, `q` tells whether the word has a letter
at the place `c`, this letter has the sign `b`, and the two directions of the orientation at the
ends `0` and `1` of its crossing agree, for `q = true`, or differ, for `q = false`. -/
theorem runOps_flagOps_crossFlag {c : ℕ} (hc : c < L) (b q : Bool) :
    runOps (flagOps L tok base) s (crossFlag L base c b q) =
      decide (∃ h : c < w.length,
        (w[c]).2 = b ∧ (o.out (⟨c, h⟩, 0) == o.out (⟨c, h⟩, 1)) = q) := by
  obtain ⟨hL, hlen, hmem⟩ := instanceNumbers_le hx
  have h2 := instanceNumbers_getElem?_two n w o N
  rw [crossFlag, Flags.runOps_flagOps_crossWire hL htok hne hfresh hc (Bool.toNat_lt b)
      (Bool.toNat_lt q),
    Flags.runOps_flagOps_signWire hL htok hne hlen hmem h2 htab hfresh hc (Bool.toNat_lt b),
    Flags.runOps_flagOps_eqWire hL htok hne hfresh hc (Bool.toNat_lt q),
    Flags.runOps_flagOps_orientWire hL htok hne hlen hmem h2 htab hfresh hc (by omega),
    Flags.runOps_flagOps_orientWire hL htok hne hlen hmem h2 htab hfresh hc (by omega)]
  by_cases h : c < w.length
  · obtain ⟨-, h4⟩ := instanceNumbers_getElem?_letter n w o N h
    obtain ⟨h5, h6⟩ := instanceNumbers_getElem?_crossing n w o N h
    rw [h4, h5, h6]
    have hex : (∃ h : c < w.length,
        (w[c]).2 = b ∧ (o.out (⟨c, h⟩, 0) == o.out (⟨c, h⟩, 1)) = q) ↔
        ((w[c]).2 = b ∧ (o.out (⟨c, h⟩, 0) == o.out (⟨c, h⟩, 1)) = q) :=
      ⟨fun ⟨_, h'⟩ => h', fun h' => ⟨h, h'⟩⟩
    simp only [hex]
    generalize o.out (⟨c, h⟩, 0) = o0
    generalize o.out (⟨c, h⟩, 1) = o1
    generalize (w[c]).2 = x
    cases x <;> cases b <;> cases q <;> cases o0 <;> cases o1 <;> simp [h]
  · have hex : ¬∃ h : c < w.length,
        (w[c]).2 = b ∧ (o.out (⟨c, h⟩, 0) == o.out (⟨c, h⟩, 1)) = q := fun ⟨h', _⟩ => h h'
    simp [h]

include hx htok hne htab hfresh in
/-- The parity flag of an instance. Under the hypotheses of `runOps_flagOps_letterFlag`, after
the program of the flags the parity flag tells whether the half `n` of the number of strands is
even. -/
theorem runOps_flagOps_parityFlag :
    runOps (flagOps L tok base) s (parityFlag L base) = decide (n % 2 = 0) := by
  obtain ⟨hL, -, hmem⟩ := instanceNumbers_le hx
  exact Flags.runOps_flagOps_parityWire hL htok hne hmem (instanceNumbers_getElem?_one n w o N)
    htab hfresh

end Instance

end JonesApproximation
