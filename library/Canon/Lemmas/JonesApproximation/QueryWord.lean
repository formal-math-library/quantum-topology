import Canon.Lemmas.JonesApproximation.Locality
import Canon.Quantum.Circuit

/-!
# The braid word that encodes a quantum circuit, with letters written as numbers

A quantum circuit is turned into a braid word block by block: each step `(i, p)` of the circuit
has a block word `bw i`, a braid word on the strands of a few qubits, which is moved to the
strands of the qubits `p, p + 1, …`, four strands for each qubit. The words are handled here with
their letters written as natural numbers, a letter being the index of a generator and a sign, so
that the same definitions serve the mathematics and the machine that writes the word down.

* `JonesApproximation.natWord`: the letters of a braid word as numbers.
* `JonesApproximation.shiftNat`, `JonesApproximation.invNat`: the shift of a word and the
  inverse word, on letters written as numbers.
* `JonesApproximation.stepsWordNat`: the word of a list of steps, the word of the first step
  standing last, as the matrix of a word is the product of the matrices of its letters in order.
* `JonesApproximation.queryWordNat`: the word `P⁻¹ L P` for the word `P` of a list of steps and a
  further word `L`.
* `JonesApproximation.inputSteps`: the steps that apply one gate to every position where a
  string of bits has the bit `true`.
* `JonesApproximation.reductionSteps`: these steps followed by the steps of a circuit that fit
  into a register of a given size.
-/

namespace JonesApproximation

open JonesRep

/-- The letters of a braid word as numbers: the letter `(i, b)` becomes the pair of the number
`i` and the sign `b`. -/
def natWord {n : ℕ} (w : List (Fin n × Bool)) : List (ℕ × Bool) :=
  w.map fun a => ((a.1 : ℕ), a.2)

/-- The numbers of a concatenation of words. -/
theorem natWord_append {n : ℕ} (w w' : List (Fin n × Bool)) :
    natWord (w ++ w') = natWord w ++ natWord w' :=
  List.map_append

/-- A word is determined by the numbers of its letters. -/
theorem natWord_injective {n : ℕ} : Function.Injective (natWord (n := n)) := by
  refine List.map_injective_iff.mpr fun a b h => ?_
  have h₁ : (a.1 : ℕ) = b.1 := (Prod.mk.inj h).1
  have h₂ : a.2 = b.2 := (Prod.mk.inj h).2
  exact Prod.ext (Fin.ext h₁) h₂

/-- A word with letters written as numbers, moved by `s` strands: every index grows by `s`. -/
def shiftNat (s : ℕ) (w : List (ℕ × Bool)) : List (ℕ × Bool) :=
  w.map fun a => (s + a.1, a.2)

/-- The inverse of a word with letters written as numbers: the letters in the opposite order,
each with the opposite sign. -/
def invNat (w : List (ℕ × Bool)) : List (ℕ × Bool) :=
  (w.map fun a => (a.1, !a.2)).reverse

/-- The numbers of a shifted word are the shifted numbers of the word. -/
theorem natWord_shiftWord {N m s : ℕ} (hsm : s + m ≤ N) (w : List (Fin (m - 1) × Bool)) :
    natWord (shiftWord hsm w) = shiftNat s (natWord w) := by
  simp [natWord, shiftNat, shiftWord, Function.comp_def]

/-- The numbers of the inverse word are the inverse of the numbers of the word. -/
theorem natWord_invRev {n : ℕ} (w : List (Fin n × Bool)) :
    natWord (FreeGroup.invRev w) = invNat (natWord w) := by
  simp [natWord, invNat, FreeGroup.invRev, Function.comp_def]

/-- The word of a list of steps of a circuit, with letters written as numbers: for each step
`(i, p)` the block word `bw i` moved by `4 p` strands, the word of the first step standing
last. -/
def stepsWordNat {ι : Type*} (bw : ι → List (ℕ × Bool)) (c : List (ι × ℕ)) : List (ℕ × Bool) :=
  c.reverse.flatMap fun s => shiftNat (4 * s.2) (bw s.1)

/-- The word of a list of steps, step by step: the word of the first step stands last. -/
theorem stepsWordNat_cons {ι : Type*} (bw : ι → List (ℕ × Bool)) (s : ι × ℕ)
    (c : List (ι × ℕ)) :
    stepsWordNat bw (s :: c) = stepsWordNat bw c ++ shiftNat (4 * s.2) (bw s.1) := by
  simp [stepsWordNat]

/-- The word `P⁻¹ L P`, with letters written as numbers, for the word `P` of a list of steps of
a circuit and a further word `L`. -/
def queryWordNat {ι : Type*} (bw : ι → List (ℕ × Bool)) (lw : List (ℕ × Bool))
    (c : List (ι × ℕ)) : List (ℕ × Bool) :=
  invNat (stepsWordNat bw c) ++ (lw ++ stepsWordNat bw c)

/-- The steps that apply the gate `g` at the positions `p, p + 1, …` where the string `x` has
the bit `true`, in the order of the positions. -/
def inputStepsFrom {ι : Type*} (g : ι) : ℕ → List Bool → List (ι × ℕ)
  | _, [] => []
  | p, b :: x => if b then (g, p) :: inputStepsFrom g (p + 1) x else inputStepsFrom g (p + 1) x

/-- The steps that apply the gate `g` at every position where the string `x` has the bit
`true`, in the order of the positions. -/
def inputSteps {ι : Type*} (g : ι) (x : List Bool) : List (ι × ℕ) :=
  inputStepsFrom g 0 x

/-- The positions of the steps of `inputStepsFrom g p x` lie from `p` on and before
`p + x.length`. -/
theorem le_and_lt_of_mem_inputStepsFrom {ι : Type*} (g : ι) {p : ℕ} {x : List Bool} {s : ι × ℕ}
    (hs : s ∈ inputStepsFrom g p x) : s.1 = g ∧ p ≤ s.2 ∧ s.2 < p + x.length := by
  induction x generalizing p with
  | nil => simp [inputStepsFrom] at hs
  | cons b x ih =>
    rw [inputStepsFrom] at hs
    have key : s = (g, p) ∨ s ∈ inputStepsFrom g (p + 1) x := by
      cases b with
      | false => exact Or.inr (by simpa using hs)
      | true => simpa using hs
    rcases key with rfl | h
    · exact ⟨rfl, le_rfl, by simp⟩
    · obtain ⟨h₁, h₂, h₃⟩ := ih h
      exact ⟨h₁, by omega, by rw [List.length_cons]; omega⟩

/-- The number of steps of `inputStepsFrom g p x` is at most the length of `x`. -/
theorem length_inputStepsFrom_le {ι : Type*} (g : ι) (p : ℕ) (x : List Bool) :
    (inputStepsFrom g p x).length ≤ x.length := by
  induction x generalizing p with
  | nil => simp [inputStepsFrom]
  | cons b x ih =>
    rw [inputStepsFrom]
    have := ih (p + 1)
    cases b with
    | false => simp only [Bool.false_eq_true, if_false, List.length_cons]; omega
    | true => simp only [if_true, List.length_cons]; omega

/-- The steps of the reduction for a circuit `c` over the gates `G i`, `i < K`, on `q` qubits
and an input string `x`: the steps that apply a further gate, of index `K`, at the positions
where `x` has the bit `true`, followed by the steps of `c` whose gate fits into `q` qubits. -/
def reductionSteps {K : ℕ} (G : Fin K → Quantum.Gate) (q : ℕ) (c : List (Fin K × ℕ))
    (x : List Bool) : List (Fin (K + 1) × ℕ) :=
  inputSteps (Fin.last K) x ++
    (c.filter fun s => decide (s.2 + (G s.1).1 ≤ q)).map fun s => (s.1.castSucc, s.2)

end JonesApproximation
