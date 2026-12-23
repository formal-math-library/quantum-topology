import Canon.Lemmas.JonesApproximation.Circuit.Flags
import Canon.Lemmas.JonesApproximation.Circuit.Tokenizer

/-!
# The parser of an instance of the Jones approximation problems

The parser is the reversible program that a circuit for the Jones polynomial of a plat closure
runs first: the tokenizer (`JonesApproximation.tokOps`), which turns the code of the instance on
the first wires into the token table of its numbers, followed by the program of the flags
(`JonesApproximation.flagOps`), which reads the table.

* `JonesApproximation.parseOps L base`, `JonesApproximation.parseSize L`: the program, for codes
  of length `L`, and the number of its own wires, which start at `base`; the flags are the wires
  `letterFlag`, `crossFlag` and `parityFlag` of the region that starts at `base + tokSize L`.
* `JonesApproximation.runOps_parseOps`: on the code of an instance, the parser changes no wire
  outside its own and leaves the flags of the instance: its letters, the signs of its crossings
  and the parity of the half of its number of strands.
* `JonesApproximation.forall_mem_parseOps`: the controlled negations of the parser have at most
  three wires, all distinct, and negate wires of the parser only.
-/

namespace JonesApproximation

open Quantum.Wire

/-- The parser for codes of length `L` on the first `L` wires, with its own wires from `base`
on: the tokenizer, and then the program of the flags on the wires after those of the
tokenizer. -/
def parseOps (L base : ℕ) : List (List ℕ) :=
  tokOps L base ++ flagOps L (tokWire L base) (base + tokSize L)

/-- The number of wires of the parser for codes of length `L`: those of the tokenizer and those
of the flags. -/
def parseSize (L : ℕ) : ℕ :=
  tokSize L + flagSize L

/-- Two wires of the token table with columns at most `L` are equal only if their rows and
their columns are. -/
theorem tokWire_inj {L base τ a τ' a' : ℕ} (ha : a ≤ L) (ha' : a' ≤ L)
    (h : tokWire L base τ a = tokWire L base τ' a') : τ = τ' ∧ a = a' := by
  simp only [tokWire] at h
  exact Flags.mul_add_inj (m := L + 1) (by omega) (by omega) (by omega)

/-- The controlled negations of the parser have at least one and at most three wires, all
distinct and among the first `n` wires when the wires of the parser are, and each negates a
wire of the parser. -/
theorem forall_mem_parseOps {L base n : ℕ} (hL : 2 ≤ L) (hbase : L ≤ base)
    (hn : base + parseSize L ≤ n) :
    ∀ op ∈ parseOps L base, op ≠ [] ∧ op.length ≤ 3 ∧ op.Nodup ∧ (∀ i ∈ op, i < n) ∧
      ∀ c ∈ op.getLast?, base ≤ c ∧ c < base + parseSize L := by
  intro op hop
  simp only [parseSize] at hn ⊢
  rcases List.mem_append.1 hop with h | h
  · obtain ⟨h1, h2, h3, h4⟩ := tokOps_valid hbase (n := n) (by omega) op h
    refine ⟨h1, h2, h3, h4, fun c hc => ?_⟩
    have := tokOps_getLast op h c hc
    omega
  · obtain ⟨h1, h2, h3, h4, h5⟩ := forall_mem_flagOps hL
      (fun τ hτ a ha => (tokWire_lt base hτ ha).2)
      (fun τ _ a ha τ' _ a' ha' e => (tokWire_inj ha ha' e).1) op h
    refine ⟨h1, h2, h3, fun i hi => ?_, fun c hc => ?_⟩
    · have := h4 i hi
      omega
    · have h6 := h5 c hc
      have h7 : c ∈ op := List.mem_of_getLast? hc
      have := h4 c h7
      omega

/-- **The parser.** Let the first `L` wires hold the code, of length `L`, of an instance made of
a braid word `w` on `2n` strands, an orientation `o` of its plat closure and a number `N`, and
let the wires of the parser, the `parseSize L` wires from `base ≥ L` on, hold `false`. Then the
parser changes no other wire, and it leaves on the flags, the wires of the region that starts at
`base + tokSize L`:

* on the letter flag of `j < L`, `a < 2 * L` and `b`, whether the word has a letter at the place
  `j` and this letter is the generator `a` with the sign `b`;
* on the crossing flag of `c < L`, `b` and `q`, whether the word has a letter at the place `c`
  with the sign `b` and the directions of the orientation at the ends `0` and `1` of its
  crossing agree, for `q = true`, or differ, for `q = false`;
* on the parity flag, whether `n` is even. -/
theorem runOps_parseOps {n : ℕ} {w : List (Fin (2 * n - 1) × Bool)}
    {o : (Braid.platClosure n w).Orientation} {N L base : ℕ}
    (hx : (instanceCode n w o N).length = L) (hbase : L ≤ base) {s : ℕ → Bool}
    (hs : ∀ i < L, s i = (instanceCode n w o N).getD i false)
    (h0 : ∀ i, base ≤ i → i < base + parseSize L → s i = false) :
    (∀ i, i < base ∨ base + parseSize L ≤ i → runOps (parseOps L base) s i = s i) ∧
      (∀ j < L, ∀ a < 2 * L, ∀ b : Bool,
        runOps (parseOps L base) s (letterFlag L (base + tokSize L) j a b) =
          decide (∃ h : j < w.length, (w[j]).1.val = a ∧ (w[j]).2 = b)) ∧
      (∀ c < L, ∀ b q : Bool,
        runOps (parseOps L base) s (crossFlag L (base + tokSize L) c b q) =
          decide (∃ h : c < w.length,
            (w[c]).2 = b ∧ (o.out (⟨c, h⟩, 0) == o.out (⟨c, h⟩, 1)) = q)) ∧
      runOps (parseOps L base) s (parityFlag L (base + tokSize L)) = decide (n % 2 = 0) := by
  have hL : 2 ≤ L := (instanceNumbers_le hx).1
  have hx' : (wordCode.unaryCode (instanceNumbers n w o N)).length = L := by
    rw [← instanceCode_eq_unaryCode]
    exact hx
  have htok : ∀ τ ≤ L, ∀ a ≤ L, tokWire L base τ a < base + tokSize L :=
    fun τ hτ a ha => (tokWire_lt base hτ ha).2
  have hne : ∀ τ ≤ L, ∀ a ≤ L, ∀ τ' ≤ L, ∀ a' ≤ L,
      tokWire L base τ a = tokWire L base τ' a' → τ = τ' :=
    fun τ _ a ha τ' _ a' ha' e => (tokWire_inj ha ha' e).1
  obtain ⟨hframe, htab⟩ := runOps_tokOps hx' hbase
    (fun i hi => by rw [hs i hi, instanceCode_eq_unaryCode])
    (fun i h1 h2 => h0 i h1 (by simp only [parseSize]; omega))
  have hfresh : ∀ i, base + tokSize L ≤ i → i < base + tokSize L + flagSize L →
      runOps (tokOps L base) s i = false := fun i h1 h2 => by
    rw [hframe i (Or.inr h1)]
    exact h0 i (by omega) (by simp only [parseSize]; omega)
  simp only [parseOps, runOps_append]
  refine ⟨fun i hi => ?_, fun j hj a ha b => ?_, fun c hc b q => ?_, ?_⟩
  · simp only [parseSize] at hi
    rw [runOps_flagOps_of_not_mem hL htok hne _ (by omega), hframe i (by omega)]
  · exact runOps_flagOps_letterFlag hx htok hne htab hfresh hj ha b
  · exact runOps_flagOps_crossFlag hx htok hne htab hfresh hc b q
  · exact runOps_flagOps_parityFlag hx htok hne htab hfresh

end JonesApproximation
