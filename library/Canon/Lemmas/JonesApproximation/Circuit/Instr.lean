import Canon.Lemmas.JonesApproximation.Circuit.PathGate
import Canon.Lemmas.JonesApproximation.PlatFormula.Parity
import Canon.Lemmas.Quantum.Wire.Sampling

/-!
# The instructions of the Hadamard tests for the Jones polynomial of a plat closure

The quantum part of the circuit that approximates the Jones polynomial at `e^{πi/r}` runs
Hadamard tests (`Quantum.Wire.testSteps`) on copies of a walk register: `2 * L + 2` vertices of
the graph of the path model, each written on `r` wires of which exactly one holds `true`. The
instructions of a test are controlled by flags, wires that hold classical values read off the
instance.

* `innerGate r`: the gates that the instructions control: the gate of a crossing
  (`pathGate r true`, `pathGate r false`) and the scalar `e^{πi/(2r)}`.
* `pathInstrs r L lf`: for each place `j < L` of the word, each generator `a` and each sign `b`,
  the gate of the crossing on the vertices `a`, `a + 1`, `a + 2`, controlled by the flag
  `lf j a b`.
* `phaseInstrs r L cf pf`: the scalar `e^{πi/(2r)}`, repeated `crossingExponent r b q` times
  under the flag `cf c b q` for each crossing `c < L`, and `2 * r` times under the flag `pf`.
* `imagInstrs r one`: the scalar repeated `3 * r` times under the wire `one`: the factor `-i`
  that turns the real part into the imaginary part.
-/

namespace JonesApproximation

open Quantum Quantum.Wire

/-- The gate on no qubit that multiplies by `e^{πi/(2r)}`. -/
noncomputable def phaseScalarGate (r : ℕ) : Gate :=
  ⟨0, Complex.exp ((Real.pi / (2 * r) : ℝ) * Complex.I) •
      (1 : Matrix (Fin 0 → Bool) (Fin 0 → Bool) ℂ), by
    rw [Matrix.mem_unitaryGroup_iff, star_smul, star_one, smul_mul_smul_comm, mul_one,
      Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I]
    simp⟩

/-- The gates that the instructions of the Hadamard tests control: the gate of a crossing for a
generator (index `6`) and for an inverse (index `7`), on the `3 * r` wires of three vertices, and
the scalar `e^{πi/(2r)}` on no wire (the other indices). -/
noncomputable def innerGate (r : ℕ) (i : Fin 8) : Gate :=
  if i = 6 then ⟨3 * r, pathGate r true, pathGate_mem_unitaryGroup r true⟩
  else if i = 7 then ⟨3 * r, pathGate r false, pathGate_mem_unitaryGroup r false⟩
  else phaseScalarGate r

/-- The wires, in a walk register, of the vertices `a`, `a + 1`, `a + 2`: the `3 * r` wires from
`a * r` on. -/
def tripleList (r a : ℕ) : List ℕ :=
  (List.range (3 * r)).map fun i => a * r + i

/-- The instructions that apply the gates of the crossings of a word with at most `L` letters:
for each place `j < L`, each generator `a < 2 * L` and each sign `b`, the gate of the crossing on
the vertices `a`, `a + 1`, `a + 2`, controlled by the wire `lf j a b`. -/
def pathInstrs (r L : ℕ) (lf : ℕ → ℕ → Bool → ℕ) : List (Fin 8 × ℕ × List ℕ) :=
  (List.range L).flatMap fun j => (List.range (2 * L)).flatMap fun a =>
    [((6 : Fin 8), lf j a true, tripleList r a), ((7 : Fin 8), lf j a false, tripleList r a)]

/-- The instructions that apply the scalar `e^{πi/(2r)}`: for each crossing `c < L`, each sign
`b` and each `q`, `crossingExponent r b q` times under the wire `cf c b q`; then `2 * r` times
under the wire `pf`. -/
def phaseInstrs (r L : ℕ) (cf : ℕ → Bool → Bool → ℕ) (pf : ℕ) : List (Fin 8 × ℕ × List ℕ) :=
  ((List.range L).flatMap fun c => [true, false].flatMap fun b => [true, false].flatMap fun q =>
      List.replicate (crossingExponent r b q) ((5 : Fin 8), cf c b q, [])) ++
    List.replicate (2 * r) ((5 : Fin 8), pf, [])

/-- The instructions that apply the scalar `e^{πi/(2r)}` `3 * r` times under the wire `one`. -/
def imagInstrs (r one : ℕ) : List (Fin 8 × ℕ × List ℕ) :=
  List.replicate (3 * r) ((5 : Fin 8), one, [])

end JonesApproximation
