import Canon.Lemmas.JonesApproximation.Circuit.Instr
import Canon.Lemmas.JonesApproximation.Circuit.Parser
import Canon.Lemmas.Quantum.Wire.Route

/-!
# The circuit that approximates the Jones polynomial of a plat closure

The circuit for inputs of `L` bits, as a list of steps over eight gates (the controlled negations
on one, two and three qubits, the exchange of two qubits, the Hadamard gate, the doubly
controlled scalar `e^{πi/(2r)}` and the doubly controlled gates of a crossing and of its
inverse). Its qubits, in this order:

* the `L` qubits of the input;
* `A` qubits, the number of bits of the answer (the answer is read off the first `A` qubits);
* `oneWire`, which a negation sets to `true`;
* the qubits of the parser, from `parseBase` on;
* `2 * sampleCount L` copies, from `copyBase` on, of a control qubit followed by a walk register
  of `walkSize r L` qubits: `2 * L + 2` vertices of the graph of the path model, each written on
  `r` qubits of which one holds `true`;
* the qubits of the program `F` that turns the outcomes of the control qubits into the answer,
  from `fmtBase` on; the program is a parameter;
* unused qubits, then `zeroWire`, the idle qubit of every gate, and from `benchBase` on the
  `3 * r + 4` qubits to which the qubits of each gate are brought.

The circuit runs the parser and writes the walk `1, 2, 1, 2, …` in every copy (`preOps`); runs
the Hadamard test of every copy, with the gates of the crossings of the word and the scalars of
the writhe controlled by the flags of the parser, the second half of the copies with one more
scalar `-i` (`instrs`); and runs `F`.
-/

namespace JonesApproximation

open Quantum Quantum.Wire

/-- The number of the wires `base + t * stride`, `t < T`, that hold `false`. -/
def falseCount (s : ℕ → Bool) (base stride : ℕ) : ℕ → ℕ
  | 0 => 0
  | T + 1 => falseCount s base stride T + if s (base + T * stride) then 0 else 1

/-- The exponent `e` of the number `2 ^ e - 1` of samples of each part of the value, for inputs
of `L` bits. -/
def sampleExp (L : ℕ) : ℕ :=
  2 * Nat.size L + 8

/-- The number of Hadamard tests for the real part of the value, and for its imaginary part, on
inputs of `L` bits. -/
def sampleCount (L : ℕ) : ℕ :=
  2 ^ sampleExp L - 1

/-- The number of qubits of a walk register: `2 * L + 2` vertices on `r` qubits each. -/
def walkSize (r L : ℕ) : ℕ :=
  (2 * L + 2) * r

/-- The qubit that holds `true` after the first steps of the circuit. -/
def oneWire (L A : ℕ) : ℕ :=
  L + A

/-- The first qubit of the parser. -/
def parseBase (L A : ℕ) : ℕ :=
  L + A + 1

/-- The first qubit of the copies: the control qubit of the first Hadamard test. -/
def copyBase (L A : ℕ) : ℕ :=
  L + A + 1 + parseSize L

/-- The first qubit after the copies: the first qubit of the program that writes the answer. -/
def fmtBase (r L A : ℕ) : ℕ :=
  copyBase L A + 2 * sampleCount L * (walkSize r L + 1)

/-- The idle qubit of every gate, after `fs` qubits kept for the program that writes the answer
and enough qubits for the copies; it holds `false`. -/
def zeroWire (r L A fs : ℕ) : ℕ :=
  copyBase L A + 2 * (1024 * (L * L) + 256) * (walkSize r L + 1) + fs

/-- The first qubit of the bench. -/
def benchBase (r L A fs : ℕ) : ℕ :=
  zeroWire r L A fs + 1

/-- The number of qubits of the circuit. -/
def qubitCount (r L A fs : ℕ) : ℕ :=
  benchBase r L A fs + (3 * r + 4)

/-- The negations that write the walk `1, 2, 1, 2, …` on a walk register of `2 * L + 2` vertices
whose first qubit is the wire `wb`. -/
def zigzagOps (r L wb : ℕ) : List (List ℕ) :=
  (List.range (L + 1)).flatMap fun u => [[wb + 2 * u * r + 1], [wb + (2 * u + 1) * r + 2]]

/-- The program that the circuit runs first: the parser, the negation that sets `oneWire`, and
the negations that write the walk `1, 2, 1, 2, …` in every copy. -/
def preOps (r L A : ℕ) : List (List ℕ) :=
  parseOps L (parseBase L A) ++ [oneWire L A] ::
    (List.range (2 * sampleCount L)).flatMap fun t =>
      zigzagOps r L (copyBase L A + t * (walkSize r L + 1) + 1)

/-- The instructions of the Hadamard test of the copy `t`: the gates of the crossings of the
word, the scalars of the writhe and of the parity of the number of strands and, for the copies
of the second half, the scalar `-i`. -/
def instrs (r L A t : ℕ) : List (Fin 8 × ℕ × List ℕ) :=
  pathInstrs r L (letterFlag L (parseBase L A + tokSize L)) ++
    phaseInstrs r L (crossFlag L (parseBase L A + tokSize L))
      (parityFlag L (parseBase L A + tokSize L)) ++
    if sampleCount L ≤ t then imagInstrs r (oneWire L A) else []

/-- The index of the controlled negation on `k` qubits among the eight gates. -/
def opIndex (k : ℕ) : Fin 8 :=
  if k ≤ 1 then 0 else if k ≤ 2 then 1 else 2

/-- The steps of the circuit, each gate with the list of its wires: the first program, the
Hadamard tests of the copies, and the program `F` that writes the answer. -/
def wireSteps (r L A : ℕ) (F : List (List ℕ)) : List (Fin 8 × List ℕ) :=
  samplingSteps opIndex 4 (preOps r L A) F (2 * sampleCount L) (copyBase L A) (walkSize r L)
    (instrs r L A)

/-- The circuit for inputs of `L` bits and answers of `A` bits, with the program `F` on `fs`
qubits: every step of `wireSteps` gets the idle qubit `zeroWire` in front and is carried out on
the bench, to which exchanges of neighbouring qubits (the gate of index `3`) bring its wires. -/
def idealCircuit (r L A fs : ℕ) (F : List (List ℕ)) : List (Fin 8 × ℕ) :=
  Wire.route 3 (benchBase r L A fs)
    ((wireSteps r L A F).map fun s => (s.1, zeroWire r L A fs :: s.2))

end JonesApproximation
