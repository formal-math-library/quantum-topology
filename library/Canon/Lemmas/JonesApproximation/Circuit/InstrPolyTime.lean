import Canon.Lemmas.Complexity.PolyTime.RawCircuit
import Canon.Lemmas.JonesApproximation.Circuit.Instr

/-!
# The instructions of the Hadamard tests are written in polynomial time

The lists of instructions `JonesApproximation.pathInstrs`, `JonesApproximation.phaseInstrs` and
`JonesApproximation.imagInstrs` of `Canon.Lemmas.JonesApproximation.Circuit.Instr` are computed
in polynomial time from the bound `L` on the number of letters, given in unary, and the wires of
the flags that control them, for a fixed root of unity.
-/

namespace JonesApproximation

open Complexity

variable {γ : Type} [PCode γ]

/-- The wires of three vertices of a walk register are computed in polynomial time from the
first vertex. -/
theorem polyTime_tripleList (r : ℕ) {a : γ → ℕ} (ha : PolyTime a) :
    PolyTime fun c => tripleList r (a c) := by
  have hg : PolyTime fun p : γ × ℕ => a p.1 * r + p.2 :=
    ((ha.comp PolyTime.fst').mul (polyTime_const r)).add PolyTime.snd'
  exact PolyTime.map (g := fun c i => a c * r + i) hg (polyTime_const (List.range (3 * r)))

/-- The instructions of the crossings are computed in polynomial time from the bound on the
number of letters, in unary, and the wires of the letter flags. -/
theorem polyTime_pathInstrs (r : ℕ) {L : γ → ℕ} {lf : γ → ℕ → ℕ → Bool → ℕ}
    (hL : PolyTime fun c => List.replicate (L c) ())
    (hlf : PolyTime fun p : γ × ℕ × ℕ × Bool => lf p.1 p.2.1 p.2.2.1 p.2.2.2) :
    PolyTime fun c => pathInstrs r (L c) (lf c) := by
  have hL2 : PolyTime fun c => List.replicate (2 * L c) () :=
    (hL.append hL).congr fun c => by rw [List.replicate_append_replicate, two_mul]
  have htriple : PolyTime fun p : (γ × ℕ) × ℕ => tripleList r p.2 :=
    polyTime_tripleList r PolyTime.snd'
  have hflag : ∀ b : Bool, PolyTime fun p : (γ × ℕ) × ℕ => lf p.1.1 p.1.2 p.2 b := fun b =>
    hlf.comp ((PolyTime.fst'.comp PolyTime.fst').prodMk
      ((PolyTime.snd'.comp PolyTime.fst').prodMk (PolyTime.snd'.prodMk (polyTime_const b))))
  have hpair : PolyTime fun p : (γ × ℕ) × ℕ =>
      [((6 : Fin 8), lf p.1.1 p.1.2 p.2 true, tripleList r p.2),
        ((7 : Fin 8), lf p.1.1 p.1.2 p.2 false, tripleList r p.2)] :=
    ((polyTime_const (6 : Fin 8)).prodMk ((hflag true).prodMk htriple)).cons
      (((polyTime_const (7 : Fin 8)).prodMk ((hflag false).prodMk htriple)).cons
        (polyTime_const []))
  have hinner : PolyTime fun p : γ × ℕ => (List.range (2 * L p.1)).flatMap fun a =>
      [((6 : Fin 8), lf p.1 p.2 a true, tripleList r a),
        ((7 : Fin 8), lf p.1 p.2 a false, tripleList r a)] :=
    PolyTime.flatMap (g := fun (p : γ × ℕ) a =>
      [((6 : Fin 8), lf p.1 p.2 a true, tripleList r a),
        ((7 : Fin 8), lf p.1 p.2 a false, tripleList r a)]) hpair
      (PolyTime.listRange (hL2.comp PolyTime.fst'))
  exact PolyTime.flatMap (g := fun c j => (List.range (2 * L c)).flatMap fun a =>
    [((6 : Fin 8), lf c j a true, tripleList r a), ((7 : Fin 8), lf c j a false, tripleList r a)])
    hinner (PolyTime.listRange hL)

/-- The instructions of the scalars are computed in polynomial time from the bound on the number
of letters, in unary, the wires of the crossing flags and the wire of the parity flag. -/
theorem polyTime_phaseInstrs (r : ℕ) {L : γ → ℕ} {cf : γ → ℕ → Bool → Bool → ℕ} {pf : γ → ℕ}
    (hL : PolyTime fun c => List.replicate (L c) ())
    (hcf : PolyTime fun p : γ × ℕ × Bool × Bool => cf p.1 p.2.1 p.2.2.1 p.2.2.2)
    (hpf : PolyTime pf) : PolyTime fun c => phaseInstrs r (L c) (cf c) (pf c) := by
  have hrep : ∀ b q : Bool, PolyTime fun p : γ × ℕ =>
      List.replicate (crossingExponent r b q) ((5 : Fin 8), cf p.1 p.2 b q, ([] : List ℕ)) :=
    fun b q => PolyTime.replicate (polyTime_const _)
      ((polyTime_const (5 : Fin 8)).prodMk ((hcf.comp (PolyTime.fst'.prodMk
        (PolyTime.snd'.prodMk ((polyTime_const b).prodMk (polyTime_const q))))).prodMk
          (polyTime_const [])))
  have hfour : PolyTime fun p : γ × ℕ => [true, false].flatMap fun b =>
      [true, false].flatMap fun q =>
        List.replicate (crossingExponent r b q) ((5 : Fin 8), cf p.1 p.2 b q, ([] : List ℕ)) := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact ((hrep true true).append (hrep true false)).append
      ((hrep false true).append (hrep false false))
  have hmain : PolyTime fun c => (List.range (L c)).flatMap fun j =>
      [true, false].flatMap fun b => [true, false].flatMap fun q =>
        List.replicate (crossingExponent r b q) ((5 : Fin 8), cf c j b q, ([] : List ℕ)) :=
    PolyTime.flatMap (g := fun c j => [true, false].flatMap fun b =>
      [true, false].flatMap fun q =>
        List.replicate (crossingExponent r b q) ((5 : Fin 8), cf c j b q, ([] : List ℕ)))
      hfour (PolyTime.listRange hL)
  have hparity : PolyTime fun c =>
      List.replicate (2 * r) ((5 : Fin 8), pf c, ([] : List ℕ)) :=
    PolyTime.replicate (polyTime_const _)
      ((polyTime_const (5 : Fin 8)).prodMk (hpf.prodMk (polyTime_const [])))
  exact hmain.append hparity

/-- The instructions of the factor that turns the real part into the imaginary part are computed
in polynomial time from the wire that controls them. -/
theorem polyTime_imagInstrs (r : ℕ) {one : γ → ℕ} (hone : PolyTime one) :
    PolyTime fun c => imagInstrs r (one c) :=
  PolyTime.replicate (polyTime_const _)
    ((polyTime_const (5 : Fin 8)).prodMk (hone.prodMk (polyTime_const [])))

end JonesApproximation
