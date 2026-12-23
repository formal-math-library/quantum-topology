/-
Move III for the local wiring of a triangle of a tangle diagram, in frame coordinates.
-/
import Canon.Lemmas.KhovanovRozansky.Moves.FrameWiring
import Canon.Lemmas.KhovanovRozansky.Moves.StrandWeight

/-!
# The local wiring of a triangle and of the flipped triangle

Three crossings of an oriented tangle diagram are joined by three edges that bound a face.  In
frame coordinates (the strands leave the `i`-th crossing at the darts `(i, 0)`, `(i, 1)` and
arrive at `(i, 2)`, `(i, 3)`) the local wiring of the three crossings and the three edges
depends only on the directions of the three sides, recorded by three Booleans `a`, `b`, `c`, and
on the strands in front, recorded by three Booleans `u₀`, `u₁`, `u₂`.  This file describes the
local wiring (`Triangle.codes`) and the local wiring of the diagram with the triangle flipped
(`Triangle.flipped`) and shows, from the braid relation in strand form, that their complexes over
the six outer ends (`Triangle.ends`) are equivalent when the three strands lie in three layers
and the sides of the triangle are not directed around it
(`Triangle.complexEquiv_codes_flipped_of_ne`).

The corners of the triangle are the darts `p`, `q`, `s` of the three crossings; the sides join
the dart after `p` to `q`, the dart after `q` to `s` and the dart after `s` to `p`.  The Boolean
`a` tells whether the strand leaves the second crossing at `q`, `b` whether it leaves the third
at `s`, and `c` whether it leaves the first at `p`; the Booleans `u₀`, `u₁`, `u₂` tell whether
the strand through `p`, through `q`, through `s` is in front at its crossing.
-/

open MatrixFactorization

namespace KhovanovRozansky

namespace Triangle

variable {n : ℕ}

/-- The position of the corner dart at each of the three crossings, counted back from the frame:
the frame position of the `i`-th crossing is its corner position plus `shift a b c i`. -/
def shift (a b c : Bool) : Fin 3 → ZMod 4 :=
  ![if c then (if a then 3 else 0) else (if a then 2 else 1),
    if a then (if b then 3 else 0) else (if b then 2 else 1),
    if b then (if c then 3 else 0) else (if c then 2 else 1)]

/-- The dart `t` steps counterclockwise after the corner dart of the `i`-th crossing, in frame
coordinates. -/
def corner (a b c : Bool) (i : Fin 3) (t : ZMod 4) : Fin 3 × ZMod 4 :=
  (i, t - shift a b c i)

/-- The three sides of the triangle in frame coordinates, each from the dart at which it starts
to the dart at which it ends. -/
def sides (a b c : Bool) : List ((Fin 3 × ZMod 4) × (Fin 3 × ZMod 4)) :=
  [if a then (corner a b c 1 0, corner a b c 0 1) else (corner a b c 0 1, corner a b c 1 0),
    if b then (corner a b c 2 0, corner a b c 1 1) else (corner a b c 1 1, corner a b c 2 0),
    if c then (corner a b c 0 0, corner a b c 2 1) else (corner a b c 2 1, corner a b c 0 0)]

/-- The exchange of passages at the triangle, in frame coordinates. -/
def perm (a b c : Bool) : Equiv.Perm (Fin 3 × ZMod 4) :=
  Equiv.swap (corner a b c 0 1) (corner a b c 1 2) *
    Equiv.swap (corner a b c 0 3) (corner a b c 1 0) *
    Equiv.swap (corner a b c 1 1) (corner a b c 2 2) *
    Equiv.swap (corner a b c 1 3) (corner a b c 2 0) *
    Equiv.swap (corner a b c 2 1) (corner a b c 0 2) *
    Equiv.swap (corner a b c 2 3) (corner a b c 0 0)

/-- The signs of the three crossings, in the convention of Khovanov and Rozansky, when `u₀`,
`u₁`, `u₂` tell whether the strand through the corner dart is in front at the first, the second,
the third crossing: a crossing is positive when the strand that leaves at its frame position is
behind. -/
def sign (a b c u₀ u₁ u₂ : Bool) : Fin 3 → Bool :=
  ![!(xor u₀ (decide (shift a b c 0 = 1 ∨ shift a b c 0 = 3))),
    !(xor u₁ (decide (shift a b c 1 = 1 ∨ shift a b c 1 = 3))),
    !(xor u₂ (decide (shift a b c 2 = 1 ∨ shift a b c 2 = 3)))]

/-- The three crossings of the triangle in frame coordinates. -/
def crossings (a b c u₀ u₁ u₂ : Bool) : List (PieceCode (Fin 3 × ZMod 4)) :=
  List.ofFn fun i => frameCrossing (sign a b c u₀ u₁ u₂ i) i

/-- The three crossings of the triangle with their ends exchanged by the exchange of passages. -/
def flippedCrossings (a b c u₀ u₁ u₂ : Bool) : List (PieceCode (Fin 3 × ZMod 4)) :=
  List.ofFn fun i => (frameCrossing (sign a b c u₀ u₁ u₂ i) i).map (perm a b c)

/-- The local wiring of the triangle: the three crossings in frame coordinates and an arc along
each side. -/
def codes (a b c u₀ u₁ u₂ : Bool) : List (PieceCode (Fin 3 × ZMod 4)) :=
  frameCodes (sign a b c u₀ u₁ u₂) (sides a b c)

/-- The local wiring of the flipped triangle, with its variables renamed by the exchange of
passages: the three crossings with their ends exchanged, and an arc along each side. -/
def flipped (a b c u₀ u₁ u₂ : Bool) : List (PieceCode (Fin 3 × ZMod 4)) :=
  flippedCrossings a b c u₀ u₁ u₂ ++ (sides a b c).map fun p => .arc p.1 p.2

/-- The six outer ends of the triangle in frame coordinates: first the three at which strands
enter, then the three at which strands leave; when the sides are not directed around the
triangle, each triple is listed from left to right for the strands drawn upwards. -/
def ends (a b c : Bool) : Fin (3 + 3) → Fin 3 × ZMod 4 :=
  match a, b, c with
  | false, false, false => ![(0, 2), (1, 2), (2, 2), (0, 1), (1, 1), (2, 1)]
  | false, false, true => ![(1, 2), (0, 2), (0, 3), (1, 1), (2, 1), (2, 0)]
  | false, true, false => ![(0, 2), (2, 2), (2, 3), (0, 1), (1, 1), (1, 0)]
  | false, true, true => ![(0, 2), (0, 3), (2, 3), (1, 1), (1, 0), (2, 0)]
  | true, false, false => ![(2, 2), (1, 2), (1, 3), (2, 1), (0, 1), (0, 0)]
  | true, false, true => ![(1, 2), (1, 3), (0, 3), (2, 1), (2, 0), (0, 0)]
  | true, true, false => ![(2, 2), (2, 3), (1, 3), (0, 1), (0, 0), (1, 0)]
  | true, true, true => ![(0, 3), (1, 3), (2, 3), (0, 0), (1, 0), (2, 0)]

/-- The place of a local dart in the list of all twelve. -/
def dartIndex (v : Fin 3 × ZMod 4) : ℕ :=
  4 * v.1.val + v.2.val

/-- The six outer ends are different darts. -/
theorem ends_injective (a b c : Bool) : Function.Injective (ends a b c) := by
  cases a <;> cases b <;> cases c <;> decide

/-- The sides of the triangle start at different darts. -/
theorem nodup_sides_fst (a b c : Bool) : ((sides a b c).map Prod.fst).Nodup := by
  cases a <;> cases b <;> cases c <;> decide

/-- A dart at which no side of the triangle starts or ends is one of the six outer ends. -/
theorem mem_range_ends (a b c : Bool) (x : Fin 3 × ZMod 4)
    (h : ∀ p ∈ sides a b c, x ≠ p.1 ∧ x ≠ p.2) : x ∈ Set.range (ends a b c) := by
  have key : ∀ x : Fin 3 × ZMod 4, (∀ p ∈ sides a b c, x ≠ p.1 ∧ x ≠ p.2) →
      ∃ i, ends a b c i = x := by
    cases a <;> cases b <;> cases c <;> decide
  exact key x h

/-- The potentials of the local wiring of the triangle add up to the potential of three strands
at the six outer ends. -/
theorem wiringPiece_codes_fst (a b c u₀ u₁ u₂ : Bool) :
    (wiringPiece n (codes a b c u₀ u₁ u₂)).1 =
      MvPolynomial.rename (ends a b c) (strandPotential n 3) := by
  refine wiringPiece_fst_eq_rename_strandPotential _ _ ?_
  cases a <;> cases b <;> cases c <;> cases u₀ <;> cases u₁ <;> cases u₂ <;> decide

/-- The potentials of the local wiring of the flipped triangle add up to the potential of three
strands at the six outer ends. -/
theorem wiringPiece_flipped_fst (a b c u₀ u₁ u₂ : Bool) :
    (wiringPiece n (flipped a b c u₀ u₁ u₂)).1 =
      MvPolynomial.rename (ends a b c) (strandPotential n 3) := by
  refine wiringPiece_fst_eq_rename_strandPotential _ _ ?_
  cases a <;> cases b <;> cases c <;> cases u₀ <;> cases u₁ <;> cases u₂ <;> decide

/-- The case `a = false`, `b = false`, `c = true`, `u = (false, false, true)` of move III for
the local wiring of a triangle. -/
private theorem case_fft_fft (C : WiringCalculus n) (hbraid : WiringBraidMixed n) :
    ComplexEquiv
      (wiringComplex n (codes false false true false false true) (ends false false true)
        (strandPotential n 3))
      (wiringComplex n (flipped false false true false false true) (ends false false true)
        (strandPotential n 3)) :=
  C.complexEquiv_of_braidMixed hbraid _ _ (crossings false false true false false true)
    (flippedCrossings false false true false false true) _ false false false true
    ![(1, 2), (0, 2), (0, 3), (1, 1), (2, 1), (2, 0), (0, 1), (0, 0), (1, 0)]
    ![(1, 2), (0, 2), (0, 3), (1, 1), (2, 1), (2, 0), (0, 0), (1, 0), (0, 1)]
    (fun v => [7, 6, 1, 2, 8, 3, 0, 6, 5, 4, 8, 7].getD (dartIndex v) 0)
    (fun v => [6, 8, 1, 2, 7, 3, 0, 8, 5, 4, 7, 6].getD (dartIndex v) 0)
    [(1, 3), (2, 2), (2, 3)]
    (fun v => [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (0, 1), (2, 0), (2, 1),
      (1, 0), (0, 0)].getD (dartIndex v) v)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The case `a = false`, `b = false`, `c = true`, `u = (false, true, false)` of move III for
the local wiring of a triangle. -/
private theorem case_fft_ftf (C : WiringCalculus n) (hbraid : WiringBraidMixed n) :
    ComplexEquiv
      (wiringComplex n (codes false false true false true false) (ends false false true)
        (strandPotential n 3))
      (wiringComplex n (flipped false false true false true false) (ends false false true)
        (strandPotential n 3)) :=
  C.complexEquiv_of_braidMixed hbraid _ _ (crossings false false true false true false)
    (flippedCrossings false false true false true false) _ false true true true
    ![(1, 2), (0, 2), (0, 3), (1, 1), (2, 1), (2, 0), (0, 1), (0, 0), (1, 0)]
    ![(1, 2), (0, 2), (0, 3), (1, 1), (2, 1), (2, 0), (0, 0), (1, 0), (0, 1)]
    (fun v => [7, 6, 1, 2, 8, 3, 0, 6, 5, 4, 8, 7].getD (dartIndex v) 0)
    (fun v => [6, 8, 1, 2, 7, 3, 0, 8, 5, 4, 7, 6].getD (dartIndex v) 0)
    [(1, 3), (2, 2), (2, 3)]
    (fun v => [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (0, 1), (2, 0), (2, 1),
      (1, 0), (0, 0)].getD (dartIndex v) v)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The case `a = false`, `b = false`, `c = true`, `u = (false, true, true)` of move III for
the local wiring of a triangle. -/
private theorem case_fft_ftt (C : WiringCalculus n) (hbraid : WiringBraidMixed n) :
    ComplexEquiv
      (wiringComplex n (codes false false true false true true) (ends false false true)
        (strandPotential n 3))
      (wiringComplex n (flipped false false true false true true) (ends false false true)
        (strandPotential n 3)) :=
  C.complexEquiv_of_braidMixed hbraid _ _ (crossings false false true false true true)
    (flippedCrossings false false true false true true) _ false false true true
    ![(1, 2), (0, 2), (0, 3), (1, 1), (2, 1), (2, 0), (0, 1), (0, 0), (1, 0)]
    ![(1, 2), (0, 2), (0, 3), (1, 1), (2, 1), (2, 0), (0, 0), (1, 0), (0, 1)]
    (fun v => [7, 6, 1, 2, 8, 3, 0, 6, 5, 4, 8, 7].getD (dartIndex v) 0)
    (fun v => [6, 8, 1, 2, 7, 3, 0, 8, 5, 4, 7, 6].getD (dartIndex v) 0)
    [(1, 3), (2, 2), (2, 3)]
    (fun v => [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (0, 1), (2, 0), (2, 1),
      (1, 0), (0, 0)].getD (dartIndex v) v)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The case `a = false`, `b = false`, `c = true`, `u = (true, false, false)` of move III for
the local wiring of a triangle. -/
private theorem case_fft_tff (C : WiringCalculus n) (hbraid : WiringBraidMixed n) :
    ComplexEquiv
      (wiringComplex n (codes false false true true false false) (ends false false true)
        (strandPotential n 3))
      (wiringComplex n (flipped false false true true false false) (ends false false true)
        (strandPotential n 3)) :=
  C.complexEquiv_of_braidMixed hbraid _ _ (crossings false false true true false false)
    (flippedCrossings false false true true false false) _ false true false false
    ![(1, 2), (0, 2), (0, 3), (1, 1), (2, 1), (2, 0), (0, 1), (0, 0), (1, 0)]
    ![(1, 2), (0, 2), (0, 3), (1, 1), (2, 1), (2, 0), (0, 0), (1, 0), (0, 1)]
    (fun v => [7, 6, 1, 2, 8, 3, 0, 6, 5, 4, 8, 7].getD (dartIndex v) 0)
    (fun v => [6, 8, 1, 2, 7, 3, 0, 8, 5, 4, 7, 6].getD (dartIndex v) 0)
    [(1, 3), (2, 2), (2, 3)]
    (fun v => [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (0, 1), (2, 0), (2, 1),
      (1, 0), (0, 0)].getD (dartIndex v) v)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The case `a = false`, `b = false`, `c = true`, `u = (true, false, true)` of move III for
the local wiring of a triangle. -/
private theorem case_fft_tft (C : WiringCalculus n) (hbraid : WiringBraidMixed n) :
    ComplexEquiv
      (wiringComplex n (codes false false true true false true) (ends false false true)
        (strandPotential n 3))
      (wiringComplex n (flipped false false true true false true) (ends false false true)
        (strandPotential n 3)) :=
  C.complexEquiv_of_braidMixed hbraid _ _ (crossings false false true true false true)
    (flippedCrossings false false true true false true) _ false false false false
    ![(1, 2), (0, 2), (0, 3), (1, 1), (2, 1), (2, 0), (0, 1), (0, 0), (1, 0)]
    ![(1, 2), (0, 2), (0, 3), (1, 1), (2, 1), (2, 0), (0, 0), (1, 0), (0, 1)]
    (fun v => [7, 6, 1, 2, 8, 3, 0, 6, 5, 4, 8, 7].getD (dartIndex v) 0)
    (fun v => [6, 8, 1, 2, 7, 3, 0, 8, 5, 4, 7, 6].getD (dartIndex v) 0)
    [(1, 3), (2, 2), (2, 3)]
    (fun v => [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (0, 1), (2, 0), (2, 1),
      (1, 0), (0, 0)].getD (dartIndex v) v)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The case `a = false`, `b = false`, `c = true`, `u = (true, true, false)` of move III for
the local wiring of a triangle. -/
private theorem case_fft_ttf (C : WiringCalculus n) (hbraid : WiringBraidMixed n) :
    ComplexEquiv
      (wiringComplex n (codes false false true true true false) (ends false false true)
        (strandPotential n 3))
      (wiringComplex n (flipped false false true true true false) (ends false false true)
        (strandPotential n 3)) :=
  C.complexEquiv_of_braidMixed hbraid _ _ (crossings false false true true true false)
    (flippedCrossings false false true true true false) _ false true true false
    ![(1, 2), (0, 2), (0, 3), (1, 1), (2, 1), (2, 0), (0, 1), (0, 0), (1, 0)]
    ![(1, 2), (0, 2), (0, 3), (1, 1), (2, 1), (2, 0), (0, 0), (1, 0), (0, 1)]
    (fun v => [7, 6, 1, 2, 8, 3, 0, 6, 5, 4, 8, 7].getD (dartIndex v) 0)
    (fun v => [6, 8, 1, 2, 7, 3, 0, 8, 5, 4, 7, 6].getD (dartIndex v) 0)
    [(1, 3), (2, 2), (2, 3)]
    (fun v => [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (0, 1), (2, 0), (2, 1),
      (1, 0), (0, 0)].getD (dartIndex v) v)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The case `a = false`, `b = true`, `c = false`, `u = (false, false, true)` of move III for
the local wiring of a triangle. -/
private theorem case_ftf_fft (C : WiringCalculus n) (hbraid : WiringBraidMixed n) :
    ComplexEquiv
      (wiringComplex n (codes false true false false false true) (ends false true false)
        (strandPotential n 3))
      (wiringComplex n (flipped false true false false false true) (ends false true false)
        (strandPotential n 3)) :=
  C.complexEquiv_of_braidMixed hbraid _ _ (crossings false true false false false true)
    (flippedCrossings false true false false false true) _ false true false false
    ![(0, 2), (2, 2), (2, 3), (0, 1), (1, 1), (1, 0), (2, 1), (2, 0), (0, 0)]
    ![(0, 2), (2, 2), (2, 3), (0, 1), (1, 1), (1, 0), (2, 0), (0, 0), (2, 1)]
    (fun v => [8, 3, 0, 6, 5, 4, 8, 7, 7, 6, 1, 2].getD (dartIndex v) 0)
    (fun v => [7, 3, 0, 8, 5, 4, 7, 6, 6, 8, 1, 2].getD (dartIndex v) 0)
    [(1, 2), (1, 3), (0, 3)]
    (fun v => [(0, 0), (0, 1), (0, 2), (2, 1), (1, 0), (1, 1), (0, 0), (2, 0), (2, 0), (2, 1),
      (2, 2), (2, 3)].getD (dartIndex v) v)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The case `a = false`, `b = true`, `c = false`, `u = (false, true, false)` of move III for
the local wiring of a triangle. -/
private theorem case_ftf_ftf (C : WiringCalculus n) (hbraid : WiringBraidMixed n) :
    ComplexEquiv
      (wiringComplex n (codes false true false false true false) (ends false true false)
        (strandPotential n 3))
      (wiringComplex n (flipped false true false false true false) (ends false true false)
        (strandPotential n 3)) :=
  C.complexEquiv_of_braidMixed hbraid _ _ (crossings false true false false true false)
    (flippedCrossings false true false false true false) _ false false false true
    ![(0, 2), (2, 2), (2, 3), (0, 1), (1, 1), (1, 0), (2, 1), (2, 0), (0, 0)]
    ![(0, 2), (2, 2), (2, 3), (0, 1), (1, 1), (1, 0), (2, 0), (0, 0), (2, 1)]
    (fun v => [8, 3, 0, 6, 5, 4, 8, 7, 7, 6, 1, 2].getD (dartIndex v) 0)
    (fun v => [7, 3, 0, 8, 5, 4, 7, 6, 6, 8, 1, 2].getD (dartIndex v) 0)
    [(1, 2), (1, 3), (0, 3)]
    (fun v => [(0, 0), (0, 1), (0, 2), (2, 1), (1, 0), (1, 1), (0, 0), (2, 0), (2, 0), (2, 1),
      (2, 2), (2, 3)].getD (dartIndex v) v)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The case `a = false`, `b = true`, `c = false`, `u = (false, true, true)` of move III for
the local wiring of a triangle. -/
private theorem case_ftf_ftt (C : WiringCalculus n) (hbraid : WiringBraidMixed n) :
    ComplexEquiv
      (wiringComplex n (codes false true false false true true) (ends false true false)
        (strandPotential n 3))
      (wiringComplex n (flipped false true false false true true) (ends false true false)
        (strandPotential n 3)) :=
  C.complexEquiv_of_braidMixed hbraid _ _ (crossings false true false false true true)
    (flippedCrossings false true false false true true) _ false false false false
    ![(0, 2), (2, 2), (2, 3), (0, 1), (1, 1), (1, 0), (2, 1), (2, 0), (0, 0)]
    ![(0, 2), (2, 2), (2, 3), (0, 1), (1, 1), (1, 0), (2, 0), (0, 0), (2, 1)]
    (fun v => [8, 3, 0, 6, 5, 4, 8, 7, 7, 6, 1, 2].getD (dartIndex v) 0)
    (fun v => [7, 3, 0, 8, 5, 4, 7, 6, 6, 8, 1, 2].getD (dartIndex v) 0)
    [(1, 2), (1, 3), (0, 3)]
    (fun v => [(0, 0), (0, 1), (0, 2), (2, 1), (1, 0), (1, 1), (0, 0), (2, 0), (2, 0), (2, 1),
      (2, 2), (2, 3)].getD (dartIndex v) v)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The case `a = false`, `b = true`, `c = false`, `u = (true, false, false)` of move III for
the local wiring of a triangle. -/
private theorem case_ftf_tff (C : WiringCalculus n) (hbraid : WiringBraidMixed n) :
    ComplexEquiv
      (wiringComplex n (codes false true false true false false) (ends false true false)
        (strandPotential n 3))
      (wiringComplex n (flipped false true false true false false) (ends false true false)
        (strandPotential n 3)) :=
  C.complexEquiv_of_braidMixed hbraid _ _ (crossings false true false true false false)
    (flippedCrossings false true false true false false) _ false true true true
    ![(0, 2), (2, 2), (2, 3), (0, 1), (1, 1), (1, 0), (2, 1), (2, 0), (0, 0)]
    ![(0, 2), (2, 2), (2, 3), (0, 1), (1, 1), (1, 0), (2, 0), (0, 0), (2, 1)]
    (fun v => [8, 3, 0, 6, 5, 4, 8, 7, 7, 6, 1, 2].getD (dartIndex v) 0)
    (fun v => [7, 3, 0, 8, 5, 4, 7, 6, 6, 8, 1, 2].getD (dartIndex v) 0)
    [(1, 2), (1, 3), (0, 3)]
    (fun v => [(0, 0), (0, 1), (0, 2), (2, 1), (1, 0), (1, 1), (0, 0), (2, 0), (2, 0), (2, 1),
      (2, 2), (2, 3)].getD (dartIndex v) v)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The case `a = false`, `b = true`, `c = false`, `u = (true, false, true)` of move III for
the local wiring of a triangle. -/
private theorem case_ftf_tft (C : WiringCalculus n) (hbraid : WiringBraidMixed n) :
    ComplexEquiv
      (wiringComplex n (codes false true false true false true) (ends false true false)
        (strandPotential n 3))
      (wiringComplex n (flipped false true false true false true) (ends false true false)
        (strandPotential n 3)) :=
  C.complexEquiv_of_braidMixed hbraid _ _ (crossings false true false true false true)
    (flippedCrossings false true false true false true) _ false true true false
    ![(0, 2), (2, 2), (2, 3), (0, 1), (1, 1), (1, 0), (2, 1), (2, 0), (0, 0)]
    ![(0, 2), (2, 2), (2, 3), (0, 1), (1, 1), (1, 0), (2, 0), (0, 0), (2, 1)]
    (fun v => [8, 3, 0, 6, 5, 4, 8, 7, 7, 6, 1, 2].getD (dartIndex v) 0)
    (fun v => [7, 3, 0, 8, 5, 4, 7, 6, 6, 8, 1, 2].getD (dartIndex v) 0)
    [(1, 2), (1, 3), (0, 3)]
    (fun v => [(0, 0), (0, 1), (0, 2), (2, 1), (1, 0), (1, 1), (0, 0), (2, 0), (2, 0), (2, 1),
      (2, 2), (2, 3)].getD (dartIndex v) v)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The case `a = false`, `b = true`, `c = false`, `u = (true, true, false)` of move III for
the local wiring of a triangle. -/
private theorem case_ftf_ttf (C : WiringCalculus n) (hbraid : WiringBraidMixed n) :
    ComplexEquiv
      (wiringComplex n (codes false true false true true false) (ends false true false)
        (strandPotential n 3))
      (wiringComplex n (flipped false true false true true false) (ends false true false)
        (strandPotential n 3)) :=
  C.complexEquiv_of_braidMixed hbraid _ _ (crossings false true false true true false)
    (flippedCrossings false true false true true false) _ false false true true
    ![(0, 2), (2, 2), (2, 3), (0, 1), (1, 1), (1, 0), (2, 1), (2, 0), (0, 0)]
    ![(0, 2), (2, 2), (2, 3), (0, 1), (1, 1), (1, 0), (2, 0), (0, 0), (2, 1)]
    (fun v => [8, 3, 0, 6, 5, 4, 8, 7, 7, 6, 1, 2].getD (dartIndex v) 0)
    (fun v => [7, 3, 0, 8, 5, 4, 7, 6, 6, 8, 1, 2].getD (dartIndex v) 0)
    [(1, 2), (1, 3), (0, 3)]
    (fun v => [(0, 0), (0, 1), (0, 2), (2, 1), (1, 0), (1, 1), (0, 0), (2, 0), (2, 0), (2, 1),
      (2, 2), (2, 3)].getD (dartIndex v) v)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The case `a = false`, `b = true`, `c = true`, `u = (false, false, true)` of move III for
the local wiring of a triangle. -/
private theorem case_ftt_fft (C : WiringCalculus n) (hbraid : WiringBraidMixed n) :
    ComplexEquiv
      (wiringComplex n (codes false true true false false true) (ends false true true)
        (strandPotential n 3))
      (wiringComplex n (flipped false true true false false true) (ends false true true)
        (strandPotential n 3)) :=
  C.complexEquiv_of_braidMixed hbraid _ _ (crossings false true true false false true)
    (flippedCrossings false true true false false true) _ true true true true
    ![(0, 2), (0, 3), (2, 3), (1, 1), (1, 0), (2, 0), (0, 1), (0, 0), (2, 1)]
    ![(0, 2), (0, 3), (2, 3), (1, 1), (1, 0), (2, 0), (2, 1), (0, 1), (0, 0)]
    (fun v => [7, 6, 0, 1, 4, 3, 6, 8, 5, 8, 7, 2].getD (dartIndex v) 0)
    (fun v => [8, 7, 0, 1, 4, 3, 7, 6, 5, 6, 8, 2].getD (dartIndex v) 0)
    [(1, 2), (1, 3), (2, 2)]
    (fun v => [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (0, 1), (2, 1), (2, 0), (2, 1),
      (0, 0), (2, 3)].getD (dartIndex v) v)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The case `a = false`, `b = true`, `c = true`, `u = (false, true, false)` of move III for
the local wiring of a triangle. -/
private theorem case_ftt_ftf (C : WiringCalculus n) (hbraid : WiringBraidMixed n) :
    ComplexEquiv
      (wiringComplex n (codes false true true false true false) (ends false true true)
        (strandPotential n 3))
      (wiringComplex n (flipped false true true false true false) (ends false true true)
        (strandPotential n 3)) :=
  C.complexEquiv_of_braidMixed hbraid _ _ (crossings false true true false true false)
    (flippedCrossings false true true false true false) _ true true false false
    ![(0, 2), (0, 3), (2, 3), (1, 1), (1, 0), (2, 0), (0, 1), (0, 0), (2, 1)]
    ![(0, 2), (0, 3), (2, 3), (1, 1), (1, 0), (2, 0), (2, 1), (0, 1), (0, 0)]
    (fun v => [7, 6, 0, 1, 4, 3, 6, 8, 5, 8, 7, 2].getD (dartIndex v) 0)
    (fun v => [8, 7, 0, 1, 4, 3, 7, 6, 5, 6, 8, 2].getD (dartIndex v) 0)
    [(1, 2), (1, 3), (2, 2)]
    (fun v => [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (0, 1), (2, 1), (2, 0), (2, 1),
      (0, 0), (2, 3)].getD (dartIndex v) v)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The case `a = false`, `b = true`, `c = true`, `u = (false, true, true)` of move III for
the local wiring of a triangle. -/
private theorem case_ftt_ftt (C : WiringCalculus n) (hbraid : WiringBraidMixed n) :
    ComplexEquiv
      (wiringComplex n (codes false true true false true true) (ends false true true)
        (strandPotential n 3))
      (wiringComplex n (flipped false true true false true true) (ends false true true)
        (strandPotential n 3)) :=
  C.complexEquiv_of_braidMixed hbraid _ _ (crossings false true true false true true)
    (flippedCrossings false true true false true true) _ true true true false
    ![(0, 2), (0, 3), (2, 3), (1, 1), (1, 0), (2, 0), (0, 1), (0, 0), (2, 1)]
    ![(0, 2), (0, 3), (2, 3), (1, 1), (1, 0), (2, 0), (2, 1), (0, 1), (0, 0)]
    (fun v => [7, 6, 0, 1, 4, 3, 6, 8, 5, 8, 7, 2].getD (dartIndex v) 0)
    (fun v => [8, 7, 0, 1, 4, 3, 7, 6, 5, 6, 8, 2].getD (dartIndex v) 0)
    [(1, 2), (1, 3), (2, 2)]
    (fun v => [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (0, 1), (2, 1), (2, 0), (2, 1),
      (0, 0), (2, 3)].getD (dartIndex v) v)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The case `a = false`, `b = true`, `c = true`, `u = (true, false, false)` of move III for
the local wiring of a triangle. -/
private theorem case_ftt_tff (C : WiringCalculus n) (hbraid : WiringBraidMixed n) :
    ComplexEquiv
      (wiringComplex n (codes false true true true false false) (ends false true true)
        (strandPotential n 3))
      (wiringComplex n (flipped false true true true false false) (ends false true true)
        (strandPotential n 3)) :=
  C.complexEquiv_of_braidMixed hbraid _ _ (crossings false true true true false false)
    (flippedCrossings false true true true false false) _ true false false true
    ![(0, 2), (0, 3), (2, 3), (1, 1), (1, 0), (2, 0), (0, 1), (0, 0), (2, 1)]
    ![(0, 2), (0, 3), (2, 3), (1, 1), (1, 0), (2, 0), (2, 1), (0, 1), (0, 0)]
    (fun v => [7, 6, 0, 1, 4, 3, 6, 8, 5, 8, 7, 2].getD (dartIndex v) 0)
    (fun v => [8, 7, 0, 1, 4, 3, 7, 6, 5, 6, 8, 2].getD (dartIndex v) 0)
    [(1, 2), (1, 3), (2, 2)]
    (fun v => [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (0, 1), (2, 1), (2, 0), (2, 1),
      (0, 0), (2, 3)].getD (dartIndex v) v)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The case `a = false`, `b = true`, `c = true`, `u = (true, false, true)` of move III for
the local wiring of a triangle. -/
private theorem case_ftt_tft (C : WiringCalculus n) (hbraid : WiringBraidMixed n) :
    ComplexEquiv
      (wiringComplex n (codes false true true true false true) (ends false true true)
        (strandPotential n 3))
      (wiringComplex n (flipped false true true true false true) (ends false true true)
        (strandPotential n 3)) :=
  C.complexEquiv_of_braidMixed hbraid _ _ (crossings false true true true false true)
    (flippedCrossings false true true true false true) _ true false true true
    ![(0, 2), (0, 3), (2, 3), (1, 1), (1, 0), (2, 0), (0, 1), (0, 0), (2, 1)]
    ![(0, 2), (0, 3), (2, 3), (1, 1), (1, 0), (2, 0), (2, 1), (0, 1), (0, 0)]
    (fun v => [7, 6, 0, 1, 4, 3, 6, 8, 5, 8, 7, 2].getD (dartIndex v) 0)
    (fun v => [8, 7, 0, 1, 4, 3, 7, 6, 5, 6, 8, 2].getD (dartIndex v) 0)
    [(1, 2), (1, 3), (2, 2)]
    (fun v => [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (0, 1), (2, 1), (2, 0), (2, 1),
      (0, 0), (2, 3)].getD (dartIndex v) v)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The case `a = false`, `b = true`, `c = true`, `u = (true, true, false)` of move III for
the local wiring of a triangle. -/
private theorem case_ftt_ttf (C : WiringCalculus n) (hbraid : WiringBraidMixed n) :
    ComplexEquiv
      (wiringComplex n (codes false true true true true false) (ends false true true)
        (strandPotential n 3))
      (wiringComplex n (flipped false true true true true false) (ends false true true)
        (strandPotential n 3)) :=
  C.complexEquiv_of_braidMixed hbraid _ _ (crossings false true true true true false)
    (flippedCrossings false true true true true false) _ true false false false
    ![(0, 2), (0, 3), (2, 3), (1, 1), (1, 0), (2, 0), (0, 1), (0, 0), (2, 1)]
    ![(0, 2), (0, 3), (2, 3), (1, 1), (1, 0), (2, 0), (2, 1), (0, 1), (0, 0)]
    (fun v => [7, 6, 0, 1, 4, 3, 6, 8, 5, 8, 7, 2].getD (dartIndex v) 0)
    (fun v => [8, 7, 0, 1, 4, 3, 7, 6, 5, 6, 8, 2].getD (dartIndex v) 0)
    [(1, 2), (1, 3), (2, 2)]
    (fun v => [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (0, 1), (2, 1), (2, 0), (2, 1),
      (0, 0), (2, 3)].getD (dartIndex v) v)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The case `a = true`, `b = false`, `c = false`, `u = (false, false, true)` of move III for
the local wiring of a triangle. -/
private theorem case_tff_fft (C : WiringCalculus n) (hbraid : WiringBraidMixed n) :
    ComplexEquiv
      (wiringComplex n (codes true false false false false true) (ends true false false)
        (strandPotential n 3))
      (wiringComplex n (flipped true false false false false true) (ends true false false)
        (strandPotential n 3)) :=
  C.complexEquiv_of_braidMixed hbraid _ _ (crossings true false false false false true)
    (flippedCrossings true false false false false true) _ false true true true
    ![(2, 2), (1, 2), (1, 3), (2, 1), (0, 1), (0, 0), (1, 1), (1, 0), (2, 0)]
    ![(2, 2), (1, 2), (1, 3), (2, 1), (0, 1), (0, 0), (1, 0), (2, 0), (1, 1)]
    (fun v => [5, 4, 8, 7, 7, 6, 1, 2, 8, 3, 0, 6].getD (dartIndex v) 0)
    (fun v => [5, 4, 7, 6, 6, 8, 1, 2, 7, 3, 0, 8].getD (dartIndex v) 0)
    [(0, 3), (2, 3), (0, 2)]
    (fun v => [(0, 0), (0, 1), (2, 0), (1, 0), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1),
      (2, 2), (1, 1)].getD (dartIndex v) v)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The case `a = true`, `b = false`, `c = false`, `u = (false, true, false)` of move III for
the local wiring of a triangle. -/
private theorem case_tff_ftf (C : WiringCalculus n) (hbraid : WiringBraidMixed n) :
    ComplexEquiv
      (wiringComplex n (codes true false false false true false) (ends true false false)
        (strandPotential n 3))
      (wiringComplex n (flipped true false false false true false) (ends true false false)
        (strandPotential n 3)) :=
  C.complexEquiv_of_braidMixed hbraid _ _ (crossings true false false false true false)
    (flippedCrossings true false false false true false) _ false true false false
    ![(2, 2), (1, 2), (1, 3), (2, 1), (0, 1), (0, 0), (1, 1), (1, 0), (2, 0)]
    ![(2, 2), (1, 2), (1, 3), (2, 1), (0, 1), (0, 0), (1, 0), (2, 0), (1, 1)]
    (fun v => [5, 4, 8, 7, 7, 6, 1, 2, 8, 3, 0, 6].getD (dartIndex v) 0)
    (fun v => [5, 4, 7, 6, 6, 8, 1, 2, 7, 3, 0, 8].getD (dartIndex v) 0)
    [(0, 3), (2, 3), (0, 2)]
    (fun v => [(0, 0), (0, 1), (2, 0), (1, 0), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1),
      (2, 2), (1, 1)].getD (dartIndex v) v)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The case `a = true`, `b = false`, `c = false`, `u = (false, true, true)` of move III for
the local wiring of a triangle. -/
private theorem case_tff_ftt (C : WiringCalculus n) (hbraid : WiringBraidMixed n) :
    ComplexEquiv
      (wiringComplex n (codes true false false false true true) (ends true false false)
        (strandPotential n 3))
      (wiringComplex n (flipped true false false false true true) (ends true false false)
        (strandPotential n 3)) :=
  C.complexEquiv_of_braidMixed hbraid _ _ (crossings true false false false true true)
    (flippedCrossings true false false false true true) _ false true true false
    ![(2, 2), (1, 2), (1, 3), (2, 1), (0, 1), (0, 0), (1, 1), (1, 0), (2, 0)]
    ![(2, 2), (1, 2), (1, 3), (2, 1), (0, 1), (0, 0), (1, 0), (2, 0), (1, 1)]
    (fun v => [5, 4, 8, 7, 7, 6, 1, 2, 8, 3, 0, 6].getD (dartIndex v) 0)
    (fun v => [5, 4, 7, 6, 6, 8, 1, 2, 7, 3, 0, 8].getD (dartIndex v) 0)
    [(0, 3), (2, 3), (0, 2)]
    (fun v => [(0, 0), (0, 1), (2, 0), (1, 0), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1),
      (2, 2), (1, 1)].getD (dartIndex v) v)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The case `a = true`, `b = false`, `c = false`, `u = (true, false, false)` of move III for
the local wiring of a triangle. -/
private theorem case_tff_tff (C : WiringCalculus n) (hbraid : WiringBraidMixed n) :
    ComplexEquiv
      (wiringComplex n (codes true false false true false false) (ends true false false)
        (strandPotential n 3))
      (wiringComplex n (flipped true false false true false false) (ends true false false)
        (strandPotential n 3)) :=
  C.complexEquiv_of_braidMixed hbraid _ _ (crossings true false false true false false)
    (flippedCrossings true false false true false false) _ false false false true
    ![(2, 2), (1, 2), (1, 3), (2, 1), (0, 1), (0, 0), (1, 1), (1, 0), (2, 0)]
    ![(2, 2), (1, 2), (1, 3), (2, 1), (0, 1), (0, 0), (1, 0), (2, 0), (1, 1)]
    (fun v => [5, 4, 8, 7, 7, 6, 1, 2, 8, 3, 0, 6].getD (dartIndex v) 0)
    (fun v => [5, 4, 7, 6, 6, 8, 1, 2, 7, 3, 0, 8].getD (dartIndex v) 0)
    [(0, 3), (2, 3), (0, 2)]
    (fun v => [(0, 0), (0, 1), (2, 0), (1, 0), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1),
      (2, 2), (1, 1)].getD (dartIndex v) v)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The case `a = true`, `b = false`, `c = false`, `u = (true, false, true)` of move III for
the local wiring of a triangle. -/
private theorem case_tff_tft (C : WiringCalculus n) (hbraid : WiringBraidMixed n) :
    ComplexEquiv
      (wiringComplex n (codes true false false true false true) (ends true false false)
        (strandPotential n 3))
      (wiringComplex n (flipped true false false true false true) (ends true false false)
        (strandPotential n 3)) :=
  C.complexEquiv_of_braidMixed hbraid _ _ (crossings true false false true false true)
    (flippedCrossings true false false true false true) _ false false true true
    ![(2, 2), (1, 2), (1, 3), (2, 1), (0, 1), (0, 0), (1, 1), (1, 0), (2, 0)]
    ![(2, 2), (1, 2), (1, 3), (2, 1), (0, 1), (0, 0), (1, 0), (2, 0), (1, 1)]
    (fun v => [5, 4, 8, 7, 7, 6, 1, 2, 8, 3, 0, 6].getD (dartIndex v) 0)
    (fun v => [5, 4, 7, 6, 6, 8, 1, 2, 7, 3, 0, 8].getD (dartIndex v) 0)
    [(0, 3), (2, 3), (0, 2)]
    (fun v => [(0, 0), (0, 1), (2, 0), (1, 0), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1),
      (2, 2), (1, 1)].getD (dartIndex v) v)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The case `a = true`, `b = false`, `c = false`, `u = (true, true, false)` of move III for
the local wiring of a triangle. -/
private theorem case_tff_ttf (C : WiringCalculus n) (hbraid : WiringBraidMixed n) :
    ComplexEquiv
      (wiringComplex n (codes true false false true true false) (ends true false false)
        (strandPotential n 3))
      (wiringComplex n (flipped true false false true true false) (ends true false false)
        (strandPotential n 3)) :=
  C.complexEquiv_of_braidMixed hbraid _ _ (crossings true false false true true false)
    (flippedCrossings true false false true true false) _ false false false false
    ![(2, 2), (1, 2), (1, 3), (2, 1), (0, 1), (0, 0), (1, 1), (1, 0), (2, 0)]
    ![(2, 2), (1, 2), (1, 3), (2, 1), (0, 1), (0, 0), (1, 0), (2, 0), (1, 1)]
    (fun v => [5, 4, 8, 7, 7, 6, 1, 2, 8, 3, 0, 6].getD (dartIndex v) 0)
    (fun v => [5, 4, 7, 6, 6, 8, 1, 2, 7, 3, 0, 8].getD (dartIndex v) 0)
    [(0, 3), (2, 3), (0, 2)]
    (fun v => [(0, 0), (0, 1), (2, 0), (1, 0), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1),
      (2, 2), (1, 1)].getD (dartIndex v) v)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The case `a = true`, `b = false`, `c = true`, `u = (false, false, true)` of move III for
the local wiring of a triangle. -/
private theorem case_tft_fft (C : WiringCalculus n) (hbraid : WiringBraidMixed n) :
    ComplexEquiv
      (wiringComplex n (codes true false true false false true) (ends true false true)
        (strandPotential n 3))
      (wiringComplex n (flipped true false true false false true) (ends true false true)
        (strandPotential n 3)) :=
  C.complexEquiv_of_braidMixed hbraid _ _ (crossings true false true false false true)
    (flippedCrossings true false true false false true) _ true true false false
    ![(1, 2), (1, 3), (0, 3), (2, 1), (2, 0), (0, 0), (1, 1), (1, 0), (0, 1)]
    ![(1, 2), (1, 3), (0, 3), (2, 1), (2, 0), (0, 0), (0, 1), (1, 1), (1, 0)]
    (fun v => [5, 8, 7, 2, 7, 6, 0, 1, 4, 3, 6, 8].getD (dartIndex v) 0)
    (fun v => [5, 6, 8, 2, 8, 7, 0, 1, 4, 3, 7, 6].getD (dartIndex v) 0)
    [(0, 2), (2, 2), (2, 3)]
    (fun v => [(0, 0), (0, 1), (1, 0), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1),
      (1, 1), (0, 1)].getD (dartIndex v) v)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The case `a = true`, `b = false`, `c = true`, `u = (false, true, false)` of move III for
the local wiring of a triangle. -/
private theorem case_tft_ftf (C : WiringCalculus n) (hbraid : WiringBraidMixed n) :
    ComplexEquiv
      (wiringComplex n (codes true false true false true false) (ends true false true)
        (strandPotential n 3))
      (wiringComplex n (flipped true false true false true false) (ends true false true)
        (strandPotential n 3)) :=
  C.complexEquiv_of_braidMixed hbraid _ _ (crossings true false true false true false)
    (flippedCrossings true false true false true false) _ true false false true
    ![(1, 2), (1, 3), (0, 3), (2, 1), (2, 0), (0, 0), (1, 1), (1, 0), (0, 1)]
    ![(1, 2), (1, 3), (0, 3), (2, 1), (2, 0), (0, 0), (0, 1), (1, 1), (1, 0)]
    (fun v => [5, 8, 7, 2, 7, 6, 0, 1, 4, 3, 6, 8].getD (dartIndex v) 0)
    (fun v => [5, 6, 8, 2, 8, 7, 0, 1, 4, 3, 7, 6].getD (dartIndex v) 0)
    [(0, 2), (2, 2), (2, 3)]
    (fun v => [(0, 0), (0, 1), (1, 0), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1),
      (1, 1), (0, 1)].getD (dartIndex v) v)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The case `a = true`, `b = false`, `c = true`, `u = (false, true, true)` of move III for
the local wiring of a triangle. -/
private theorem case_tft_ftt (C : WiringCalculus n) (hbraid : WiringBraidMixed n) :
    ComplexEquiv
      (wiringComplex n (codes true false true false true true) (ends true false true)
        (strandPotential n 3))
      (wiringComplex n (flipped true false true false true true) (ends true false true)
        (strandPotential n 3)) :=
  C.complexEquiv_of_braidMixed hbraid _ _ (crossings true false true false true true)
    (flippedCrossings true false true false true true) _ true false false false
    ![(1, 2), (1, 3), (0, 3), (2, 1), (2, 0), (0, 0), (1, 1), (1, 0), (0, 1)]
    ![(1, 2), (1, 3), (0, 3), (2, 1), (2, 0), (0, 0), (0, 1), (1, 1), (1, 0)]
    (fun v => [5, 8, 7, 2, 7, 6, 0, 1, 4, 3, 6, 8].getD (dartIndex v) 0)
    (fun v => [5, 6, 8, 2, 8, 7, 0, 1, 4, 3, 7, 6].getD (dartIndex v) 0)
    [(0, 2), (2, 2), (2, 3)]
    (fun v => [(0, 0), (0, 1), (1, 0), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1),
      (1, 1), (0, 1)].getD (dartIndex v) v)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The case `a = true`, `b = false`, `c = true`, `u = (true, false, false)` of move III for
the local wiring of a triangle. -/
private theorem case_tft_tff (C : WiringCalculus n) (hbraid : WiringBraidMixed n) :
    ComplexEquiv
      (wiringComplex n (codes true false true true false false) (ends true false true)
        (strandPotential n 3))
      (wiringComplex n (flipped true false true true false false) (ends true false true)
        (strandPotential n 3)) :=
  C.complexEquiv_of_braidMixed hbraid _ _ (crossings true false true true false false)
    (flippedCrossings true false true true false false) _ true true true true
    ![(1, 2), (1, 3), (0, 3), (2, 1), (2, 0), (0, 0), (1, 1), (1, 0), (0, 1)]
    ![(1, 2), (1, 3), (0, 3), (2, 1), (2, 0), (0, 0), (0, 1), (1, 1), (1, 0)]
    (fun v => [5, 8, 7, 2, 7, 6, 0, 1, 4, 3, 6, 8].getD (dartIndex v) 0)
    (fun v => [5, 6, 8, 2, 8, 7, 0, 1, 4, 3, 7, 6].getD (dartIndex v) 0)
    [(0, 2), (2, 2), (2, 3)]
    (fun v => [(0, 0), (0, 1), (1, 0), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1),
      (1, 1), (0, 1)].getD (dartIndex v) v)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The case `a = true`, `b = false`, `c = true`, `u = (true, false, true)` of move III for
the local wiring of a triangle. -/
private theorem case_tft_tft (C : WiringCalculus n) (hbraid : WiringBraidMixed n) :
    ComplexEquiv
      (wiringComplex n (codes true false true true false true) (ends true false true)
        (strandPotential n 3))
      (wiringComplex n (flipped true false true true false true) (ends true false true)
        (strandPotential n 3)) :=
  C.complexEquiv_of_braidMixed hbraid _ _ (crossings true false true true false true)
    (flippedCrossings true false true true false true) _ true true true false
    ![(1, 2), (1, 3), (0, 3), (2, 1), (2, 0), (0, 0), (1, 1), (1, 0), (0, 1)]
    ![(1, 2), (1, 3), (0, 3), (2, 1), (2, 0), (0, 0), (0, 1), (1, 1), (1, 0)]
    (fun v => [5, 8, 7, 2, 7, 6, 0, 1, 4, 3, 6, 8].getD (dartIndex v) 0)
    (fun v => [5, 6, 8, 2, 8, 7, 0, 1, 4, 3, 7, 6].getD (dartIndex v) 0)
    [(0, 2), (2, 2), (2, 3)]
    (fun v => [(0, 0), (0, 1), (1, 0), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1),
      (1, 1), (0, 1)].getD (dartIndex v) v)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The case `a = true`, `b = false`, `c = true`, `u = (true, true, false)` of move III for
the local wiring of a triangle. -/
private theorem case_tft_ttf (C : WiringCalculus n) (hbraid : WiringBraidMixed n) :
    ComplexEquiv
      (wiringComplex n (codes true false true true true false) (ends true false true)
        (strandPotential n 3))
      (wiringComplex n (flipped true false true true true false) (ends true false true)
        (strandPotential n 3)) :=
  C.complexEquiv_of_braidMixed hbraid _ _ (crossings true false true true true false)
    (flippedCrossings true false true true true false) _ true false true true
    ![(1, 2), (1, 3), (0, 3), (2, 1), (2, 0), (0, 0), (1, 1), (1, 0), (0, 1)]
    ![(1, 2), (1, 3), (0, 3), (2, 1), (2, 0), (0, 0), (0, 1), (1, 1), (1, 0)]
    (fun v => [5, 8, 7, 2, 7, 6, 0, 1, 4, 3, 6, 8].getD (dartIndex v) 0)
    (fun v => [5, 6, 8, 2, 8, 7, 0, 1, 4, 3, 7, 6].getD (dartIndex v) 0)
    [(0, 2), (2, 2), (2, 3)]
    (fun v => [(0, 0), (0, 1), (1, 0), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1),
      (1, 1), (0, 1)].getD (dartIndex v) v)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The case `a = true`, `b = true`, `c = false`, `u = (false, false, true)` of move III for
the local wiring of a triangle. -/
private theorem case_ttf_fft (C : WiringCalculus n) (hbraid : WiringBraidMixed n) :
    ComplexEquiv
      (wiringComplex n (codes true true false false false true) (ends true true false)
        (strandPotential n 3))
      (wiringComplex n (flipped true true false false false true) (ends true true false)
        (strandPotential n 3)) :=
  C.complexEquiv_of_braidMixed hbraid _ _ (crossings true true false false false true)
    (flippedCrossings true true false false false true) _ true false false true
    ![(2, 2), (2, 3), (1, 3), (0, 1), (0, 0), (1, 0), (2, 1), (2, 0), (1, 1)]
    ![(2, 2), (2, 3), (1, 3), (0, 1), (0, 0), (1, 0), (1, 1), (2, 1), (2, 0)]
    (fun v => [4, 3, 6, 8, 5, 8, 7, 2, 7, 6, 0, 1].getD (dartIndex v) 0)
    (fun v => [4, 3, 7, 6, 5, 6, 8, 2, 8, 7, 0, 1].getD (dartIndex v) 0)
    [(0, 3), (1, 2), (0, 2)]
    (fun v => [(0, 0), (0, 1), (2, 1), (1, 1), (1, 0), (1, 1), (2, 0), (1, 3), (2, 0), (2, 1),
      (2, 2), (2, 3)].getD (dartIndex v) v)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The case `a = true`, `b = true`, `c = false`, `u = (false, true, false)` of move III for
the local wiring of a triangle. -/
private theorem case_ttf_ftf (C : WiringCalculus n) (hbraid : WiringBraidMixed n) :
    ComplexEquiv
      (wiringComplex n (codes true true false false true false) (ends true true false)
        (strandPotential n 3))
      (wiringComplex n (flipped true true false false true false) (ends true true false)
        (strandPotential n 3)) :=
  C.complexEquiv_of_braidMixed hbraid _ _ (crossings true true false false true false)
    (flippedCrossings true true false false true false) _ true true true true
    ![(2, 2), (2, 3), (1, 3), (0, 1), (0, 0), (1, 0), (2, 1), (2, 0), (1, 1)]
    ![(2, 2), (2, 3), (1, 3), (0, 1), (0, 0), (1, 0), (1, 1), (2, 1), (2, 0)]
    (fun v => [4, 3, 6, 8, 5, 8, 7, 2, 7, 6, 0, 1].getD (dartIndex v) 0)
    (fun v => [4, 3, 7, 6, 5, 6, 8, 2, 8, 7, 0, 1].getD (dartIndex v) 0)
    [(0, 3), (1, 2), (0, 2)]
    (fun v => [(0, 0), (0, 1), (2, 1), (1, 1), (1, 0), (1, 1), (2, 0), (1, 3), (2, 0), (2, 1),
      (2, 2), (2, 3)].getD (dartIndex v) v)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The case `a = true`, `b = true`, `c = false`, `u = (false, true, true)` of move III for
the local wiring of a triangle. -/
private theorem case_ttf_ftt (C : WiringCalculus n) (hbraid : WiringBraidMixed n) :
    ComplexEquiv
      (wiringComplex n (codes true true false false true true) (ends true true false)
        (strandPotential n 3))
      (wiringComplex n (flipped true true false false true true) (ends true true false)
        (strandPotential n 3)) :=
  C.complexEquiv_of_braidMixed hbraid _ _ (crossings true true false false true true)
    (flippedCrossings true true false false true true) _ true false true true
    ![(2, 2), (2, 3), (1, 3), (0, 1), (0, 0), (1, 0), (2, 1), (2, 0), (1, 1)]
    ![(2, 2), (2, 3), (1, 3), (0, 1), (0, 0), (1, 0), (1, 1), (2, 1), (2, 0)]
    (fun v => [4, 3, 6, 8, 5, 8, 7, 2, 7, 6, 0, 1].getD (dartIndex v) 0)
    (fun v => [4, 3, 7, 6, 5, 6, 8, 2, 8, 7, 0, 1].getD (dartIndex v) 0)
    [(0, 3), (1, 2), (0, 2)]
    (fun v => [(0, 0), (0, 1), (2, 1), (1, 1), (1, 0), (1, 1), (2, 0), (1, 3), (2, 0), (2, 1),
      (2, 2), (2, 3)].getD (dartIndex v) v)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The case `a = true`, `b = true`, `c = false`, `u = (true, false, false)` of move III for
the local wiring of a triangle. -/
private theorem case_ttf_tff (C : WiringCalculus n) (hbraid : WiringBraidMixed n) :
    ComplexEquiv
      (wiringComplex n (codes true true false true false false) (ends true true false)
        (strandPotential n 3))
      (wiringComplex n (flipped true true false true false false) (ends true true false)
        (strandPotential n 3)) :=
  C.complexEquiv_of_braidMixed hbraid _ _ (crossings true true false true false false)
    (flippedCrossings true true false true false false) _ true true false false
    ![(2, 2), (2, 3), (1, 3), (0, 1), (0, 0), (1, 0), (2, 1), (2, 0), (1, 1)]
    ![(2, 2), (2, 3), (1, 3), (0, 1), (0, 0), (1, 0), (1, 1), (2, 1), (2, 0)]
    (fun v => [4, 3, 6, 8, 5, 8, 7, 2, 7, 6, 0, 1].getD (dartIndex v) 0)
    (fun v => [4, 3, 7, 6, 5, 6, 8, 2, 8, 7, 0, 1].getD (dartIndex v) 0)
    [(0, 3), (1, 2), (0, 2)]
    (fun v => [(0, 0), (0, 1), (2, 1), (1, 1), (1, 0), (1, 1), (2, 0), (1, 3), (2, 0), (2, 1),
      (2, 2), (2, 3)].getD (dartIndex v) v)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The case `a = true`, `b = true`, `c = false`, `u = (true, false, true)` of move III for
the local wiring of a triangle. -/
private theorem case_ttf_tft (C : WiringCalculus n) (hbraid : WiringBraidMixed n) :
    ComplexEquiv
      (wiringComplex n (codes true true false true false true) (ends true true false)
        (strandPotential n 3))
      (wiringComplex n (flipped true true false true false true) (ends true true false)
        (strandPotential n 3)) :=
  C.complexEquiv_of_braidMixed hbraid _ _ (crossings true true false true false true)
    (flippedCrossings true true false true false true) _ true false false false
    ![(2, 2), (2, 3), (1, 3), (0, 1), (0, 0), (1, 0), (2, 1), (2, 0), (1, 1)]
    ![(2, 2), (2, 3), (1, 3), (0, 1), (0, 0), (1, 0), (1, 1), (2, 1), (2, 0)]
    (fun v => [4, 3, 6, 8, 5, 8, 7, 2, 7, 6, 0, 1].getD (dartIndex v) 0)
    (fun v => [4, 3, 7, 6, 5, 6, 8, 2, 8, 7, 0, 1].getD (dartIndex v) 0)
    [(0, 3), (1, 2), (0, 2)]
    (fun v => [(0, 0), (0, 1), (2, 1), (1, 1), (1, 0), (1, 1), (2, 0), (1, 3), (2, 0), (2, 1),
      (2, 2), (2, 3)].getD (dartIndex v) v)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The case `a = true`, `b = true`, `c = false`, `u = (true, true, false)` of move III for
the local wiring of a triangle. -/
private theorem case_ttf_ttf (C : WiringCalculus n) (hbraid : WiringBraidMixed n) :
    ComplexEquiv
      (wiringComplex n (codes true true false true true false) (ends true true false)
        (strandPotential n 3))
      (wiringComplex n (flipped true true false true true false) (ends true true false)
        (strandPotential n 3)) :=
  C.complexEquiv_of_braidMixed hbraid _ _ (crossings true true false true true false)
    (flippedCrossings true true false true true false) _ true true true false
    ![(2, 2), (2, 3), (1, 3), (0, 1), (0, 0), (1, 0), (2, 1), (2, 0), (1, 1)]
    ![(2, 2), (2, 3), (1, 3), (0, 1), (0, 0), (1, 0), (1, 1), (2, 1), (2, 0)]
    (fun v => [4, 3, 6, 8, 5, 8, 7, 2, 7, 6, 0, 1].getD (dartIndex v) 0)
    (fun v => [4, 3, 7, 6, 5, 6, 8, 2, 8, 7, 0, 1].getD (dartIndex v) 0)
    [(0, 3), (1, 2), (0, 2)]
    (fun v => [(0, 0), (0, 1), (2, 1), (1, 1), (1, 0), (1, 1), (2, 0), (1, 3), (2, 0), (2, 1),
      (2, 2), (2, 3)].getD (dartIndex v) v)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Move III for the local wiring of a triangle whose sides are not directed around it.**  When
the three strands lie in three layers, the complex of the local wiring of the triangle, over its
six outer ends, is equivalent to that of the local wiring of the flipped triangle: after the
contraction of the arcs along the sides the two wirings are the two sides of the braid
relation. -/
theorem complexEquiv_codes_flipped_of_ne (C : WiringCalculus n) (hbraid : WiringBraidMixed n)
    (a b c u₀ u₁ u₂ : Bool) (hu : ¬ (u₀ = u₁ ∧ u₁ = u₂)) (h : ¬ (a = b ∧ b = c)) :
    ComplexEquiv (wiringComplex n (codes a b c u₀ u₁ u₂) (ends a b c) (strandPotential n 3))
      (wiringComplex n (flipped a b c u₀ u₁ u₂) (ends a b c) (strandPotential n 3)) := by
  cases a <;> cases b <;> cases c <;> cases u₀ <;> cases u₁ <;> cases u₂
  · exact absurd ⟨rfl, rfl⟩ h
  · exact absurd ⟨rfl, rfl⟩ h
  · exact absurd ⟨rfl, rfl⟩ h
  · exact absurd ⟨rfl, rfl⟩ h
  · exact absurd ⟨rfl, rfl⟩ h
  · exact absurd ⟨rfl, rfl⟩ h
  · exact absurd ⟨rfl, rfl⟩ h
  · exact absurd ⟨rfl, rfl⟩ h
  · exact absurd ⟨rfl, rfl⟩ hu
  · exact case_fft_fft C hbraid
  · exact case_fft_ftf C hbraid
  · exact case_fft_ftt C hbraid
  · exact case_fft_tff C hbraid
  · exact case_fft_tft C hbraid
  · exact case_fft_ttf C hbraid
  · exact absurd ⟨rfl, rfl⟩ hu
  · exact absurd ⟨rfl, rfl⟩ hu
  · exact case_ftf_fft C hbraid
  · exact case_ftf_ftf C hbraid
  · exact case_ftf_ftt C hbraid
  · exact case_ftf_tff C hbraid
  · exact case_ftf_tft C hbraid
  · exact case_ftf_ttf C hbraid
  · exact absurd ⟨rfl, rfl⟩ hu
  · exact absurd ⟨rfl, rfl⟩ hu
  · exact case_ftt_fft C hbraid
  · exact case_ftt_ftf C hbraid
  · exact case_ftt_ftt C hbraid
  · exact case_ftt_tff C hbraid
  · exact case_ftt_tft C hbraid
  · exact case_ftt_ttf C hbraid
  · exact absurd ⟨rfl, rfl⟩ hu
  · exact absurd ⟨rfl, rfl⟩ hu
  · exact case_tff_fft C hbraid
  · exact case_tff_ftf C hbraid
  · exact case_tff_ftt C hbraid
  · exact case_tff_tff C hbraid
  · exact case_tff_tft C hbraid
  · exact case_tff_ttf C hbraid
  · exact absurd ⟨rfl, rfl⟩ hu
  · exact absurd ⟨rfl, rfl⟩ hu
  · exact case_tft_fft C hbraid
  · exact case_tft_ftf C hbraid
  · exact case_tft_ftt C hbraid
  · exact case_tft_tff C hbraid
  · exact case_tft_tft C hbraid
  · exact case_tft_ttf C hbraid
  · exact absurd ⟨rfl, rfl⟩ hu
  · exact absurd ⟨rfl, rfl⟩ hu
  · exact case_ttf_fft C hbraid
  · exact case_ttf_ftf C hbraid
  · exact case_ttf_ftt C hbraid
  · exact case_ttf_tff C hbraid
  · exact case_ttf_tft C hbraid
  · exact case_ttf_ttf C hbraid
  · exact absurd ⟨rfl, rfl⟩ hu
  · exact absurd ⟨rfl, rfl⟩ h
  · exact absurd ⟨rfl, rfl⟩ h
  · exact absurd ⟨rfl, rfl⟩ h
  · exact absurd ⟨rfl, rfl⟩ h
  · exact absurd ⟨rfl, rfl⟩ h
  · exact absurd ⟨rfl, rfl⟩ h
  · exact absurd ⟨rfl, rfl⟩ h
  · exact absurd ⟨rfl, rfl⟩ h

end Triangle

end KhovanovRozansky
