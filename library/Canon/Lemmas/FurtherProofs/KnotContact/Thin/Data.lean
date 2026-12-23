/-
What the counts of discs give for the algebra of a thin knot that follows a braid word.
-/
import Canon.Lemmas.NgDGA.Markov
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Annulus
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Blocks
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Units

/-!
# Thin data

The strands of a thin knot follow the blocks of a braid word, each for `q` steps, over one half of
the circle, and rest over the other one.  The discs of a step and those over the resting half depend
on the letter of the step alone.  So the differentials of all these knots are given by the same
integers, `StepCounts`, which are not known but for a few of them.

The strands are numbered from top to bottom at the beginning of each block; the numbers change after
its last step.  The knot is cut on the strand `0` in the step `1`, and a disc that passes there is
multiplied by a unit `l`.

## Main definitions

* `KnotContact.Thin.StepCounts n`: the integers.
* `KnotContact.Thin.StepCounts.IsTriangular D N`: what is known of them.
* `KnotContact.Thin.IsThin D q β U μ l d X Y ξ η`: the differential `d` of the knot along `β`.
-/

noncomputable section

namespace KnotContact.Thin

open Braid NgDGA Windows

variable {n m : ℕ}

/-- The strand of a letter that passes outside of the other one: the upper one for a generator. -/
def outer (g : Fin (n - 1) × Bool) : Fin n :=
  if g.2 then lowStrand g.1 else highStrand g.1

/-- The strand of a letter that passes inside. -/
def inner (g : Fin (n - 1) × Bool) : Fin n :=
  if g.2 then highStrand g.1 else lowStrand g.1

theorem outer_ne_inner (g : Fin (n - 1) × Bool) : outer g ≠ inner g := by
  rcases g with ⟨k, _ | _⟩
  · exact (lowStrand_ne_highStrand k).symm
  · exact lowStrand_ne_highStrand k

/-- The two strands of a letter, the outer one first. -/
def outward (g : Fin (n - 1) × Bool) : OffDiag (Fin n) :=
  ⟨(outer g, inner g), outer_ne_inner g⟩

/-- The two strands of a letter, the inner one first. -/
def inward (g : Fin (n - 1) × Bool) : OffDiag (Fin n) :=
  ⟨(inner g, outer g), (outer_ne_inner g).symm⟩

namespace Blocks

/-- The letter of the step `s`, if each block has `q` steps. -/
def letter (β : Blocks n) (q : ℕ) (s : ZMod (2 * m)) : Option (Fin (n - 1) × Bool) :=
  β.getD (s.val / q) none

/-- The change of the numbers of the strands after the step `s`. -/
def renumber (β : Blocks n) (q : ℕ) (s : ZMod (2 * m)) : Equiv.Perm (Fin n) :=
  if q ∣ s.val + 1 then (β.letter q s).elim 1 fun g => BraidGroup.adjSwap n g.1 else 1

/-- The short chord `p` at the narrow slice before the step `s`, or after it, in the numbers of the
strands before the step. -/
def short (β : Blocks n) (q : ℕ) (s : ZMod (2 * m)) : OffDiag (Fin n) × Bool → SlicedChord n m
  | (p, false) => .a s p
  | (p, true) => .a (s + 1) (pairMap (β.renumber q s) p)

end Blocks

/-- The integers that count discs: those of the steps through letters, and those over the half where
the strands rest. -/
structure StepCounts (n : ℕ) where
  /-- The differential of the short chord `p` in the step `k` through the letter `g`, in the short
  chords before the step, with `false`, and after it, with `true`. -/
  short (k : ℕ) (g : Fin (n - 1) × Bool) (p : OffDiag (Fin n)) :
    FreeAlgebra ℤ (OffDiag (Fin n) × Bool)
  /-- The discs from a long chord that ends on the outer strand to one that ends on the inner
  strand, where both begin on the resting strand `j`.  Their words have a short chord and then a
  long one, each before the step or after it. -/
  finish (k : ℕ) (g : Fin (n - 1) × Bool) (j : Fin n) (u v : Bool) : ℤ
  /-- The discs from a long chord that begins on the outer strand to one that begins on the inner
  strand, where both end on the resting strand `i`.  Their words have a long chord and then a short
  one. -/
  start (k : ℕ) (g : Fin (n - 1) × Bool) (i : Fin n) (u v : Bool) : ℤ
  /-- The half turns over the resting half, backwards and forwards round the axis: on and above the
  diagonal the covector goes up, on and below it the covector goes down. -/
  turn : Bool → Weight ℤ (Fin n)

namespace StepCounts

/-- What is known of the integers.  A short chord bounds its neighbours and products of shorter
ones; those between the two strands of a letter bound their neighbours alone.  When these neighbours
are identified, the number of discs from one long chord to another one does not depend on the
resting strand.  The four numbers of half turns without corners agree. -/
structure IsTriangular (D : StepCounts n) (N : ℤ) : Prop where
  short : ∀ k g, ∃ rank : OffDiag (Fin n) → ℕ, ∀ p, ∃ x y : ℤˣ,
    D.short k g p - ((x : ℤ) • FreeAlgebra.ι ℤ (p, false) + (y : ℤ) • FreeAlgebra.ι ℤ (p, true)) ∈
      Submodule.span ℤ {z | ∃ w : List (OffDiag (Fin n) × Bool),
        2 ≤ w.length ∧ (∀ a ∈ w, rank a.1 < rank p) ∧ z = (w.map (FreeAlgebra.ι ℤ)).prod}
  finish : ∀ k g, ∃ x y : ℤˣ, D.short k g (outward g) =
      (x : ℤ) • FreeAlgebra.ι ℤ (outward g, false) + (y : ℤ) • FreeAlgebra.ι ℤ (outward g, true) ∧
    ∃ ν : ℤ, ∀ j, ∑ v, (y * D.finish k g j false v - x * D.finish k g j true v) = ν
  start : ∀ k g, ∃ x y : ℤˣ, D.short k g (inward g) =
      (x : ℤ) • FreeAlgebra.ι ℤ (inward g, false) + (y : ℤ) • FreeAlgebra.ι ℤ (inward g, true) ∧
    ∃ ν : ℤ, ∀ i, ∑ v, (y * D.start k g i v false - x * D.start k g i v true) = ν
  turn_α : ∀ b i j, j < i → (D.turn b).α i j = 0
  turn_β : ∀ b i j, i < j → (D.turn b).β i j = 0
  turn_δ : ∀ b, (D.turn b).δ = N
  turn_γ : ∀ b, (D.turn b).γ = N

variable {R : Type*} [CommRing R]

/-- The half turns over the resting half as a matrix of cords: `u` and `v` are the weights of those
where the covector goes up and down. -/
def halfTurn (D : StepCounts n) (b : Bool) (u v : R) : Matrix (Fin n) (Fin n) (CordAlg R (Fin n)) :=
  weighted (fun i j => u * (D.turn b).α i j + v * (D.turn b).β i j)
    (u * (D.turn b).δ + v * (D.turn b).γ) (FreeAlgebra.ι R)

/-- The words with a long chord in the differentials of the long chords of the step `s`, with `M`
and `N` in the places of the long chords before and after the step. -/
def long (D : StepCounts n) (q : ℕ) (β : Blocks n) (l : Rˣ) (s : ZMod (2 * m))
    (M N : Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))) :
    Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m)) :=
  let r : ZMod (2 * m) := opposite s
  let c : Bool → Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))
    | false => M
    | true => fun i j =>
      (((if r = 1 then firstScale l i else 1) * (if s = 1 then firstScale l j else 1)⁻¹ : Rˣ) : R) •
        N (β.renumber q r i) (β.renumber q s j)
  fun i j => c false i j - c true i j +
    ((β.letter q r).elim 0 fun g => if i = outer g then ∑ u, ∑ v,
      (D.finish r.val g j u v : R) •
        (FreeAlgebra.ι R (β.short q r (outward g, u)) * c v (inner g) j) else 0) +
    (β.letter q s).elim 0 fun g => if j = outer g then ∑ u, ∑ v,
      (D.start s.val g i u v : R) •
        (c u i (inner g) * FreeAlgebra.ι R (β.short q s (inward g, v))) else 0

end StepCounts

/-- The values `d` are the differential of a thin knot that follows `β`, with `q` steps for each
block.  Long chords at narrow slices bound the half turns `X` and `Y` over the two halves of the
circle, those at wide slices the half turns `ξ` and `η`, and each kind is flat by itself. -/
structure IsThin {R : Type*} [CommRing R] (D : StepCounts n) (q : ℕ) (β : Blocks n) (U μ l : Rˣ)
    (d : SlicedChord n m → FreeAlgebra R (SlicedChord n m))
    (X Y ξ η : ZMod (2 * m) → Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))) : Prop where
  isSemifree : IsSemifree SlicedChord.degree d
  b_rest : ∀ s p, β.letter q s = none → d (.b s p) = FreeAlgebra.ι R (.a s p) -
    (if s = 1 then ((firstScale l p.1.1 * (firstScale l p.1.2)⁻¹ : Rˣ) : R) else 1) •
      FreeAlgebra.ι R (.a (s + 1) p)
  b : ∀ s p g, β.letter q s = some g →
    d (.b s p) = FreeAlgebra.lift ℤ (FreeAlgebra.ι R ∘ β.short q s) (D.short s.val g p)
  c : ∀ s i j, d (.c s i j) = X s i j + Y s i j
  e : ∀ s i j, d (.e s i j) =
    D.long q β l s (longChords R s) (longChords R (s + 1)) i j + ξ s i j + η s i j
  X_mem : ∀ s i j, X s i j ∈ arc R (s - 1) (m + 2)
  Y_mem : ∀ s i j, Y s i j ∈ arc R (opposite s - 1) (m + 2)
  ξ_mem : ∀ s i j, ξ s i j ∈ arc R (s - 1) (m + 3)
  η_mem : ∀ s i j, η s i j ∈ arc R (opposite s - 1) (m + 3)
  X_homog : ∀ s, MatHomog SlicedChord.degree 0 (X s)
  Y_homog : ∀ s, MatHomog SlicedChord.degree 0 (Y s)
  ξ_homog : ∀ s, MatHomog SlicedChord.degree 1 (ξ s)
  η_homog : ∀ s, MatHomog SlicedChord.degree 1 (η s)
  flat_X : ∀ s, D.long q β l s (X s) (X (s + 1)) + (ξ s).map (signedDer SlicedChord.degree d) = 0
  flat_Y : ∀ s, D.long q β l s (Y s) (Y (s + 1)) + (η s).map (signedDer SlicedChord.degree d) = 0
  turn_X : (X m).map (collapse R) = D.halfTurn true (U : R) μ
  turn_Y : (Y 0).map (collapse R) = D.halfTurn false 1 (μ : R)

end KnotContact.Thin
