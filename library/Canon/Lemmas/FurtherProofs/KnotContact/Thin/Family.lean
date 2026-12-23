/-
What the counts of discs give for the differentials of all thin knots that follow words in blocks.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.WordCount
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.CutFraming
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.FlatWords

/-!
# Families of thin knots

One structure near that of the quadric serves the thin knots of all words with a given number of
blocks.  The differential of a chord has a flat part, from the discs that join short chords, or long
ones, and two parts of half turns over the two halves of the circle.  The discs over a step, and
those over the half where the strands rest, depend on the letters there alone.

## Main definitions

* `KnotContact.Thin.IsThinFamily flat half ε`: the parts of the differentials of a family, with
  their words, the dependence on the letters, and the integers of the shortest words.
-/

noncomputable section

namespace KnotContact.Thin

open NgDGA Windows Braid

variable {n m : ℕ}

namespace Blocks

/-- There are `M` blocks, the first and the last one are empty, and the strands close up to one. -/
structure IsClosed (M : ℕ) (β : Blocks n) : Prop where
  length_eq : β.length = M
  first : β.getD 0 none = none
  last : β.getD (M - 1) none = none
  sameCycle : ∀ i j, (β.slot M).SameCycle i j

/-- The exponents of the loop along the knot with the covector pointing away from the axis. -/
def loopClass (β : Blocks n) : Fin 3 → ℤ :=
  let e := (BraidGroup.exponentSum n (BraidGroup.mk n (FreeGroup.mk β.reduceOption))).toAdd
  ![1, e, (n - e - 1) / 2]

open Classical in
/-- The exponents of a flat word `w` of the chord `x`.  The knot is cut on the strand `0` in the
step `1`. -/
def flatClass (β : Blocks n) (x : SlicedChord n m) (w : List (SlicedChord n m)) : Fin 3 → ℤ :=
  if (∃ p, x = .b 1 p) ∨ ∃ i j, x = .e 1 i j ∨ x = .e (opposite 1) i j then
    (w.map (SlicedChord.firstEnds 2)).sum • β.loopClass else 0

/-- The long chord between two strands at the narrow slices before the step `s`, or after it, in the
numbers of the strands before the step. -/
def long (β : Blocks n) (q : ℕ) (s : ZMod (2 * m)) (i j : Fin n) : Bool → SlicedChord n m
  | false => .c s i j
  | true => .c (s + 1) (β.renumber q (opposite s) i) (β.renumber q s j)

end Blocks

/-- The exponents of a half turn over the resting half: forwards round the axis for `σ = 1`, and up
with the covector for `δ = 1`. -/
def turnClass (σ δ : ℤˣ) : Fin 3 → ℤ :=
  ![0, if δ = 1 then 0 else 1, if σ = -1 ∧ δ = 1 then 1 else 0]

/-- The slice whose long chords have half turns over the resting half in the direction `σ`. -/
def restSlice (m : ℕ) (σ : ℤˣ) : ZMod (2 * m) :=
  if σ = 1 then 0 else (m : ZMod (2 * m))

section Parts

variable {M q : ℕ}
  (flat : Blocks n → SlicedChord n (M * q) → FreeAlgebra Coefficient (SlicedChord n (M * q)))
  (half : Blocks n → ℤˣ → SlicedChord n (M * q) → FreeAlgebra Coefficient (SlicedChord n (M * q)))

/-- The words of the discs between two narrow slices, `flat β`, and of the half turns in the
direction `σ`, `half β σ`. -/
structure HasFamilyWords : Prop where
  /-- The words of the flat discs and their classes. -/
  flat_word : ∀ β, β.IsClosed M → ∃ length : SlicedChord n (M * q) → ℝ, ∀ x w a,
    wordCount w a (flat β x) ≠ 0 → β.FlatWord q length x w ∧ a = β.flatClass x w ∧
      (w.map SlicedChord.degree).sum + 1 = x.degree
  /-- The letters of the half turns. -/
  half_word : ∀ β, β.IsClosed M → ∀ σ x w a, wordCount w a (half β σ x) ≠ 0 →
    x.IsLong ∧ (∀ y ∈ w, y ∈ x.halfChords σ) ∧ (w.map SlicedChord.degree).sum + 1 = x.degree
  /-- The half turns over the resting half have at most one letter. -/
  rest_word : ∀ β, β.IsClosed M → ∀ σ i j w a,
    wordCount w a (half β σ (.c (restSlice (M * q) σ) i j)) ≠ 0 → ∃ δ, a = turnClass σ δ ∧
      (i = j ∧ w = [] ∨ ∃ s p, p.1 = (i, j) ∧ w = [.a s p] ∧ if δ = 1 then i < j else j < i)
  /-- The turns round the axis along a disc, in half turns: once along the knot they vanish. -/
  turns : ∀ β, β.IsClosed M → ∃ g : SlicedChord n (M * q) → ZMod (2 * n), ∀ x,
    flat β x ∈ homog Coefficient g (g x) ∧
      ∀ σ : ℤˣ, half β σ x ∈ homog Coefficient g (g x + (σ : ℤ))

/-- The discs over a step, and those over the resting half, are the same for all blocks with the
same letters there. -/
structure IsFamilyLocal : Prop where
  /-- The flat discs of short chords depend on the letter of the step. -/
  flat_b : ∀ β β', β.IsClosed M → β'.IsClosed M → ∀ s p, s ≠ 1 → β.letter q s = β'.letter q s →
    flat β (.b s p) = flat β' (.b s p)
  /-- Those of long chords depend on the letters at their ends. -/
  flat_e : ∀ β β', β.IsClosed M → β'.IsClosed M → ∀ s i j, s ≠ 1 → opposite s ≠ 1 →
    β.letter q s = β'.letter q s → β.letter q (opposite s) = β'.letter q (opposite s) →
    flat β (.e s i j) = flat β' (.e s i j)
  /-- The half turns over the resting half are the same for all blocks. -/
  half_c : ∀ β β', β.IsClosed M → β'.IsClosed M → ∀ σ i j,
    half β σ (.c (restSlice (M * q) σ) i j) = half β' σ (.c (restSlice (M * q) σ) i j)

/-- The integers of the shortest words.  The two strips from a chord at a wide slice to its
neighbours, before and after the step, have the signs `ε`: those of the short chords between two
strands at rest, and those of the long chords. -/
structure HasFamilyStrips (ε : Option (OffDiag (Fin n)) → Bool → ℤˣ) : Prop where
  /-- The two strips of a short chord between strands at rest. -/
  strip_rest : ∀ β, β.IsClosed M → ∀ s p v, β.letter q s = none →
    wordCount [β.short q s (p, v)] (β.flatClass (.b s p) [β.short q s (p, v)]) (flat β (.b s p)) =
      ε (some p) v
  /-- Those of a short chord in a step through a letter. -/
  strip_letter : ∀ β, β.IsClosed M → ∀ s g p v, β.letter q s = some g →
    IsUnit (wordCount [β.short q s (p, v)] 0 (flat β (.b s p)))
  /-- Those of a long chord. -/
  strip_long : ∀ β, β.IsClosed M → ∀ s i j v,
    wordCount [β.long q s i j v] (β.flatClass (.e s i j) [β.long q s i j v]) (flat β (.e s i j)) =
      ε none v
  /-- The number of half turns without letters over the resting half. -/
  turn : ∃ N : ℤ, ∀ β, β.IsClosed M → ∀ σ δ i,
    wordCount [] (turnClass σ δ) (half β σ (.c (restSlice (M * q) σ) i i)) = N

/-- The differentials of the thin knots that follow `M` blocks of `q` steps have the parts `flat β`
and `half β σ`. -/
structure IsThinFamily (ε : Option (OffDiag (Fin n)) → Bool → ℤˣ) : Prop extends
    HasFamilyWords flat half, IsFamilyLocal flat half, HasFamilyStrips flat half ε where
  /-- They are differentials. -/
  isSemifree : ∀ β, β.IsClosed M →
    IsSemifree SlicedChord.degree fun x => flat β x + half β 1 x + half β (-1) x

end Parts

end KnotContact.Thin

end
