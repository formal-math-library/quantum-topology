/-
What the counts of discs give for a thin knot and a point of its axis.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.WordAlgebra
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.TripleMap
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Data
import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# The triple of a thin knot and a point of its axis

Each strand of a thin knot is joined to a point of the axis at every slice.  In a step from one
narrow slice to the next one these chords stay the same, but for the strand of a letter that passes
outside of the other one, which gets a multiple of the other one.  At the ends of the blocks the
product of a chord from the point and a chord to the point is the short chord between their strands.

The covector of a chord has an angle in the normal plane, from outwards by right-handed turns.
Chords from the point have the angle `0`, and those to it are given the angle `-π`.  A short chord
is given an angle in `(-π, π]` at its end, and at its beginning the same one, less a full turn if
the chord goes down.  With these capping paths no classes of the torus are seen in the products.

## Main definitions

* `KnotContact.Thin.AxisNames`: names for the chords that enter in the triple.
* `KnotContact.Thin.TripleValues`: the values that give a triple.
* `KnotContact.Thin.AxisChoice`: the choices of capping paths and signs.
* `KnotContact.Thin.HasShortRelations`: the relations of its short chords.
* `KnotContact.Thin.HasMixedRelations`: those of the chords from the point and to the point.
* `KnotContact.Thin.IsAxisTriple`: the values are those of a thin knot along a braid word.
* `KnotContact.Thin.TripleValues.HasShortProducts`: the products are short chords up to signs.
-/

noncomputable section

namespace KnotContact.Thin

open Multiplicative MulOpposite Braid NgDGA Set

variable {n m : ℕ} {A₀ A₁ B₀ B₁ C₁ C₂ : Type}

/-- Names for the chords of a thin knot and a point of its axis that enter in the triple. -/
structure AxisNames (n m : ℕ) (A₀ A₁ B₀ B₁ C₁ C₂ : Type) where
  /-- The short chords at the narrow slices. -/
  short : ZMod (2 * m) × OffDiag (Fin n) ≃ A₀
  /-- The short chords at the wide slices, and the long ones at the narrow slices. -/
  pure : (ZMod (2 * m) × OffDiag (Fin n)) ⊕ (ZMod (2 * m) × Fin n × Fin n) ≃ A₁
  /-- The chords from the point to the strands at the narrow slices. -/
  toNarrow : ZMod (2 * m) × Fin n ≃ B₀
  /-- The same at the wide slices. -/
  toWide : ZMod (2 * m) × Fin n ≃ B₁
  /-- The chords to the point from the strands at the narrow slices. -/
  fromNarrow : ZMod (2 * m) × Fin n ≃ C₁
  /-- The same at the wide slices. -/
  fromWide : ZMod (2 * m) × Fin n ≃ C₂

/-- The values that give a triple: the differentials in lowest degree and the product. -/
structure TripleValues (A₀ A₁ B₀ B₁ C₁ C₂ : Type) where
  /-- The relations of the ring. -/
  pure : A₁ → ChordAlgebra A₀
  /-- The relations of the left module. -/
  toKnot : B₁ → B₀ →₀ ChordAlgebra A₀
  /-- The relations of the right module. -/
  fromKnot : C₂ → C₁ →₀ ChordAlgebra A₀
  /-- The products of two chords of lowest degree. -/
  product : B₀ → C₁ → ChordAlgebra A₀

/-- A class of the torus in the free algebra. -/
def classElement (γ : Multiplicative (ℤ × ℤ)) : ChordAlgebra A₀ :=
  wordElement (Monoid.Coprod.inl γ)

/-- The choices of capping paths and signs as they are seen in the steps of a thin knot. -/
structure AxisChoice (n m : ℕ) where
  /-- The class of the way along a strand through a step. -/
  passage : ZMod (2 * m) → Fin n → Multiplicative (ℤ × ℤ)
  /-- The sign of this way, for chords from the point. -/
  sign : ZMod (2 * m) → Fin n → ℤˣ
  /-- One for a short chord at a narrow slice that goes down, and zero for one that goes up. -/
  down : ZMod (2 * m) → OffDiag (Fin n) → ℤ

section Steps

variable (N : AxisNames n m A₀ A₁ B₀ B₁ C₁ C₂) (C : AxisChoice n m) (β : Blocks n) (q : ℕ)
  (s : ZMod (2 * m))

/-- The short chord `p` at the narrow slice before the step `s`, or after it, in the numbers of the
strands before the step. -/
def AxisNames.shortAt (p : OffDiag (Fin n)) : Bool → ChordAlgebra A₀
  | false => wordElement (chordLetter (N.short (s, p)))
  | true => classElement (C.passage s p.1.1) *
      wordElement (chordLetter (N.short (s + 1, pairMap (β.renumber q s) p))) *
        classElement (C.passage s p.1.2)⁻¹

/-- The turn that the capping paths of this chord make if it goes down. -/
def AxisChoice.turnAt (p : OffDiag (Fin n)) : Bool → ChordAlgebra A₀
  | false => classElement (ofAdd (0, -C.down s p))
  | true => classElement (ofAdd (0, -C.down (s + 1) (pairMap (β.renumber q s) p)))

/-- The chord from the point to the strand `i` at the narrow slice before the step `s`, or after
it. -/
def AxisNames.toAt (i : Fin n) : Bool → B₀ →₀ ChordAlgebra A₀
  | false => Finsupp.single (N.toNarrow (s, i)) 1
  | true => Finsupp.single (N.toNarrow (s + 1, β.renumber q s i)) (classElement (C.passage s i))

/-- The chord to the point from the strand `i` at the narrow slice before the step `s`, or after
it. -/
def AxisNames.fromAt (i : Fin n) : Bool → C₁ →₀ ChordAlgebra A₀
  | false => Finsupp.single (N.fromNarrow (s, i)) 1
  | true => Finsupp.single (N.fromNarrow (s + 1, β.renumber q s i)) (classElement (C.passage s i)⁻¹)

end Steps

namespace Blocks

/-- The exponent sum of the word. -/
def exponent (β : Blocks n) : ℤ :=
  (β.reduceOption.countP fun a => a.2 = true : ℤ) - β.reduceOption.countP fun a => a.2 = false

end Blocks

namespace TripleValues

variable (T : TripleValues A₀ A₁ B₀ B₁ C₁ C₂) (N : AxisNames n m A₀ A₁ B₀ B₁ C₁ C₂)

/-- The relations of the short chords at the wide slices that are at most one block away from the
narrow slice `s`. -/
def nearIdeal (q : ℕ) (s : ZMod (2 * m)) : TwoSidedIdeal (ChordAlgebra A₀) :=
  .span {z | ∃ (d : ℤ) (p : OffDiag (Fin n)), |d| ≤ q ∧ z = T.pure (N.pure (.inl (s + d, p)))}

/-- The relations of all short chords, and words in short chords and a relation of a long one with a
rank less than `r`. -/
def lowerIdeal (rank : ZMod (2 * m) × Fin n × Fin n → ℕ) (r : ℕ) :
    TwoSidedIdeal (ChordAlgebra A₀) :=
  .span (range (fun p => T.pure (N.pure (.inl p))) ∪ {z | ∃ c a w, rank c < r ∧
    (z = wordElement (chordLetter a) * w * T.pure (N.pure (.inr c)) ∨
      z = T.pure (N.pure (.inr c)) * w * wordElement (chordLetter a))})

end TripleValues

/-- The relations of the short chords at the wide slices. -/
structure HasShortRelations (N : AxisNames n m A₀ A₁ B₀ B₁ C₁ C₂) (C : AxisChoice n m)
    (β : Blocks n) (q : ℕ) (T : TripleValues A₀ A₁ B₀ B₁ C₁ C₂) : Prop where
  /-- A short chord at a wide slice bounds its neighbours and words in shorter ones. -/
  short : ∀ s, ∃ rank : OffDiag (Fin n) → ℕ, ∀ p, ∃ (x : Bool → ℤˣ)
    (γ γ' : Bool → Multiplicative (ℤ × ℤ)), T.pure (N.pure (.inl (s, p))) -
        ∑ b, (x b : ℤ) • (classElement (γ b) * N.shortAt C β q s p b * classElement (γ' b)) ∈
      Subring.closure (range classElement ∪
        {z | ∃ r b, rank r < rank p ∧ z = N.shortAt C β q s r b})
  /-- There is a chord in each word of this relation. -/
  short_mem : ∀ s p, T.pure (N.pure (.inl (s, p))) ∈
    TwoSidedIdeal.span (range fun a => wordElement (chordLetter a))
  /-- The short chord to the outer strand of a letter from the inner one bounds its neighbours. -/
  short_outward : ∀ s g, β.letter q s = some g → ∃ (x : Bool → ℤˣ) (γ : Multiplicative (ℤ × ℤ)),
    T.pure (N.pure (.inl (s, outward g))) = (∑ b, (x b : ℤ) •
      (N.shortAt C β q s (outward g) b * C.turnAt β q s (outward g) b)) * classElement γ
  /-- So does the one to the inner strand. -/
  short_inward : ∀ s g, β.letter q s = some g → ∃ (x : Bool → ℤˣ) (γ : Multiplicative (ℤ × ℤ)),
    T.pure (N.pure (.inl (s, inward g))) = classElement γ * ∑ b, (x b : ℤ) •
      (C.turnAt β q s (inward g) b * N.shortAt C β q s (inward g) b)

/-- The relations of the chords between the point and the strands at the wide slices. -/
structure HasMixedRelations (N : AxisNames n m A₀ A₁ B₀ B₁ C₁ C₂) (C : AxisChoice n m)
    (β : Blocks n) (q : ℕ) (T : TripleValues A₀ A₁ B₀ B₁ C₁ C₂) : Prop where
  /-- A chord from the point at a wide slice bounds its neighbours, if its strand is not the outer
  one of a letter. -/
  toKnot : ∀ s i, (∀ g, β.letter q s = some g → i ≠ outer g) →
    ∃ x : ℤˣ, T.toKnot (N.toWide (s, i)) =
      (x : ℤ) • (N.toAt C β q s i false - (C.sign s i : ℤ) • N.toAt C β q s i true)
  /-- That of the outer strand of a letter also bounds multiples of those of the inner one. -/
  toKnot_outer : ∀ s g, β.letter q s = some g → ∃ (x : ℤˣ) (ν : Bool → Bool → ℤ),
    T.toKnot (N.toWide (s, outer g)) =
      (x : ℤ) • (N.toAt C β q s (outer g) false -
        (C.sign s (outer g) : ℤ) • N.toAt C β q s (outer g) true) +
      ∑ b, ∑ c, ν b c • (N.shortAt C β q s (outward g) b * C.turnAt β q s (outward g) b) •
        N.toAt C β q s (inner g) c
  /-- A chord to the point at a wide slice bounds its neighbours, if its strand is not the outer one
  of a letter. -/
  fromKnot : ∀ s i, (∀ g, β.letter q s = some g → i ≠ outer g) → ∃ x : Bool → ℤˣ,
    T.fromKnot (N.fromWide (s, i)) = ∑ b, (x b : ℤ) • N.fromAt C β q s i b
  /-- That of the outer strand of a letter also bounds multiples of those of the inner one. -/
  fromKnot_outer : ∀ s g, β.letter q s = some g → ∃ (x : Bool → ℤˣ) (ν : Bool → Bool → ℤ),
    T.fromKnot (N.fromWide (s, outer g)) =
      ∑ b, (x b : ℤ) • N.fromAt C β q s (outer g) b +
      ∑ b, ∑ c, ν b c • op (C.turnAt β q s (inward g) b * N.shortAt C β q s (inward g) b) •
        N.fromAt C β q s (inner g) c

/-- The values `T` are those of a thin knot along the word of `β`, with `q` steps for each block,
and of a point of its axis. -/
structure IsAxisTriple (N : AxisNames n m A₀ A₁ B₀ B₁ C₁ C₂) (C : AxisChoice n m) (β : Blocks n)
    (q : ℕ) (T : TripleValues A₀ A₁ B₀ B₁ C₁ C₂) : Prop extends HasShortRelations N C β q T,
    HasMixedRelations N C β q T where
  /-- At the ends of the blocks the strands are numbered from top to bottom. -/
  down_eq : ∀ s p, q ∣ s.val → C.down s p = if p.1.2 < p.1.1 then 1 else 0
  /-- The class of the way along the knot. -/
  prod_passage : ∏ s ∈ Finset.range (2 * m), ∏ i, C.passage s i = ofAdd (1, β.exponent)
  /-- The product with a relation of the left module at the same slice. -/
  near_left : ∀ s i j, extendProduct T.product (T.toKnot (N.toWide (s, i)))
    (Finsupp.single (N.fromNarrow (s, j)) 1) ∈ T.nearIdeal N q s
  /-- The product with a relation of the right module at the same slice. -/
  near_right : ∀ s i j, extendProduct T.product (Finsupp.single (N.toNarrow (s + 1, i)) 1)
    (T.fromKnot (N.fromWide (s, j))) ∈ T.nearIdeal N q s
  /-- The product with a relation of the left module that is not next to the opposite slice. -/
  far : ∀ s t i j, s ≠ opposite t → s + 1 ≠ opposite t →
    extendProduct T.product (T.toKnot (N.toWide (s, i))) (Finsupp.single (N.fromNarrow (t, j)) 1) ∈
      TwoSidedIdeal.span (range fun p => T.pure (N.pure (.inl p)))
  /-- Just before and just after the opposite slice there are multiples of the long chord, between
  the same classes.  If the chord to the outer strand of a letter bounds multiples of that to the
  inner one, then the long chords to the inner strand have lower ranks than those to the outer
  one. -/
  long : ∃ rank : ZMod (2 * m) × Fin n × Fin n → ℕ,
    (∀ s g j, β.letter q s = some g →
      (∃ x : ℤˣ, T.toKnot (N.toWide (s, outer g)) = (x : ℤ) • (N.toAt C β q s (outer g) false -
        (C.sign s (outer g) : ℤ) • N.toAt C β q s (outer g) true)) ∨
      rank (opposite s, inner g, j) < rank (opposite s, outer g, j) ∧
        rank (opposite (s + 1), β.renumber q s (inner g), j) <
          rank (opposite (s + 1), β.renumber q s (outer g), j)) ∧
    ∀ s i j, ∃ (κ κ' : ℤ) (γ γ' : Multiplicative (ℤ × ℤ)),
      let t := opposite (s + 1)
      let i' := β.renumber q s i
      let c := classElement γ * T.pure (N.pure (.inr (t, i', j))) * classElement γ'
      extendProduct T.product (T.toKnot (N.toWide (s, i)))
          (Finsupp.single (N.fromNarrow (t, j)) 1) - κ • (classElement (C.passage s i) * c) ∈
            T.lowerIdeal N rank (rank (t, i', j)) ∧
        extendProduct T.product (T.toKnot (N.toWide (s + 1, i')))
          (Finsupp.single (N.fromNarrow (t, j)) 1) - κ' • c ∈
            T.lowerIdeal N rank (rank (t, i', j))

/-- At the ends of the blocks the products of the chords from the point and to the point are the
short chords between their strands, up to signs. -/
structure TripleValues.HasShortProducts (T : TripleValues A₀ A₁ B₀ B₁ C₁ C₂)
    (N : AxisNames n m A₀ A₁ B₀ B₁ C₁ C₂) (q : ℕ) : Prop where
  self : ∀ s i, q ∣ s.val → ∃ x : ℤˣ, T.product (N.toNarrow (s, i)) (N.fromNarrow (s, i)) -
    (x : ℤ) • (1 + classElement (ofAdd (0, 1))) ∈ T.nearIdeal N q s
  short : ∀ s (p : OffDiag (Fin n)), q ∣ s.val → ∃ x : ℤˣ,
    T.product (N.toNarrow (s, p.1.1)) (N.fromNarrow (s, p.1.2)) -
      (x : ℤ) • wordElement (chordLetter (N.short (s, p))) ∈ T.nearIdeal N q s

end KnotContact.Thin

end
