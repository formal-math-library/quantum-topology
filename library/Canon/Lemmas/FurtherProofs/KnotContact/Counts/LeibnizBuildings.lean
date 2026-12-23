/-
Buildings of discs of a symplectisation with two positive punctures.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.Products

/-!
# Buildings of the Leibniz rule

The discs of a symplectisation with two positive punctures, at chords `a` and `c`, break in three
ways.  A disc with one positive puncture hangs at one of them; or it lies on top, positive at `a`,
and the other disc hangs at its last puncture; or it is positive at `c`, and the other disc hangs at
its first puncture.

## Main definitions

* `KnotContact.DiscKind.Count.LeftJoin`, `KnotContact.DiscKind.Count.RightJoin`: the buildings with
  a disc on top, with their words, signs and neighbourhoods.
* `KnotContact.DiscKind.Count.leftValue`, `KnotContact.DiscKind.Count.rightValue`: the sums of their
  signs at their words.
-/

open scoped LaurentPolynomial OnePoint

noncomputable section

namespace KnotContact.DiscKind.Count

variable {X : Type} {𝒟 : DiscKind X X} {𝒟₀ : DiscKind (X × X) X} (C : 𝒟.Count) (P : 𝒟₀.Count)
  (a : X × X)

/-- A disc of `C` on top of a disc of `P`, at the chord at infinity of the latter. -/
structure LeftJoin where
  /-- The disc on top. -/
  top : C.index a.1
  /-- The letter where the other disc hangs. -/
  letter : Fin (𝒟.arity (C.disc top))
  /-- The disc below. -/
  centre : P.index (𝒟.chord (C.disc top) letter, a.2)
  /-- It is the last letter. -/
  letter_add_one : (letter : ℕ) + 1 = 𝒟.arity (C.disc top)

/-- A disc of `C` on top of a disc of `P`, at the second positive puncture of the latter. -/
structure RightJoin where
  /-- The disc on top. -/
  top : C.index a.2
  /-- The letter where the other disc hangs. -/
  letter : Fin (𝒟.arity (C.disc top))
  /-- The disc below. -/
  centre : P.index (a.1, 𝒟.chord (C.disc top) letter)
  /-- It is the first letter. -/
  letter_eq : (letter : ℕ) = 0

variable {C P a}

/-- The joint word of the two discs. -/
def LeftJoin.word (t : LeftJoin C P a) : ChordWord X :=
  C.toDiscCount.wordBefore t.top t.letter * P.toDiscCount.word t.centre

/-- The joint word of the two discs. -/
def RightJoin.word (t : RightJoin C P a) : ChordWord X :=
  P.toDiscCount.word t.centre * C.toDiscCount.wordAfter t.top t.letter

/-- The joint exponent of the two discs. -/
def LeftJoin.fibre (t : LeftJoin C P a) : ℤ :=
  C.fibre t.top + P.fibre t.centre

/-- The joint exponent of the two discs. -/
def RightJoin.fibre (t : RightJoin C P a) : ℤ :=
  C.fibre t.top + P.fibre t.centre

/-- The product of the signs of the two discs. -/
def LeftJoin.sign (t : LeftJoin C P a) : ℤ :=
  C.sign t.top * P.sign t.centre

/-- The product of the signs of the two discs. -/
def RightJoin.sign (t : RightJoin C P a) : ℤ :=
  C.sign t.top * P.sign t.centre

variable (C P a) in
/-- The buildings with a disc on top at infinity, the joint word `w` and the joint exponent `m`. -/
def LeftJoined (w : ChordWord X) (m : ℤ) : Type :=
  {t : LeftJoin C P a // t.word = w ∧ t.fibre = m}

variable (C P a) in
/-- The buildings with a disc on top at the second positive puncture, the joint word `w` and the
joint exponent `m`. -/
def RightJoined (w : ChordWord X) (m : ℤ) : Type :=
  {t : RightJoin C P a // t.word = w ∧ t.fibre = m}

/-- The maps near such a building. -/
def leftNhd {w : ChordWord X} {m : ℤ} (t : LeftJoined C P a w m) : ℝ → Set (𝒟₀.Moduli a w m) :=
  buildingNhd 𝒟.scalings 𝒟₀.scalings _ (𝒟.map (C.disc t.1.top))
    (fun _ : Unit => 𝒟₀.map (P.disc t.1.centre))
    (fun _ => ((𝒟.puncture (C.disc t.1.top) t.1.letter : ℝ) : OnePoint ℝ)) fun _ => ∞

/-- The maps near such a building; `second` gives the second positive puncture of the disc below. -/
def rightNhd (second : 𝒟₀.Disc → ℝ) {w : ChordWord X} {m : ℤ} (t : RightJoined C P a w m) :
    ℝ → Set (𝒟₀.Moduli a w m) :=
  buildingNhd 𝒟₀.scalings 𝒟.scalings _ (𝒟₀.map (P.disc t.1.centre))
    (fun _ : Unit => 𝒟.map (C.disc t.1.top))
    (fun _ => ((second (P.disc t.1.centre) : ℝ) : OnePoint ℝ))
    fun _ => ((𝒟.puncture (C.disc t.1.top) t.1.letter : ℝ) : OnePoint ℝ)

variable (C P a)

/-- The sum of the signs at the words, for the buildings with a disc on top at infinity. -/
def leftValue : WordAlgebra ℤ[T;T⁻¹] X :=
  ∑ᶠ t : LeftJoin C P a, (t.sign • LaurentPolynomial.T t.fibre : ℤ[T;T⁻¹]) •
    MonoidAlgebra.of ℤ[T;T⁻¹] _ t.word

/-- The sum of the signs at the words, for the buildings with a disc on top at the second positive
puncture. -/
def rightValue : WordAlgebra ℤ[T;T⁻¹] X :=
  ∑ᶠ t : RightJoin C P a, (t.sign • LaurentPolynomial.T t.fibre : ℤ[T;T⁻¹]) •
    MonoidAlgebra.of ℤ[T;T⁻¹] _ t.word

end KnotContact.DiscKind.Count

end
