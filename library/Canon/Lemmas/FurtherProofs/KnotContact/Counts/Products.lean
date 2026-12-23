/-
Buildings of discs with two positive punctures.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.Kinds

/-!
# Buildings with two positive punctures

The discs of a cobordism with two positive punctures, at chords `a` and `c`, have a third sort of
ends: a disc of the lower data with two positive punctures, on top of which hang two discs of the
cobordism, one positive at `a` by its last negative puncture and one positive at `c` by its first.

## Main definitions

* `KnotContact.DiscKind.Count.Joined`: these buildings, with their signs and neighbourhoods.
* `KnotContact.DiscKind.Count.joinedValue`: the sum of their signs at their words.
-/

open scoped LaurentPolynomial OnePoint

noncomputable section

namespace KnotContact

namespace DiscCount

variable {R X Y : Type} [CommRing R] (C : DiscCount R X Y) {c : X} (D : C.disc c)
  (k : Fin (C.arity D))

/-- The word of a disc before its letter `k`. -/
def wordBefore : ChordWord Y :=
  Monoid.Coprod.inl (C.arc D 0) * ((List.ofFn fun i =>
    chordLetter (C.chord D i) * Monoid.Coprod.inl (C.arc D i.succ)).take k).prod

/-- The word of a disc after its letter `k`. -/
def wordAfter : ChordWord Y :=
  Monoid.Coprod.inl (C.arc D k.succ) * ((List.ofFn fun i =>
    chordLetter (C.chord D i) * Monoid.Coprod.inl (C.arc D i.succ)).drop (k + 1)).prod

end DiscCount

namespace DiscKind.Count

variable {X Y : Type} {𝒟 : DiscKind X Y} {𝒟₀ : DiscKind (Y × Y) Y} (F : 𝒟.Count) (P : 𝒟₀.Count)
  (a : X × X)

/-- Two discs of `F` on top of a disc of `P`, with the letters where they hang: the last letter of
the first disc and the first letter of the second one. -/
structure Join where
  /-- The disc on top at the puncture at infinity. -/
  left : F.index a.1
  /-- The disc on top at the second positive puncture. -/
  right : F.index a.2
  /-- The last letter of the first one. -/
  leftEnd : Fin (𝒟.arity (F.disc left))
  /-- The first letter of the second one. -/
  rightEnd : Fin (𝒟.arity (F.disc right))
  /-- The disc below. -/
  centre : P.index (𝒟.chord (F.disc left) leftEnd, 𝒟.chord (F.disc right) rightEnd)
  /-- It is the last letter. -/
  leftEnd_add_one : (leftEnd : ℕ) + 1 = 𝒟.arity (F.disc left)
  /-- It is the first letter. -/
  rightEnd_eq : (rightEnd : ℕ) = 0

variable {F P a}

/-- The joint word of the three discs. -/
def Join.word (t : Join F P a) : ChordWord Y :=
  F.toDiscCount.wordBefore t.left t.leftEnd * P.toDiscCount.word t.centre *
    F.toDiscCount.wordAfter t.right t.rightEnd

/-- The joint exponent of the three discs. -/
def Join.fibre (t : Join F P a) : ℤ :=
  F.fibre t.left + P.fibre t.centre + F.fibre t.right

/-- The product of the signs of the three discs. -/
def Join.sign (t : Join F P a) : ℤ :=
  F.sign t.left * P.sign t.centre * F.sign t.right

variable (F P a) in
/-- The sum of the signs at the words. -/
def joinedValue : WordAlgebra ℤ[T;T⁻¹] Y :=
  ∑ᶠ t : Join F P a, (t.sign • LaurentPolynomial.T t.fibre : ℤ[T;T⁻¹]) •
    MonoidAlgebra.of ℤ[T;T⁻¹] _ t.word

variable (F P a) in
/-- The buildings with the joint word `w` and the joint exponent `m`. -/
def Joined (w : ChordWord Y) (m : ℤ) : Type :=
  {t : Join F P a // t.word = w ∧ t.fibre = m}

/-- The maps near such a building, among the discs of the kind `𝒟'`; `second` gives the second
positive puncture of the disc below.  Near that disc the covectors are small: only large multiples
of them are near its own. -/
def joinedNhd {𝒟' : DiscKind (X × X) Y} (second : 𝒟₀.Disc → ℝ) {w : ChordWord Y} {m : ℤ}
    (t : Joined F P a w m) : ℝ → Set (𝒟'.Moduli a w m) := fun ε =>
  buildingNhd {c | c ∈ 𝒟₀.scalings ∧ ε⁻¹ < (c : ℝ)} 𝒟.scalings _ (𝒟₀.map (P.disc t.1.centre))
    ![𝒟.map (F.disc t.1.left), 𝒟.map (F.disc t.1.right)]
    ![∞, ((second (P.disc t.1.centre) : ℝ) : OnePoint ℝ)]
    ![((𝒟.puncture (F.disc t.1.left) t.1.leftEnd : ℝ) : OnePoint ℝ),
      ((𝒟.puncture (F.disc t.1.right) t.1.rightEnd : ℝ) : OnePoint ℝ)] ε

end DiscKind.Count

end KnotContact

end
