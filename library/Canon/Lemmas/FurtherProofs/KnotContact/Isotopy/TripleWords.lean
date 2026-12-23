/-
The words that give the triple of enhanced knot contact homology.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.CountData
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.LeadingDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.TripleMap

/-!
# Words and triples

The boundary of a disc on a conormal torus and a fibre sphere changes from one to the other at the
mixed chords alone.  So in lowest degree the words are those of the triple: pure chords, with one
mixed chord at the end or at the beginning.

## Main definitions

* `KnotContact.IsComposable`: words along the boundary of a disc.
* `KnotContact.DiscKind.Count.HasPathWords`: counts with such words.
* `KnotContact.pureWords`, `KnotContact.leftWords`, `KnotContact.rightWords`: the chains of the
  triple as words.
* `KnotContact.LinkChoices.IsChoice`: the choices of given data.
* `KnotContact.LinkChoices.HasValues`: counts whose values are those of given data.
* `KnotContact.LinkChoices.LowestValues.IsReadFrom`: values in lowest degree as words.
-/

open scoped LaurentPolynomial

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {p : Space}

/-- The classes `β` with the chords `b` between them can be read along a boundary that begins on the
torus if `s` holds, and ends there if `t` does: each arc has both ends on the torus, or both on the
fibre sphere, where its class is zero. -/
def IsComposable (s t : Prop) {k : ℕ} (β : Fin (k + 1) → Multiplicative (ℤ × ℤ))
    (b : Fin k → LinkChord K p) : Prop :=
  let source : Fin (k + 1) → Prop := Fin.cons s fun i => (b i).start ∈ unitConormal K
  source = Fin.snoc (fun i => (b i).finish ∈ unitConormal K) t ∧ ∀ j, source j ∨ β j = 1

/-- The words of the discs at `a` can be read from `s a` to `t a`, their degree is `n` less than
`deg a`, and `U` is set to one. -/
def DiscKind.Count.HasPathWords {X : Type} {𝒟 : DiscKind X (LinkChord K p)} (C : 𝒟.Count)
    (s t : X → Prop) (deg : X → ℕ) (n : ℕ) : Prop :=
  ∀ a (i : C.index a), IsComposable (s a) (t a) (C.arc i) (𝒟.chord (C.disc i)) ∧
    ∑ j, (𝒟.chord (C.disc i) j).degree + n = deg a ∧ C.fibre i = 0

/-- Words in chords with a property as words in all chords. -/
def pureWords {P : LinkChord K p → Prop} :
    ChordAlgebra {c // P c} →+* WordAlgebra ℤ[T;T⁻¹] (LinkChord K p) :=
  (MonoidAlgebra.lift ℤ (WordAlgebra ℤ[T;T⁻¹] (LinkChord K p)) (ChordWord {c // P c})
    ((MonoidAlgebra.of ℤ[T;T⁻¹] _).comp (Monoid.Coprod.map (MonoidHom.id _)
      (FreeMonoid.map Subtype.val)))).toRingHom

/-- Combinations of chords to `K` from the point, coefficients on the left, as words. -/
def leftWords (x : ToKnotChord K p 0 →₀ ChordAlgebra (PureChord K p 0)) :
    WordAlgebra ℤ[T;T⁻¹] (LinkChord K p) :=
  x.sum fun b r => pureWords r * MonoidAlgebra.of _ _ (chordLetter b.1)

/-- Combinations of chords to the point from `K`, coefficients on the right, as words. -/
def rightWords (y : FromKnotChord K p 1 →₀ ChordAlgebra (PureChord K p 0)) :
    WordAlgebra ℤ[T;T⁻¹] (LinkChord K p) :=
  y.sum fun c s => MonoidAlgebra.of _ _ (chordLetter c.1) * pureWords s

namespace LinkChoices

variable {K' : SpaceKnot}

/-- The choices of `M` are those of the data `D`. -/
structure IsChoice (D : LinkChoices K) (M : CountData K D.point (LinkChord K D.point)) :
    Prop where
  /-- The normal field. -/
  normal_eq : M.coordinates.normal = D.normal
  /-- The capping paths. -/
  framing : M.coordinates.IsChordFraming D.coord M.framing
  /-- `U` is set to one. -/
  exponent_eq : M.exponent = 0
  /-- The capping operators. -/
  cap_eq : M.cap = D.cap
  /-- They are generic. -/
  isGeneric : M.IsGenericProduct (insertedCocap D.cap D.cocap) D.acs

/-- The values `v` of the discs with one positive puncture and `m` of those with two are those of
the data. -/
structure HasValues {D : LinkChoices K} (hD : D.HasFiniteCounts)
    (v : LinkChord K D.point → WordAlgebra ℤ[T;T⁻¹] (LinkChord K D.point))
    (m : LinkChord K D.point × LinkChord K D.point →
      WordAlgebra ℤ[T;T⁻¹] (LinkChord K D.point)) : Prop where
  /-- The relations of the ring. -/
  pure : ∀ c : PureChord K D.point 1, v c.1 = pureWords (dA hD c)
  /-- The relations of the left module. -/
  toKnot : ∀ c : ToKnotChord K D.point 1, v c.1 = leftWords (dB hD c)
  /-- The relations of the right module. -/
  fromKnot : ∀ c : FromKnotChord K D.point 2, v c.1 = rightWords (dC hD c)
  /-- The product. -/
  product : ∀ (b : AnyToKnotChord K D.point) (c : AnyFromKnotChord K D.point),
    m (b.1, c.1) = pureWords (product hD b c)

/-- The values `φ` of a cobordism on the chords of lowest degree, the sign `κ` being that of the
chords from `K`. -/
structure LowestValues.IsReadFrom {D : LinkChoices K} {D' : LinkChoices K'}
    (F : LowestValues D D') (κ : ℤˣ)
    (φ : LinkChord K D.point → WordAlgebra ℤ[T;T⁻¹] (LinkChord K' D'.point)) : Prop where
  /-- The values on the pure chords. -/
  pure : ∀ a, φ a.1 = pureWords (F.pure a)
  /-- The values on the chords to `K` from the point. -/
  toKnot : ∀ b, φ b.1 = leftWords (F.toKnot b)
  /-- The values on the chords to the point from `K`. -/
  fromKnot : ∀ c, φ c.1 = (κ : ℤ) • rightWords (F.fromKnot c)

end LinkChoices

end KnotContact

end
