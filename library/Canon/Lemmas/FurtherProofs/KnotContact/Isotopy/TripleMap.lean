/-
Maps of the triples of enhanced knot contact homology in lowest degree.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Cord.Official
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.WordAlgebra

/-!
# Maps of triples

The counts of a cobordism give values on the chords of lowest degree of one knot in the algebra and
the modules of another one.

## Main definitions

* `KnotContact.LinkChoices.LowestValues D D'`: values on the chords of lowest degree.
* `KnotContact.LinkChoices.LowestValues.IsTripleMap`: they give a map of the triples.
-/

noncomputable section

namespace KnotContact.LinkChoices

variable {K K' : SpaceKnot} {D : LinkChoices K} {D' : LinkChoices K'}

section Letters

variable (hD : D.HasFiniteCounts)

/-- The class of a pure chord of degree `0`. -/
def pureClass (a : PureChord K D.point 0) : RingKK hD :=
  toCokernelRing (dA hD) (wordElement (chordLetter a))

/-- The class of a chord of degree `0` to `K` from the point. -/
def toKnotClass (b : ToKnotChord K D.point 0) : ModKp hD :=
  leftClass (dA hD) (dB hD) (Finsupp.single b 1)

/-- The class of a chord of degree `1` to the point from `K`. -/
def fromKnotClass (c : FromKnotChord K D.point 1) : ModPK hD :=
  rightClass (dA hD) (dC hD) (Finsupp.single c 1)

end Letters

variable (D D') in
/-- Values on the chords of lowest degree of `D` in the algebra and the modules of `D'`. -/
structure LowestValues where
  /-- The values on the pure chords. -/
  pure : PureChord K D.point 0 → ChordAlgebra (PureChord K' D'.point 0)
  /-- The values on the chords to `K` from the point. -/
  toKnot : ToKnotChord K D.point 0 →
    ToKnotChord K' D'.point 0 →₀ ChordAlgebra (PureChord K' D'.point 0)
  /-- The values on the chords to the point from `K`. -/
  fromKnot : FromKnotChord K D.point 1 →
    FromKnotChord K' D'.point 1 →₀ ChordAlgebra (PureChord K' D'.point 0)

namespace LowestValues

variable (F : LowestValues D D')

/-- The values on combinations of chords to `K`, coefficients on the left. -/
def left (x : ToKnotChord K D.point 0 →₀ ChordAlgebra (PureChord K D.point 0)) :
    ToKnotChord K' D'.point 0 →₀ ChordAlgebra (PureChord K' D'.point 0) :=
  x.sum fun b r => wordHom F.pure r • F.toKnot b

/-- The values on combinations of chords from `K`, coefficients on the right. -/
def right (y : FromKnotChord K D.point 1 →₀ ChordAlgebra (PureChord K D.point 0)) :
    FromKnotChord K' D'.point 1 →₀ ChordAlgebra (PureChord K' D'.point 0) :=
  y.sum fun c s => MulOpposite.op (wordHom F.pure s) • F.fromKnot c

/-- The values give a map of the triples that carries the product to the product. -/
structure IsTripleMap (hD : D.HasFiniteCounts) (hD' : D'.HasFiniteCounts) : Prop where
  /-- Relations of the ring go to relations. -/
  pure : ∀ c, toCokernelRing (dA hD') (wordHom F.pure (dA hD c)) = 0
  /-- Relations of the left module go to relations. -/
  toKnot : ∀ c, leftClass (dA hD') (dB hD') (F.left (dB hD c)) = 0
  /-- Relations of the right module go to relations. -/
  fromKnot : ∀ c, rightClass (dA hD') (dC hD') (F.right (dC hD c)) = 0
  /-- The product of two chords goes to the product of their values. -/
  product : ∀ b c, toCokernelRing (dA hD') (wordHom F.pure
      (toDegreeZero (product hD ⟨b.1, b.2.1⟩ ⟨c.1, c.2.1⟩))) =
    lowestProduct hD' (F.toKnot b) (F.fromKnot c)

end LowestValues

end KnotContact.LinkChoices

end
