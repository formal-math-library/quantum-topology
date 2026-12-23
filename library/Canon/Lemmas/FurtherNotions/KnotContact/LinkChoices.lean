/-
The choices that are made before the discs of enhanced knot contact homology are counted.
-/
import Canon.KnotContact.Enhanced

/-!
# The choices of enhanced knot contact homology

Generic data, capping paths and capping operators are chosen before discs are counted.  The proofs
begin with such choices alone; that they have counts and a product on homology, so that they give
the triple `KnotContact.EnhancedKCHData`, is shown later (`KnotContact.LinkChoices.enhanced`).

## Main definitions

* `KnotContact.LinkChoices K`: generic data for `K`, with the choices that give words and signs.
* `KnotContact.LinkChoices.HasFiniteCounts`: the discs to be counted are finite in number and have
  one signed count.
* `KnotContact.LinkChoices.RingKK`, `ModKp`, `ModPK`, `mu`: the triple and the product on chains.
* `KnotContact.LinkChoices.IsWellDefined`: the counts exist and the product descends.
* `KnotContact.LinkChoices.IsomorphicFixingTorus`: isomorphism of the triples.
-/

noncomputable section

namespace KnotContact

/-- A product on representatives descends along the maps `left` and `right` to classes. -/
def Descends {X Y M N R : Type} (left : X → M) (right : Y → N) (product : X → Y → R) : Prop :=
  ∀ x₁ x₂ y₁ y₂, left x₁ = left x₂ → right y₁ = right y₂ → product x₁ y₁ = product x₂ y₂

/-- Two triples with products are isomorphic by maps that preserve the product and fix the classes
of the torus.  Each is given by a ring `R` with the images `torus` of the classes, a left module
`M` and a right module `N` with the maps `left`, `right` from their representatives, and the
product on representatives: a ring isomorphism `f`, isomorphisms `g`, `h` of the modules over it,
and `f (μ (x, y)) = μ' (g x, h y)` for all representatives. -/
def AreIsomorphicFixingTorus {R R' M M' N N' X X' Y Y' : Type} [Ring R] [Ring R'] [AddCommGroup M]
    [Module R M] [AddCommGroup M'] [Module R' M'] [AddCommGroup N] [Module Rᵐᵒᵖ N]
    [AddCommGroup N'] [Module R'ᵐᵒᵖ N'] (torus : Multiplicative (ℤ × ℤ) → R) (left : X → M)
    (right : Y → N) (product : X → Y → R) (torus' : Multiplicative (ℤ × ℤ) → R')
    (left' : X' → M') (right' : Y' → N') (product' : X' → Y' → R') : Prop :=
  ∃ (f : R ≃+* R') (g : M ≃+ M') (h : N ≃+ N'),
    (∀ r x, g (r • x) = f r • g x) ∧
      (∀ r y, h (MulOpposite.op r • y) = MulOpposite.op (f r) • h y) ∧
      (∀ γ, f (torus γ) = torus' γ) ∧
      ∀ x y x' y', g (left x) = left' x' → h (right y) = right' y' →
        f (product x y) = product' x' y'

/-- The choices that are made before discs are counted for an oriented knot in `ℝ³`: a point off the
knot, generic data for the link of its conormal torus and the fibre sphere, capping paths, which
make the arcs of a disc into classes of the torus, and capping and cocapping operators, which sign
the discs. -/
structure LinkChoices (K : SpaceKnot) where
  /-- The point off the knot. -/
  point : Space
  /-- The almost complex structure. -/
  acs : Phase → Phase →L[ℝ] Phase
  /-- The data are generic. -/
  isRegular : IsRegularLinkStructure K point acs
  /-- The Seifert normal field. -/
  normal : ℝ → Space
  /-- The capping paths. -/
  coord : LinkChord K point → Bool → ℝ × ℝ
  /-- They are capping paths. -/
  isEndCoordinates : IsEndCoordinates K normal point coord
  /-- The capping operators. -/
  cap : LinkChord K point → EndOperator
  /-- They are capping operators. -/
  isCapping : ∀ c, IsCapping acs c (cap c)
  /-- The cocapping operators of the chords to `p` from `K`, the only ones at which a counted
  disc has a finite positive puncture. -/
  cocap : AnyFromKnotChord K point → EndOperator
  /-- They are cocapping operators, coherent with the capping ones. -/
  isCocapping : ∀ c, IsCocapping acs c.1 (cocap c) ∧ AreCoherent acs c.1 (cap c.1) (cocap c)

namespace LinkChoices

variable {K K' : SpaceKnot} (D : LinkChoices K) (D' : LinkChoices K')

theorem isSeifertNormal : IsSeifertNormal K D.normal :=
  D.isEndCoordinates.isSeifertNormal

/-- The discs that enter in the triple and in the product have signed counts: for every chord one
degree above the lowest ones those that its differential counts, and for every pair of mixed
chords those with the two as positive punctures, are finitely many, and one value is the sum of
their signs at their words. -/
structure HasFiniteCounts : Prop where
  /-- The discs from a pure chord of degree `1` have one signed count. -/
  count_dA : ∀ c : PureChord K D.point 1, ∃! x,
    IsSignedCount D.cap (insertedCocap D.cap D.cocap) (IsDifferentialDisc (J := D.acs) c.1)
      (HasPureWord D.normal D.coord) wordElement x
  /-- The discs from a chord to `K` from `p` of degree `1` have one signed count. -/
  count_dB : ∀ c : ToKnotChord K D.point 1, ∃! x,
    IsSignedCount D.cap (insertedCocap D.cap D.cocap) (IsDifferentialDisc (J := D.acs) c.1)
      (HasToKnotWord D.normal D.coord) mixedElement x
  /-- The discs from a chord to `p` from `K` of degree `2` have one signed count. -/
  count_dC : ∀ c : FromKnotChord K D.point 2, ∃! x,
    IsSignedCount D.cap (insertedCocap D.cap D.cocap) (IsDifferentialDisc (J := D.acs) c.1)
      (HasFromKnotWord D.normal D.coord) mixedElement x
  /-- The discs with two positive punctures at mixed chords have one signed count. -/
  count_product : ∀ (a : AnyToKnotChord K D.point) (c : AnyFromKnotChord K D.point), ∃! x,
    IsSignedCount D.cap (insertedCocap D.cap D.cocap) (IsProductDisc (J := D.acs) a.1 c.1)
      (HasProductWord D.normal D.coord) wordElement x

variable {D D'} (hD : D.HasFiniteCounts)

/-- The differential on pure chords of degree `1`: the count of rigid discs, the only one for the
choices made. -/
def dA (c : PureChord K D.point 1) : ChordAlgebra (PureChord K D.point 0) :=
  (hD.count_dA c).exists.choose

/-- The differential on chords to `K` from `p` of degree `1`. -/
def dB (c : ToKnotChord K D.point 1) :
    ToKnotChord K D.point 0 →₀ ChordAlgebra (PureChord K D.point 0) :=
  (hD.count_dB c).exists.choose

/-- The differential on chords to `p` from `K` of degree `2`. -/
def dC (c : FromKnotChord K D.point 2) :
    FromKnotChord K D.point 1 →₀ ChordAlgebra (PureChord K D.point 0) :=
  (hD.count_dC c).exists.choose

/-- The product of two mixed chords: the count of rigid discs with both as positive punctures. -/
def product (a : AnyToKnotChord K D.point) (c : AnyFromKnotChord K D.point) :
    ChordAlgebra (AnyPureChord K D.point) :=
  (hD.count_product a c).exists.choose

/-- The ring `R_KK` of the triple. -/
abbrev RingKK : Type :=
  CokernelRing (dA hD)

/-- The left `R_KK`-module `R_Kp`. -/
abbrev ModKp : Type :=
  LeftHomology (dA hD) (dB hD)

/-- The right `R_KK`-module `R_pK`. -/
abbrev ModPK : Type :=
  RightHomology (dA hD) (dC hD)

/-- The product `μ` on words with one mixed chord, of all degrees. -/
def mu (x : AnyToKnotChord K D.point →₀ ChordAlgebra (AnyPureChord K D.point))
    (y : AnyFromKnotChord K D.point →₀ ChordAlgebra (AnyPureChord K D.point)) :
    ChordAlgebra (AnyPureChord K D.point) :=
  extendProduct (product hD) x y

/-- The product on chains of lowest degree, with values in the ring `R_KK`. -/
def lowestProduct (x : ToKnotChord K D.point 0 →₀ ChordAlgebra (PureChord K D.point 0))
    (y : FromKnotChord K D.point 1 →₀ ChordAlgebra (PureChord K D.point 0)) : RingKK hD :=
  toCokernelRing (dA hD) (toDegreeZero (mu hD (fromLowest x) (fromLowest y)))

variable (D D')

/-- The product gives a map `R_Kp ⊗ R_pK → R_KK`: the counts exist, and chains of lowest degree with
the same classes in the modules have products with one class in the ring. -/
def IsWellDefined : Prop :=
  ∃ hD : D.HasFiniteCounts,
    Descends (leftClass (dA hD) (dB hD) : _ → ModKp hD) (rightClass (dA hD) (dC hD) : _ → ModPK hD)
      (lowestProduct hD)

/-- An isomorphism of the triples of two knots that preserves the product and is the identity on
`ℤ[l^±1, m^±1]`: both choices have their counts, and there are a ring isomorphism of the rings
`R_KK`, isomorphisms of the left and of the right module over it, and the equation
`f [μ (x, y)] = [μ' (g x, h y)]`. -/
def IsomorphicFixingTorus : Prop :=
  ∃ (hD : D.HasFiniteCounts) (hD' : D'.HasFiniteCounts),
    AreIsomorphicFixingTorus (torusClass (dA hD))
      (leftClass (dA hD) (dB hD) : _ → ModKp hD) (rightClass (dA hD) (dC hD) : _ → ModPK hD)
      (lowestProduct hD)
      (torusClass (dA hD'))
      (leftClass (dA hD') (dB hD') : _ → ModKp hD') (rightClass (dA hD') (dC hD') : _ → ModPK hD')
      (lowestProduct hD')

end LinkChoices

end KnotContact
