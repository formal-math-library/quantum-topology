/-
The chain maps of a third move are those homotopic to the one that simplifies and unsimplifies.
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.ThirdMoveOfRetract
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.ThirdMoveUnique

/-!
# The map of a third move by simplification

Clark, Morrison and Walker construct the map of a third move with Bar-Natan's algorithm: the complex
of one side is simplified, which cancels the states with the small circle, an isotopy carries what
is left to the other side, and there it is unsimplified.  The chain maps that
`ClarkMorrisonWalker.IsThirdMoveMap` describes by their entries are exactly those homotopic to this
composite.

## Main definitions

* `FurtherNotions.ClarkMorrisonWalker.IsSimplifyingMap`: a composite of this kind.

## Main results

* `FurtherNotions.ClarkMorrisonWalker.isThirdMoveMap_iff_homotopic`: the two descriptions agree.
* `FurtherNotions.ClarkMorrisonWalker.IsSimplifyingMap.exists_homotopyEquiv`: the composites are
  homotopy equivalences.
-/

noncomputable section

open scoped Classical

namespace FurtherNotions.ClarkMorrisonWalker

open BarNatan CategoryTheory _root_.ClarkMorrisonWalker _root_.ClarkMorrisonWalker.Triangle

variable {R : Type} [CommRing R] {ω : Rˣ} {d : ℕ} {ss : Fin d → List Bool}
  {h : Equiv.Perm (Fin 3)} {a b c : Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, b, c, !a, !b, !c] ss) []}
  {T : ∀ j, OrientedTangleDiagram (ss j)}
  {m : ℕ} {J : D.PieceRegion (withActive (moveSide h a b c false).1 T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive (moveSide h a b c false).1 T))) ≃
    D.SeamLoop (withActive (moveSide h a b c false).1 T)}
  {hJ : D.IsRegionGluing (withActive (moveSide h a b c false).1 T) J}
  {m' : ℕ} {J' : D.PieceRegion (withActive (moveSide h a b c true).1 T) → Fin m'}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive (moveSide h a b c true).1 T))) ≃
    D.SeamLoop (withActive (moveSide h a b c true).1 T)}
  {hJ' : D.IsRegionGluing (withActive (moveSide h a b c true).1 T) J'}

variable (h a b c) in
/-- The chain map **simplifies** the complex of one side of a third move and **unsimplifies** to
that of the other: the states with the small circle and those that cancel with them are removed on
one side, an isotopy carries the states that are left to the other side, and there the removed ones
are put back.  What is left is a quotient of both complexes if the orthogonal layer comes first, and
else a subcomplex of both. -/
def IsSimplifyingMap
    (φ : recordComplex R ω (D.composite (withActive _ T) J ν hJ) ⟶
      recordComplex R ω (D.composite (withActive _ T) J' ν' hJ')) : Prop :=
  if triangleCircle (heights h) (apex h) then
    ProjectsThenUnsimplifies (chainEntry φ)
      (statesDiff R ω (D.composite (withActive (moveSide h a b c false).1 T) J ν hJ))
      (statesDiff R ω (D.composite (withActive (moveSide h a b c true).1 T) J' ν' hJ'))
      (fun u => IsRetractState h (holeState (moveSide h a b c false).1 T u))
      (IsRuledMultiple D T J ν hJ J ν hJ (flip fun p q (k : R) => IncludesTo h p q ∧ IsUnit k))
      (IsRuledMultiple D T J' ν' hJ' J ν hJ (flip (IsSlideCoefficient h a b c ω⁻¹)))
      (IsHomotopicToId _)
  else SimplifiesThenIncludes (chainEntry φ)
    (statesDiff R ω (D.composite (withActive (moveSide h a b c false).1 T) J ν hJ))
    (fun u => IsRetractState h (holeState (moveSide h a b c false).1 T u))
    (IsRuledMultiple D T J ν hJ J ν hJ (fun p q (k : R) => IncludesTo h p q ∧ IsUnit k))
    (IsRuledMultiple D T J ν hJ J' ν' hJ' (IsSlideCoefficient h a b c ω))
    (IsHomotopicToId _)

variable {φ φ₀ : recordComplex R ω (D.composite (withActive _ T) J ν hJ) ⟶
  recordComplex R ω (D.composite (withActive _ T) J' ν' hJ')}

/-- **The maps of a third move are those homotopic to the map that simplifies one side and
unsimplifies to the other**, where `ω ^ 2 = -1`. -/
theorem isThirdMoveMap_iff_homotopic (hω : (ω : R) ^ 2 = -1) (hφ₀ : IsSimplifyingMap h a b c φ₀) :
    IsThirdMoveMap h a b c φ ↔ Nonempty (Homotopy φ φ₀) :=
  ⟨fun hφ => hφ.homotopic (isThirdMoveMap_of_retract hω ⟨.refl _⟩ hφ₀),
    fun H => isThirdMoveMap_of_retract hω H hφ₀⟩

/-- **A map that simplifies and unsimplifies is a homotopy equivalence.** -/
theorem IsSimplifyingMap.exists_homotopyEquiv (hω : (ω : R) ^ 2 = -1)
    (hφ₀ : IsSimplifyingMap h a b c φ₀) : ∃ e : HomotopyEquiv _ _, e.hom = φ₀ :=
  (isThirdMoveMap_of_retract hω ⟨.refl _⟩ hφ₀).exists_homotopyEquiv

end FurtherNotions.ClarkMorrisonWalker

end
