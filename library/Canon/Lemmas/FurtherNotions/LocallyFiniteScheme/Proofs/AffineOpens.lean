import Canon.DerivedGeometry.SchemeAlmostFiniteType
import Canon.Lemmas.LanglandsSpectral.ICN.PartLaft
import Canon.Lemmas.FurtherNotions.LocallyFiniteScheme.Proofs.Affine
import Canon.Lemmas.FurtherNotions.LocallyFiniteType.Proofs.AffineTruncations
import Canon.Lemmas.FurtherNotions.LocallyFiniteType.Proofs.FiniteTypeColimit

/-!
# Affine opens of prestacks locally almost of finite type

Over a field of characteristic zero, the algebra of an affine open of a prestack locally almost of
finite type is almost of finite type: the open is again locally almost of finite type, and it is the
spectrum of that algebra.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry I*, Chapter 2,
Proposition 3.5.3.

## Main results

* `FurtherNotions.LocallyFiniteScheme.isAlmostFiniteType_of_isStronglyInitial`
* `FurtherNotions.LocallyFiniteScheme.isAlmostFiniteType_of_isAffineOpenPoint`
* `DerivedGeometry.Prestack.IsSchemeAlmostFiniteType.isAlmostFiniteType`
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace FurtherNotions.LocallyFiniteScheme

open DerivedGeometry DerivedGeometry.animatedAlgebras DerivedGeometry.Prestack
open LanglandsSpectral (fullPart leftFibrations_fullPart)

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {y : Y.points _⦋0⦌}

/-- The algebra of an affine prestack locally almost of finite type is almost of finite type. -/
theorem isAlmostFiniteType_of_isStronglyInitial (hY : IsLocallyAlmostOfFiniteType Y)
    (hy : InfinityCat.IsStronglyInitial y) : IsAlmostFiniteType (Y.proj.app _ y) := by
  obtain ⟨e, he⟩ := exists_spec_isEquivalence hy
  obtain ⟨g, hg⟩ := LanglandsSpectral.exists_inverse_of_isEquivalence e he
  exact LocallyFiniteType.isAlmostFiniteType_of_isLocallyAlmostOfFiniteType
    (LanglandsSpectral.isLocallyAlmostOfFiniteType_of_isEquivalence g hg hY)
    fun _ => LocallyFiniteType.isFilteredColimitOfFinite

/-- **Affine opens of a prestack locally almost of finite type** have algebras almost of finite
type. -/
theorem isAlmostFiniteType_of_isAffineOpenPoint (hY : IsLocallyAlmostOfFiniteType Y)
    (hy : IsAffineOpenPoint Y y) : IsAlmostFiniteType (Y.proj.app _ y) := by
  obtain ⟨P, hP, h, hi⟩ := hy
  have hfwd : ∀ a b, SSet.Edge a b → a ∈ P → b ∈ P := fun _ _ d => hP.mem_of_edge d
  let Z : Prestack k := ⟨fullPart Y.obj P, leftFibrations_fullPart Y.property hfwd⟩
  have hZ : IsLocallyAlmostOfFiniteType Z :=
    LanglandsSpectral.isLocallyAlmostOfFiniteType_part hfwd hY hP
  exact isAlmostFiniteType_of_isStronglyInitial (Y := Z) (y := ⟨y, h⟩) hZ hi

/-- The affine opens of a scheme almost of finite type have algebras almost of finite type. -/
theorem _root_.DerivedGeometry.Prestack.IsSchemeAlmostFiniteType.isAlmostFiniteType
    (hY : IsSchemeAlmostFiniteType Y) (y : Y.points _⦋0⦌) (hy : IsAffineOpenPoint Y y) :
    IsAlmostFiniteType (Y.proj.app _ y) :=
  isAlmostFiniteType_of_isAffineOpenPoint hY.2.1 hy

end FurtherNotions.LocallyFiniteScheme
