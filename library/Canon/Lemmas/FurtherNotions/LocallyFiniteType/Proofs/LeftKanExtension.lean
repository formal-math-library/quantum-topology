import Canon.DerivedGeometry.CoherentSheaves
import Canon.Lemmas.FurtherNotions.LocallyFiniteType.Proofs.FiniteTypeColimit

/-!
# Prestacks locally almost of finite type as left Kan extensions

The library's notion of a laft prestack (locally almost of finite type) asks for convergence and
for the preservation of filtered colimits of `n`-truncated algebras, whatever `n`.  Gaitsgory and
Rozenblyum put in place of the second condition that the points over `n`-truncated algebras are
determined, by left Kan extension, by those over the algebras of finite type.  Over a field of
characteristic zero, and over any Noetherian `ℚ`-algebra, the two conditions agree.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry I*, Chapter 2, Sections 1.6
and 1.7.

## Main definitions

* `DerivedGeometry.Prestack.IsLeftKanExtendedFromFinite n Y`: the source's condition.

## Main results

* `DerivedGeometry.Prestack.preservesFilteredColimitsOfTruncated_iff_isLeftKanExtendedFromFinite`:
  the two conditions agree, for every prestack and every `n`.
* `DerivedGeometry.Prestack.isLocallyAlmostOfFiniteType_iff_isLeftKanExtendedFromFinite`,
  `DerivedGeometry.Prestack.isLocallyAlmostFiniteType_iff_isLeftKanExtendedFromFinite`: the source's
  definition of prestacks locally almost of finite type.
-/

universe u

open CategoryTheory SSet FurtherNotions.LocallyFiniteType

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- The points of a prestack `Y` over `n`-truncated algebras are *determined by finite type*: as a
functor from `n`-truncated algebras to spaces, `Y` is obtained from its values at the algebras of
finite type by left Kan extension.  So a map from it to another such functor `F` is the same as a
map between the two functors on the algebras of finite type.  With functors to spaces in place of
left fibrations this is the pointwise left Kan extension, by the theorem
`FurtherNotions.LocallyFiniteType.isLeftKanExtendedFromFinite_iff_isPointwiseLeftKanExtension`.

See more: gaitsgory-rozenblyum-vol1 p.142
Convention: functors to spaces are left fibrations; the left Kan extension is the value of the left adjoint of restriction, as on p.64 of the source, given by its universal property. -/
def IsLeftKanExtendedFromFinite (n : ℕ) (Y : Prestack k) : Prop :=
  IsUniversalMapTo ⊤ (finiteRestriction n Y)

variable [Algebra ℚ k] [IsNoetherianRing k]

/-- **Preserving filtered colimits means being determined by finite type**: for every prestack and
every `n`, the points over `n`-truncated algebras take filtered colimits to colimits of spaces if and
only if they come by left Kan extension from the points over the algebras of finite type. -/
theorem preservesFilteredColimitsOfTruncated_iff_isLeftKanExtendedFromFinite (n : ℕ)
    (Y : Prestack k) :
    PreservesFilteredColimitsOfTruncated n Y ↔ IsLeftKanExtendedFromFinite n Y :=
  preservesFilteredColimitsOfTruncated_iff Y
    (fun _ hA => preservesFilteredColimitsOfTruncated_of_isAlmostFiniteType hA n)
    isFilteredColimitOfFinite

/-- **The laft prestacks of the source are those of the library**: `Y` is locally almost of finite
type exactly when convergence holds and, whatever `n`, the points of `Y` over `n`-truncated algebras
come by left Kan extension from those over the algebras of finite type. -/
theorem isLocallyAlmostOfFiniteType_iff_isLeftKanExtendedFromFinite (Y : Prestack k) :
    IsLocallyAlmostOfFiniteType Y ↔ IsConvergent Y ∧ ∀ n, IsLeftKanExtendedFromFinite n Y :=
  and_congr_right fun _ => forall_congr' fun n =>
    preservesFilteredColimitsOfTruncated_iff_isLeftKanExtendedFromFinite n Y

/-- **The laft derived schemes of the source are those of the library**: the condition is the one
on the prestack, convergence together with left Kan extension from the algebras of finite type. -/
theorem isLocallyAlmostFiniteType_iff_isLeftKanExtendedFromFinite (Y : Prestack k) :
    IsLocallyAlmostFiniteType Y ↔ IsConvergent Y ∧ ∀ n, IsLeftKanExtendedFromFinite n Y :=
  isLocallyAlmostOfFiniteType_iff_isLeftKanExtendedFromFinite Y

end DerivedGeometry.Prestack

end
