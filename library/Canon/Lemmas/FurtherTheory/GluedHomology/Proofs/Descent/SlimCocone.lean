/-
Left Kan extensions from disks, read on slices.
-/
import Canon.Lemmas.FurtherTheory.GluedHomology.Proofs.Formal.Extension
import Canon.Lemmas.FurtherTheory.GluedHomology.Proofs.Small.MemberSlices

/-!
# Left Kan extension from disks, on the slice over a manifold

For a functor on the manifolds of a class that is left Kan extended from disks, its cocone on the
part over disks of the slice over a manifold, instead of the fat slice of the definition, is a
colimit cylinder as well.

## Main results

* `FurtherTheory.GluedHomology.quasicategory_disksPart`
* `FurtherTheory.GluedHomology.isColimitCylinder_slimCocone_disksPart`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat

noncomputable section

namespace FurtherTheory.GluedHomology

variable {n : ℕ} (P : ManifoldClass.{u} n)

/-- The underlying ∞-category of manifolds of a class is a quasicategory. -/
instance quasicategory_underlying_proj :
    Quasicategory (underlying (MfldOp.proj P) : SSet.{u + 1}) :=
  have := (isSymmetricMonoidal_proj P).isCoCartesianFibration.1
  quasicategory_fibre _ _

/-- The disks in the underlying ∞-category of manifolds of a class form a quasicategory. -/
instance quasicategory_disksPart : Quasicategory (disksPart P : SSet.{u + 1}) := by
  rw [disksPart, ← fullSubcomplex_isDiskVertex, SSet.preimage_fullSubcomplex]
  exact SSet.quasicategory_fullSubcomplex _

variable {P} {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} [IsSymmetricMonoidal q] {F : MfldOp P ⟶ V}

/-- The cocone of a functor left Kan extended from disks on the disks in the slice over a manifold
is a colimit cylinder with the value at the manifold as its end. -/
theorem isColimitCylinder_slimCocone_disksPart
    (h : IsExtendedFrom (MfldOp.proj P) q (IsDiskVertex P) F) (M : Mfld P) :
    IsColimitCylinder
      (((disksPart P).preimage (SSet.overVertex.forget (mfldVertex M))).ι ▷ Δ[1] ≫
        altSliceOver.slimCocone (mfldVertex M) ≫ underlyingMap F h.1)
      ((underlyingMap F h.1).app _ (mfldVertex M)) := by
  have := quasicategory_fibre q (NFin.pt.{u + 1} 1)
  exact (HomologyTheories.isLeftKanExtendedAt_iff_isColimitCylinder_slimCocone (DiskOp P) F h.1 _).1
    (fullSubcomplex_isDiskVertex P ▸ h.2 (mfldVertex M))

end FurtherTheory.GluedHomology

end
