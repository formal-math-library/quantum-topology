/-
The disks over a manifold: the slices of the proofs and the official ones.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.ReadKan
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Existence.MemberSlices
import Canon.HomologyTheories.Proofs.Descent.SlimCocone
import Canon.HomologyTheories.Proofs.Monoidal.FamilyDiscs
import Canon.Lemmas.InfinityCat.NerveInnerFibration
import Canon.Lemmas.InfinityCat.OperadicNerveKan
import Canon.Lemmas.Links2.Proofs.Quasicategory.FullSlice

/-!
# The disks over a manifold

The proofs write down the disks over a manifold in several ∞-categories: as the objects with a given
property over an object in the operadic nerve of a topological category, in that of the finitary
manifolds and in that of the surfaces.  Each of these is the official `Published2.fullSlice` of
objects of a full subcategory over an object, or equivalent to it over that subcategory.

## Main results

* `Published2.Links.DisksOver.exists_isEquivalenceOver_memberSlice`: topological categories.
* `Published2.Links.DisksOver.exists_isEquivalenceOver_mfldMemberSlice`: finitary manifolds.
* `Published2.Links.DisksOver.exists_isEquivalenceOver_surfaceMemberSlice` and
  `Published2.Links.DisksOver.disksOver_eq_fullSlice`: surfaces.
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat InfinityCat.OperadicNerve FactorizationHomology

namespace Published2.Links.DisksOver

section Nerve

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) ↦ p.1 ≫ p.2}

/-- The underlying ∞-category of an operadic nerve is an ∞-category. -/
instance quasicategory_underlying : Quasicategory (underlying (proj U hC) : SSet.{u + 1}) :=
  have : InnerFibration (proj U hC) := innerFibration_of_quasicategory_nerve _
  quasicategory_fibre _ _

/-- The families all of whose members have a given property span a full subcategory of the
underlying ∞-category, which is an ∞-category. -/
instance quasicategory_preimage_memberSubcomplex (P : C → Prop) :
    Quasicategory ((memberSubcomplex U hC P).preimage (underlying (proj U hC)).ι : SSet.{u + 1}) :=
  Export.Higher.quasicategory_fullSubcomplex
    {v : (underlying (proj U hC) : SSet.{u + 1}) _⦋0⦌ | ∀ i, P ((family v.1).2 i)}

open HomologyTheories.OperadPart in
/-- For every property `P` of the objects of a topological category and every object `M`, the
slice `HomologyTheories.OperadPart.memberSlice P M` of the proofs is equivalent to the official
∞-category of objects with the property `P` over `M`, over the ∞-category of objects with the
property `P`. -/
theorem exists_isEquivalenceOver_memberSlice (P : C → Prop) (M : C) :
    ∃ e : (memberSlice (U := U) (hC := hC) P M : SSet.{u + 1}) ⟶
        (fullSlice (underlyingPart P) (yonedaEquiv.symm (memberVertex M)) : SSet.{u + 1}),
      IsEquivalenceOver ((underlyingPart P).fromPreimage _) ((underlyingPart P).fromPreimage _) e :=
  Quasicategory.exists_isEquivalenceOver_fullSlice (underlyingPart P) (memberVertex M)

end Nerve

section Manifolds

variable {n : ℕ}

/-- For every finitary manifold `M` the slice `HomologyTheories.memberSlice M` of the proofs is
equivalent to the official ∞-category of disks over `M`, over the ∞-category of disks. -/
theorem exists_isEquivalenceOver_mfldMemberSlice (M : Mfld.{u} n) :
    ∃ e : (HomologyTheories.memberSlice M : SSet.{u + 1}) ⟶
        (fullSlice (HomologyTheories.disksPart n)
          (yonedaEquiv.symm (IsFactorizationHomology.mfldVertex n M)) : SSet.{u + 1}),
      IsEquivalenceOver ((HomologyTheories.disksPart n).fromPreimage _)
        ((HomologyTheories.disksPart n).fromPreimage _) e :=
  have := HomologyTheories.quasicategory_underlying_proj.{u} n
  have := HomologyTheories.quasicategory_disksPart.{u} n
  Quasicategory.exists_isEquivalenceOver_fullSlice (HomologyTheories.disksPart n)
    (IsFactorizationHomology.mfldVertex n M)

end Manifolds

section Surfaces

open Mfld2Op

variable {s : Bool}

/-- For every surface `M`, oriented or framed, the slice `Mfld2Op.memberSlice M` of the proofs is
equivalent to the official ∞-category of disks over `M`, over the ∞-category of disks. -/
theorem exists_isEquivalenceOver_surfaceMemberSlice (M : Surface.{u} s) :
    ∃ e : (memberSlice M : SSet.{u + 1}) ⟶
        (fullSlice (disksPart s) (yonedaEquiv.symm (Mfld2Op.vertex M)) : SSet.{u + 1}),
      IsEquivalenceOver ((disksPart s).fromPreimage _) ((disksPart s).fromPreimage _) e :=
  have : Quasicategory (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}) := quasicategory_underlying
  have : Quasicategory (disksPart.{u} s : SSet.{u + 1}) :=
    quasicategory_preimage_memberSubcomplex (Surface.IsDiskUnion false)
  Quasicategory.exists_isEquivalenceOver_fullSlice (disksPart s) (Mfld2Op.vertex M)

/-- For every oriented surface `M` the simplicial set `Bridge.disksOver M` of the proofs is the
official ∞-category of disks over `M`. -/
theorem disksOver_eq_fullSlice (M : Surface.{u + 1} false) :
    Bridge.disksOver.{u} M =
      (fullSlice (disksPart.{u + 1} false) (yonedaEquiv.symm (Mfld2Op.vertex M)) :
        SSet.{u + 2}) :=
  rfl

end Surfaces

end Published2.Links.DisksOver
