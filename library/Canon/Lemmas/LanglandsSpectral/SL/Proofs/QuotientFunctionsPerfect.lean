import Canon.DerivedGeometry.PerfectArtinStack
import Canon.Lemmas.DerivedGeometry.AffineDescent.EffectiveDescent
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.OpenLocus.Proofs.FiniteType
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.QuotientDiagonal
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.QuotientHalf
import Canon.Lemmas.DerivedGeometry.StructureSheafLineBundle
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.UnitCoordinates

/-!
# Quotients of quasi-affine schemes are perfect

An Artin stack that is the quotient by an affine group of finite type of a quasi-compact scheme
with affine diagonal on which functions with affine loci cover the field points is perfect: the
structure sheaf is then an ample linearisation.

See more: Ben-Zvi–Francis–Nadler, *Integral transforms and Drinfeld centers*, Corollary 3.22.

## Main results

* `LanglandsSpectral.isPerfectArtinStack_of_quotient_functions`: the theorem.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory InfinityCat InfinityCat.Operators
open DerivedGeometry DerivedGeometry.PerfectStacks DerivedGeometry.Prestack

noncomputable section

namespace LanglandsSpectral

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k]

/-- **A quotient of a quasi-affine scheme that is an Artin stack is perfect.** -/
theorem isPerfectArtinStack_of_quotient_functions {H : Type u} [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] {X Z : Prestack k} {q : X ⟶ Z} (hq : IsQuotientStack k H q)
    (hZ : IsArtinStack Z) (hX : IsQuasiCompactScheme X) (hXdiag : HasAffineDiagonal X.proj)
    {J : Type (u + 1)} (f : J → ∀ y : (dgPoints X : SSet.{u + 1}) _⦋0⦌, schemeRing y)
    (hf : ∀ j {y z : (dgPoints X : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge y.1.1 z.1.1),
      edgeRes e (f j y) = f j z)
    (haff : ∀ j, IsAffineSubprestack
      {y : (classicalDGPoints X : SSet.{u + 1}) _⦋0⦌ | IsUnit (f j y.1)})
    (hfield : ∀ y : (classicalDGPoints X : SSet.{u + 1}) _⦋0⦌,
      IsField (algebraOf ((classicalDGPoints.algebra X).app _ y)).1.zeroHomology →
        ∃ j, IsUnit (f j y.1)) :
    IsPerfectArtinStack Z := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have hT := isEquivalence_toAnimated k
  have hYX := isSymmetricMonoidal_qcohProj hm X
  have hYZ := isSymmetricMonoidal_qcohProj hm Z
  have hBG := isAffineMorphism_forget_trivialTorsor_of_finiteType (k := k) (H := H)
    (fun {T L : SSet.{u + 1}} (p : T ⟶ L) r =>
      AffineDescent.exists_isStronglyInitial_of_etale hT p r)
  obtain ⟨io⟩ : Nonempty (homotopyClass hYZ (structureSheaf Z) ≅ 𝟙_ _) :=
    nonempty_iso_unit_of_isTensorOf (C := qcohTensorCategory Z hYZ)
      ((congrArg (fun v => IsTensorOf (qcohProj Z) v _) (funext fun i => i.elim0)).mp
        ((isUnitVertex_structureSheaf Z).isTensorOf_const hYZ.isCoCartesianFibration 0))
      (underlyingColour (C := qcohTensorCategory Z hYZ) (structureSheaf Z)).2
  have h := hq.isPerfectStack_of_coordinates hm hBG hZ.2.1 hXdiag hX.2 hT
    (isLineBundle_structureSheaf Z) fun φ LX _ hLX =>
      nonempty_ampleCoordinates_unit _ hT hXdiag φ LX hLX hX.2 f hf haff hfield
        ((pullbackColourMap hm q).mapIso io ≪≫
          (Functor.Monoidal.εIso (pullbackColourMap hm q)).symm)
  exact ⟨hZ, h.2.1, h.2.2.1⟩

end LanglandsSpectral

end
