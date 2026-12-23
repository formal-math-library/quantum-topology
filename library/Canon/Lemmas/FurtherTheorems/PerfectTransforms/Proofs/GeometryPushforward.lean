import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.PerfectStackInputs
import Canon.Lemmas.DerivedGeometry.IndProper.FibreProductSquares
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.ProjectionTransfer
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.GeometryFibres
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.GeometrySlices

/-!
# Pushforward along maps with perfect fibres, over any commutative ring

Let `f : X ⟶ Y` be a map of prestacks over a commutative ring whose fibre products with affine
schemes over `Y` are perfect stacks; `X` and `Y` are any prestacks.  Pullback of quasi-coherent
sheaves along `f`, and along each base change of `f`, has a right adjoint that preserves small
colimits and satisfies the projection formula (Ben-Zvi, Francis and Nadler, Proposition 3.10).

## Main results

* `FurtherTheorems.PerfectTransforms.exists_descendedPushforward_fst`: pushforward is pointwise.
* `FurtherTheorems.PerfectTransforms.exists_qcPushforward_fst`: base changes.
* `FurtherTheorems.PerfectTransforms.exists_qcPushforward_of_perfect_fibres`: the map itself.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators DerivedGeometry
open DerivedGeometry.Prestack
open scoped Cardinal

namespace FurtherTheorems.PerfectTransforms

variable {k : Type u} [CommRing k] (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k))

section Descended

variable [Quasicategory (animatedAlgebras k)] {M : SSet.{u + 1}}
  {q₂ : M ⟶ animatedAlgebras k ⊗ NFin.{u + 1}}
  (D : ∀ Y : Prestack k,
    (coCartesianSections q₂ (Y.proj ▷ NFin.{u + 1}) : SSet.{u + 1}) ⟶ QCTensor Y)
  (hD : ∀ Y : Prestack k,
    IsEquivalenceOver (coCartesianSectionsProj q₂ (Y.proj ▷ NFin.{u + 1})) (qcProj Y) (D Y))
  (hDs : ∀ Y : Prestack k,
    IsSymMonFunctor (coCartesianSectionsProj q₂ (Y.proj ▷ NFin.{u + 1})) (qcProj Y) (D Y))
  (hp : FamilySheaves.IsModuleFamily q₂)

include hq hD hDs in
/-- On a perfect stack the compact descended sheaves are the dualisable ones. -/
theorem isCardinalCompact_iff_isDualisable_descended {W : Prestack k} (hW : IsPerfectQC W)
    (x : (underlying (FamilySheaves.sheaves hp.family W.proj).proj : SSet.{u + 1}) _⦋0⦌) :
    SSet.IsCardinalCompact.{u} ℵ₀ x ↔
      InfinityCat.IsDualisable (FamilySheaves.sheaves hp.family W.proj).proj x := by
  have := (isSymmetricMonoidal_qcProj hq W).isCoCartesianFibration.1
  have := (hp.family.isSymmetricMonoidal_sections W.proj).isCoCartesianFibration.1
  exact ⟨(perfect_descendedSheaves hq D hD hDs hp hW).2 x, fun hx =>
    ((hD W).isEquivalence_underlyingMap.isCardinalCompact_iff ℵ₀ x).1 ((hW.compact.2 _).2
      (Operators.isDualisable_map (C := FamilySheaves.sheaves hp.family W.proj)
        (D := qcMonoidal hq W) (hDs W) hx))⟩

variable {X Y Z : Prestack k} (f : X ⟶ Y)
  (hf : ∀ (A : (animatedAlgebras k) _⦋0⦌) (u : Spec A ⟶ Y), IsPerfectQC (fibreProduct u f))
  (π : Z ⟶ Y)

include hq hD hDs hf in
/-- **Pushforward along base changes of a map with perfect fibres** is pointwise, preserves small
colimits and satisfies the projection formula. -/
theorem exists_descendedPushforward_fst :
    FamilySheaves.HasPointwisePushforward q₂ Z.proj (Hom.points (fibreProduct.fst π f)) ∧
      ∃ (G : underlyingQCat (FamilySheaves.sheaves hp.family (fibreProduct π f).proj) ⟶
          underlyingQCat (FamilySheaves.sheaves hp.family Z.proj))
        (adj : InfinityCat.Adjunction (FamilySheaves.pullbackFunctor hp.family
          (Hom.points (fibreProduct.fst π f)) (Hom.points_proj _)) G),
        SSet.PreservesSmallColimits.{u} G.hom ∧ SatisfiesProjectionFormula
          (FamilySheaves.isSymmetricMonoidalFunctor_pullback hp.family
            (Hom.points (fibreProduct.fst π f)) (Hom.points_proj _)) adj := by
  have := pointSlice.quasicategory_base Z
  have key : ∀ (w : (fibreProduct π f).points ⟶ animatedAlgebras k)
      (hw : Hom.points (fibreProduct.fst π f) ≫ Z.proj = w),
      FamilySheaves.HasPointwisePushforward q₂ Z.proj (Hom.points (fibreProduct.fst π f)) ∧
        ∃ (G : underlyingQCat (FamilySheaves.sheaves hp.family w) ⟶
            underlyingQCat (FamilySheaves.sheaves hp.family Z.proj))
          (adj : InfinityCat.Adjunction (FamilySheaves.pullbackFunctor hp.family
            (Hom.points (fibreProduct.fst π f)) hw) G),
          SSet.PreservesSmallColimits.{u} G.hom ∧ SatisfiesProjectionFormula
            (FamilySheaves.isSymmetricMonoidalFunctor_pullback hp.family
              (Hom.points (fibreProduct.fst π f)) hw) adj := by
    rintro _ rfl
    obtain ⟨G, adj, hext, hG, hpf⟩ := exists_pushforward_of_perfect_slices hp
      (animatedAlgebras.hasPushouts k) Z.property (z := Hom.points (fibreProduct.fst π f))
      (fibreProduct.leftFibrations_fst π f) fun z => by
        let t := pointSlice.toBase Z z
        have hz := HomInitial.isStronglyInitial_identity z
        have hW : IsPerfectQC (fibreProduct (t ≫ π) f) :=
          isPerfectQC_fibreProduct_of_isStronglyInitial f hf (t ≫ π)
            (y := pointSlice.identityPoint Z z) hz
        refine ⟨_, _, Hom.points t, Hom.points (fibreProduct.mapLeft (g := f) t rfl),
          Hom.points (fibreProduct.fst (t ≫ π) f), (fibreProduct.isPullback_fst_mapLeft t π f).flip,
          pointSlice.identityPoint Z z, pointSlice.leftFibrations_points Z z,
          pointSlice.toBase_identityPoint Z z, hz, ?_⟩
        have hw : Hom.points (fibreProduct.fst (t ≫ π) f) ≫ Hom.points t ≫ Z.proj =
            (fibreProduct (t ≫ π) f).proj := by rw [Hom.points_proj, Hom.points_proj]
        rw [hw]
        exact ⟨(perfect_descendedSheaves hq D hD hDs hp hW).1,
          isCardinalCompact_iff_isDualisable_descended hq D hD hDs hp hW⟩
    exact ⟨hext, G, adj, hG, hpf⟩
  exact key _ (Hom.points_proj _)

end Descended

variable {X Y Z : Prestack k} (f : X ⟶ Y)
  (hf : ∀ (A : (animatedAlgebras k) _⦋0⦌) (u : Spec A ⟶ Y), IsPerfectQC (fibreProduct u f))

include hf in
/-- **Pushforward along base changes of a map with perfect fibres**: pullback has a right adjoint
that preserves small colimits and satisfies the projection formula. -/
theorem exists_qcPushforward_fst (π : Z ⟶ Y) :
    ∃ (G : underlyingQCat (qcMonoidal hq (fibreProduct π f)) ⟶ underlyingQCat (qcMonoidal hq Z))
      (adj : InfinityCat.Adjunction (underlyingFunctor
        (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst π f))) G),
      SSet.PreservesSmallColimits.{u} G.hom ∧ SatisfiesProjectionFormula (C := qcMonoidal hq Z)
        (D := qcMonoidal hq (fibreProduct π f))
        (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst π f)) adj := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨M, q₂, D, hp, hD, hDs, hnat⟩ := exists_moduleFamily_descendedSheaves (k := k)
  have := fun W : Prestack k => (isSymmetricMonoidal_qcProj hq W).isCoCartesianFibration.1
  have := fun W : Prestack k =>
    (hp.family.isSymmetricMonoidal_sections W.proj).isCoCartesianFibration.1
  obtain ⟨-, G, adj, hG, hpf⟩ := exists_descendedPushforward_fst hq D hD hDs hp f hf π
  exact exists_rightAdjoint_of_equivalences (C := FamilySheaves.sheaves hp.family Z.proj)
    (D := FamilySheaves.sheaves hp.family (fibreProduct π f).proj) (C' := qcMonoidal hq Z)
    (D' := qcMonoidal hq (fibreProduct π f)) _
    (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst π f)) (hDs Z)
    (hDs (fibreProduct π f)) (hnat _) (hD Z).isEquivalence_underlyingMap
    (hD (fibreProduct π f)).isEquivalence_underlyingMap (qc_stable_cocomplete hq Z).2.1 hG hpf

include hf in
/-- **Pushforward along a map with perfect fibres**: pullback has a right adjoint that preserves
small colimits and satisfies the projection formula. -/
theorem exists_qcPushforward_of_perfect_fibres :
    ∃ (G : underlyingQCat (qcMonoidal hq X) ⟶ underlyingQCat (qcMonoidal hq Y))
      (adj : InfinityCat.Adjunction
        (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq f)) G),
      SSet.PreservesSmallColimits.{u} G.hom ∧ SatisfiesProjectionFormula (C := qcMonoidal hq Y)
        (D := qcMonoidal hq X) (isSymmetricMonoidalFunctor_qcPullback hq f) adj := by
  obtain ⟨G, adj, hG, hpf⟩ := exists_qcPushforward_fst hq f hf (𝟙 Y)
  exact exists_rightAdjoint_of_equivalences (C := qcMonoidal hq Y)
    (D := qcMonoidal hq (pathReplacement f)) (C' := qcMonoidal hq Y) (D' := qcMonoidal hq X) _
    (isSymmetricMonoidalFunctor_qcPullback hq f) (isSymmetricMonoidalFunctor_qcPullback hq (𝟙 Y))
    (isSymmetricMonoidalFunctor_qcPullback hq (pathReplacement.incl f))
    (by rw [← qcPullback_comp, ← qcPullback_comp, Category.comp_id]
        exact congrArg qcPullback (pathReplacement.incl_proj f).symm)
    (isEquivalence_qcPullback (isPointwiseEquivalence_id Y))
    (isEquivalence_qcPullback (pathReplacement.isWeakEquivalence_fibre_incl f))
    (qc_stable_cocomplete hq Y).2.1 hG hpf

end FurtherTheorems.PerfectTransforms
