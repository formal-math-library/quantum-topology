import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ClassifyingFibresAffine
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.KernelOfDictionary
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.KernelReduction
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.RanOrthogonal

/-!
# Spectral localisation from its geometric inputs

For a smooth proper curve left adjoints of pullback along `U × Ran ⟶ U` keep connective sheaves
and restriction of local systems to tuples has affine fibres.  So spectral localisation holds as
soon as connective algebras are affine and, for each classifying stack, the local systems form a
perfect Artin stack and the spread sheaves are presentable (Gaitsgory,
*Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3).

## Main results

* `LanglandsSpectral.spectralLocalisation_of_leaves`: the reduction.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat SSet Simplicial Opposite
open MonoidalCategory CartesianMonoidalCategory LanglandsStatement
open DerivedGeometry.Prestack InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k]
  (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom] [GeometricallyConnected X.hom]
  [SmoothOfRelativeDimension 1 X.hom] [Nonempty X.left]
  (H : Type u) [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]

/-- **Spectral localisation from its geometric inputs.** -/
theorem spectralLocalisation_of_leaves
    (hdict : ∀ B ∈ connectiveAlgebras k, ∃ (A : (DGAlgebra k) _⦋0⦌)
      (η : Edge B ((unitAlgebras k).app _ A)), InfinityCat.IsUniversalArrow (unitAlgebras k) η ∧
        IsQuasiIsoEdge ((algebraFamilyForget k).app _ η.edge))
    (hBG : ∀ (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj), IsClassifyingStack k H η →
      Prestack.IsPerfectArtinStack (localSystems X BG) ∧
      (∀ I, @InfinityCat.IsPresentable.{u} ((spreadSheaves X BG).obj I)
        (quasicategory_spreadSheaves X BG I))) :
    (∃ (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj), IsClassifyingStack k H η) ∧
    ∀ (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj), IsClassifyingStack k H η →
    let LS : SSet.{u + 1} := Prestack.QCoh (localSystems X BG)
    let pRep := restrictionFamily.proj (spreadSheaves X BG)
    let pLS := restrictionFamily.proj (sheavesWithTuples X BG)
    ∃ (_ : LS.Quasicategory) (_ : (LS ⊗ surjectionBase.{u}).Quasicategory)
      (_ : (restrictionFamily (sheavesWithTuples X BG)).Quasicategory)
      (P : (⟨restrictionFamily (sheavesWithTuples X BG), inferInstance⟩ : SSet.QCat.{u + 1}) ⟶
        ⟨LS ⊗ surjectionBase.{u}, inferInstance⟩),
      IsRelativeLeftAdjoint pLS (snd LS surjectionBase.{u})
        (ObjectProperty.homMk (forgetPullback X BG)) P ∧
      ∃ (C : SSet.QCat.{u + 1}) (j : restrictionFamily (spreadSheaves X BG) ⟶ C.obj),
        IsFamilyColimit.{u} pRep j ∧
        ∃ L : C ⟶ (⟨LS, inferInstance⟩ : SSet.QCat.{u + 1}),
          SSet.PreservesSmallColimits.{u} L.hom ∧
          AreNaturallyEquivalentOver (snd LS surjectionBase.{u})
            (lift (j ≫ L.hom) pRep) (evaluationPullback X BG ≫ P.hom) ∧
          ∃ R : (⟨LS, inferInstance⟩ : SSet.QCat.{u + 1}) ⟶ C,
            Nonempty (InfinityCat.Adjunction L R) ∧ InfinityCat.IsFullyFaithful R.hom ∧
              SSet.PreservesSmallColimits.{u} R.hom := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  refine spectralLocalisation_of_kernel X H hq fun BG η hη => ?_
  obtain ⟨hL, hW⟩ := hBG BG η hη
  have haff := fun (I : SurjectionIndex.{u}) (U : Prestack k)
      (u₀ : U ⟶ spreadPrestack X BG (ULift.down I).carrier)
      (_ : ∃ y : (dgPoints U : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial y) =>
    isAffineMorphism_fibreToProd_classifyingStack X BG η hη (ULift.down I).carrier U u₀
  exact ⟨hL, hW, haff, fun adjr _ adjb _ adjΔ =>
    nonempty_ranKernel_iso_of_dictionary X BG hq (hasAffineDiagonal_of_isClassifyingStack hη)
      hL.1.2.1 haff hdict
      (connectiveHo_of_isUniversalArrowTo_prodFst_ranSpace X) adjr adjb adjΔ⟩

end LanglandsSpectral

end
