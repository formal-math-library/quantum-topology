import Canon.InfinityCat.EquivalentOver
import Canon.Lemmas.LanglandsStatement.Proofs.SurjectionBaseShape
import Canon.Lemmas.LanglandsStatement.RestrictionFamilyAdjoint
import Canon.Lemmas.LanglandsStatement.RestrictionFamilyTransfer

/-!
# Assembly of spectral localisation

For a prestack `W` the clauses of spectral localisation follow from statements on the single
sheaf categories: presentability of `QCoh (Maps(X_dR, W))`, left adjoints of the restrictions to
diagonals and of the pullbacks along forgetting the points, right adjoints of `ev_I^*` preserving
colimits and commuting with those left adjoints, a colimit of the family, and the identification
of the identity of `QCoh (Maps(X_dR, W))` with the colimit of the round trips.

## Main results

* `LanglandsStatement.exists_spectralLocalisation_of_values`: the assembly.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat SSet Simplicial Opposite
open MonoidalCategory CartesianMonoidalCategory

open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [CommRing k] [Algebra ℚ k] (X : Over (Spec (CommRingCat.of k)))
  (W : Prestack k)

/-- **Spectral localisation from the single sheaf categories.** -/
theorem exists_spectralLocalisation_of_values
    (hLS : Quasicategory (Prestack.QCoh (localSystems X W) : SSet.{u + 1}))
    (hLSp : InfinityCat.IsPresentable.{u} (Prestack.QCoh (localSystems X W) : SSet.{u + 1}))
    (hA : ∀ I, Quasicategory ((spreadSheaves X W).obj I))
    (hB : ∀ I, Quasicategory ((sheavesWithTuples X W).obj I))
    (hev : ∀ I, ∃ r : (⟨(sheavesWithTuples X W).obj I, hB I⟩ : SSet.QCat.{u + 1}) ⟶
        ⟨(spreadSheaves X W).obj I, hA I⟩,
      Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk
        ((evaluationTransformation X W).app I) :
          (⟨(spreadSheaves X W).obj I, hA I⟩ : SSet.QCat.{u + 1}) ⟶
            ⟨(sheavesWithTuples X W).obj I, hB I⟩) r) ∧
      SSet.PreservesSmallColimits.{u} r.hom)
    (hl : ∀ {I J : SurjectionIndex.{u}} (f : I ⟶ J),
      ∃ l : (⟨(spreadSheaves X W).obj J, hA J⟩ : SSet.QCat.{u + 1}) ⟶
          ⟨(spreadSheaves X W).obj I, hA I⟩,
        Nonempty (InfinityCat.Adjunction l (ObjectProperty.homMk ((spreadSheaves X W).map f) :
          (⟨(spreadSheaves X W).obj I, hA I⟩ : SSet.QCat.{u + 1}) ⟶
            ⟨(spreadSheaves X W).obj J, hA J⟩)))
    (hl' : ∀ {I J : SurjectionIndex.{u}} (f : I ⟶ J),
      ∃ l : (⟨(sheavesWithTuples X W).obj J, hB J⟩ : SSet.QCat.{u + 1}) ⟶
          ⟨(sheavesWithTuples X W).obj I, hB I⟩,
        Nonempty (InfinityCat.Adjunction l (ObjectProperty.homMk
          ((sheavesWithTuples X W).map f) :
          (⟨(sheavesWithTuples X W).obj I, hB I⟩ : SSet.QCat.{u + 1}) ⟶
            ⟨(sheavesWithTuples X W).obj J, hB J⟩)))
    (hex : ∀ {I J : SurjectionIndex.{u}} (f : I ⟶ J) (y : ((spreadSheaves X W).obj J) _⦋0⦌),
      ∃ (x : ((spreadSheaves X W).obj I) _⦋0⦌) (η : Edge y (((spreadSheaves X W).map f).app _ x))
        (η' : Edge (((evaluationTransformation X W).app J).app _ y)
          (((sheavesWithTuples X W).map f).app _
            (((evaluationTransformation X W).app I).app _ x))),
        η'.edge = ((evaluationTransformation X W).app J).app _ η.edge ∧
        (SSet.Truncated.mapHomotopyCategory
            ((truncation 2).map ((spreadSheaves X W).map f))).IsUniversalArrowTo
          (M := HomotopyCategory.mk y) (N := HomotopyCategory.mk x)
          (HomotopyCategory.homMk η.toTruncated) ∧
        (SSet.Truncated.mapHomotopyCategory
            ((truncation 2).map ((sheavesWithTuples X W).map f))).IsUniversalArrowTo
          (M := HomotopyCategory.mk (((evaluationTransformation X W).app J).app _ y))
          (N := HomotopyCategory.mk (((evaluationTransformation X W).app I).app _ x))
          (HomotopyCategory.homMk η'.toTruncated))
    (hpr : ∀ I, ∃ l : (⟨(sheavesWithTuples X W).obj I, hB I⟩ : SSet.QCat.{u + 1}) ⟶
        ⟨(Prestack.QCoh (localSystems X W) : SSet.{u + 1}), hLS⟩,
      Nonempty (InfinityCat.Adjunction l (ObjectProperty.homMk
        (Prestack.underlyingPullback (forgetTuple X W (ULift.down I).carrier)))))
    (hprc : ∀ I, SSet.PreservesSmallColimits.{u}
      ((forgetConeTransformation X W).app I :
        (Prestack.QCoh (localSystems X W) : SSet.{u + 1}) ⟶ (sheavesWithTuples X W).obj I))
    (hcolim : ∃ (C : SSet.QCat.{u + 1}) (j : restrictionFamily (spreadSheaves X W) ⟶ C.obj),
      IsFamilyColimit.{u} (restrictionFamily.proj (spreadSheaves X W)) j)
    (hfix : ∀ [Quasicategory (restrictionFamily (spreadSheaves X W))]
        [Quasicategory (restrictionFamily (sheavesWithTuples X W))]
        [Quasicategory ((Prestack.QCoh (localSystems X W) : SSet.{u + 1}) ⊗ surjectionBase.{u})]
        (P : (⟨restrictionFamily (sheavesWithTuples X W), inferInstance⟩ : SSet.QCat.{u + 1}) ⟶
          ⟨(Prestack.QCoh (localSystems X W) : SSet.{u + 1}) ⊗ surjectionBase.{u}, inferInstance⟩),
      IsRelativeLeftAdjoint (restrictionFamily.proj (sheavesWithTuples X W))
        (snd (Prestack.QCoh (localSystems X W) : SSet.{u + 1}) surjectionBase.{u})
        (ObjectProperty.homMk (forgetPullback X W)) P →
      ∀ (C : SSet.QCat.{u + 1}) (j : restrictionFamily (spreadSheaves X W) ⟶ C.obj),
        IsFamilyColimit.{u} (restrictionFamily.proj (spreadSheaves X W)) j →
      ∀ (L : C ⟶ (⟨(Prestack.QCoh (localSystems X W) : SSet.{u + 1}), hLS⟩ : SSet.QCat.{u + 1}))
        (e' : (⟨restrictionFamily (sheavesWithTuples X W), inferInstance⟩ : SSet.QCat.{u + 1}) ⟶
          ⟨restrictionFamily (spreadSheaves X W), inferInstance⟩),
        InfinityCat.Adjunction (ObjectProperty.homMk (evaluationPullback X W)) e' →
        e'.hom ≫ restrictionFamily.proj (spreadSheaves X W) =
          restrictionFamily.proj (sheavesWithTuples X W) →
        AreNaturallyEquivalentOver
          (snd (Prestack.QCoh (localSystems X W) : SSet.{u + 1}) surjectionBase.{u})
          (lift (j ≫ L.hom) (restrictionFamily.proj (spreadSheaves X W)))
          (evaluationPullback X W ≫ P.hom) →
        ∃ b : (surjectionBase.{u} ⊗ (Prestack.QCoh (localSystems X W) : SSet.{u + 1})) ⊗ Δ[1] ⟶
            (Prestack.QCoh (localSystems X W) : SSet.{u + 1}),
          ι₀ ≫ b = lift (snd _ _) (fst _ _) ≫ forgetPullback X W ≫ e'.hom ≫ j ≫ L.hom ∧
          ι₁ ≫ b = snd _ _ ∧
          ∀ d : (Prestack.QCoh (localSystems X W) : SSet.{u + 1}) _⦋0⦌,
            IsColimitCocone (lift (𝟙 _) (SSet.const d) ▷ Δ[1] ≫ b) d) :
    let LS : SSet.{u + 1} := Prestack.QCoh (localSystems X W)
    let pRep := restrictionFamily.proj (spreadSheaves X W)
    let pLS := restrictionFamily.proj (sheavesWithTuples X W)
    ∃ (_ : LS.Quasicategory) (_ : (LS ⊗ surjectionBase.{u}).Quasicategory)
      (_ : (restrictionFamily (sheavesWithTuples X W)).Quasicategory)
      (P : (⟨restrictionFamily (sheavesWithTuples X W), inferInstance⟩ : SSet.QCat.{u + 1}) ⟶
        ⟨LS ⊗ surjectionBase.{u}, inferInstance⟩),
      IsRelativeLeftAdjoint pLS (snd LS surjectionBase.{u})
        (ObjectProperty.homMk (forgetPullback X W)) P ∧
      ∃ (C : SSet.QCat.{u + 1}) (j : restrictionFamily (spreadSheaves X W) ⟶ C.obj),
        IsFamilyColimit.{u} pRep j ∧
        ∃ L : C ⟶ (⟨LS, inferInstance⟩ : SSet.QCat.{u + 1}),
          SSet.PreservesSmallColimits.{u} L.hom ∧
          AreNaturallyEquivalentOver (snd LS surjectionBase.{u})
            (lift (j ≫ L.hom) pRep) (evaluationPullback X W ≫ P.hom) ∧
          ∃ R : (⟨LS, inferInstance⟩ : SSet.QCat.{u + 1}) ⟶ C,
            Nonempty (InfinityCat.Adjunction L R) ∧ InfinityCat.IsFullyFaithful R.hom ∧
              SSet.PreservesSmallColimits.{u} R.hom := by
  intro LS pRep pLS
  obtain ⟨hLSS, hR', P, hP⟩ := exists_isRelativeLeftAdjoint_forgetPullback X W hLS hB hpr
  have hS : (surjectionBase.{u}).Quasicategory := SSet.JoyalHorn.quasicategory_op
  have hR : (restrictionFamily (spreadSheaves X W)).Quasicategory :=
    have := innerFibration_restrictionFamily_proj hA
    quasicategory_of_innerFibration (restrictionFamily.proj (spreadSheaves X W))
  obtain ⟨C, j, hj⟩ := hcolim
  obtain ⟨hC, hCp⟩ := hj.2.2.2.1
  refine ⟨hLS, hLSS, hR', P, hP, C, j, hj, ?_⟩
  exact exists_localisation_restrictionFamily (D := spreadSheaves X W)
    (D' := sheavesWithTuples X W) hA hB (E := ⟨LS, hLS⟩) (C := C) hS
    (j := ObjectProperty.homMk j) hj (hasColimitsOfShape_surjectionBase hCp) hLSp
    (fun L hL => preservesColimitsOfShape_surjectionBase hL) (evaluationTransformation X W)
    hev hl hl' hex (forgetConeTransformation X W) hprc (push := P) hP
    (fun L e' a he' hLe => hfix P hP C j hj L e' a he' hLe)

end LanglandsStatement

end
