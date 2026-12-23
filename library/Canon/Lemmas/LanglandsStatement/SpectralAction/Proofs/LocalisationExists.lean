import Canon.Lemmas.LanglandsStatement.SpectralAction.Proofs.LeftAdjoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.LeftAdjointValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.RanColimits
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Frames.Proofs.AdjointableFamilies
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.DeterminedPowers
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ModuleSheaves
import Canon.Lemmas.SatakeTheory.Tori.Proofs.ColourValues
import Canon.Lemmas.SatakeTheory.Tori.Proofs.TorusImage

/-!
# The localisation functor

Sheaves on the local systems have sheaves over the Ran space with their sections of colours.  This
functor preserves small colimits and has a left adjoint, the localisation functor from the
representations over the Ran space.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.2.2.

## Main results

* `SatakeTheory.CoarseFunctor.exists_isLeftAdjoint_of_colourSections`: the localisation functor.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsStatement SSet LanglandsSpectral ClassicalLanglands
  LanglandsTheory SatakeTheory.ModuleFibre SatakeTheory.Tori
open LanglandsTheory.RanTuples (Labels)
open LanglandsTheory.ModuleLabels (fromTupleSheaves isEquivalence_fromTupleSheaves)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  [Algebra.FiniteType k Hd] {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {t : newColours (representationFamily.proj X BG) ⟶ representationFamily X BG}
  {j : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶ fibre (plainProj (spectralFamily.proj X BG))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}

/-- **The localisation functor exists**: the functor `μ` that gives sheaves on the local systems
sheaves over the Ran space with the same sections of colours preserves small colimits and has a left
adjoint. -/
theorem exists_isLeftAdjoint_of_colourSections (hη : IsClassifyingStack k Hd η)
    (hLS : (localSystems X BG).IsPerfectArtinStack)
    (hj : j ≫ (fibre _ _).ι ≫ pullback.fst _ _ = spectralFamily.fromSheaves X BG ≫ (fibre _ _).ι)
    (Y : ColourEmbedding (plainProj (spectralFamily.proj X BG)) (representationFamily.proj X BG)
      (pullback.fst _ _ ≫ spectralFamily.keepColours X BG))
    (hV : HasRestrictionValues (fromTupleSheaves X BG) Y)
    (ht : t ≫ representationFamily.proj X BG =
      pullback.snd _ _ ≫ nerveMap LabelledOperator.coloursLast)
    (ht' : IsTransportOf (representationFamily.proj X BG) LabelledOperator.coloursIso.hom
      (pullback.snd _ _) (pullback.fst _ _) t)
    {μ : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶ QCoh (ranSpread X BG)}
    (hμ : Y.HasColourSections ht j μ) :
    SSet.PreservesSmallColimits.{u} μ ∧
      ∃ F : (QCoh (ranSpread X BG) : SSet.{u + 1}) ⟶ QCoh (localSystems X BG),
        IsLeftAdjoint F μ := by
  have hB := SpectralFibration.isCoCartesianFibration_spectralFamily X BG
  have := (isCoCartesianFibration_representationFamily X BG).1
  have : InnerFibration (plainProj (spectralFamily.proj X BG)) :=
    (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _) hB).1
  have : InnerFibration (pullback.snd (representationFamily.proj X BG)
      (nerveMap LabelledOperator.colours.{u + 1})) :=
    ⟨MorphismProperty.pullback_snd _ _ InnerFibration.mem⟩
  have hQC (s) : Quasicategory (fibre (pullback.snd (representationFamily.proj X BG)
    (nerveMap LabelledOperator.colours)) s : SSet.{u + 1}) := quasicategory_fibre _ _
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have hQ (Z : Prestack k) : Quasicategory (QCoh Z : SSet.{u + 1}) := quasicategory_qcoh Z
  have hj' : j ≫ (fibre _ _).ι ≫ pullback.fst _ _ =
      (underlyingPullback (forgetTuple X BG (ULift.{u} (Fin 0))) ≫ fromTupleSheaves X BG 0) ≫
        (fibre _ _).ι := hj.trans (congrArg (· ≫ _) (fromSheaves_eq X BG))
  choose V hV₁ hV₂ using fun m => exists_newColours_of_spreadSheaves X BG
    (Fin.elim0 : Fin 0 → Fin (m + 1))
  choose R a hR using fun m => Y.exists_adjoint_ranSheaves ht ht' j hμ (hV₁ m) (hV₂ m)
  choose M hM hM' hM₀ using fun m => exists_relabelled_moduleSheaves
    (isEquivalence_fromTupleSheaves X BG) hB (Tori.carries_fromTupleSheaves X BG) Y hj'
    ⟨m, Fin.elim0⟩
  have hμ' : SSet.PreservesSmallColimits.{u} μ := preservesSmallColimits_of_spreadRange fun m => by
    have := (hM m).2.1
    have := hQC (nerveEquiv.symm ⟨PlainOperator.moduleObject 0, m, Fin.elim0⟩)
    have h₁ := (congrArg (j ≫ ·) (Y.fibreMap_map_fibreValue
      (d := ColourEmbedding.newLabelVertex m))).trans (Category.assoc _ _ _).symm
    have h₂ := ((congrArg (AreNaturallyEquivalent _) h₁).mp
      (Y.areNaturallyEquivalent_spreadRange ht ht' j hμ (hV₁ m) (hV₂ m))).trans
        ((hM₀ m).comp_right _)
    have h₃ := preservesSmallColimits_adjoint_spectralFamily Y hη hLS (s := 0)
      (fun l _ hE => hV.exists_values (isEquivalence_fromTupleSheaves X BG) l hE)
      (T := ⟨PlainOperator.moduleObject 0, m, Fin.elim0⟩) rfl
    exact preservesSmallColimits_of_comp_isEquivalence (hV₁ m)
      ((FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent h₂).2
        (PresentableObj.preservesSmallColimits_comp (PresentableObj.preservesSmallColimits_comp
          (preservesSmallColimits_underlyingPullback_field _) (hM m).preservesSmallColimits) h₃))
  have hW (m : ℕ) : IsUniversallyLeftAdjointable (spreadRange X BG (Labels.{u} m)) :=
    (SubsetFamily.isAdjointable_tuples X (Labels.{u} m)).of_isPullback
      ((isDiscreteLeftFibration_functorDeRham _).leftFibrations_of_comp
        (Hom.points_proj _) ((functorDeRham k).obj _).property)
      (isPullback_spreadRange_tuples X BG (Labels.{u} m)).flip
  refine ⟨hμ', StableHomotopy.exists_isLeftAdjoint (hC := isStableCategory_qcoh _)
    (hD := isStableCategory_qcoh _) hμ' (fun _ => inferInstance)
    (StableHomotopy.isRightAdjoint_of_forall_comp (ι := ULift.{u} ℕ)
      (hB := fun m => isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} m.down)))
      (W := fun m => underlyingPullback (spreadRange X BG (Labels.{u} m.down)))
      (isCocomplete_qcoh _) (isCocomplete_qcoh _) hμ'
      (fun _ => preservesSmallColimits_underlyingPullback_field _) (fun m => ?_)
      (fun e he => isInvertibleEdge_of_spreadRange e fun m => he ⟨m⟩) fun m => ?_)⟩
  · obtain ⟨_, ⟨adj⟩⟩ := (hW m.down).exists_adjunction_underlyingPullback (hQ _) (hQ _)
    exact adj.homotopyCategoryAdjunction.isRightAdjoint
  · obtain ⟨_, ⟨adj⟩⟩ := (Tori.isUniversallyLeftAdjointable_prodFst_tuplesDeRham
      (S := localSystems X BG) X (Labels.{u} m.down)).exists_adjunction_underlyingPullback
        (hQ _) (hQ _)
    obtain ⟨i⟩ := (hR m.down).nonempty_iso_hoFunctor
    refine @Functor.isRightAdjoint_of_iso _ _ _ _ _ _ i.symm ?_
    exact StableHomotopy.isRightAdjoint_hoFunctor_map (Category.assoc _ _ _).symm (hM₀ m.down)
      adj.homotopyCategoryAdjunction.isRightAdjoint (hM m.down) (a m.down).some.isRightAdjoint

end SatakeTheory.CoarseFunctor

end
