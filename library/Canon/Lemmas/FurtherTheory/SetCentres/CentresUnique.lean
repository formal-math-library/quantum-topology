import Canon.Lemmas.InfinityCat.RelativeAdjoint.FinalUnique
import Canon.Lemmas.FieldTheoryResults.DefectTriple.CentreFinal
import Canon.Lemmas.FieldTheoryResults.DefectTriple.UncurriedEquivalence

/-!
# Families of centres are unique

Two families of actions on algebras, depending on equivalences of algebras, whose members are
centres are naturally equivalent: they are sections with final values of one coCartesian fibration
(Lurie, *Higher topos theory*, 2.4.4.9).

## Main result

* `FurtherTheory.SetCentres.areNaturallyEquivalentOver_of_isCentre`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits InfinityCat ChainFactorization MonoidalCategory

noncomputable section

namespace FurtherTheory.SetCentres

open FieldTheoryResults.DefectTriple

/-- Two families of centres of algebras are naturally equivalent over the pointed finite sets. -/
theorem areNaturallyEquivalentOver_of_isCentre {E V : SSet.{u}} (p : E ⟶ NFin.{u})
    (q : V ⟶ NFin.{u}) [IsSymmetricMonoidal q]
    {S S' : (InfinityCat.core (FunTensor p q : SSet.{u}) : SSet.{u}) ⟶
      (ihom (nerve ModuleFamily.{u} ⊗ E)).obj V}
    (hS : Subcomplex.range S ≤ FunBitensor moduleEnvelope p q)
    (hS' : Subcomplex.range S' ≤ FunBitensor moduleEnvelope p q)
    (hι : S ≫ (MonoidalClosed.pre (moduleInclusion E)).app V =
      (InfinityCat.core _).ι ≫ (FunTensor p q).ι)
    (hι' : S' ≫ (MonoidalClosed.pre (moduleInclusion E)).app V =
      (InfinityCat.core _).ι ≫ (FunTensor p q).ι)
    (hc : ∀ B : (InfinityCat.core (FunTensor p q : SSet.{u}) : SSet.{u}) _⦋0⦌,
      ∃ h : S.app _ B ∈ (algebraActions p q B.1).obj _, IsCentre p q B.1 ⟨S.app _ B, h⟩)
    (hc' : ∀ B : (InfinityCat.core (FunTensor p q : SSet.{u}) : SSet.{u}) _⦋0⦌,
      ∃ h : S'.app _ B ∈ (algebraActions p q B.1).obj _, IsCentre p q B.1 ⟨S'.app _ B, h⟩) :
    AreNaturallyEquivalentOver q (MonoidalClosed.uncurry S) (MonoidalClosed.uncurry S') := by
  have := (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
  have := (isCoCartesianFibration_actions p q).1
  let k := (InfinityCat.core (FunTensor p q : SSet.{u})).ι
  let m := pullback.fst (restrictToModuleColour p q) k ≫ (FunBitensor moduleEnvelope p q).ι
  have section_of {T : (InfinityCat.core (FunTensor p q : SSet.{u}) : SSet.{u}) ⟶
      (ihom (nerve ModuleFamily.{u} ⊗ E)).obj V}
      (hT : Subcomplex.range T ≤ FunBitensor moduleEnvelope p q)
      (hTι : T ≫ (MonoidalClosed.pre (moduleInclusion E)).app V = k ≫ (FunTensor p q).ι)
      (hTc : ∀ B : (InfinityCat.core (FunTensor p q : SSet.{u}) : SSet.{u}) _⦋0⦌,
        ∃ h : T.app _ B ∈ (algebraActions p q B.1).obj _, IsCentre p q B.1 ⟨T.app _ B, h⟩) :
      ∃ σ : (InfinityCat.core (FunTensor p q : SSet.{u}) : SSet.{u}) ⟶
          pullback (restrictToModuleColour p q) k,
        σ ≫ pullback.snd _ _ = 𝟙 _ ∧ σ ≫ m = T ∧
          ∀ B, IsFinalOver (pullback.snd (restrictToModuleColour p q) k) (σ.app _ B) := by
    let σ := pullback.lift (f := restrictToModuleColour p q) (g := k) (Subcomplex.lift T hT) (𝟙 _)
      (by
        rw [← cancel_mono (FunTensor p q).ι, Category.assoc, restrictToModuleColour_ι,
          Category.id_comp, ← hTι]
        rfl)
    have hσT : σ ≫ m = T := by rw [pullback.lift_fst_assoc, Subcomplex.lift_ι]
    have hσ : σ ≫ pullback.snd _ _ = 𝟙 _ := pullback.lift_snd _ _ _
    refine ⟨σ, hσ, hσT, fun B => ?_⟩
    obtain ⟨h, hB⟩ := hTc B
    refine isFinalOver_of_isCentre (σ.app _ B) ?_ ⟨_, h⟩ hB ?_
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app hσ (op ⦋0⦌)) B
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app hσT (op ⦋0⦌)) B
  obtain ⟨σ, hσ, rfl, hσf⟩ := section_of hS hι hc
  obtain ⟨σ', hσ', rfl, hσf'⟩ := section_of hS' hι' hc'
  obtain ⟨H, h₀, h₁, -, hH⟩ := (areNaturallyEquivalentOver_of_isFinalOver (hσ.trans hσ'.symm)
    hσf hσf').exists_invertibleTransformation
  have hq : (FunBitensor moduleEnvelope p q).ι ≫ (ihom _).map q =
      SSet.const (homVertexEquiv _ NFin.{u} (smashProj moduleEnvelope p)) :=
    (congrArg (Subcomplex.homOfLE (inf_le_left : FunBitensor moduleEnvelope p q ≤ _) ≫ ·)
      (fibre_ι_comp _ _)).trans (comp_const _ _)
  exact areNaturallyEquivalentOver_uncurry m _
    (by rw [Category.assoc, hq, comp_const]) ⟨H, h₀, h₁, hH⟩

end FurtherTheory.SetCentres

end
