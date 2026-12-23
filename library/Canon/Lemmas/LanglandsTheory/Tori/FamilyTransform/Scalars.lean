import Canon.LanglandsStatement.GlobalAutomorphicFamily
import Canon.Lemmas.InfinityCat.CorrespondenceSimplex
import Canon.Lemmas.LanglandsTheory.Sections.Frame
import Canon.Lemmas.LanglandsTheory.Tori.FamilyTransform.Middle
import Canon.Lemmas.LanglandsTheory.Tori.ScalarsIsofibration

/-!
# Scalars on the middle family of spectral and automorphic spaces

The kept scalar points of the spectral spaces and of the global automorphic spaces agree over the
operations and the algebras, so they are points of the middle space.  Keeping them gives the
scalars of the middle family, and both pullbacks to it keep scalars.  The middle spaces form a
left fibration over operations and algebras when both do, and then keeping scalars is an inner
fibration.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main definitions and results

* `LanglandsTheory.FamilyTransform.middleScalarPoints` and `middleScalars`.
* `LanglandsTheory.FamilyTransform.fromFirst_middleScalars`, `fromSecond_middleScalars`.
* `LanglandsTheory.FamilyTransform.innerFibration_middleScalars`.
-/

universe u w

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry LanglandsStatement ClassicalLanglands
  LanglandsSpectral LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsTheory.FamilyTransform

section General

variable {O O' : Type w} [Category.{0} O] [Category.{0} O'] {π : O ⥤ FinPtd.{w}}
  {π' : O' ⥤ FinPtd.{w}} {Φ : O ⥤ O'} (ι : PositionEmbedding Φ π π') {B E W V W' : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {ωV : V ⟶ nerve (Operation π)} {βV : V ⟶ B}
  {ω' : W' ⟶ nerve (Operation π')} {β' : W' ⟶ B} (p : E ⟶ B ⊗ NFin.{w})
  {α : pullback (nerveMap (KeptOperation.toKept ι)) ω' ⟶ W}
  (hω : α ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι))
  (hβ : α ≫ β = pullback.snd _ _ ≫ β')
  {αV : pullback (nerveMap (KeptOperation.toKept ι)) ω' ⟶ V}
  (hωV : αV ≫ ωV = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι))
  (hβV : αV ≫ βV = pullback.snd _ _ ≫ β') (g : V ⟶ W) (hg : g ≫ ω = ωV) (hgβ : g ≫ β = βV)
  (hα : αV ≫ g = α)

include hα in
/-- Restriction to kept colours commutes with pullback along a map of spaces that carries the kept
points to the kept points. -/
theorem pullback_keep :
    correspondenceFamily.pullback p g hg hgβ ≫ correspondenceFamily.keep ι p αV hωV hβV =
      correspondenceFamily.keep ι p α hω hβ := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine CorrespondenceSimplex.mk_congr ?_ _ _
  change partPoints.keep ι αV hωV x.1 ≫ partPoints.map g hg x.1 ≫ x.2.1 = _
  rw [← Category.assoc]
  refine congrArg (· ≫ x.2.1) ?_
  refine pullback.hom_ext (f := nerveMap (SubOperation.toOperation x.1)) (g := ω) ?_ ?_
  · simp only [Category.assoc, partPoints.keep, partPoints.map]
    erw [pullback.lift_fst, pullback.lift_fst, pullback.lift_fst]
  · simp only [Category.assoc, partPoints.keep, partPoints.map]
    erw [pullback.lift_snd, pullback.lift_snd_assoc, pullback.lift_snd]
    rw [Category.assoc, hα]

/-- The middle of two left fibrations over operations and a base is one. -/
theorem leftFibrations_middle {ω₂ : V ⟶ nerve (Operation π)} {β₂ : V ⟶ B}
    (h₁ : leftFibrations (lift ω β)) (h₂ : leftFibrations (lift ω₂ β₂)) :
    leftFibrations (lift (middleOperation ω β ω₂ β₂) (middleBase ω β ω₂ β₂)) := by
  rw [show lift (middleOperation ω β ω₂ β₂) (middleBase ω β ω₂ β₂) =
    pullback.fst (lift ω β) (lift ω₂ β₂) ≫ lift ω β from (comp_lift _ _ _).symm]
  exact MorphismProperty.comp_mem leftHornInclusions.{w}.rlp _ _
    (MorphismProperty.of_isPullback (P := leftHornInclusions.{w}.rlp)
      (IsPullback.of_hasPullback (lift ω β) (lift ω₂ β₂)).flip h₂) h₁

end General

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
  (W : Prestack k)

/-- The middle space of the spectral and the global automorphic spaces. -/
abbrev middleSpace : SSet.{u + 1} :=
  middle (pullback.fst (localSystemPoints.toAlgebras X W) (toAnimated k) ≫
      localSystemPoints.toOperation X W)
    (pullback.snd (localSystemPoints.toAlgebras X W) (toAnimated k))
    (globalOperations χ hχ) (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k))

/-- The middle family of the spectral and the global automorphic spaces. -/
abbrev middleFamily : SSet.{u + 1} :=
  correspondenceFamily
    (middleOperation (pullback.fst (localSystemPoints.toAlgebras X W) (toAnimated k) ≫
        localSystemPoints.toOperation X W)
      (pullback.snd (localSystemPoints.toAlgebras X W) (toAnimated k)) (globalOperations χ hχ)
      (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)))
    (middleBase (pullback.fst (localSystemPoints.toAlgebras X W) (toAnimated k) ≫
        localSystemPoints.toOperation X W)
      (pullback.snd (localSystemPoints.toAlgebras X W) (toAnimated k)) (globalOperations χ hχ)
      (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k))) (moduleFamilyProj k)

/-- The kept scalar points of the middle space. -/
def middleScalarPoints :
    pullback (nerveMap (KeptOperation.toKept scalarEmbedding.{u + 1}))
      (pullback.fst (snd (nerve (Operation (𝟭 FinPtd.{u + 1}))) (animatedAlgebras k))
        (toAnimated k) ≫ fst _ _) ⟶ middleSpace χ hχ W :=
  pullback.lift (spectralFamily.scalarColourPoints X W) (keptScalarDgPoints χ hχ) (by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, lift_fst, lift_fst,
        spectralFamily.scalarColourPoints_toOperation]
      exact (keptScalarDgPoints_operations χ hχ).symm
    · rw [Category.assoc, Category.assoc, lift_snd, lift_snd, spectralFamily.scalarColourPoints,
        keptScalarDgPoints, pullback.lift_snd, pullback.lift_snd])

omit [CharZero k] in
/-- They lie over the operations. -/
theorem middleScalarPoints_operation :
    middleScalarPoints χ hχ W ≫ pullback.fst _ _ ≫
        (pullback.fst (localSystemPoints.toAlgebras X W) (toAnimated k) ≫
          localSystemPoints.toOperation X W) =
      pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole scalarEmbedding.{u + 1}) := by
  rw [middleScalarPoints, pullback.lift_fst_assoc, spectralFamily.scalarColourPoints_toOperation]

omit [CharZero k] in
/-- They lie over the algebras. -/
theorem middleScalarPoints_base :
    middleScalarPoints χ hχ W ≫ pullback.fst _ _ ≫
        pullback.snd (localSystemPoints.toAlgebras X W) (toAnimated k) =
      pullback.snd _ _ ≫ pullback.snd _ _ := by
  rw [middleScalarPoints, pullback.lift_fst_assoc, spectralFamily.scalarColourPoints,
    pullback.lift_snd]

/-- **The scalars of the middle family**, over the operators. -/
def middleScalars : middleFamily χ hχ W ⟶ Sections.scalarBase k :=
  pullback.lift
    (correspondenceFamily.keep scalarEmbedding (moduleFamilyProj k) (middleScalarPoints χ hχ W)
      (middleScalarPoints_operation χ hχ W) (middleScalarPoints_base χ hχ W))
    (correspondenceFamily.proj _ _ _) (correspondenceFamily.keep_proj _ _ _ _ _)

/-- They lie over the operators. -/
theorem middleScalars_proj :
    middleScalars χ hχ W ≫ Sections.scalarBaseProj k = correspondenceFamily.proj _ _ _ :=
  pullback.lift_snd _ _ _

/-- Pullback from the spectral family keeps scalars. -/
theorem fromFirst_middleScalars :
    fromFirst _ _ (globalOperations χ hχ)
        (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k))
        (moduleFamilyProj k) ≫ middleScalars χ hχ W =
      Sections.toScalarBase X W := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      (Eq.trans ?_ (pullback.lift_fst _ _ _).symm))
    exact pullback_keep scalarEmbedding (moduleFamilyProj k) _ _ _ _ _ _ _
      (pullback.lift_fst _ _ _)
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      (Eq.trans ?_ (pullback.lift_snd _ _ _).symm))
    rfl

/-- Pullback from the automorphic family keeps scalars. -/
theorem fromSecond_middleScalars :
    ((globalAutomorphicFamily χ hχ).ι ≫
        fromSecond (pullback.fst (localSystemPoints.toAlgebras X W) (toAnimated k) ≫
            localSystemPoints.toOperation X W)
          (pullback.snd (localSystemPoints.toAlgebras X W) (toAnimated k))
          (globalOperations χ hχ)
          (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k))
          (moduleFamilyProj k)) ≫ middleScalars χ hχ W =
      pullback.lift (globalAutomorphicFamily.keepScalars χ hχ)
        (globalAutomorphicFamily.proj χ hχ)
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          (correspondenceFamily.keep_proj _ _ _ _ _)).trans (Category.assoc _ _ _).symm)) := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      (Eq.trans ?_ (pullback.lift_fst _ _ _).symm))
    exact (Category.assoc _ _ _).trans (congrArg ((globalAutomorphicFamily χ hχ).ι ≫ ·)
      (pullback_keep scalarEmbedding (moduleFamilyProj k) _ _ _ _ _ _ _ (pullback.lift_snd _ _ _)))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      (Eq.trans ?_ (pullback.lift_snd _ _ _).symm))
    rfl

/-- **Keeping the scalars of the middle family is an inner fibration.** -/
theorem innerFibration_middleScalars (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) :
    InnerFibration (middleScalars χ hχ W) :=
  have := quasicategory_moduleBase k
  have := quasicategory_dgAlgebra k
  have := mono_scalarColourPoints X W
  have : Mono (middleScalarPoints χ hχ W) := mono_of_mono_fac (pullback.lift_fst _ _ _)
  have hW := leftFibrations_middle (SpectralFibration.leftFibrations_dgPointsOver X W)
    (leftFibrations_globalOperations χ hχ hG)
  innerFibration_keep scalarEmbedding (moduleFamilyProj k) (middleScalarPoints χ hχ W)
    (middleScalarPoints_operation χ hχ W) (middleScalarPoints_base χ hχ W)
    (isCoCartesianFibration_moduleFamilyProj k)
    (fun _ _ h₀ hn _ => extendsFromParts_horn _ _ hW (isCoCartesianFibration_moduleFamilyProj k)
      (hasPartitionExtensions_moduleFamilyProj k) h₀ hn)
    (fun _ _ h₀ hn _ => extendsFromParts_horn _ _ leftFibrations_scalarPairs
      (isCoCartesianFibration_moduleFamilyProj k) (hasPartitionExtensions_moduleFamilyProj k)
      h₀ hn)

end LanglandsTheory.FamilyTransform
