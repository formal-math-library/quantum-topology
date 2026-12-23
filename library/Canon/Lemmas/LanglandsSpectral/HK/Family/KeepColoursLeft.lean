import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.LanglandsSpectral.HK.Family.KeepColoursFibration
import Canon.Lemmas.LanglandsSpectral.HK.Family.PartitionExtensions
import Canon.Lemmas.LanglandsSpectral.HK.Family.SplitExtends

/-!
# Restriction to colours from the left fibrations of chains

When the chains on the curve and on discs form left fibrations over operations and algebras, so
do their dg points over operations and algebras; sections then extend from the parts over inner
horns, so that restriction of the automorphic family to colours is an inner fibration and is
fibred in isofibrations.

## Main results

* `LanglandsSpectral.leftFibrations_lift_dgPoints`
* `LanglandsSpectral.innerFibration_keepColours_of_leftFibrations`,
  `LanglandsSpectral.isIsofibration_fibreMap_keepColours_of_leftFibrations`
-/

universe u w

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet

noncomputable section

namespace LanglandsSpectral

/-- A space over operations and algebras pulled back to another space of algebras is a base
change. -/
theorem leftFibrations_lift_dgPoints {W N A D : SSet.{w}} (h : W ⟶ N ⊗ A) (c : D ⟶ A)
    (hh : leftFibrations h) :
    leftFibrations (lift (pullback.fst (h ≫ snd N A) c ≫ h ≫ fst N A) (pullback.snd _ _)) := by
  refine MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (f := N ◁ c) (g := h)
    (f' := pullback.fst (h ≫ snd N A) c) ?_ hh
  refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => pullback.lift s.fst (s.snd ≫ snd _ _) (by
      rw [reassoc_of% s.condition, whiskerLeft_snd, Category.assoc]))
    (fun s => pullback.lift_fst _ _ _) (fun s => ?_) (fun s m hm₁ hm₂ => ?_)⟩⟩
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, whiskerLeft_fst, lift_fst]
    · simp only [Category.assoc, whiskerLeft_snd, lift_snd_assoc, pullback.condition]
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, pullback.lift_fst_assoc, reassoc_of% s.condition,
        whiskerLeft_fst]
    · rw [Category.assoc, lift_snd, pullback.lift_snd]
  · refine pullback.hom_ext (by rw [hm₁, pullback.lift_fst]) ?_
    rw [pullback.lift_snd, ← hm₂, Category.assoc, lift_snd]

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))

omit [CharZero k] in
include hG in
/-- The dg points of the global spaces form a left fibration over operations and algebras. -/
theorem leftFibrations_globalOperations :
    leftFibrations (lift (globalOperations χ hχ)
      (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k))) :=
  leftFibrations_lift_dgPoints (globalAutomorphicPoints χ hχ).hom (toAnimated k)
    (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (IsPullback.of_hasPullback _ _).flip hG)

omit [CharZero k] in
include hL in
/-- The dg points of the local spaces form a left fibration over operations and algebras. -/
theorem leftFibrations_localOperations :
    leftFibrations (lift (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
      (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k))) :=
  leftFibrations_lift_dgPoints (automorphicPoints k H X).hom (toAnimated k)
    (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (IsPullback.of_hasPullback _ _).flip hL)

/-- The base of the modules is a quasicategory. -/
theorem quasicategory_moduleBase (k : Type u) [CommRing k] [Algebra ℚ k] :
    Quasicategory (DGAlgebra k ⊗ NFin.{u + 1}) :=
  have := quasicategory_dgAlgebra k
  quasicategory_tensor_NFin (DGAlgebra k)

/-- Modules extend from the parts of partitions. -/
theorem hasPartitionExtensions_moduleFamilyProj (k : Type u) [CommRing k] [Algebra ℚ k] :
    HasPartitionExtensions (moduleFamilyProj k) :=
  have := quasicategory_dgAlgebra k
  hasPartitionExtensions_of_isCoCartesianFamily (isCoCartesianFamily_moduleFamilyProj k)

include hG hL in
/-- Restriction of all sheaves to colours is an inner fibration. -/
theorem innerFibration_heckeSheavesLift_of_leftFibrations :
    InnerFibration (heckeSheavesLift χ hχ) :=
  have := quasicategory_moduleBase k
  have := quasicategory_dgAlgebra k
  innerFibration_heckeSheavesLift χ hχ (isCoCartesianFibration_moduleFamilyProj k)
    (fun _ _ h₀ hn _ => extendsFromParts_horn _ _ (leftFibrations_globalOperations χ hχ hG)
      (isCoCartesianFibration_moduleFamilyProj k) (hasPartitionExtensions_moduleFamilyProj k)
      h₀ hn)
    (fun _ _ h₀ hn _ => extendsFromParts_horn _ _ (leftFibrations_localOperations hL)
      (isCoCartesianFibration_moduleFamilyProj k) (hasPartitionExtensions_moduleFamilyProj k)
      h₀ hn)

include hG hL in
/-- **Restriction to colours is an inner fibration** over the base change. -/
theorem innerFibration_keepColours_of_leftFibrations :
    InnerFibration (pullback.lift (globalAutomorphicFamily.keepColours χ hχ)
      (globalAutomorphicFamily.proj χ hχ) (globalAutomorphicFamily.keepColours_proj χ hχ)) :=
  have := innerFibration_heckeSheavesLift_of_leftFibrations χ hχ hG hL
  innerFibration_keepColours χ hχ

include hG hL in
/-- **Restriction to colours is fibred in isofibrations** over the base change. -/
theorem isIsofibration_fibreMap_keepColours_of_leftFibrations
    (s : (nerve HeckeActionOperad.{u + 1}) _⦋0⦌) :
    InfinityCat.IsIsofibration
      (fibreMap (pullback.lift (globalAutomorphicFamily.keepColours χ hχ)
        (globalAutomorphicFamily.proj χ hχ) (globalAutomorphicFamily.keepColours_proj χ hχ))
        (pullback.lift_snd _ _ _) s) := by
  have := quasicategory_moduleBase k
  have := quasicategory_dgAlgebra k
  have := innerFibration_heckeSheavesLift_of_leftFibrations χ hχ hG hL
  have : InnerFibration (globalProjection χ hχ) :=
    innerFibration_proj_of_leftFibration _ _ (leftFibrations_globalOperations χ hχ hG)
      (isCoCartesianFibration_moduleFamilyProj k) (hasPartitionExtensions_moduleFamilyProj k)
  have : InnerFibration (localProjection k H X) :=
    innerFibration_proj_of_leftFibration _ _ (leftFibrations_localOperations hL)
      (isCoCartesianFibration_moduleFamilyProj k) (hasPartitionExtensions_moduleFamilyProj k)
  exact isIsofibration_fibreMap_keepColours χ hχ (isCoCartesianFibration_moduleFamilyProj k) s

end LanglandsSpectral
