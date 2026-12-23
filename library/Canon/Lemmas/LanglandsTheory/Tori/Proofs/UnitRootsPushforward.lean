import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.InfinityCat.ProjectionMap
import Canon.Lemmas.DerivedGeometry.BaseChange.Proofs.LocallyProduct
import Canon.Lemmas.DerivedGeometry.DeRhamPointEvaluation
import Canon.Lemmas.DerivedGeometry.PullbackOfEquivalence
import Canon.Lemmas.InfinityCat.EquivalenceOfHomotopyCategory
import Canon.Lemmas.InfinityCat.Generation.PreservesCoproducts
import Canon.Lemmas.InfinityCat.InvolutionColimit
import Canon.Lemmas.InfinityCat.ProductHoEquivalence
import Canon.Lemmas.InfinityCat.Proofs.RightAdjointCompactGenerator
import Canon.Lemmas.LanglandsTheory.Tori.SignCover
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.PointGenerator
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Pushforward from the square roots of one to the point

Over a field of characteristic zero the functor of square roots of one is, locally on clopens of
the algebras, two points.  So crystals on its de Rham prestack are pairs of complexes, pullback
from the point is the diagonal, its right adjoint exists and it preserves small colimits, as the
structure sheaf is compact.

## Main results

* `LanglandsTheory.isEquivalence_piLift_unitRootsPoint`: crystals are pairs of crystals on points;
* `LanglandsTheory.exists_pushforward_deRham_unitRoots`: the cocontinuous pushforward.
-/

universe u w

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet InfinityCat
open CategoryTheory.Triangulated.CompactThick InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace LanglandsTheory

section Category

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]

/-- A functor to a category that a finite family of functors identifies with tuples is a left
adjoint when its composites with the family are equivalences. -/
theorem isLeftAdjoint_of_jointly_equivalence {ι : Type} [Finite ι] [HasFiniteProducts C]
    (F : A ⥤ B) (S : ι → B ⥤ C) (hS : (Functor.pi' S).IsEquivalence)
    (E : A ⥤ C) [E.IsEquivalence] (h : ∀ i, F ⋙ S i = E) : F.IsLeftAdjoint := by
  let D := (piEquivalenceFunctorDiscrete ι C).inverse
  have hcomp : F ⋙ Functor.pi' S = Functor.pi' fun _ : ι => E := Functor.pi_ext _ _ h
  let e : E ⋙ Functor.const (Discrete ι) ⋙ D ≅ Functor.pi' fun _ : ι => E :=
    NatIso.ofComponents (fun a => Iso.refl _) fun f =>
      (Category.comp_id _).trans (Category.id_comp _).symm
  have := hasLimitsOfShape_discrete C ι
  have : (Functor.const (Discrete ι) (C := C)).IsLeftAdjoint := ⟨_, ⟨constLimAdj⟩⟩
  have : (Functor.pi' fun _ : ι => E).IsLeftAdjoint := Functor.isLeftAdjoint_of_iso e
  let K := (Functor.pi' S).asEquivalence
  have : (F ⋙ K.functor).IsLeftAdjoint := hcomp ▸ this
  exact Functor.isLeftAdjoint_of_iso (Functor.associator F K.functor K.inverse ≪≫
    Functor.isoWhiskerLeft F K.unitIso.symm ≪≫ F.rightUnitor)

end Category

/-- An object is compact when finitely many functors that are jointly faithful and preserve
coproducts carry it to compact objects. -/
theorem factorsFiniteSums_of_jointly_faithful {B C : Type*} [Category* B] [Category* C]
    [Preadditive B] [Preadditive C] [HasCoproducts.{w} C] {ι : Type} [Fintype ι] (S : ι → B ⥤ C)
    [∀ i, (S i).Additive]
    [∀ (i : ι) (J : Type w), PreservesColimitsOfShape (Discrete J) (S i)]
    (hS : ∀ {X Y : B} (f g : X ⟶ Y), (∀ i, (S i).map f = (S i).map g) → f = g) {X : B}
    (hX : ∀ i, factorsFiniteSums.{w} C ((S i).obj X)) : factorsFiniteSums.{w} B X := by
  classical
  intro J Y _ f
  have hiso : ∀ i, IsIso (sigmaComparison (S i) Y) := fun i => inferInstance
  choose t ht using fun i => hX i (fun j => (S i).obj (Y j))
    ((S i).map f ≫ inv (sigmaComparison (S i) Y))
  refine ⟨Finset.univ.biUnion t, hS _ _ fun i => ?_⟩
  have key : ∀ s : Finset J, sigmaComparison (S i) Y ≫ (S i).map (sigmaRestrict Y s) =
      sigmaRestrict (fun j => (S i).obj (Y j)) s ≫ sigmaComparison (S i) Y := by
    intro s
    refine Sigma.hom_ext _ _ fun j => ?_
    by_cases hj : j ∈ s
    · rw [ι_comp_sigmaComparison_assoc, ← (S i).map_comp, ι_sigmaRestrict_of_mem _ hj,
        reassoc_of% (ι_sigmaRestrict_of_mem (fun j => (S i).obj (Y j)) hj),
        ι_comp_sigmaComparison]
    · rw [ι_comp_sigmaComparison_assoc, ← (S i).map_comp, ι_sigmaRestrict_of_notMem _ hj,
        reassoc_of% (ι_sigmaRestrict_of_notMem (fun j => (S i).obj (Y j)) hj),
        Functor.map_zero, zero_comp]
  have h := comp_sigmaRestrict_mono _
    (Finset.subset_biUnion_of_mem t (Finset.mem_univ i)) (ht i)
  rw [(S i).map_comp, ← IsIso.inv_hom_id_assoc (sigmaComparison (S i) Y)
    ((S i).map (sigmaRestrict Y _)), key, ← Category.assoc (inv _), ← Category.assoc,
    ← Category.assoc, h, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack LanglandsSpectral

variable (k : Type u) [Field k] [CharZero k]

/-- The point of the square roots of one at a sign. -/
def unitRootsPoint (σ : ℤˣ) :
    (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ (ofFunctor (unitRoots k)).toBasedCategory :=
  signPairsSection (ClassicalPrestack.base k) σ

/-- **Crystals on the square roots of one are pairs of crystals on points.** -/
theorem isEquivalence_piLift_unitRootsPoint :
    InfinityCat.IsEquivalence
      (Pi.lift fun σ : ℤˣ => ClassicalPrestack.dmodPullback (unitRootsPoint k σ)) := by
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  have h : InfinityCat.IsEquivalence (Pi.lift fun σ : ULift.{u + 1} ℤˣ =>
      ClassicalPrestack.dmodPullback (unitRootsPoint k σ.down)) :=
    isEquivalence_piLift_signPairsSection (ClassicalPrestack.base k)
  have := (isStableCategory_qcoh (ClassicalPrestack.base k).deRham).quasicategory
  let Q := Pi.whiskerEquiv (f := fun _ : ℤˣ =>
      (Prestack.QCoh (ClassicalPrestack.base k).deRham : SSet.{u + 1}))
    (g := fun _ : ULift.{u + 1} ℤˣ =>
      (Prestack.QCoh (ClassicalPrestack.base k).deRham : SSet.{u + 1}))
    Equiv.ulift.{u + 1}.symm fun _ => Iso.refl _
  have e : (Pi.lift fun σ : ULift.{u + 1} ℤˣ =>
      ClassicalPrestack.dmodPullback (unitRootsPoint k σ.down)) ≫ Q.inv =
      Pi.lift fun σ : ℤˣ => ClassicalPrestack.dmodPullback (unitRootsPoint k σ) :=
    Pi.hom_ext _ _ fun σ => by simp [Q]
  have := (isStableCategory_qcoh (ofFunctor (unitRoots k)).deRham).quasicategory
  exact e ▸ h.comp (isEquivalence_of_isIso _)

variable [Quasicategory (DGAlgebra k)] (hq : IsCoCartesianFamily (moduleFamilyProj k))

/-- **Pushforward from the de Rham prestack of the square roots of one to the point preserves
small colimits.** -/
theorem exists_pushforward_deRham_unitRoots :
    ∃ Gq : underlyingQCat (qcohMonoidal hq (ofFunctor (unitRoots k)).deRham) ⟶
        underlyingQCat (qcohMonoidal hq (point k)),
      Nonempty (InfinityCat.Adjunction (underlyingFunctor
        (C := qcohMonoidal hq (point k))
        (D := qcohMonoidal hq (ofFunctor (unitRoots k)).deRham)
        (isSymMonFunctor_pullback hq (toPoint (ofFunctor (unitRoots k)).deRham))) Gq) ∧
      SSet.PreservesSmallColimits.{u} Gq.hom := by
  let G := (ofFunctor (unitRoots k)).deRham
  let P := (ClassicalPrestack.base k).deRham
  have h₀ : IsStableCategory (QCoh (point k) : SSet.{u + 1}) := isStableCategory_qcoh _
  have hG : IsStableCategory (QCoh G : SSet.{u + 1}) := isStableCategory_qcoh _
  have hP : IsStableCategory (QCoh P : SSet.{u + 1}) := isStableCategory_qcoh _
  have := h₀.quasicategory
  have := hG.quasicategory
  have := hP.quasicategory
  let := hasZeroObject_hoFunctor hP.exists_zero
  let := hoPreadditive hP
  let := hoPreadditive hG
  let := suspensionHasShift hP
  let := suspensionHasShift hG
  let := additive_shiftFunctor_hoFunctor hP
  let := additive_shiftFunctor_hoFunctor hG
  let := hasZeroObject_hoFunctor hG.exists_zero
  let := cofiberPretriangulated hP (suspensionShiftIso hP)
  let := cofiberPretriangulated hG (suspensionShiftIso hG)
  have : HasCoproducts.{u} (hoFunctor.obj (QCoh P : SSet.{u + 1})) :=
    DiscreteDiagram.hasCoproducts.{u, u + 1} (isCocomplete_qcoh P)
  have : HasCoproducts.{u} (hoFunctor.obj (QCoh G : SSet.{u + 1})) :=
    DiscreteDiagram.hasCoproducts.{u, u + 1} (isCocomplete_qcoh G)
  have : HasFiniteCoproducts (hoFunctor.obj (QCoh P : SSet.{u + 1})) :=
    hasFiniteCoproducts_of_hasCoproducts _
  have : HasFiniteBiproducts (hoFunctor.obj (QCoh P : SSet.{u + 1})) :=
    HasFiniteBiproducts.of_hasFiniteCoproducts
  let σ : ℤˣ → (hoFunctor.obj (QCoh G : SSet.{u + 1}) ⥤ hoFunctor.obj (QCoh P : SSet.{u + 1})) :=
    fun b => (hoFunctor.map (ClassicalPrestack.dmodPullback (unitRootsPoint k b))).toFunctor
  let F := (hoFunctor.map (underlyingPullback (toPoint G))).toFunctor
  let E := (hoFunctor.map (underlyingPullback (toPoint P))).toFunctor
  have hE : InfinityCat.IsEquivalence (underlyingPullback (toPoint P)) := by
    have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
    have : Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
    have : IsIso (ClassicalPrestack.base k).pointsProjection :=
      inferInstanceAs (IsIso (𝟙 (nerve (CommAlgCat.{u} k))))
    have : IsIso P.proj :=
      (isPullback_fibreProduct (ClassicalPrestack.base k).pointsProjection
        (animatedAlgebras.reducedPiZero k)).isIso_snd_of_isIso
    have := animatedAlgebras.quasicategory k
    have : InnerFibration P.proj := P.property.innerFibration
    have : Quasicategory P.points := quasicategory_of_innerFibration P.proj
    exact isEquivalence_underlyingPullback_of_isEquivalence _ (isEquivalence_of_isIso P.proj)
  have : E.IsEquivalence := isEquivalence_hoFunctor_map hE
  have hσ : (Functor.pi' σ).IsEquivalence :=
    isEquivalence_pi'_of_isEquivalence_pi_lift (isEquivalence_piLift_unitRootsPoint k)
  have hcomp : ∀ b, underlyingPullback (toPoint G) ≫ ClassicalPrestack.dmodPullback (unitRootsPoint k b) =
      underlyingPullback (toPoint P) := fun b => by
    have e : underlyingPullback (toPoint G) ≫ ClassicalPrestack.dmodPullback (unitRootsPoint k b) =
        underlyingPullback (ClassicalPrestack.deRhamMap (unitRootsPoint k b) ≫ toPoint G) := by
      rw [ClassicalPrestack.dmodPullback, ← cancel_mono (QCoh P).ι, underlyingPullback,
        underlyingPullback, Category.assoc, underlyingMap_ι, Subcomplex.lift_ι,
        Subcomplex.lift_ι_assoc, Category.assoc, Prestack.pullback_comp]
    exact e.trans (congrArg underlyingPullback (toPoint_ext _ _))
  have hFσ : ∀ b, F ⋙ σ b = E := fun b =>
    (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm.trans
      (congrArg (fun g => (hoFunctor.map g).toFunctor) (hcomp b))
  have : F.IsLeftAdjoint := isLeftAdjoint_of_jointly_equivalence F σ hσ E hFσ
  let f := underlyingFunctor
    (C := qcohMonoidal hq (point k)) (D := qcohMonoidal hq G)
    (isSymMonFunctor_pullback hq (toPoint G))
  have := (underlyingQCat (qcohMonoidal hq (point k))).property
  have := (underlyingQCat (qcohMonoidal hq G)).property
  have : (Truncated.mapHomotopyCategory ((truncation 2).map f.hom)).IsLeftAdjoint :=
    inferInstanceAs F.IsLeftAdjoint
  obtain ⟨Gq, ⟨adj⟩⟩ := exists_adjunction_of_isLeftAdjoint f
    (fun _ => hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh (point k)) fun _ => inferInstance)
    (fun _ => (preservesSmallColimits_iff _).1
      (preservesSmallColimits_underlyingPullback_field (toPoint G)) _ fun _ => inferInstance)
  have hpres : ∀ b J, Limits.PreservesColimitsOfShape (Discrete J) (σ b) := fun b J =>
    DiscreteDiagram.preservesCoproducts _ (isCocomplete_qcoh G)
      (fun S hS => (preservesSmallColimits_iff _).1
        (preservesSmallColimits_underlyingPullback_field _) _ fun _ => hS) J
  have hadd : ∀ b, (σ b).Additive := fun b =>
    additive_hoFunctor_map.{u} hG hP (isCocomplete_qcoh G)
      (preservesSmallColimits_underlyingPullback_field _)
  have hOP : factorsFiniteSums.{u} (hoFunctor.obj (QCoh P : SSet.{u + 1}))
      (SSet.hoObj ((underlyingPullback (toPoint P)).app _ (structureSheaf (point k)))) :=
    (isCardinalCompact_iff_factorsFiniteSums_of_isCocomplete hP (isCocomplete_qcoh P) _).1
      ((hE.isCardinalCompact_iff _ _).2
        (isCompactGenerator_structureSheaf_point (k := k)).1)
  refine ⟨Gq, ⟨adj⟩, InfinityCat.Adjunction.preservesSmallColimits_of_isCompactGenerator.{u,
      u + 1} adj h₀ hG (isCocomplete_qcoh (point k))
    (isCocomplete_qcoh G) (x := structureSheaf (point k))
    (isCompactGenerator_structureSheaf_point (k := k)) ?_⟩
  refine (isCardinalCompact_iff_factorsFiniteSums_of_isCocomplete hG (isCocomplete_qcoh G) _).2 ?_
  refine factorsFiniteSums_of_jointly_faithful σ (fun g g' h => ?_) fun b => ?_
  · exact (Functor.pi' σ).map_injective (funext h)
  · exact (factorsFiniteSums.{u} (hoFunctor.obj (QCoh P : SSet.{u + 1}))).prop_of_iso
      (eqToIso (congrArg (fun T => T.obj (SSet.hoObj (structureSheaf (point k)))) (hFσ b)).symm) hOP

end LanglandsTheory

end
