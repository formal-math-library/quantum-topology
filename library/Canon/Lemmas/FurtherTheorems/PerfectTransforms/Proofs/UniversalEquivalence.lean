import Canon.Bridge.Proofs.InfinityCat.Equivalence.FullyFaithful
import Canon.InfinityCat.Conservative
import Canon.InfinityCat.PresentableTensor.Proofs.UniversalArrow
import Canon.Lemmas.InfinityCat.AdjunctionUnit
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowInvertible
import Canon.Lemmas.InfinityCat.UniversalArrowHomotopyClasses
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousEquivalence

/-!
# Equivalences and universal arrows

An arrow that is universal to an equivalence of infinity-categories is invertible.  Conversely, a
conservative functor to which every object has an invertible universal arrow is an equivalence.
The transpose, under an adjunction, of a universal arrow to a functor is a universal arrow to its
composite with the right adjoint.

## Main results

* `FurtherTheorems.PerfectTransforms.isInvertibleEdge_of_isUniversalArrow`
* `FurtherTheorems.PerfectTransforms.isEquivalence_of_isUniversalArrow`
* `FurtherTheorems.PerfectTransforms.exists_transpose`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)
open InfinityCat

namespace FurtherTheorems.PerfectTransforms

/-- A universal arrow to an equivalence of categories is an isomorphism. -/
theorem isIso_of_bijective_comp_map {X Y : Type*} [Category* X] [Category* Y] (G : Y ⥤ X)
    [G.IsEquivalence] {M : X} {N : Y} (η : M ⟶ G.obj N)
    (h : ∀ W : Y, Function.Bijective fun g : N ⟶ W => η ≫ G.map g) : IsIso η := by
  let a := G.objObjPreimageIso M
  obtain ⟨g, hg⟩ := (h (G.objPreimage M)).2 a.inv
  have hg : η ≫ G.map g = a.inv := hg
  have h₁ : g ≫ G.preimage (a.hom ≫ η) = 𝟙 N := (h N).1 (by simp [reassoc_of% hg])
  refine ⟨G.map g ≫ a.hom, by rw [reassoc_of% hg, Iso.inv_hom_id], ?_⟩
  rw [Category.assoc, ← G.map_preimage (a.hom ≫ η), ← G.map_comp, h₁, G.map_id]

variable {A C : SSet.{u}} [Quasicategory A] [Quasicategory C] {G : A ⟶ C}

/-- **Universal arrows to equivalences are invertible.** -/
theorem isInvertibleEdge_of_isUniversalArrow (hG : IsEquivalence G) {c : C _⦋0⦌} {d : A _⦋0⦌}
    {e : Edge c (G.app _ d)} (he : IsUniversalArrow G e) : InfinityCat.IsInvertibleEdge e := by
  have : (Truncated.mapHomotopyCategory ((truncation 2).map G)).IsEquivalence :=
    isEquivalence_hoFunctor_map hG
  refine (isInvertibleEdge_iff_isIso_class e).2 (isIso_of_bijective_comp_map
    (Truncated.mapHomotopyCategory ((truncation 2).map G)) (N := HomotopyCategory.mk d)
    (HomotopyCategory.homMk e.toTruncated) fun W => ?_)
  obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective W
  exact he.bijective_homMk y

/-- **Equivalences from universal arrows.** A conservative functor to which every object has an
invertible universal arrow is an equivalence. -/
theorem isEquivalence_of_isUniversalArrow (hG : IsConservative G)
    (h : ∀ c : C _⦋0⦌, ∃ (d : A _⦋0⦌) (e : Edge c (G.app _ d)),
      IsUniversalArrow G e ∧ InfinityCat.IsInvertibleEdge e) : IsEquivalence G := by
  refine isEquivalence_of_isFullyFaithful_of_essSurj (isFullyFaithful_iff.2 fun M N => ?_)
    fun c => ?_
  · obtain ⟨d, e, he, hi⟩ := h (G.app _ M)
    obtain ⟨g, ⟨s⟩⟩ := he.exists_compStruct (Edge.id (G.app _ M))
    refine (he.of_isInvertibleEdge g (hG g ?_) s).isHomotopyEquivalence
      (isComparisonMap_id_mapSpaceMap G M N)
    have h₁ := (isInvertibleEdge_iff_isIso_class e).1 hi
    have h₂ : IsIso (HomotopyCategory.homMk e.toTruncated ≫
        HomotopyCategory.homMk (g.map G).toTruncated) := by
      rw [(TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨s⟩]
      exact (isInvertibleEdge_iff_isIso_class _).1 (isInvertibleEdge_id _)
    exact (isInvertibleEdge_iff_isIso_class _).2
      (IsIso.of_isIso_comp_left (HomotopyCategory.homMk e.toTruncated) _)
  · obtain ⟨d, e, -, hi⟩ := h c
    obtain ⟨I⟩ := hi.nonempty_invStruct
    exact ⟨d, I.inv, e, e, ⟨I.invHomId⟩, ⟨I.homInvId⟩⟩

/-- **Transposes of universal arrows.** An arrow from `F x` to `J m` has a transpose, whose image
under `F` followed by the counit is the arrow, and which is universal to `J` followed by the right
adjoint if the arrow is universal to `J`. -/
theorem exists_transpose {C D : SSet.QCat.{u}} {F : C ⟶ D} {R : D ⟶ C}
    (adj : InfinityCat.Adjunction F R) {J : A ⟶ D.obj} {x : C.obj _⦋0⦌} {m : A _⦋0⦌}
    (θ : Edge (F.hom.app _ x) (J.app _ m)) :
    ∃ (η : Edge x ((J ≫ R.hom).app _ m))
      (ε : Edge (F.hom.app _ (R.hom.app _ (J.app _ m))) (J.app _ m)),
      ε.edge = SSet.yonedaEquiv (lift (SSet.const (J.app _ m)) (𝟙 Δ[1]) ≫ adj.counit) ∧
        Nonempty (Edge.CompStruct (η.map F.hom) ε θ) ∧
        (IsUniversalArrow J θ → IsUniversalArrow (J ≫ R.hom) η) := by
  have := C.property
  have := D.property
  obtain ⟨e, he, hu⟩ := adj.isUnitTransformation.2.2 x
  obtain ⟨η, hη⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk e.toTruncated ≫
    HomotopyCategory.homMk (θ.map R.hom).toTruncated)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff e (θ.map R.hom) η).2 hη.symm
  let a := adj.homotopyCategoryAdjunction
  refine ⟨η, TwoCells.componentEdge (f := R ≫ F) (g := 𝟙 D) adj.counit adj.ι₀_counit
    adj.ι₁_counit (J.app _ m), rfl, (TwoCells.nonempty_compStruct_iff _ _ _).2 ?_, fun h =>
    hu.comp_of_compStruct h s⟩
  have key : ∀ {X : ((truncation 2).obj C.obj).HomotopyCategory}
      {Y : ((truncation 2).obj D.obj).HomotopyCategory} (t : (HoCat.functor F).obj X ⟶ Y),
      (HoCat.functor F).map (a.unit.app X ≫ (HoCat.functor R).map t) ≫ a.counit.app Y = t :=
    fun t => by simp
  refine Eq.trans (congrArg (· ≫ _) ?_) (key (X := HomotopyCategory.mk x)
    (Y := HomotopyCategory.mk (J.app _ m)) (HomotopyCategory.homMk θ.toTruncated))
  obtain rfl : e = TwoCells.componentEdge (f := 𝟙 C) (g := F ≫ R) adj.unit adj.ι₀_unit
    adj.ι₁_unit x := Edge.ext he
  exact congrArg (HoCat.functor F).map hη

end FurtherTheorems.PerfectTransforms
