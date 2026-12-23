import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CoCartesianBaseEquivalence
import Canon.Lemmas.InfinityCat.DiscreteSpacesEquivalence
import Canon.Lemmas.InfinityCat.LeftAdjointImageTransfer
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.InfinityCat.Monadicity.VertexReplacement
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.PresentableAlgebras.SmallRetract
import Canon.Lemmas.InfinityCat.SectionsSmall.Invariance
import Canon.Lemmas.InfinityCat.SectionsSmall.TotalSpace
import Canon.Lemmas.InfinityCat.SmallModelMappingSpaces
import Canon.Lemmas.SSet.NerveSmall

/-!
# Small models of total spaces over essentially small categories

The total space of a coCartesian fibration over the nerve of an essentially small category is
equivalent to a small quasicategory when its fibres have small fillers and small sets of classes
of objects.

## Main results

* `InfinityCat.exists_small_isEquivalence_nerve`: the small model of the base.
* `InfinityCat.IsCoCartesianFibration.exists_small_isEquivalence`: the small model.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- The nerve of an essentially small category has a small model. -/
theorem exists_small_isEquivalence_nerve (B : Type (u + 1)) [Category.{u} B]
    [EssentiallySmall.{u} B] :
    ∃ (N₀ : SSet.{u + 1}) (_ : Quasicategory N₀), (∀ d, Small.{u} (N₀.obj d)) ∧
      ∃ g : N₀ ⟶ nerve B, IsEquivalence g := by
  let rep : ULift.{u + 1} (SmallModel.{u} B) → B := fun j =>
    (equivSmallModel.{u} B).inverse.obj j.down
  let B₀ := InducedCategory B rep
  have : (inducedFunctor rep).EssSurj := ⟨fun b =>
    ⟨⟨(equivSmallModel.{u} B).functor.obj b⟩,
      ⟨((equivSmallModel.{u} B).unitIso.app b).symm⟩⟩⟩
  have : (inducedFunctor rep).IsEquivalence := {}
  have : Small.{u} B₀ := inferInstanceAs (Small.{u} (ULift.{u + 1} (SmallModel.{u} B)))
  have hB₀ : ∀ d, Small.{u} ((nerve B₀).obj d) := fun d => small_nerve_obj_of_locallySmall B₀ d
  exact ⟨nerve B₀, inferInstance, hB₀, nerveMap (inducedFunctor rep),
    isEquivalence_nerveMap_of_isEquivalence _⟩

/-- A quasicategory with a small model has small fillers and a small set of classes of objects. -/
theorem hasSmallFillers_and_classes_of_isEquivalence {C R : SSet.{u + 1}}
    (hC : ∀ d, Small.{u} (C.obj d)) {i : C ⟶ R} (hi : IsEquivalence i) :
    HasSmallFillers.{u} R ∧ ∃ T : Set (R _⦋0⦌), Small.{u} T ∧
      ∀ x, ∃ t ∈ T, ∃ e : Edge t x, IsInvertibleEdge e := by
  obtain ⟨_, _, G, h₁, h₂⟩ := hi
  refine ⟨(hasSmallFillers_of_small hC).of_isEquivalence
    ⟨inferInstance, inferInstance, i, h₂.symm, h₁.symm⟩, Set.range (i.app (op ⦋0⦌)), ?_,
    fun x => ⟨_, ⟨G.app _ x, rfl⟩, ?_⟩⟩
  · have := hC (op ⦋0⦌)
    exact small_range _
  · obtain ⟨j⟩ := vertexIso_app_of_areNaturallyEquivalent h₂ x
    exact exists_isInvertibleEdge_of_iso j

/-- **The total space of a coCartesian fibration over an essentially small category has a small
model**, when its fibres have small fillers and small sets of classes of objects. -/
theorem IsCoCartesianFibration.exists_small_isEquivalence {B : Type (u + 1)} [Category.{u} B]
    [EssentiallySmall.{u} B] {R : SSet.{u + 1}} {p : R ⟶ nerve B}
    (hp : IsCoCartesianFibration p)
    (hfib : ∀ b, HasSmallFillers.{u} (fibre p b : SSet.{u + 1}))
    (hcl : ∀ b, ∃ T : Set ((fibre p b : SSet.{u + 1}) _⦋0⦌), Small.{u} T ∧
      ∀ x, ∃ t ∈ T, ∃ e : Edge t x, IsInvertibleEdge e) :
    ∃ (C : SSet.{u + 1}) (_ : Quasicategory C), (∀ d, Small.{u} (C.obj d)) ∧
      ∃ i : C ⟶ R, IsEquivalence i := by
  have := hp.1
  have : Quasicategory R := quasicategory_of_innerFibration p
  obtain ⟨N₀, _, hB₀, g, hg⟩ := exists_small_isEquivalence_nerve B
  have sq := IsPullback.of_hasPullback p g
  have hp' : IsCoCartesianFibration (pullback.snd p g) := hp.of_isPullback sq
  have := hp'.1
  have : Quasicategory (pullback p g : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (pullback.snd p g)
  obtain ⟨-, -, G, -, hG⟩ := id hg
  obtain ⟨ht, j, -, hj⟩ := hp.exists_isEquivalence_lift_of_isPullback sq hg hG.symm
  have hR : HasSmallFillers.{u} R :=
    (hp'.hasSmallFillers hB₀ fun s =>
      HasSmallFillers.of_iso (fibreIsoOfIsPullback sq s) (hfib _)).of_isEquivalence hj
  choose T hT hTcl using hcl
  let S : Set (R _⦋0⦌) :=
    ⋃ b : N₀ _⦋0⦌, (fun x => (fibre p (g.app _ b)).ι.app _ x) '' T (g.app _ b)
  have : ∀ b, Small.{u} ((fun x => (fibre p (g.app _ b)).ι.app _ x) '' T (g.app _ b)) := fun b =>
    have := hT (g.app _ b)
    small_image _ _
  have := hB₀ (op ⦋0⦌)
  have : Small.{u} S := small_iUnion _
  let F : R.Subcomplex := fullSubcomplex R S
  have hF : IsEquivalence F.ι := by
    refine isEquivalence_fullSubcomplex_ι fun x => ?_
    obtain ⟨-, -, G', -, h⟩ := id ht
    obtain ⟨i⟩ := vertexIso_app_of_areNaturallyEquivalent h x
    obtain ⟨f, hf⟩ := exists_isInvertibleEdge_of_iso i
    let x₀ := G'.app _ x
    let b := (pullback.snd p g).app _ x₀
    have hx₀ : x₀ ∈ (fibre (pullback.snd p g) b).obj (op ⦋0⦌) := (vertex_mem_fibre_iff _ _ _).2 rfl
    let y : (fibre p (g.app _ b) : SSet.{u + 1}) _⦋0⦌ :=
      (fibreIsoOfIsPullback sq b).hom.app _ ⟨x₀, hx₀⟩
    obtain ⟨t, htT, e, he⟩ := hTcl (g.app _ b) y
    refine ⟨_, Set.mem_iUnion.2 ⟨b, t, htT, rfl⟩, ?_⟩
    exact exists_invertible_composite_edge (IsInvertibleEdge.map he (fibre p (g.app _ b)).ι) hf
  have := quasicategory_fullSubcomplex (X := R) S
  have : Small.{u} ((F : SSet.{u + 1}) _⦋0⦌) := small_of_injective
    (f := fun x : (F : SSet.{u + 1}) _⦋0⦌ =>
      (⟨x.1, (vertex_mem_fullSubcomplex_iff _).1 x.2⟩ : S))
    fun x y h => Subtype.ext (congrArg (fun z : S => z.1) h)
  obtain ⟨J, hJ, i, r, H, hir, H₀, H₁, -, hH⟩ := (hR.fullSubcomplex S).exists_smallRetract
  have hJq : Quasicategory J := quasicategory_of_retract i r hir
  refine ⟨J, hJq, hJ, i ≫ F.ι, IsEquivalence.comp ⟨hJq, inferInstance, r, ?_, ?_⟩ hF⟩
  · rw [hir]
    exact areNaturallyEquivalent_refl _
  · exact AreNaturallyEquivalent.symm ⟨H, H₀, H₁, hH⟩

end InfinityCat
