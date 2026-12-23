/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.FunctorEvaluation
import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.SpacesObject
import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.SpacesUniversal
import Canon.Lemmas.FoundationalLemmas.PrL.Components
import Canon.Lemmas.InfinityCat.FunctorEvaluation
import Canon.Lemmas.InfinityCat.KernelTheoryOfFunctors
import Canon.Lemmas.InfinityCat.LeftAdjointImageTransfer
import Canon.Lemmas.InfinityCat.PrLDuality.RightFamilies
import Canon.Lemmas.InfinityCat.PrLExchange.UniversalFunctors
import Canon.Lemmas.InfinityCat.PrLLimits.PullbackFree
import Canon.Lemmas.InfinityCat.Proofs.AtomicPresheaves
import Canon.Lemmas.InfinityCat.UniversalArrowHomotopyClasses
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.FreeCocompletion

/-!
# The right adjoint of an object of a small infinity-category

An object `c` of a small infinity-category `C` gives a functor from spaces to presheaves that
preserves colimits and takes the point to the presheaf of `c`.  Its right adjoint is evaluation at
`c`, so it preserves colimits too.

## Main results

* `InfinityCat.IsUniversalFor.exists_isEquivalence`: universal functors are unique.
* `InfinityCat.exists_adjunction_evalAt`
* `InfinityCat.exists_adjunction_of_isFreeCocompletion`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open CobordismGeneral.Localisation (areNaturallyEquivalent_of_natEquiv)
open InfinityFoundations (IsYonedaEmbedding)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace InfinityCat

attribute [local instance] TwoCells.homCategoryQCat

section Unique

variable {W T T' : SSet.QCat.{u}} {M : ∀ E : SSet.QCat.{u}, (W ⟶ E) → Prop} {P : W ⟶ T}
  {P' : W ⟶ T'}

/-- Functors that keep small colimits are equivalent if they are after a universal functor. -/
theorem IsUniversalFor.nonempty_iso (hP : IsUniversalFor.{w} M P) {E : SSet.QCat.{u}}
    (hE : HasSmall.{w} E) {f g : T ⟶ E} (hf : SSet.PreservesSmallColimits.{w} f.hom)
    (hg : SSet.PreservesSmallColimits.{w} g.hom) (j : P ≫ f ≅ P ≫ g) : Nonempty (f ≅ g) := by
  obtain ⟨a, ha⟩ := (hP.bijective hE hf hg).2 j.hom
  obtain ⟨b, hb⟩ := (hP.bijective hE hg hf).2 j.inv
  exact ⟨⟨a, b, (hP.bijective hE hf hf).1
    ((Bicategory.whiskerLeft_comp P a b).trans ((congrArg₂ (· ≫ ·) ha hb).trans
      (j.hom_inv_id.trans (Bicategory.whiskerLeft_id P _).symm))), (hP.bijective hE hg hg).1
    ((Bicategory.whiskerLeft_comp P b a).trans ((congrArg₂ (· ≫ ·) hb ha).trans
      (j.inv_hom_id.trans (Bicategory.whiskerLeft_id P _).symm)))⟩⟩

/-- **Universal functors are unique** up to an equivalence. -/
theorem IsUniversalFor.exists_isEquivalence (hP : IsUniversalFor.{w} M P)
    (hP' : IsUniversalFor.{w} M P') (hT : HasSmall.{w} T) (hT' : HasSmall.{w} T') (hM : M T P)
    (hM' : M T' P') : ∃ e : T ⟶ T', InfinityCat.IsEquivalence e.hom ∧ Nonempty (P ≫ e ≅ P') := by
  obtain ⟨e, he, ⟨i⟩⟩ := hP.exists_extension hT' hM'
  obtain ⟨f, hf, ⟨j⟩⟩ := hP'.exists_extension hT hM
  obtain ⟨k⟩ := hP.nonempty_iso hT (PresentableObj.preservesSmallColimits_id _)
    (PresentableObj.preservesSmallColimits_comp he hf) (f := 𝟙 T) (g := e ≫ f)
    (Bicategory.rightUnitor P ≪≫ j.symm ≪≫ Bicategory.whiskerRightIso i.symm f ≪≫
      Bicategory.associator P e f)
  obtain ⟨l⟩ := hP'.nonempty_iso hT' (PresentableObj.preservesSmallColimits_comp hf he)
    (PresentableObj.preservesSmallColimits_id _) (f := f ≫ e) (g := 𝟙 T')
    ((Bicategory.associator P' f e).symm ≪≫ Bicategory.whiskerRightIso j e ≪≫ i ≪≫
      (Bicategory.rightUnitor P').symm)
  exact ⟨e, ⟨T.property, T'.property, f.hom, areNaturallyEquivalent_hom_of_iso k,
    areNaturallyEquivalent_hom_of_iso l⟩, ⟨i⟩⟩

end Unique

/-- Objects that corepresent one functor are isomorphic. -/
theorem nonempty_iso_of_corepresents {X E : Type*} [Category* X] [Category* E] {G : X ⥤ E} {p : E}
    {a b : X} (η : p ⟶ G.obj a) (θ : p ⟶ G.obj b)
    (hη : ∀ y, Function.Bijective fun g : a ⟶ y => η ≫ G.map g)
    (hθ : ∀ y, Function.Bijective fun g : b ⟶ y => θ ≫ G.map g) : Nonempty (a ≅ b) := by
  obtain ⟨f, hf⟩ := (hη b).2 θ
  obtain ⟨g, hg⟩ := (hθ a).2 η
  dsimp only at hf hg
  exact ⟨⟨f, g, (hη a).1
    (by simp only [G.map_comp, reassoc_of% hf, hg, G.map_id, Category.comp_id]),
    (hθ b).1 (by simp only [G.map_comp, reassoc_of% hg, hf, G.map_id, Category.comp_id])⟩⟩

variable {C : SSet.{w + 1}} [Quasicategory C] [∀ n, Small.{w} (C.obj n)]

/-- The presheaf of an object is the value at the point of a left adjoint of evaluation. -/
theorem exists_adjunction_evalAt [Quasicategory kanComplexNerve.{w}] [Quasicategory C.op]
    {j : C ⟶ presheaves.{w} C} (hj : IsYonedaEmbedding j)
    (c : C _⦋0⦌) : ∃ F : (⟨kanComplexNerve.{w}, inferInstance⟩ : SSet.QCat.{w + 1}) ⟶
        ⟨presheaves.{w} C, inferInstance⟩,
      Nonempty (InfinityCat.Adjunction F (ObjectProperty.homMk
        (SSet.evalAt kanComplexNerve.{w} (opObjEquiv.symm c)))) ∧
      Nonempty (hoObj (F.hom.app _ kanComplexNerve.point.{w}) ≅ hoObj (j.app _ c)) := by
  obtain ⟨F, ⟨adj⟩⟩ := exists_leftAdjoint_evalAt.{w} (J := C.op) (E := kanComplexNerve.{w})
    (fun n => inferInstanceAs (Small.{w} (C.obj n))) isPresentable_spaces.1 (opObjEquiv.symm c)
  refine ⟨F, ⟨adj⟩, ?_⟩
  obtain ⟨v, hm, hi, η, hη, hu⟩ := InfinityFoundations.exists_corepresented hj
    InfinityFoundations.hasColimitsAlong_vertex
      (fun k z θ ↦ isColimitCylinder_of_isWeakEquivalence_points k z θ)
      (opObjEquiv.symm c)
  have a := adj.homotopyCategoryAdjunction
  refine nonempty_iso_of_corepresents (G := mapHomotopyCategory ((truncation 2).map
    (SSet.evalAt kanComplexNerve.{w} (opObjEquiv.symm c)))) (b := hoObj (j.app _ c))
    (a.unit.app (HomotopyCategory.mk kanComplexNerve.point.{w}))
      (HomotopyCategory.homMk η.toTruncated)
      (fun y => ?_) fun y => ?_
  · exact (a.homEquiv (HomotopyCategory.mk kanComplexNerve.point.{w}) y).bijective
  · obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective y
    exact hu.bijective_homMk y

/-- Universality of a functor, from restriction along it. -/
theorem isUniversalFor_homMk {A B : SSet.{u}} (hA : Quasicategory A) (hB : Quasicategory B)
    (φ : A ⟶ B) (Q : ∀ E : SSet.{u}, Set (((ihom A).obj E) _⦋0⦌))
    (h : ∀ (E : SSet.{u}) [Quasicategory E],
      (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
        RestrictsToEquivalence φ (cocontinuousMaps.{w} B E) (Q E)) :
    IsUniversalFor.{w} (W := ⟨A, hA⟩) (T := ⟨B, hB⟩)
      (fun E H => diagramVertex H.hom ∈ Q E.obj) (ObjectProperty.homMk φ) :=
  isUniversalFor_of_restrictsToEquivalence (W := ⟨A, hA⟩) (T := ⟨B, hB⟩) fun E hE =>
    have := E.property
    h E.obj hE

/-- The functor from the point to spaces that gives the point is universal. -/
theorem isUniversalFor_point (hΔ : Quasicategory (Δ[0] : SSet.{w + 1}))
    (hS : Quasicategory kanComplexNerve.{w}) :
    IsUniversalFor.{w} (W := ⟨(Δ[0] : SSet.{w + 1}), hΔ⟩) (T := ⟨kanComplexNerve.{w}, hS⟩)
      (fun _ _ => True) (ObjectProperty.homMk pointMap.{w}) := by
  have h := isUniversalFor_homMk.{w} hΔ hS pointMap.{w} (fun _ => Set.univ)
    fun E _ hE => restrictsToEquivalence_point hE
  exact ⟨fun {_} hE {_} _ => h.exists_extension hE (Set.mem_univ _), h.bijective⟩

/-- **An object of a small infinity-category** gives a functor to the free cocompletion whose right
adjoint preserves small colimits. -/
theorem exists_adjunction_of_isFreeCocompletion [Quasicategory (Δ[0] : SSet.{w + 1})]
    {X U : SSet.QCat.{w + 1}} (hX : HasSmall.{w} X) (hU : HasSmall.{w} U) {j : C ⟶ X.obj}
    (hj : Supplements.IsFreeCocompletion.{w} j) (c : C _⦋0⦌)
    {P : (⟨(Δ[0] : SSet.{w + 1}), inferInstance⟩ : SSet.QCat) ⟶ U}
    (hP : IsUniversalFor.{w} (fun _ _ => True) P) {Φ : U ⟶ X}
    (hΦ : SSet.PreservesSmallColimits.{w} Φ.hom)
    (hc : AreNaturallyEquivalent (P ≫ Φ).hom (SSet.const (j.app _ c))) :
    ∃ G : X ⟶ U, Nonempty (InfinityCat.Adjunction Φ G) ∧ SSet.PreservesSmallColimits.{w} G.hom := by
  have hS : Quasicategory kanComplexNerve.{w} := quasicategory_kanComplexNerve
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  have := X.property
  obtain ⟨y, hy⟩ := InfinityFoundations.exists_isYonedaEmbedding C
  obtain ⟨F, ⟨adj⟩, ⟨i⟩⟩ := exists_adjunction_evalAt hy c
  have hC := (isPresentable_presheaves_small C ‹_›).1
  have hSp : SSet.IsCocomplete.{w} kanComplexNerve.{w} := isPresentable_spaces.1
  obtain ⟨e, he, ⟨m⟩⟩ := hP.exists_isEquivalence (isUniversalFor_point inferInstance hS) hU
    (fun K hK => hasColimitsOfShape_of_isCocomplete hSp hK) trivial trivial
  obtain ⟨f, hf, ef⟩ := hj.exists_isEquivalence
    (Supplements.isFreeCocompletion_of_isYonedaEmbedding hy)
    (isCocomplete_of_hasColimitsOfShape hX) hC
  let S : SSet.QCat.{w + 1} := ⟨kanComplexNerve.{w}, hS⟩
  let Y : SSet.QCat.{w + 1} := ⟨presheaves.{w} C, inferInstance⟩
  let f' : X ⟶ Y := ObjectProperty.homMk f
  have hfc : SSet.PreservesSmallColimits.{w} f := hf.preservesSmallColimits
  have hec : SSet.PreservesSmallColimits.{w} e.hom :=
    have := U.property
    he.preservesSmallColimits
  have hF : SSet.PreservesSmallColimits.{w} F.hom := preservesSmallColimits_of_adjunction adj
  -- the two functors agree on the object that generates
  have h₁ : AreNaturallyEquivalent (P ≫ Φ ≫ f').hom (SSet.const (y.app _ c)) := by
    have h := hc.comp_right f
    rw [SSet.const_comp] at h
    obtain ⟨k⟩ := vertexIso_app_of_areNaturallyEquivalent (areNaturallyEquivalent_of_natEquiv ef) c
    obtain ⟨a, ha⟩ := TwoCells.exists_homMk_eq (E := presheaves.{w} C) k.hom
    exact h.trans (areNaturallyEquivalent_const_of_edge a
      ((isInvertibleEdge_iff_isIso_class a).2 (ha ▸ k.isIso_hom)))
  have h₂ : AreNaturallyEquivalent (P ≫ e ≫ F).hom (SSet.const (y.app _ c)) := by
    have h := (areNaturallyEquivalent_hom_of_iso m).comp_right F.hom
    obtain ⟨a, ha⟩ := TwoCells.exists_homMk_eq (E := presheaves.{w} C) i.hom
    refine h.trans ?_
    change AreNaturallyEquivalent (SSet.const _ ≫ F.hom) _
    rw [SSet.const_comp]
    exact areNaturallyEquivalent_const_of_edge a
      ((isInvertibleEdge_iff_isIso_class a).2 (ha ▸ i.isIso_hom))
  obtain ⟨k⟩ := InfinityCat.nonempty_iso_of_areNaturallyEquivalent (f := P ≫ Φ ≫ f')
    (g := P ≫ e ≫ F) (h₁.trans h₂.symm)
  obtain ⟨l⟩ := hP.nonempty_iso (E := Y) (fun K hK => hasColimitsOfShape_of_isCocomplete hC hK)
    (PresentableObj.preservesSmallColimits_comp hΦ hfc)
    (PresentableObj.preservesSmallColimits_comp hec hF) (f := Φ ≫ f') (g := e ≫ F) k
  obtain ⟨G, hG, hGe⟩ := exists_rightAdjoint_square Φ adj he (ΦD := f') hf
    (areNaturallyEquivalent_hom_of_iso l)
  refine ⟨G, hG, ?_⟩
  obtain ⟨-, -, e', h₃, h₄⟩ := id he
  have := U.property
  have he' : InfinityCat.IsEquivalence e' := ⟨hS, U.property, e.hom, h₄.symm, h₃.symm⟩
  have hGe' := (h₃.comp_left G.hom).trans (hGe.comp_right e')
  refine (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent hGe').2
    (PresentableObj.preservesSmallColimits_comp (PresentableObj.preservesSmallColimits_comp hfc
      (preservesSmallColimits_evalAt hSp _)) he'.preservesSmallColimits)

end InfinityCat

end
