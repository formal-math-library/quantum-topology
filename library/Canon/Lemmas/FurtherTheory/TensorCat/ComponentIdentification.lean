/-
Identifications of bimodule categories with one component of a graded extension.
-/
import Canon.Lemmas.TensorCat.GradedExtension.Comparison
import Canon.Lemmas.TensorCat.GradedExtension.Invertible

/-!
# Identifications with one component

* `FurtherTheory.GradedExtension.exists_comp_componentIncl_iso`: bimodule functors with values in
  one component of an extension factor through it.
* `FurtherTheory.GradedExtension.exists_equiv_comp_iso`: two fully faithful bimodule functors onto
  one component of an extension differ by an equivalence.
-/

noncomputable section

namespace FurtherTheory.GradedExtension

open TensorCat TensorCat.GradedExtension CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]
  {E : GradedExtension C G}

/-- A bimodule functor with values in one component factors through it. -/
theorem exists_comp_componentIncl_iso {Q : FinBimodCat k C C} (q : Q ⟶ E.toBimod) {g : G}
    (hq : ∀ u, E.grading.component g ((intoTotal q).obj u)) :
    ∃ L : Q ⟶ E.component g, Nonempty (L ≫ E.componentIncl g ≅ q) := by
  let F : Q.carrier ⥤ (E.component g).carrier :=
    ObjectProperty.lift (E.grading.component g) (intoTotal q) hq
  let l (c u) := @asIso _ _ _ _ (leftLineator q c u) (inferInstanceAs (IsIso (δₗ q.toFunctor c u)))
  let r (u c) := @asIso _ _ _ _ (rightLineator q u c) (inferInstanceAs (IsIso (δᵣ q.toFunctor u c)))
  let L : Q ⟶ E.component g := {
    toFunctor := F
    leftLinear := leftLinearOfLineator F
      (fun c u => (E.grading.component g).isoMk (l c u))
      (fun f u => ObjectProperty.hom_ext _ (δₗ_naturality_left q.toFunctor f u))
      (fun c _ _ f => ObjectProperty.hom_ext _ (δₗ_naturality_right q.toFunctor c f))
      (fun c c' u => ObjectProperty.hom_ext _ (δₗ_associativity q.toFunctor c c' u))
      (fun u => ObjectProperty.hom_ext _ (δₗ_unitality_hom q.toFunctor u))
    rightLinear := rightLinearOfLineator F
      (fun u c => (E.grading.component g).isoMk (r u c))
      (fun u _ _ f => ObjectProperty.hom_ext _ (δᵣ_naturality_right q.toFunctor u f))
      (fun f c => ObjectProperty.hom_ext _ (δᵣ_naturality_left q.toFunctor f c))
      (fun u c c' => ObjectProperty.hom_ext _ (δᵣ_associativity q.toFunctor u c c'))
      (fun u => ObjectProperty.hom_ext _ (δᵣ_unitality_hom q.toFunctor u))
    isRightExactLinear := E.isRightExactLinear_of_comp_component_ι q.isRightExactLinear
    middle c u d := ObjectProperty.hom_ext _ (q.middle c u d) }
  let i : intoTotal (L ≫ E.componentIncl g) ≅ intoTotal q := Iso.refl _
  have left (c u) : leftLineator (L ≫ E.componentIncl g) c u = leftLineator q c u :=
    Category.comp_id _
  have right (u c) : rightLineator (L ≫ E.componentIncl g) u c = rightLineator q u c :=
    Category.comp_id _
  refine ⟨L, ⟨⟨i.hom, fun c u => ?_, fun u c => ?_⟩, ⟨i.inv, fun c u => ?_, fun u c => ?_⟩,
    BimoduleFunctor.hom_ext i.hom_inv_id, BimoduleFunctor.hom_ext i.inv_hom_id⟩⟩
  · exact ((congrArg (leftLineator (L ≫ E.componentIncl g) c u ≫ ·)
      (MonoidalCategory.whiskerLeft_id (C := E.total.carrier) _ _)).trans
        (Category.comp_id _)).trans ((left c u).trans (Category.id_comp _).symm)
  · exact ((congrArg (rightLineator (L ≫ E.componentIncl g) u c ≫ ·)
      (MonoidalCategory.id_whiskerRight (C := E.total.carrier) _ _)).trans
        (Category.comp_id _)).trans ((right u c).trans (Category.id_comp _).symm)
  · exact ((congrArg (leftLineator q c u ≫ ·)
      (MonoidalCategory.whiskerLeft_id (C := E.total.carrier) _ _)).trans
        (Category.comp_id _)).trans ((left c u).symm.trans (Category.id_comp _).symm)
  · exact ((congrArg (rightLineator q u c ≫ ·)
      (MonoidalCategory.id_whiskerRight (C := E.total.carrier) _ _)).trans
        (Category.comp_id _)).trans ((right u c).symm.trans (Category.id_comp _).symm)

/-- A functor to one component is an equivalence when it is fully faithful onto the component in
the extension. -/
theorem isEquivalence_of_comp_componentIncl {Q : FinBimodCat k C C} {q : Q ⟶ E.toBimod} {g : G}
    {L : Q ⟶ E.component g} (i : L ≫ E.componentIncl g ≅ q) [(intoTotal q).Full]
    [(intoTotal q).Faithful] (he : ∀ x, E.grading.component g x → (intoTotal q).essImage x) :
    L.toFunctor.IsEquivalence := by
  let F : Q.carrier ⥤ (E.grading.component g).FullSubcategory := L.toFunctor
  let j : F ⋙ (E.grading.component g).ι ≅ intoTotal q := FinBimodCat.toFunctorIso i
  have hf : F.Full := Functor.Full.of_comp_faithful_iso j
  have hf' : F.Faithful := Functor.Faithful.of_comp_iso j
  refine { full := hf, faithful := hf', essSurj := ⟨fun X => ?_⟩ }
  obtain ⟨u, ⟨e⟩⟩ := he X.obj X.property
  exact ⟨u, ⟨ObjectProperty.isoMk _ (j.app u ≪≫ e)⟩⟩

/-- Identifications with one component differ by an equivalence. -/
theorem exists_equiv_comp_iso {M N : FinBimodCat k C C} {g : G} (a : M ⟶ E.toBimod)
    (b : N ⟶ E.toBimod) [(intoTotal a).Full] [(intoTotal a).Faithful] [(intoTotal b).Full]
    [(intoTotal b).Faithful] (ha : ∀ x, E.grading.component g x ↔ (intoTotal a).essImage x)
    (hb : ∀ x, E.grading.component g x ↔ (intoTotal b).essImage x) :
    ∃ H : M ⟶ N, H.toFunctor.IsEquivalence ∧ Nonempty (a ≅ H ≫ b) := by
  obtain ⟨A, ⟨ia⟩⟩ := exists_comp_componentIncl_iso a
    fun u => (ha _).2 (Functor.obj_mem_essImage (intoTotal a) u)
  obtain ⟨B, ⟨ib⟩⟩ := exists_comp_componentIncl_iso b
    fun u => (hb _).2 (Functor.obj_mem_essImage (intoTotal b) u)
  have hA := isEquivalence_of_comp_componentIncl ia fun x => (ha x).1
  have hB := isEquivalence_of_comp_componentIncl ib fun x => (hb x).1
  obtain ⟨J, ⟨η₁⟩, ⟨η₂⟩⟩ := FinBimodCat.exists_inverse_of_isEquivalence B hB
  have hJ : J.toFunctor.IsEquivalence := Functor.IsEquivalence.mk' B.toFunctor
    (FinBimodCat.toFunctorIso η₂).symm (FinBimodCat.toFunctorIso η₁)
  exact ⟨A ≫ J, inferInstanceAs (A.toFunctor ⋙ J.toFunctor).IsEquivalence,
    ⟨ia.symm ≪≫ Bicategory.whiskerLeftIso _ ((Bicategory.leftUnitor _).symm ≪≫
      Bicategory.whiskerRightIso η₂.symm _ ≪≫ Bicategory.associator _ _ _ ≪≫
        Bicategory.whiskerLeftIso J ib) ≪≫ (Bicategory.associator _ _ _).symm⟩⟩

end FurtherTheory.GradedExtension

end
