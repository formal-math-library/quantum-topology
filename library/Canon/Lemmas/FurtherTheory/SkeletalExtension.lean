/-
Braided G-crossed extensions carried along equivalences, and their skeletons.
-/
import Canon.TensorCat.Picard.CrossedExtension
import Canon.TensorCat.VecG
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.GCrossed.Pullback.Structure
import Canon.Lemmas.TensorCat.Picard.CrossedExtensionEquivalence
import Canon.Lemmas.TensorCat.SubcategoryLift
import Mathlib.CategoryTheory.Monoidal.Skeleton

/-!
# Extensions carried along an equivalence

An equivalence `F` from the category of a braided `G`-crossed extension of `C` to another braided
`G`-crossed fusion category restricts to the components of degree `1`, and the identification of
`C` followed by this restriction makes the target an extension of `C` as well, equivalent to the
given one.

* `FurtherTheory.ExtensionTransport.transport E X F`: the target `X` of `F` as an extension of `C`.
* `FurtherTheory.ExtensionTransport.isEquivalent_transport`: it is equivalent to `E`.
* `FurtherTheory.ExtensionTransport.exists_isEquivalent_skeletal`: every extension is equivalent to
  one whose category has no two different isomorphic objects.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v v' u u'

namespace FurtherTheory.ExtensionTransport

section Restrict

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {S : BraidedGCrossed k G C} {S' : BraidedGCrossed k G D} (F : BraidedGCrossed.Hom S S')

/-- A functor of braided `G`-crossed categories is compatible with the identifications of the
translations by equal elements. -/
theorem η_comp_congrIso {g g' : G} (h : g = g') (X : C) :
    (F.η g).hom.app X ≫ (S'.action.congrIso h).hom.app (F.functor.obj X) =
      F.functor.map ((S.action.congrIso h).hom.app X) ≫ (F.η g').hom.app X := by
  subst h
  simp [GroupAction.congrIso]

/-- A functor of braided `G`-crossed categories is compatible with the isomorphisms between the
translations by `1` and the identity functors. -/
theorem η_one_comp_unitIso (X : C) :
    (F.η 1).hom.app X ≫ S'.action.unitIso.hom.app (F.functor.obj X) =
      F.functor.map (S.action.unitIso.hom.app X) := by
  apply (S'.action.F 1).map_injective
  rw [← cancel_epi ((F.η 1).hom.app ((S.action.F 1).obj X))]
  have hγ := F.η_γ 1 1 X
  have hn : F.functor.map ((S.action.F 1).map (S.action.unitIso.hom.app X)) ≫
        (F.η 1).hom.app X =
      (F.η 1).hom.app ((S.action.F 1).obj X) ≫
        (S'.action.F 1).map (F.functor.map (S.action.unitIso.hom.app X)) :=
    (F.η 1).hom.naturality (S.action.unitIso.hom.app X)
  rw [S.action.map_unitIso_hom_app, NatTrans.comp_app, Functor.map_comp, Category.assoc,
    ← η_comp_congrIso, ← reassoc_of% hγ] at hn
  rw [Functor.map_comp, S'.action.map_unitIso_hom_app, NatTrans.comp_app]
  exact hn

/-- The restriction of a functor of braided `G`-crossed categories to the components of degree
`1`. -/
def restrict :
    (S.grading.component 1).FullSubcategory ⥤ (S'.grading.component 1).FullSubcategory :=
  (S'.grading.component 1).lift ((S.grading.component 1).ι ⋙ F.functor) fun X =>
    F.map_component 1 X.obj X.property

/-- The restriction to the components of degree `1` is monoidal. -/
instance restrictMonoidal : (restrict F).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (S'.grading.component 1).isoMk (Functor.Monoidal.εIso F.functor)
      μIso := fun X Y =>
        (S'.grading.component 1).isoMk (Functor.Monoidal.μIso F.functor X.obj Y.obj)
      μIso_hom_natural_left := fun f X' =>
        ObjectProperty.hom_ext _ (μ_natural_left F.functor f.hom X'.obj)
      μIso_hom_natural_right := fun X' f =>
        ObjectProperty.hom_ext _ (μ_natural_right F.functor X'.obj f.hom)
      associativity := fun X Y Z =>
        ObjectProperty.hom_ext _
          (Functor.LaxMonoidal.associativity F.functor X.obj Y.obj Z.obj)
      left_unitality := fun X =>
        ObjectProperty.hom_ext _ (Functor.LaxMonoidal.left_unitality F.functor X.obj)
      right_unitality := fun X =>
        ObjectProperty.hom_ext _ (Functor.LaxMonoidal.right_unitality F.functor X.obj) }

/-- The restriction to the components of degree `1` is braided. -/
theorem restrict_map_braiding (X Y : (S.grading.component 1).FullSubcategory) :
    letI := S.trivialComponentBraided
    letI := S'.trivialComponentBraided
    μ (restrict F) X Y ≫ (restrict F).map (β_ X Y).hom =
      (β_ ((restrict F).obj X) ((restrict F).obj Y)).hom ≫ μ (restrict F) Y X := by
  refine ObjectProperty.hom_ext _ ?_
  have hX := F.map_component 1 X.obj X.property
  change μ F.functor X.obj Y.obj ≫ F.functor.map (S.trivialBraiding X.obj X.property Y.obj).hom =
    (S'.trivialBraiding (F.functor.obj X.obj) hX (F.functor.obj Y.obj)).hom ≫
      μ F.functor Y.obj X.obj
  have h := F.map_braiding 1 X.obj X.property Y.obj
  have hn : F.functor.map (S.action.unitIso.hom.app Y.obj) ▷ F.functor.obj X.obj ≫
        μ F.functor Y.obj X.obj =
      μ F.functor ((S.action.F 1).obj Y.obj) X.obj ≫
        F.functor.map (S.action.unitIso.hom.app Y.obj ▷ X.obj) :=
    μ_natural_left F.functor (S.action.unitIso.hom.app Y.obj) X.obj
  rw [BraidedGCrossed.trivialBraiding_hom, BraidedGCrossed.trivialBraiding_hom,
    ← cancel_epi (δ F.functor X.obj Y.obj), Category.assoc, Functor.Monoidal.δ_μ_assoc,
    ← reassoc_of% h, ← comp_whiskerRight_assoc, η_one_comp_unitIso, hn,
    Functor.Monoidal.δ_μ_assoc, Functor.map_comp]

variable [F.functor.IsEquivalence]

/-- The restriction of an equivalence to the components of degree `1` is an equivalence. -/
instance restrict_isEquivalence : (restrict F).IsEquivalence where
  faithful := ⟨fun h => ObjectProperty.hom_ext _
    (F.functor.map_injective (congrArg (fun f => f.hom) h))⟩
  full := ⟨fun f => ⟨ObjectProperty.homMk (F.functor.preimage f.hom),
    ObjectProperty.hom_ext _ (F.functor.map_preimage f.hom)⟩⟩
  essSurj := by
    obtain ⟨F', hF', u, -⟩ := F.exists_inverse
    exact ⟨fun Y => ⟨⟨F'.functor.obj Y.obj, F'.map_component 1 Y.obj Y.property⟩,
      ⟨(S'.grading.component 1).isoMk
        (F'.functor.preimageIso (u.app (F'.functor.obj Y.obj)))⟩⟩⟩

/-- The restriction of an equivalence to the components of degree `1` is a tensor functor. -/
theorem restrict_isTensorFunctor : IsTensorFunctor k (restrict F) :=
  have := F.isTensorFunctor.additive
  have := F.isTensorFunctor.linear
  have : (restrict F).Additive := SubcategoryLift.additive _ _ _
  have : (restrict F).Linear k := SubcategoryLift.linear _ _ _
  IsTensorFunctor.of_isEquivalence (restrict F)

end Restrict

section Skeleton

variable (k : Type w) [Field k] (T : Type u) [Category.{v} T] [Preadditive T] [Linear k T]

attribute [local instance] isIsomorphicSetoid

/-- The skeleton of a preadditive category is preadditive. -/
@[instance_reducible]
def skeletonPreadditive : Preadditive (Skeleton T) :=
  inferInstanceAs (Preadditive (InducedCategory (C := Quotient (isIsomorphicSetoid T)) T
    Quotient.out))

attribute [local instance] skeletonPreadditive

/-- The skeleton of a linear category is linear. -/
@[instance_reducible]
def skeletonLinear : Linear k (Skeleton T) :=
  inferInstanceAs (Linear k (InducedCategory (C := Quotient (isIsomorphicSetoid T)) T
    Quotient.out))

attribute [local instance] skeletonLinear

/-- A linear monoidal category is tensor equivalent to its skeleton. -/
theorem isTensorEquivalent_skeleton [MonoidalCategory T] : IsTensorEquivalent k (Skeleton T) T :=
  have : (skeletonEquivalence T).functor.Additive := ⟨rfl⟩
  have : (skeletonEquivalence T).functor.Linear k := ⟨fun _ _ => rfl⟩
  ⟨(skeletonEquivalence T).functor, inferInstance, IsTensorFunctor.of_isEquivalence _,
    inferInstance⟩

end Skeleton

section Transport

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]

variable (E : BraidedGCrossedExtension.{w, w', v, u} k G C)
  (X : BraidedGCrossedFusion.{w, w', v, u} k G)
  (F : BraidedGCrossed.Hom E.total.crossed X.crossed) (hF : F.functor.IsEquivalence)

include hF in
/-- The grading of the target of an equivalence from the category of an extension is faithful. -/
theorem isFaithful_of_hom : X.crossed.grading.IsFaithful := fun g => by
  obtain ⟨A, hA, hA0⟩ := E.isFaithful g
  have := F.isTensorFunctor.additive
  refine ⟨F.functor.obj A, F.map_component g A hA, fun h => hA0 ?_⟩
  rw [Limits.IsZero.iff_id_eq_zero] at h ⊢
  apply F.functor.map_injective
  rw [F.functor.map_id, h, F.functor.map_zero]

/-- The target of an equivalence of braided `G`-crossed categories from the category of an
extension of `C`, as an extension of `C`. -/
def transport : BraidedGCrossedExtension.{w, w', v, u} k G C where
  total := X
  isFaithful := isFaithful_of_hom E X F hF
  emb := E.emb ⋙ restrict F
  isTensorFunctor := E.isTensorFunctor.comp (restrict_isTensorFunctor F)
  isEquivalence :=
    have := E.isEquivalence
    inferInstance
  map_braiding A B := by
    let _ := E.total.crossed.trivialComponentBraided
    let _ := X.crossed.trivialComponentBraided
    have h := E.map_braiding A B
    have h' := restrict_map_braiding F (E.emb.obj A) (E.emb.obj B)
    rw [comp_μ, comp_μ, Functor.comp_map, Category.assoc, ← Functor.map_comp, h,
      Functor.map_comp]
    exact (reassoc_of% h') _

/-- The target of an equivalence from the category of an extension is an equivalent extension. -/
theorem isEquivalent_transport : E.IsEquivalent (transport E X F hF) := by
  let θ : (E.emb ⋙ (E.total.crossed.grading.component 1).ι) ⋙ F.functor ≅
      (E.emb ⋙ restrict F) ⋙ (X.crossed.grading.component 1).ι := Iso.refl _
  have hε : ε ((E.emb ⋙ (E.total.crossed.grading.component 1).ι) ⋙ F.functor) =
      ε ((E.emb ⋙ restrict F) ⋙ (X.crossed.grading.component 1).ι) := by
    simp only [comp_ε, ObjectProperty.ι_ε, ObjectProperty.ι_map, Category.id_comp,
      ObjectProperty.FullSubcategory.comp_hom]
    rfl
  have hμ (A B : C) : μ ((E.emb ⋙ (E.total.crossed.grading.component 1).ι) ⋙ F.functor) A B =
      μ ((E.emb ⋙ restrict F) ⋙ (X.crossed.grading.component 1).ι) A B := by
    simp only [Functor.comp_obj, ObjectProperty.ι_obj, comp_μ, ObjectProperty.tensorObj_obj,
      ObjectProperty.ι_μ, ObjectProperty.ι_map, Category.id_comp,
      ObjectProperty.FullSubcategory.comp_hom]
    rfl
  have key : NatTrans.IsMonoidal θ.hom :=
    ⟨(Category.comp_id _).trans hε, fun A B => (Category.comp_id _).trans ((hμ A B).trans
      ((Category.id_comp _).symm.trans (congrArg (· ≫ _) (id_tensorHom_id _ _).symm)))⟩
  exact ⟨F, hF, θ, key⟩

attribute [local instance] skeletonPreadditive skeletonLinear in
omit X F hF in
/-- Every extension is equivalent to one whose category is skeletal. -/
theorem exists_isEquivalent_skeletal :
    ∃ E' : BraidedGCrossedExtension.{w, w', v, u} k G C,
      E.IsEquivalent E' ∧ Skeletal E'.total.carrier := by
  have hT := isTensorEquivalent_skeleton k E.total.carrier
  have : IsFusion k (Skeleton E.total.carrier) := hT.isFusion_iff.2 inferInstance
  obtain ⟨S, F, hF, hdeg, η, hT, hE, hη, hγ, hc⟩ :=
    BraidedGCrossed.exists_isEquivalent_of_isTensorEquivalent E.total.crossed hT
  obtain ⟨F', hF', -⟩ := BraidedGCrossed.Hom.exists_inverse ⟨F, hT, hdeg, η, hη, hγ, hc⟩
  exact ⟨transport E ⟨Skeleton E.total.carrier, S⟩ F' hF', isEquivalent_transport _ _ _ _,
    skeleton_skeletal _⟩

/-- An extension with two different isomorphic objects has an equivalent extension to which no
functor is injective on objects. -/
theorem exists_isEquivalent_not_injective {A B : E.total.carrier} (e : A ≅ B) (h : A ≠ B) :
    ∃ E' : BraidedGCrossedExtension.{w, w', v, u} k G C, E.IsEquivalent E' ∧
      ∀ F : BraidedGCrossed.Hom E.total.crossed E'.total.crossed,
        ¬ Function.Injective F.functor.obj := by
  obtain ⟨E', hE, hs⟩ := exists_isEquivalent_skeletal E
  exact ⟨E', hE, fun F hF => h (hF (hs ⟨F.functor.mapIso e⟩))⟩

end Transport

/-- Two different isomorphic graded vector spaces: the two orders of a basis of degrees `1`
and `g`. -/
theorem exists_iso_ne_vecG {k : Type u} [CommRing k] {G : Type v} [Group G]
    (ω : groupCohomology.mulCocycles₃ G kˣ) {g : G} (hg : g ≠ 1) :
    ∃ A B : VecG k ω, A ≠ B ∧ Nonempty (A ≅ B) := by
  refine ⟨VecG.Obj.of k ω Bool fun b => cond b 1 g, VecG.Obj.of k ω Bool fun b => cond b g 1,
    fun h => hg ?_, ⟨VecG.monoIso (Equiv.swap false true) ?_ 1⟩⟩
  · have h₁ := (Prod.ext_iff.1 h).1
    rw [FinGradedSet.mk.injEq] at h₁
    exact congrFun (eq_of_heq h₁.2.2.2) false
  · rintro (_ | _) <;> rfl

end FurtherTheory.ExtensionTransport

end
