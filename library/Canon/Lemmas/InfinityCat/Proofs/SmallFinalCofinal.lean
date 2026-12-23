import Canon.Bridge.Proofs.Export.Higher.Cofinal
import Canon.Lemmas.InfinityCat.CofinalIso
import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Contraction
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SiftedNerve
import Mathlib.Logic.Small.Basic

/-!
# Functors with contractible categories of structured arrows to small categories

A functor from a category in the lowest universe to a category with a small type of objects and
small morphisms, with weakly contractible categories of structured arrows, has a cofinal nerve,
also when its source is read through an isomorphism of categories in a higher universe.

## Main results

* `InfinityCat.isCofinal_nerveMap_of_structuredArrow`
-/

universe u

open CategoryTheory Simplicial Opposite Limits

namespace InfinityCat

variable {A : Type} [SmallCategory A] {B : Type u} [Category.{0} B]

/-- Inverse functors give an isomorphism of the lifted nerve with the nerve. -/
def uliftNerveIso (F : A ⥤ B) (G : B ⥤ A) (hFG : F ⋙ G = 𝟭 A) (hGF : G ⋙ F = 𝟭 B) :
    SSet.uliftFunctor.{u, 0}.obj (nerve A) ≅ nerve B :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ x.down ⋙ F
      invFun := fun y ↦ ⟨y ⋙ G⟩
      left_inv := fun x ↦ ULift.ext _ _ (congrArg (x.down ⋙ ·) hFG)
      right_inv := fun y ↦ congrArg (y ⋙ ·) hGF })
    fun _ ↦ rfl

variable {K : Type u} [Category.{0} K] [Small.{0} K]

variable (K) in
/-- A copy of a category with small sets of objects in the lowest universe. -/
abbrev SmallObjects : Type := InducedCategory K (equivShrink.{0} K).symm

/-- The functor to the small copy. -/
noncomputable def toSmallObjects : K ⥤ SmallObjects K where
  obj x := equivShrink.{0} K x
  map {x y} f := InducedCategory.homMk
    (eqToHom ((equivShrink.{0} K).symm_apply_apply x) ≫ f ≫
      eqToHom ((equivShrink.{0} K).symm_apply_apply y).symm)
  map_id x := InducedCategory.hom_ext (by
    change eqToHom _ ≫ 𝟙 x ≫ eqToHom _ = 𝟙 ((equivShrink.{0} K).symm (equivShrink.{0} K x))
    simp)
  map_comp f g := InducedCategory.hom_ext (by
    change eqToHom _ ≫ (f ≫ g) ≫ eqToHom _ =
      (eqToHom _ ≫ f ≫ eqToHom _) ≫ eqToHom _ ≫ g ≫ eqToHom _
    simp)

/-- The small copy is the category. -/
theorem toSmallObjects_comp_inducedFunctor :
    toSmallObjects ⋙ inducedFunctor _ = 𝟭 K :=
  CategoryTheory.Functor.ext (fun x ↦ (equivShrink.{0} K).symm_apply_apply x) fun _ _ _ ↦ rfl

/-- Going to the category and back changes nothing. -/
theorem inducedFunctor_comp_toSmallObjects :
    inducedFunctor _ ⋙ toSmallObjects = 𝟭 (SmallObjects K) :=
  CategoryTheory.Functor.ext (fun x ↦ (equivShrink.{0} K).apply_symm_apply x) fun x y f ↦
    (inducedFunctor _).map_injective (by
      refine Eq.trans ?_ (((inducedFunctor _).map_comp _ _).trans
        (congrArg₂ (· ≫ ·) (eqToHom_map _ _)
          (((inducedFunctor _).map_comp _ _).trans (congrArg (_ ≫ ·) (eqToHom_map _ _))))).symm
      rfl)

variable {J : Type} [SmallCategory J] {J' : Type u} [Category.{0} J']

/-- A functor to a category with small sets of objects and weakly contractible categories of
structured arrows has a cofinal nerve, the source read through inverse functors. -/
theorem isCofinal_nerveMap_of_structuredArrow (F : J' ⥤ J) (G : J ⥤ J') (hFG : F ⋙ G = 𝟭 J')
    (hGF : G ⋙ F = 𝟭 J) (Φ : J ⥤ K)
    (hΦ : ∀ x : K, Canon.IsWeakEquivalence (terminal.from (nerve (StructuredArrow x Φ)))) :
    IsCofinal (nerveMap (F ⋙ Φ)) := by
  have e : (Φ ⋙ toSmallObjects) ⋙ inducedFunctor _ = Φ :=
    (congrArg (Φ ⋙ ·) toSmallObjects_comp_inducedFunctor).trans (Functor.comp_id Φ)
  have hΦ₀ : ∀ l : SmallObjects K, Canon.IsWeakEquivalence
      (terminal.from (nerve (StructuredArrow l (Φ ⋙ toSmallObjects)))) := by
    intro l
    have h := hΦ ((inducedFunctor _).obj l)
    rw [← e] at h
    exact Canon.isWeakEquivalence_terminalFrom_nerve_of_isEquivalence
      (StructuredArrow.post l (Φ ⋙ toSmallObjects) (inducedFunctor _)) h
  let a : SSet.uliftFunctor.{u, 0}.obj (nerve J) ≅ nerve J' := uliftNerveIso G F hGF hFG
  let c : SSet.uliftFunctor.{u, 0}.obj (nerve (SmallObjects K)) ≅ nerve K :=
    uliftNerveIso (inducedFunctor _) toSmallObjects inducedFunctor_comp_toSmallObjects
      toSmallObjects_comp_inducedFunctor
  have h : IsCofinal (SSet.uliftFunctor.{u, 0}.map (nerveMap (Φ ⋙ toSmallObjects)) ≫ c.hom) :=
    (Export.isCofinal_iff_o _).2 (SSet.isCofinal_uliftFunctor_nerveMap_comp _ hΦ₀ c.hom)
  have key : nerveMap (F ⋙ Φ) =
      a.symm.hom ≫ SSet.uliftFunctor.{u, 0}.map (nerveMap (Φ ⋙ toSmallObjects)) ≫ c.hom := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact (congrArg (fun Ψ : J ⥤ K ↦ (x ⋙ F) ⋙ Ψ) e).symm
  rw [key]
  exact (isCofinal_iso_comp_iff a.symm _).2 h

end InfinityCat
