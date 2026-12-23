import Canon.Lemmas.CategoryTheory.Bicategory.GrothendieckEquivalence
import Canon.Lemmas.CategoryTheory.Bicategory.StrongTransPrecomp
import Canon.Lemmas.CategoryTheory.GrothendieckOfElements

/-!
# Transporting a classified functor along a transformation

The functor into a category of elements classified by an object `c`, followed by the functor of a
strong transformation `θ`, is naturally isomorphic to the functor classified by any object
isomorphic to `θ c`.

## Main results

* `LanglandsSpectral.RK1.ofElementsMapIso`: the isomorphism.
-/

universe w v₁ v₂ u₁ u₂

open CategoryTheory CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.Grothendieck
open CategoryTheory.Bicategory
open scoped CategoryTheory.Bicategory

noncomputable section

namespace LanglandsSpectral.RK1

section Vertical

variable {C : Type u₁} [Category.{v₁} C] {G : LocallyDiscrete C ⥤ᵖ Cat.{w, w + 1}}

set_option backward.isDefEq.respectTransparency false in
attribute [local simp] PrelaxFunctor.map₂_eqToHom in
/-- A morphism of elements followed by a vertical one. -/
theorem comp_fibreInclusion_map {a b : Grothendieck G} (m : a ⟶ b) {b' : G.obj ⟨b.base⟩}
    (u : b.fiber ⟶ b') :
    m ≫ (fibreInclusion G b.base).map u =
      (⟨m.base, m.fiber ≫ u⟩ : a ⟶ (fibreInclusion G b.base).obj b') := by
  refine Grothendieck.Hom.ext _ _ (Category.comp_id _) ?_
  simp only [categoryStruct_comp_fiber, fibreInclusion_map_fiber]
  simp [G.mapComp_id_right_hom_app, Strict.rightUnitor_eqToIso, fibreInclusion]

set_option backward.isDefEq.respectTransparency false in
attribute [local simp] PrelaxFunctor.map₂_eqToHom in
/-- A vertical morphism of elements followed by another. -/
theorem fibreInclusion_map_comp {a b : Grothendieck G} (m : a ⟶ b) {a' : G.obj ⟨a.base⟩}
    (u : a' ⟶ a.fiber) :
    (fibreInclusion G a.base).map u ≫ m =
      (⟨m.base, (G.map m.base.toLoc).toFunctor.map u ≫ m.fiber⟩ :
        (fibreInclusion G a.base).obj a' ⟶ b) := by
  refine Grothendieck.Hom.ext _ _ (Category.id_comp _) ?_
  simp only [categoryStruct_comp_fiber, fibreInclusion_map_fiber]
  simp [G.mapComp_id_left_hom_app, Strict.leftUnitor_eqToIso, fibreInclusion]
  rw [← Functor.map_comp_assoc, ← Cat.Hom₂.comp_app]
  simp

end Vertical

section Transport

variable {D : Type u₂} [Category.{v₂} D] {G G' : LocallyDiscrete D ⥤ᵖ Cat.{w, w + 1}}
  (θ : StrongTrans G G')

/-- The comparison of the images of an object along a composite under a transformation. -/
theorem naturality_mapComp'_inv {a b b' : LocallyDiscrete D} (t : a ⟶ b) (f : b ⟶ b')
    (t' : a ⟶ b') (h : t ≫ f = t') (c : G.obj a) {c' : G'.obj a}
    (e : (θ.app a).toFunctor.obj c ⟶ c') :
    ((θ.naturality f).inv.toNatTrans.app ((G.map t).toFunctor.obj c) ≫
        (θ.app b').toFunctor.map ((G.mapComp' t f t' h).inv.toNatTrans.app c)) ≫
      (θ.naturality t').hom.toNatTrans.app c ≫ (G'.map t').toFunctor.map e =
    (G'.map f).toFunctor.map
        ((θ.naturality t).hom.toNatTrans.app c ≫ (G'.map t).toFunctor.map e) ≫
      (G'.mapComp' t f t' h).inv.toNatTrans.app c' := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp, Pseudofunctor.mapComp'_eq_mapComp,
    StrongTrans.naturality_comp_hom_app]
  simp only [Category.assoc, Functor.map_comp]
  rw [← Functor.map_comp_assoc, ← Cat.Hom₂.comp_app, Iso.inv_hom_id]
  simp only [Cat.Hom.toNatTrans_id, NatTrans.id_app]
  erw [Functor.map_id, Category.id_comp]
  rw [← Cat.Hom₂.comp_app_assoc, Iso.inv_hom_id]
  simp only [Cat.Hom.toNatTrans_id, NatTrans.id_app, Category.id_comp]
  exact congrArg _ ((G'.mapComp t f).inv.toNatTrans.naturality e).symm

variable {C : Type u₁} [Category.{v₁} C] (F : C ⥤ D) {d₀ : D} (c : G.obj ⟨d₀⟩)
  {c' : G'.obj ⟨d₀⟩} (e : (θ.app ⟨d₀⟩).toFunctor.obj c ≅ c')
  {P : C ⥤ Type w} (ξ : ∀ p : P.Elements, d₀ ⟶ F.obj p.1)
  (hξ : ∀ {p q : P.Elements} (φ : p ⟶ q), ξ p ≫ F.map φ.1 = ξ q)

/-- **The functor classified by `c`, transported along `θ`, is classified by `θ c`.** -/
def ofElementsMapIso :
    ofElements F G c ξ hξ ⋙ Grothendieck.map (StrongTrans.compLeft F.toPseudofunctor θ) ≅
      ofElements F G' c' ξ hξ :=
  NatIso.ofComponents
    (fun p => (fibreInclusion (F.toPseudofunctor.comp G') p.1).mapIso
      (((Cat.Hom.toNatIso (θ.naturality (ξ p).toLoc)).app c) ≪≫
        (G'.map (ξ p).toLoc).toFunctor.mapIso e))
    fun {p q} φ => by
      refine (comp_fibreInclusion_map _ _).trans
        (Eq.trans ?_ (fibreInclusion_map_comp ((ofElements F G' c' ξ hξ).map φ) _).symm)
      refine Grothendieck.Hom.ext _ _ rfl ((Category.id_comp _).trans ?_)
      exact (naturality_mapComp'_inv θ (ξ p).toLoc (F.map φ.1).toLoc (ξ q).toLoc
          (by rw [← Quiver.Hom.comp_toLoc, hξ φ]) c e.hom)

end Transport

end LanglandsSpectral.RK1

end
