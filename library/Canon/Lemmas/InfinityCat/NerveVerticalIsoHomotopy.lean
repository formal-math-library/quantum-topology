import Canon.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.NerveQCat
import Mathlib.CategoryTheory.Comma.Arrow
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Pointwise vertical isomorphisms between maps to a nerve

Let `U` be a faithful functor and `a`, `b` two maps of a simplicial set into the nerve of its
source with equal images.  Isomorphisms between their values over identities are unique, so they
make a homotopy from `a` to `b` over the nerve of the target; families over the target restricted
along the two maps are then naturally equivalent.

## Main definitions and results

* `InfinityCat.verticalArrows`: the isomorphisms over identities;
* `InfinityCat.areNaturallyEquivalentOver_comp_of_verticalIso`: the natural equivalence.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

noncomputable section

namespace InfinityCat

variable {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] (U : C ⥤ D)

/-- The isomorphisms over identities. -/
abbrev verticalArrows : ObjectProperty (Arrow C) :=
  fun f => IsIso f.hom ∧ ∃ h, U.map f.hom = eqToHom h

variable {U} [U.Faithful]

/-- Diagrams of vertical isomorphisms are determined by their sources and targets. -/
theorem verticalArrows_functor_ext {J : Type*} [Category J]
    {F G : J ⥤ (verticalArrows U).FullSubcategory}
    (h₀ : F ⋙ (verticalArrows U).ι ⋙ Arrow.leftFunc = G ⋙ (verticalArrows U).ι ⋙ Arrow.leftFunc)
    (h₁ : F ⋙ (verticalArrows U).ι ⋙ Arrow.rightFunc =
      G ⋙ (verticalArrows U).ι ⋙ Arrow.rightFunc) : F = G := by
  have hobj : ∀ j, F.obj j = G.obj j := fun j => by
    refine ObjectProperty.FullSubcategory.ext (Arrow.ext (Functor.congr_obj h₀ j)
      (Functor.congr_obj h₁ j) (U.map_injective ?_))
    obtain ⟨-, _, hF⟩ := (F.obj j).2
    obtain ⟨-, _, hG⟩ := (G.obj j).2
    simp only [U.map_comp]
    erw [hF, hG, eqToHom_map U, eqToHom_map U, eqToHom_trans, eqToHom_trans]
  refine CategoryTheory.Functor.ext hobj fun i j g => ?_
  refine InducedCategory.hom_ext (Arrow.hom_ext _ _ ?_ ?_)
  · change ((verticalArrows U).ι ⋙ Arrow.leftFunc).map (F.map g) =
      ((verticalArrows U).ι ⋙ Arrow.leftFunc).map (eqToHom _ ≫ G.map g ≫ eqToHom _)
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    exact Functor.congr_hom h₀ g
  · change ((verticalArrows U).ι ⋙ Arrow.rightFunc).map (F.map g) =
      ((verticalArrows U).ι ⋙ Arrow.rightFunc).map (eqToHom _ ≫ G.map g ≫ eqToHom _)
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    exact Functor.congr_hom h₁ g

/-- Maps into the nerve with vertically isomorphic values factor through the vertical
isomorphisms. -/
theorem exists_lift_verticalArrows {K : SSet.{u + 1}} {a b : K ⟶ nerve C}
    (h : a ≫ nerveMap U = b ≫ nerveMap U)
    (e : ∀ {d : SimplexCategoryᵒᵖ} (x : K.obj d) (i : Fin (d.unop.len + 1)),
      ∃ (f : (show ComposableArrows C d.unop.len from a.app d x).obj i ≅
          (show ComposableArrows C d.unop.len from b.app d x).obj i) (hf : _),
        U.map f.hom = eqToHom hf) :
    ∃ L : K ⟶ nerve (verticalArrows U).FullSubcategory,
      L ≫ nerveMap ((verticalArrows U).ι ⋙ Arrow.leftFunc) = a ∧
      L ≫ nerveMap ((verticalArrows U).ι ⋙ Arrow.rightFunc) = b := by
  let A : ∀ {d : SimplexCategoryᵒᵖ}, K.obj d → ComposableArrows C d.unop.len := fun x => a.app _ x
  let B : ∀ {d : SimplexCategoryᵒᵖ}, K.obj d → ComposableArrows C d.unop.len := fun x => b.app _ x
  have hAB : ∀ {d : SimplexCategoryᵒᵖ} (x : K.obj d), A x ⋙ U = B x ⋙ U := fun {d} x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app h d) x
  choose f hf hUf using fun (d : SimplexCategoryᵒᵖ) (x : K.obj d) i => e x i
  let η : ∀ {d : SimplexCategoryᵒᵖ} (x : K.obj d), A x ⟶ B x := fun {d} x =>
    { app := fun i => (f d x i).hom
      naturality := fun i j g => U.map_injective <| by
        rw [U.map_comp, U.map_comp, hUf, hUf]
        have := Functor.congr_hom (hAB x) g
        simp only [Functor.comp_map] at this
        rw [this]
        simp }
  let chain : ∀ {d : SimplexCategoryᵒᵖ}, K.obj d →
      ComposableArrows (verticalArrows U).FullSubcategory d.unop.len := fun {d} x =>
    (verticalArrows U).lift
      ({ obj := fun i => Arrow.mk ((η x).app i)
         map := fun g => Arrow.homMk ((A x).map g) ((B x).map g) ((η x).naturality g)
         map_id := fun i => Arrow.hom_ext _ _ ((A x).map_id i) ((B x).map_id i)
         map_comp := fun g g' => Arrow.hom_ext _ _ ((A x).map_comp g g') ((B x).map_comp g g') } :
        Fin (d.unop.len + 1) ⥤ Arrow C)
      fun i => ⟨show IsIso (f d x i).hom from inferInstance, hf d x i, hUf d x i⟩
  refine ⟨{ app := fun d => ↾fun x => chain x, naturality := fun {d d'} θ => ?_ }, ?_, ?_⟩
  · ext x
    change chain (K.map θ x) = (SimplexCategory.toCat.map θ.unop).toFunctor ⋙ chain x
    exact verticalArrows_functor_ext (NatTrans.naturality_apply a θ x)
      (NatTrans.naturality_apply b θ x)
  · ext d x
    rfl
  · ext d x
    rfl

/-- **Families restricted along maps with vertically isomorphic values are equivalent.** -/
theorem areNaturallyEquivalentOver_comp_of_verticalIso {K X S : SSet.{u + 1}}
    {a b : K ⟶ nerve C} (h : a ≫ nerveMap U = b ≫ nerveMap U)
    (e : ∀ {d : SimplexCategoryᵒᵖ} (x : K.obj d) (i : Fin (d.unop.len + 1)),
      ∃ (f : (show ComposableArrows C d.unop.len from a.app d x).obj i ≅
          (show ComposableArrows C d.unop.len from b.app d x).obj i) (hf : _),
        U.map f.hom = eqToHom hf)
    {q : X ⟶ S} [InnerFibration q] {Φ : nerve C ⟶ X} {β : nerve D ⟶ S}
    (hΦ : Φ ≫ q = nerveMap U ≫ β) :
    AreNaturallyEquivalentOver q (a ≫ Φ) (b ≫ Φ) := by
  obtain ⟨L, hL₀, hL₁⟩ := exists_lift_verticalArrows h e
  let η := Functor.whiskerLeft (verticalArrows U).ι (Arrow.leftToRight (C := C))
  refine areNaturallyEquivalentOver_of_transformation (L ▷ Δ[1] ≫ nerveHomotopy η ≫ Φ) ?_ ?_ ?_ ?_
  · rw [← hL₀, ι₀_comp_assoc, ι₀_nerveHomotopy_assoc, Category.assoc]
  · rw [← hL₁, ι₁_comp_assoc, ι₁_nerveHomotopy_assoc, Category.assoc]
  · have hF : ((verticalArrows U).ι ⋙ Arrow.leftFunc) ⋙ U =
        ((verticalArrows U).ι ⋙ Arrow.rightFunc) ⋙ U :=
      CategoryTheory.Functor.ext (fun x => x.2.2.choose) fun x y g => by
        have hn := congrArg U.map (Arrow.w g.hom)
        rw [U.map_comp, U.map_comp] at hn
        erw [x.2.2.choose_spec, y.2.2.choose_spec] at hn
        rw [← Category.assoc]
        exact (comp_eqToHom_iff _ _ _).1 hn
    have hη : Functor.whiskerRight η U = eqToHom hF := by
      ext x
      rw [eqToHom_app]
      exact x.2.2.choose_spec
    have hid : ∀ {F F' : (verticalArrows U).FullSubcategory ⥤ D} (hF : F = F'),
        nerveHomotopy (eqToHom hF) = fst _ Δ[1] ≫ nerveMap F := by
      rintro F _ rfl
      exact nerveHomotopy_id F
    rw [Category.assoc, Category.assoc, hΦ, ← Category.assoc (nerveHomotopy η),
      nerveHomotopy_comp_nerveMap_eq_whiskerRight, hη, hid, Category.assoc, whiskerRight_fst_assoc,
      ← hL₀, Category.assoc, Category.assoc, hΦ]
    rfl
  · intro x
    let y := L.app (op ⦋0⦌) x
    have hy := IsInvertibleEdge.map
      ((isInvertibleTransformation_nerveHomotopy_iff η).2 (fun z => z.2.1) y) Φ
    refine isInvertibleEdge_of_edge_eq ?_ hy
    rw [Edge.map_edge]
    change Φ.app _ (SSet.yonedaEquiv _) = SSet.yonedaEquiv _
    rw [← SSet.yonedaEquiv_comp, Category.assoc, lift_whiskerRight_assoc, SSet.const_comp]

end InfinityCat

end
