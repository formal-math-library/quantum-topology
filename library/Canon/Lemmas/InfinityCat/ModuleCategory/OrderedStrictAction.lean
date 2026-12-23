import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.OrderedElementsLift
import Canon.Lemmas.FurtherNotions.AssociatedMap.Actions

/-!
# Diagrams of partial orders as strict diagrams of infinity-categories

Let `G` be a functor from `I` to infinity-categories whose values are, naturally, the nerves of
those of a functor `F` to partial orders.  Then the nerve of the ordered elements of `F` is the
fibration classified by `G`: an element `x` over `i` and a map `f : i ⟶ j` give the element `F f x`
over `j`.

## Main definitions

* `InfinityCat.OrderedElements.spread F i`: the functor `(x, f) ↦ F f x`.
* `InfinityCat.OrderedElements.strictAction`: the natural action of the values of `G`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.OrderedElements

variable {I : Type u} [Category.{0} I] (F : I ⥤ PartOrd.{u})

/-- An element over `i` moves along the maps out of `i`. -/
def spread (i : I) : Fibre F i × Under i ⥤ OrderedElements F :=
  lift F (CategoryTheory.Prod.snd _ _ ⋙ Under.forget i) (fun x => F.map x.2.hom x.1.val)
    fun {x y} g => by
      refine le_of_eq_of_le ((map_map_apply F _ _ _).trans ?_)
        ((F.map y.2.hom).hom.monotone g.1.down)
      exact congrArg (fun f => F.map f x.1.val) (Under.w g.2)

variable {F} {G : I ⥤ CatObj.{u}} (φ : ∀ i, (G.obj i).carrier ≅ nerve (Fibre F i))

/-- The action of the values. -/
def act (i : I) : (G.obj i).carrier ⊗ nerve (Under i) ⟶ nerve (OrderedElements F) :=
  (φ i).hom ▷ _ ≫ (nerveProdIso _ _).inv ≫ nerveMap (spread F i)

/-- The action at a vertex. -/
theorem act_app_vertex (i : I) (x : (G.obj i).carrier _⦋0⦌) (v : (nerve (Under i)) _⦋0⦌) :
    (act φ i).app (op ⦋0⦌) (x, v) = nerveEquiv.symm (⟨(nerveEquiv v).right,
      F.map (nerveEquiv v).hom (nerveEquiv ((φ i).hom.app _ x)).val⟩ : OrderedElements F) :=
  ComposableArrows.ext₀ rfl

/-- The action lies over the targets of the maps. -/
theorem act_π (i : I) : act φ i ≫ nerveMap (π F) = snd _ _ ≫ nerveMap (Under.forget i) :=
  rfl

/-- **The fibration of a functor to partial orders.**  The values of `G` act naturally on the
ordered elements of `F`. -/
def strictAction (hφ : ∀ {i j : I} (f : i ⟶ j) (x : (G.obj i).carrier _⦋0⦌),
      (nerveEquiv ((φ j).hom.app _
        ((show (G.obj i).carrier ⟶ (G.obj j).carrier from G.map f).app _ x))).val =
        F.map f (nerveEquiv ((φ i).hom.app _ x)).val) :
    FurtherNotions.AssociatedMap.StrictAction G (nerveMap (π F)) where
  act := act φ
  act_proj := act_π φ
  act_natural {i j} f := by
    refine nerve_hom_ext F rfl fun ⟨x, v⟩ => ?_
    refine (act_app_vertex φ j _ v).trans (Eq.trans ?_ (act_app_vertex φ i x _).symm)
    refine congrArg nerveEquiv.symm (congrArg (OrderedElements.mk _) ?_)
    refine (congrArg (F.map (nerveEquiv v).hom) (hφ f x)).trans ?_
    exact map_map_apply F _ _ _
  isCoCartesianEdge_act i x v hx := by
    obtain ⟨f, g, k, rfl⟩ := ComposableArrows.mk₁_surjective v
    obtain ⟨a, b, e, he⟩ := ComposableArrows.mk₁_surjective ((φ i).hom.app _ x)
    have hi : (nerve (Fibre F i)).IsInvertibleEdge ((φ i).hom.app _ x) :=
      hx.elim fun s => ⟨(s.map (φ i).hom).ofEq rfl⟩
    rw [he] at hi
    have := isIso_of_isInvertibleEdge_nerve_mk₁ e hi
    have hab : a.val = b.val := le_antisymm e.down (inv e).down
    have hact : (act φ i).app (op ⦋1⦌) (x, ComposableArrows.mk₁ k) =
        ComposableArrows.mk₁ ((spread F i).map (X := (a, f)) (Y := (b, g)) (e, k)) := by
      change (nerveMap (spread F i)).app _ (Functor.prod' ((φ i).hom.app _ x) _) = _
      rw [he]
      exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    rw [hact]
    refine (isCoCartesianEdge_iff F _).2 ((map_map_apply F _ _ _).trans ?_)
    exact (congrArg (fun l => F.map l a.val) (Under.w k)).trans (congrArg (F.map g.hom) hab)
  exists_isEquivalence i := by
    refine ⟨(φ i).hom ≫ (fibreIso F i).hom, isEquivalence_of_isIso _, ?_⟩
    rw [Category.assoc, fibreIso_hom_ι]
    refine nerve_hom_ext F ?_ fun x => ?_
    · rw [Category.assoc, Category.assoc, act_π, nerveMap_fibreIncl_comp, lift_snd_assoc]
      exact (comp_const _ _).trans ((congrArg SSet.const (ComposableArrows.ext₀ rfl)).trans
        (const_comp _ _).symm)
    · refine Eq.trans ?_ (act_app_vertex φ i x _).symm
      refine nerveEquiv.injective (congrArg (OrderedElements.mk i) ?_)
      exact (congrArg (fun φ => PartOrd.Hom.hom φ _) (F.map_id i)).symm

end InfinityCat.OrderedElements
