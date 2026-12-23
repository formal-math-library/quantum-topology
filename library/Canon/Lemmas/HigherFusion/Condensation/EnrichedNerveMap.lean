import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherFusion.Condensation.EnrichedNerveSegal

/-!
# Maps of nerves of enriched categories

An enriched functor induces a map of nerves, functorially: it acts on the chains of the categories
at each index and degree.

## Main definitions

* `HigherFusion.enrichedNerveMap F`: the map of nerves of an enriched functor.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

namespace HigherFusion

open HigherCat

variable {n : ℕ} {C D E : Type u} [EnrichedCategory (NUpleSimplicialSpace.{u} n) C]
  [EnrichedCategory (NUpleSimplicialSpace.{u} n) D]
    [EnrichedCategory (NUpleSimplicialSpace.{u} n) E]
  (F : EnrichedFunctor (NUpleSimplicialSpace.{u} n) C D)

/-- The functor of the categories at an index and a degree induced by an enriched functor. -/
def levelFunctor (k : (Fin n → SimplexCategory)ᵒᵖ) (l : SimplexCategoryᵒᵖ) :
    CategoryTheory.Functor (LevelCat C k l) (LevelCat D k l) where
  obj x := F.obj x
  map {x y} f := ((F.map x y).app k).app l f
  map_id x := congrArg (fun t => (t.app k).app l PUnit.unit) (F.map_id x)
  map_comp {x y z} f g := congrArg (fun t => (t.app k).app l
    ((f, g) : ((enrichedHom (n := n) (C := C) x y ⊗
      enrichedHom (n := n) (C := C) y z).obj k).obj l))
    (F.map_comp x y z)

/-- These functors commute with the change of index and degree. -/
theorem levelFunctor_naturality {k k' : (Fin n → SimplexCategory)ᵒᵖ}
    {l l' : SimplexCategoryᵒᵖ} (φ : k ⟶ k') (ψ : l ⟶ l') :
    LevelCat.map (C := C) φ ψ ⋙ levelFunctor F k' l' =
      levelFunctor F k l ⋙ LevelCat.map φ ψ :=
  Functor.hext (fun _ => rfl) fun x y f => heq_of_eq
    ((congrArg (fun t => t.app l' (((enrichedHom (n := n) (C := C) x y).obj k).map ψ f))
      ((F.map x y).naturality φ)).trans
      (congrArg (((enrichedHom (n := n) (C := D) (F.obj x) (F.obj y)).map φ).app l')
        (NatTrans.naturality_apply ((F.map x y).app k) ψ f)))

/-- The map of the spaces of chains of a given length. -/
def enrichedChainsMap (a : ℕ) : enrichedChains (n := n) C a ⟶ enrichedChains D a where
  app k :=
    { app := fun l => ↾fun s => s ⋙ levelFunctor F k l
      naturality := fun l l' ψ => by
        refine ConcreteCategory.hom_ext _ _ fun s => ?_
        exact congrArg (s ⋙ ·) (levelFunctor_naturality F (𝟙 k) ψ) }
  naturality k k' φ := by
    ext l s
    exact congrArg (s ⋙ ·) (levelFunctor_naturality F φ (𝟙 l))

/-- The map of the simplicial objects of chains. -/
def enrichedChainsObjectMap : enrichedChainsObject (n := n) C ⟶ enrichedChainsObject D where
  app a := enrichedChainsMap F a.unop.len
  naturality _ _ _ := rfl

/-- The map of nerves induced by an enriched functor. -/
def enrichedNerveMap : enrichedNerve (n := n) C ⟶ enrichedNerve D :=
  (joinFirst n).map (enrichedChainsObjectMap F)

/-- Maps of nerves compose as the functors do. -/
theorem enrichedNerveMap_comp (G : EnrichedFunctor (NUpleSimplicialSpace.{u} n) D E) :
    enrichedNerveMap (F.comp _ G) = enrichedNerveMap F ≫ enrichedNerveMap G :=
  rfl

/-- Enriched functors that are equal on objects and morphisms at every index and degree induce
equal maps of nerves. -/
theorem enrichedNerveMap_congr {G : EnrichedFunctor (NUpleSimplicialSpace.{u} n) C D}
    (h : ∀ k l, levelFunctor F k l = levelFunctor G k l) :
    enrichedNerveMap F = enrichedNerveMap G :=
  congrArg (joinFirst n).map (NatTrans.ext (funext fun a => NatTrans.ext (funext fun k =>
    SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun s => congrArg (s ⋙ ·) (h k l))))

/-- Comparison maps of commuting squares are natural in maps of squares. -/
theorem comp_hoPullback_lift_map {W X Y Z W' X' Y' Z' : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z}
    {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'} {a : W ⟶ X} {b : W ⟶ Y} {a' : W' ⟶ X'} {b' : W' ⟶ Y'}
    (w : a ≫ f = b ≫ g) (w' : a' ≫ f' = b' ≫ g') (φ : W ⟶ W') (α : X ⟶ X') (β : Y ⟶ Y')
    (γ : Z ⟶ Z') (hf : f ≫ γ = α ≫ f') (hg : g ≫ γ = β ≫ g') (ha : φ ≫ a' = a ≫ α)
    (hb : φ ≫ b' = b ≫ β) :
    φ ≫ hoPullback.lift w' = hoPullback.lift w ≫ hoPullback.map α β γ hf hg := by
  rw [hoPullback.comp_lift, hoPullback.lift_map]
  congr 1

end HigherFusion
