import Canon.Lemmas.FurtherNotions.YonedaRigid.TwoSidedMaps

/-!
# Products of simplicial categories

The product of two simplicial categories is a simplicial category, with the products of the mapping
objects.  If the mapping objects of `D` are Kan complexes, they form a simplicial functor from
`Dᵒᵖ × D` to Kan complexes.  On coherent nerves it is the functor `homNerve D`.

## Main definitions and results

* `FurtherNotions.YonedaRigid.prodSimplicialCategory`: the product.
* `FurtherNotions.YonedaRigid.nerveProd`: the map from the product of the coherent nerves.
* `FurtherNotions.YonedaRigid.kanMaps D`: the simplicial functor of the mapping objects.
* `FurtherNotions.YonedaRigid.nerveProd_kanMaps`: it gives `homNerve D`.

See more: Lurie, *Higher topos theory*, Section 5.1.3.
-/

universe v u u' u''

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite SSet CoherentNerve
open CartesianMonoidalCategory (fst snd lift)

noncomputable section

namespace FurtherNotions.YonedaRigid

/-- The product of two simplicial categories, with the products of the mapping objects. -/
local instance prodSimplicialCategory (C : Type u) [Category.{v} C] [SimplicialCategory C]
    (D : Type u') [Category.{v} D] [SimplicialCategory D] : SimplicialCategory (C × D) where
  Hom x y := (x.1 ⟶[SSet.{v}] y.1) ⊗ (x.2 ⟶[SSet.{v}] y.2)
  id x := lift (eId SSet.{v} x.1) (eId SSet.{v} x.2)
  comp x y z := lift ((fst _ _ ⊗ₘ fst _ _) ≫ eComp SSet.{v} x.1 y.1 z.1)
    ((snd _ _ ⊗ₘ snd _ _) ≫ eComp SSet.{v} x.2 y.2 z.2)
  id_comp x y := by
    ext d p
    exacts [sId_comp p.1, sId_comp p.2]
  comp_id x y := by
    ext d p
    exacts [sComp_id p.1, sComp_id p.2]
  assoc x y z t := by
    ext d p
    exacts [sComp_assoc p.1.1 p.2.1.1 p.2.2.1, sComp_assoc p.1.2 p.2.1.2 p.2.2.2]
  homEquiv {x y} := ((eHomEquiv SSet.{v}).prodCongr (eHomEquiv SSet.{v})).trans
    CartesianMonoidalCategory.liftEquiv
  homEquiv_id x := congrArg₂ lift (eHomEquiv_id SSet.{v} x.1) (eHomEquiv_id SSet.{v} x.2)
  homEquiv_comp f g := (congrArg₂ lift (eHomEquiv_comp SSet.{v} f.1 g.1)
    (eHomEquiv_comp SSet.{v} f.2 g.2)).trans rfl

section Functors

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {D : Type u'} [Category.{v} D]
  [SimplicialCategory D] {T : Type u''} [Category.{v} T] [SimplicialCategory T]

/-- Two simplicial functors give one to the product. -/
def pairing (F : EnrichedFunctor SSet.{v} T C) (G : EnrichedFunctor SSet.{v} T D) :
    EnrichedFunctor SSet.{v} T (C × D) where
  obj t := (F.obj t, G.obj t)
  map s t := lift (F.map s t) (G.map s t)
  map_id t := by
    ext d p
    exact congrArg₂ Prod.mk (ConcreteCategory.congr_hom (congr_app (F.map_id t) d) p)
      (ConcreteCategory.congr_hom (congr_app (G.map_id t) d) p)
  map_comp r s t := by
    ext d p
    exact congrArg₂ Prod.mk (ConcreteCategory.congr_hom (congr_app (F.map_comp r s t) d) p)
      (ConcreteCategory.congr_hom (congr_app (G.map_comp r s t) d) p)

/-- A simplicial functor acts on the product of the opposite category with the category. -/
def opProdMap (F : EnrichedFunctor SSet.{v} C D) :
    EnrichedFunctor SSet.{v} (Cᵒᵖ × C) (Dᵒᵖ × D) where
  obj p := (op (F.obj p.1.unop), F.obj p.2)
  map p q := F.map q.1.unop p.1.unop ⊗ₘ F.map p.2 q.2
  map_id p := by
    ext d z
    exact congrArg₂ Prod.mk
      (ConcreteCategory.congr_hom (congr_app (F.map_id p.1.unop) d) z)
      (ConcreteCategory.congr_hom (congr_app (F.map_id p.2) d) z)
  map_comp p q r := by
    ext d ⟨f, g⟩
    exact congrArg₂ Prod.mk
      (congrArg (fun φ : sHom r.1.unop q.1.unop ⊗ sHom q.1.unop p.1.unop ⟶ _ => φ.app d (g.1, f.1))
        (F.map_comp r.1.unop q.1.unop p.1.unop))
      (congrArg (fun φ : sHom p.2 q.2 ⊗ sHom q.2 r.2 ⟶ _ => φ.app d (f.2, g.2))
        (F.map_comp p.2 q.2 r.2))

variable (D) in
/-- The simplicial functor that sends `(X, Y)` to the Kan complex of maps from `X` to `Y`. -/
def kanMaps [∀ X Y : D, KanComplex (sHom X Y)] : EnrichedFunctor SSet.{v} (Dᵒᵖ × D)
    (ObjectProperty.FullSubcategory fun Y : SSet.{v} => KanComplex Y) where
  obj p := ⟨sHom p.1.unop p.2, inferInstance⟩
  map p q :=
    { app d := ↾fun f => twoSided f.1 f.2
      naturality d d' θ := by
        ext f
        exact twoSided_map (S := p.1.unop) (S' := q.1.unop) (T := p.2) (T' := q.2) θ f.1 f.2 }
  map_id p := by
    ext d z
    exact twoSided_id _ _ d
  map_comp p q r := by
    ext d ⟨f, g⟩
    exact twoSided_comp (S := p.1.unop) (S' := q.1.unop) (S'' := r.1.unop) (T := p.2) (T' := q.2)
      (T'' := r.2) f.1 g.1 f.2 g.2

end Functors

section Nerves

variable (C D : Type u) [Category.{v} C] [SimplicialCategory C] [Category.{v} D]
  [SimplicialCategory D]

/-- The map from the product of two coherent nerves to the coherent nerve of the product. -/
def nerveProd : SimplicialNerve C ⊗ SimplicialNerve D ⟶ SimplicialNerve (C × D) where
  app d := ↾fun z => pairing z.1 z.2
  naturality d d' θ := by
    ext z
    exact enrichedFunctor_ext_of_sigma fun _ _ _ _ => rfl

end Nerves

/-- On coherent nerves the simplicial functor of the mapping objects is `homNerve`. -/
theorem nerveProd_kanMaps (D : Type (v + 1)) [Category.{v} D] [SimplicialCategory D]
    [∀ X Y : D, KanComplex (sHom X Y)] :
    (opNerveIso D).inv ▷ SimplicialNerve D ≫ nerveProd Dᵒᵖ D ≫ mapOfEnriched (kanMaps D) =
      homNerve D := by
  ext d z
  exact enrichedFunctor_ext_of_sigma fun _ _ _ _ => rfl

end FurtherNotions.YonedaRigid
