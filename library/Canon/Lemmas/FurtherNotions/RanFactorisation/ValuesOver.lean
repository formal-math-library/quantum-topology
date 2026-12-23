import Canon.Lemmas.InfinityCat.RelativeNerveSections

/-!
# Simplices over objects with a functor to the index category

Let a simplicial set lie over the nerve of a category, and let `G` be a functor from this category
to another one.  The simplices over an object `i` of the latter have chains of objects with a map
from their value to `i`, naturally in `i`.

## Main definitions

* `FurtherNotions.overChains`: the chains of the simplices over an object.
-/

universe w

open CategoryTheory SSet Simplicial Opposite InfinityCat.Monadicity InfinityCat.RelativeNerve

noncomputable section

namespace FurtherNotions

variable {C I : Type w} [Category.{0} C] [SmallCategory I] (G : C ⥤ I)

/-- The map of nerves of a functor to a category whose maps lie in a larger universe. -/
def largeNerveMap : nerve C ⟶ nerve I where
  app _ := ↾fun σ : ComposableArrows C _ => σ ⋙ G

variable {G} {i : I} {n l : ℕ}

/-- Functors to the objects with a map from their value depend on the objects and the maps alone. -/
theorem toCostructuredArrow_congr {D : Type*} [Category D] {H : D ⥤ C}
    {m m' : ∀ d, G.obj (H.obj d) ⟶ i} (h : ∀ d, m d = m' d)
    (hm : ∀ {d d' : D} (f : d ⟶ d'), G.map (H.map f) ≫ m' d' = m' d) :
    H.toCostructuredArrow G i m
        (fun {_ d'} f => (congrArg (_ ≫ ·) (h d')).trans ((hm f).trans (h _).symm)) =
      H.toCostructuredArrow G i m' hm := by
  obtain rfl : m = m' := funext h
  rfl

/-- The maps of the values of a chain to the last value are compatible. -/
theorem map_comp_map_last (σ : ComposableArrows C n) (f : G.obj (σ.obj (Fin.last n)) ⟶ i)
    {a b : Fin (n + 1)} (g : a ⟶ b) :
    G.map (σ.map g) ≫ G.map (σ.map (homOfLE (Fin.le_last b))) ≫ f =
      G.map (σ.map (homOfLE (Fin.le_last a))) ≫ f :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f)
    ((G.map_comp _ _).symm.trans (congrArg G.map (σ.map_comp g _).symm)))

/-- A chain of objects with a map from its last value. -/
def chainOver (σ : ComposableArrows C n) (f : G.obj (σ.obj (Fin.last n)) ⟶ i) :
    ComposableArrows (CostructuredArrow G i) n :=
  Functor.toCostructuredArrow σ G i (fun j => G.map (σ.map (homOfLE (Fin.le_last j))) ≫ f)
    (map_comp_map_last σ f)

/-- Its faces and degeneracies. -/
theorem chainOver_whiskerLeft {σ : ComposableArrows C n} {σ' : ComposableArrows C l}
    (τ : Fin (l + 1) →o Fin (n + 1)) (h : σ' = σ.whiskerLeft τ.monotone.functor)
    (f : G.obj (σ.obj (Fin.last n)) ⟶ i) {f' : G.obj (σ'.obj (Fin.last l)) ⟶ i}
    (hf : f' = eqToHom (congrArg (fun σ => G.obj (σ.obj (Fin.last l))) h) ≫
      G.map (σ.map (homOfLE (Fin.le_last (τ (Fin.last l))))) ≫ f) :
    chainOver σ' f' = (chainOver σ f).whiskerLeft τ.monotone.functor := by
  subst h
  obtain rfl : f' = G.map (σ.map (homOfLE (Fin.le_last (τ (Fin.last l))))) ≫ f :=
    hf.trans (Category.id_comp _)
  exact toCostructuredArrow_congr (H := σ.whiskerLeft τ.monotone.functor)
    (fun j => map_comp_map_last σ f (homOfLE (τ.monotone (Fin.le_last j))))
    fun g => map_comp_map_last σ f (τ.monotone.functor.map g)

/-- A further map of the last value. -/
theorem chainOver_comp (σ : ComposableArrows C n) (f : G.obj (σ.obj (Fin.last n)) ⟶ i) {j : I}
    (g : i ⟶ j) : chainOver σ (f ≫ g) = chainOver σ f ⋙ CostructuredArrow.map g :=
  toCostructuredArrow_congr (H := σ) (fun _ => (Category.assoc _ _ _).symm) fun g' =>
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) (map_comp_map_last σ f g'))

variable {K : SSet.{w}} (q : K ⟶ nerve C)

variable (G i) in
/-- **The chains of the simplices over an object.** -/
def overChains : overObj (q ≫ largeNerveMap G) i ⟶ nerve (CostructuredArrow G i) where
  app k := ↾fun x => chainOver (q.app k x.simplex : ComposableArrows C k.unop.len) x.hom
  naturality _ l f := ConcreteCategory.hom_ext _ _ fun x =>
    chainOver_whiskerLeft (σ' := q.app l (K.map f x.simplex)) f.unop.toOrderHom
      (NatTrans.naturality_apply q f x.simplex) x.hom (Category.assoc _ _ _)

/-- The simplex of a simplex over an object. -/
def overObjForget {b : K ⟶ nerve I} : overObj b i ⟶ K where
  app _ := ↾fun x => x.simplex

/-- The chains have the objects of the simplices. -/
theorem overChains_forget :
    overChains G i q ≫ nerveMap (CostructuredArrow.proj G i) = overObjForget ≫ q :=
  rfl

/-- The chains are natural in the object. -/
theorem overSimplices_map_overChains {j : I} (g : i ⟶ j) :
    (overSimplices (q ≫ largeNerveMap G)).map g ≫ overChains G j q =
      overChains G i q ≫ nerveMap (CostructuredArrow.map g) :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => chainOver_comp _ x.hom g

end FurtherNotions

end
