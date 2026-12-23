/-
Categories displayed over a preorder and the finite pointed sets under a given one.
-/
import Canon.HigherCat.Gamma
import Mathlib.Data.Complex.Basic
import Mathlib.Order.Hom.Basic

/-!
# Categories displayed over a preorder and the finite pointed sets under `⟨m⟩`

A symmetric monoidal 2-category that is known by its cells only maps to `Cat_ℂ` by the functor
represented by the unit. Its values on the images of an object `x` over `⟨m⟩` under all maps
`⟨m⟩ ⟶ ⟨k⟩` form a category displayed over the finite pointed sets under `⟨m⟩`, and those of a
string of 1-morphisms a category that is displayed over a finite ordinal as well. Composition of
maps of finite pointed sets is associative by definition, so these categories restrict strictly
along maps of finite pointed sets and monotone maps.

## Main definitions

* `FurtherProofs.CatC.Displayed m P`: the displayed categories.
* `FurtherProofs.CatC.Displayed.restrict`: restriction in both directions.
* `FurtherProofs.CatC.Displayed.restrictFunctor`: the same for displayed functors.
-/

open CategoryTheory HigherCat

namespace FurtherProofs.CatC

/-- A category displayed over the product of the preorder `P` and the category of finite pointed
sets under `⟨m⟩`: objects over `i` and `r : ⟨m⟩ ⟶ ⟨k⟩`, and morphisms from an object over `i` and
`r` to one over `j` and `r ≫ g` for `i ≤ j` and `g : ⟨k⟩ ⟶ ⟨l⟩`. The objects over maps to `⟨1⟩` have
scalars, of which nothing is asked here. -/
@[ext]
structure Displayed (m : SegalGamma) (P : Type) [Preorder P] where
  /-- The objects over `i` and `r`. -/
  Ob : P → ∀ {k : SegalGamma}, (m ⟶ k) → Type
  /-- The morphisms over `i ≤ j` and `g`. -/
  Hom : ∀ {i j : P}, i ≤ j → ∀ {k l : SegalGamma} {r : m ⟶ k} (g : k ⟶ l),
    Ob i r → Ob j (r ≫ g) → Type
  /-- The identities. -/
  id : ∀ {i : P} {k : SegalGamma} {r : m ⟶ k} (x : Ob i r), Hom (le_refl i) (𝟙 k) x x
  /-- Composition. -/
  comp : ∀ {i j l : P} {h : i ≤ j} {h' : j ≤ l} {k k' k'' : SegalGamma} {r : m ⟶ k}
    {g : k ⟶ k'} {g' : k' ⟶ k''} {x : Ob i r} {y : Ob j (r ≫ g)} {z : Ob l (r ≫ g ≫ g')},
    Hom h g x y → Hom h' (r := r ≫ g) g' y z → Hom (h.trans h') (g ≫ g') x z
  /-- The scalars of the objects over maps to `⟨1⟩`. -/
  scal : ∀ {i : P} {r : m ⟶ (1 : ℕ)} (x : Ob i r), ℂ → Hom (le_refl i) (𝟙 _) x x
  id_comp : ∀ {i j : P} {h : i ≤ j} {k k' : SegalGamma} {r : m ⟶ k} {g : k ⟶ k'} {x : Ob i r}
    {y : Ob j (r ≫ g)} (a : Hom h g x y), comp (id x) a = a
  comp_id : ∀ {i j : P} {h : i ≤ j} {k k' : SegalGamma} {r : m ⟶ k} {g : k ⟶ k'} {x : Ob i r}
    {y : Ob j (r ≫ g)} (a : Hom h g x y), comp a (id y) = a
  assoc : ∀ {i j l n : P} {h : i ≤ j} {h' : j ≤ l} {h'' : l ≤ n} {k k' k'' k₃ : SegalGamma}
    {r : m ⟶ k} {g : k ⟶ k'} {g' : k' ⟶ k''} {g'' : k'' ⟶ k₃} {x : Ob i r} {y : Ob j (r ≫ g)}
    {z : Ob l (r ≫ g ≫ g')} {w : Ob n (r ≫ g ≫ g' ≫ g'')} (a : Hom h g x y)
    (b : Hom h' (r := r ≫ g) g' y z) (c : Hom h'' (r := r ≫ g ≫ g') g'' z w),
    comp (comp a b) c = comp a (comp b c)

namespace Displayed

variable {m m' : SegalGamma} {P Q : Type} [Preorder P] [Preorder Q]

/-- A displayed functor. -/
@[ext]
structure Map (W W' : Displayed m P) : Type 1 where
  /-- The values at objects. -/
  obj : ∀ {i : P} {k : SegalGamma} {r : m ⟶ k}, W.Ob i r → W'.Ob i r
  /-- The values at morphisms. -/
  map : ∀ {i j : P} {h : i ≤ j} {k l : SegalGamma} {r : m ⟶ k} {g : k ⟶ l} {x : W.Ob i r}
    {y : W.Ob j (r ≫ g)}, W.Hom h g x y → W'.Hom h g (obj x) (obj y)
  map_id : ∀ {i : P} {k : SegalGamma} {r : m ⟶ k} (x : W.Ob i r), map (W.id x) = W'.id (obj x)
  map_comp : ∀ {i j l : P} {h : i ≤ j} {h' : j ≤ l} {k k' k'' : SegalGamma} {r : m ⟶ k}
    {g : k ⟶ k'} {g' : k' ⟶ k''} {x : W.Ob i r} {y : W.Ob j (r ≫ g)} {z : W.Ob l (r ≫ g ≫ g')}
    (a : W.Hom h g x y) (b : W.Hom h' (r := r ≫ g) g' y z),
    map (W.comp a b) = W'.comp (map a) (map b)

instance : Category (Displayed m P) where
  Hom := Map
  id W :=
    { obj := fun x => x
      map := fun a => a
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  comp F G :=
    { obj := fun x => G.obj (F.obj x)
      map := fun a => G.map (F.map a)
      map_id := fun x => (congrArg G.map (F.map_id x)).trans (G.map_id _)
      map_comp := fun a b => (congrArg G.map (F.map_comp a b)).trans (G.map_comp _ _) }

/-- Displayed functors between equal displayed categories with equal values are equal. -/
theorem Map.heq_of_heq {V V' W W' : Displayed m P} (hV : V = W) (hV' : V' = W') {F : V ⟶ V'}
    {G : W ⟶ W'} (obj : HEq (@F.obj) (@G.obj)) (map : HEq (@F.map) (@G.map)) : HEq F G := by
  subst hV hV'
  exact heq_of_eq (Map.ext (eq_of_heq obj) map)

/-- Restriction along a map of finite pointed sets and a monotone map. -/
@[simps]
def restrict (W : Displayed m P) (f : m ⟶ m') (t : Q →o P) : Displayed m' Q where
  Ob i _ r := W.Ob (t i) (f ≫ r)
  Hom h _ _ r g x y := W.Hom (t.monotone h) (r := f ≫ r) g x y
  id x := W.id x
  comp a b := W.comp a b
  scal x z := W.scal x z
  id_comp a := W.id_comp a
  comp_id a := W.comp_id a
  assoc a b c := W.assoc a b c

/-- Restriction of displayed categories and functors. -/
@[simps]
def restrictFunctor (f : m ⟶ m') (t : Q →o P) : Displayed m P ⥤ Displayed m' Q where
  obj W := W.restrict f t
  map F :=
    { obj := fun x => F.obj x
      map := fun a => F.map a
      map_id := fun x => F.map_id x
      map_comp := fun a b => F.map_comp a b }

theorem restrictFunctor_id : restrictFunctor (𝟙 m) (OrderHom.id : P →o P) = 𝟭 _ :=
  rfl

end Displayed

end FurtherProofs.CatC
