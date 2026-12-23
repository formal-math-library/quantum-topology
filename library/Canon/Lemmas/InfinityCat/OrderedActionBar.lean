import Canon.Lemmas.InfinityCat.OrderedMonoidBar
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.GroupTheory.GroupAction.Hom

/-!
# The bar construction of an ordered action

A monoid `M` that acts monotonically on a partial order `P` gives a functor on the opposite of
the simplex category that sends `[n]` to `M^n × P`: an interval map `φ : [m] → [n]` multiplies
the entries between consecutive values and lets the entries after the last value act on `P`.
The nerve of its ordered elements is `P` as an infinity-category tensored over the ordered
monoid `M`, and equivariant monotone maps give linear functors.

## Main definitions

* `InfinityCat.OrderedElements.mapFunctor α`: the functor of ordered elements of a natural
  transformation.
* `InfinityCat.ActionBar.functor M P`, `InfinityCat.ActionBar.forget M P`,
  `InfinityCat.ActionBar.map g`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

namespace OrderedElements

variable {B : Type u} [Category.{0} B] {F G : B ⥤ PartOrd.{u}}

/-- The functor of ordered elements of a natural transformation. -/
def mapFunctor (α : F ⟶ G) : OrderedElements F ⥤ OrderedElements G where
  obj x := ⟨x.base, α.app x.base x.val⟩
  map {x y} f := ⟨f.1, by
    rw [show G.map f.1 (α.app x.base x.val) = α.app y.base (F.map f.1 x.val) from
      (congrArg (fun φ => φ x.val) (α.naturality f.1)).symm]
    exact (α.app y.base).hom.monotone f.2⟩

theorem mapFunctor_comp_π (α : F ⟶ G) : mapFunctor α ⋙ π G = π F :=
  rfl

end OrderedElements

namespace ActionBar

open MonoidBar

variable (M : Type u) [Monoid M] [PartialOrder M] [MulLeftMono M] [MulRightMono M]
  (P : Type u) [PartialOrder P] [MulAction M P]

/-- The action is monotone in both variables. -/
class MonotoneAction : Prop where
  /-- Monotonicity. -/
  smul_le_smul : ∀ {a b : M} {x y : P}, a ≤ b → x ≤ y → a • x ≤ b • y

variable {M P}

/-- The map of the bar construction of an action induced by `φ : [m] → [k]`. -/
def actMap {m k : ℕ} (φ : Fin (m + 1) →o Fin (k + 1)) (x : (Fin k → M) × P) :
    (Fin m → M) × P :=
  (barMap φ x.1, segProd x.1 (φ (Fin.last m)) k • x.2)

omit [PartialOrder M] [MulLeftMono M] [MulRightMono M] [PartialOrder P] in
theorem actMap_id {k : ℕ} (x : (Fin k → M) × P) : actMap OrderHom.id x = x := by
  refine Prod.ext (barMap_id x.1) ?_
  show segProd x.1 k k • x.2 = x.2
  rw [segProd_self, one_smul]

omit [PartialOrder M] [MulLeftMono M] [MulRightMono M] [PartialOrder P] in
theorem actMap_comp {l m k : ℕ} (ψ : Fin (l + 1) →o Fin (m + 1))
    (φ : Fin (m + 1) →o Fin (k + 1)) (x : (Fin k → M) × P) :
    actMap (φ.comp ψ) x = actMap ψ (actMap φ x) := by
  refine Prod.ext (barMap_comp ψ φ x.1) ?_
  show segProd x.1 (φ (ψ (Fin.last l))) k • x.2 =
    segProd (barMap φ x.1) (ψ (Fin.last l)) m • segProd x.1 (φ (Fin.last m)) k • x.2
  rw [segProd_barMap φ x.1 _ _ (Fin.is_le _) le_rfl, ← mul_smul]
  exact congrArg (· • x.2) (segProd_mul x.1
    (Fin.le_def.1 (φ.monotone (Fin.le_last (ψ (Fin.last l))))) (Fin.is_le _)).symm

theorem monotone_actMap [MonotoneAction M P] {m k : ℕ} (φ : Fin (m + 1) →o Fin (k + 1)) :
    Monotone (actMap φ : (Fin k → M) × P → (Fin m → M) × P) := fun _ _ h =>
  ⟨monotone_barMap φ h.1, MonotoneAction.smul_le_smul (segProd_le_segProd h.1 _ _) h.2⟩

variable (M P) [MonotoneAction M P]

/-- The bar construction of an ordered action, with values in partial orders. -/
def functor : (DeltaN.{u} 1)ᵒᵖ ⥤ PartOrd.{u} where
  obj X := PartOrd.of ((Fin (X.unop.shape 0).len → M) × P)
  map f := PartOrd.ofHom ⟨actMap (f.unop 0).toOrderHom, monotone_actMap _⟩
  map_id _ := PartOrd.Hom.ext (OrderHom.ext _ _ (funext fun x => actMap_id x))
  map_comp f g := PartOrd.Hom.ext (OrderHom.ext _ _ (funext fun x =>
    actMap_comp (g.unop 0).toOrderHom (f.unop 0).toOrderHom x))

/-- The projection to the bar construction of the monoid. -/
def forget : functor M P ⟶ orderedBarFunctor M where
  app _ := PartOrd.ofHom ⟨Prod.fst, fun _ _ h => h.1⟩
  naturality _ _ _ := rfl

/-- The map to the monoidal infinity-category of the ordered monoid. -/
abbrev toMonoid : nerve (OrderedElements (functor M P)) ⟶
    nerve (OrderedElements (orderedBarFunctor M)) :=
  nerveMap (OrderedElements.mapFunctor (forget M P))

variable {M P} {Q : Type u} [PartialOrder Q] [MulAction M Q] [MonotoneAction M Q]

/-- The transformation of an equivariant monotone map. -/
def map (g : P →o Q) (hg : ∀ (a : M) (x : P), g (a • x) = a • g x) :
    functor M P ⟶ functor M Q where
  app _ := PartOrd.ofHom ⟨fun x => (x.1, g x.2), fun _ _ h => ⟨h.1, g.monotone h.2⟩⟩
  naturality _ _ _ := PartOrd.Hom.ext (OrderHom.ext _ _ (funext fun _ =>
    Prod.ext rfl (hg _ _)))

/-- A monotone map with `a • g x ≤ g (a • x)` gives a functor over the monoid; it is the
transformation of `g` when `g` is equivariant. -/
def laxFunctor (g : P →o Q) (hg : ∀ (a : M) (x : P), a • g x ≤ g (a • x)) :
    OrderedElements (functor M P) ⥤ OrderedElements (functor M Q) where
  obj x := ⟨x.base, (x.val.1, g x.val.2)⟩
  map {x y} f := ⟨f.1, ⟨f.2.1, (hg _ _).trans (g.monotone f.2.2)⟩⟩

theorem laxFunctor_comp_forget (g : P →o Q) (hg : ∀ (a : M) (x : P), a • g x ≤ g (a • x)) :
    laxFunctor g hg ⋙ OrderedElements.mapFunctor (forget M Q) =
      OrderedElements.mapFunctor (forget M P) :=
  rfl

end ActionBar

end InfinityCat
