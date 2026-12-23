/-
Composites of arrows in a strict monoidal category.
-/
import Canon.Lemmas.FurtherNotions.KirbyPlug.Row

/-!
# Composites of arrows

In a monoidal category whose associators and unitors are equalities of objects, the arrows form a
monoid.  Two arrows compose as soon as the target of the first one is the source of the second one,
as an equality of objects.  So calculations with rows of morphisms need no rebracketing.

## Main definitions

* `FurtherNotions.KirbyPair.comp`: the composite of two arrows.

## Main results

* `FurtherNotions.KirbyPair.comp_mul_comp`: the interchange law.
* `FurtherNotions.KirbyPair.prod_map_comp`: the interchange law for rows.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace FurtherNotions.KirbyPair

open KirbyPlug

variable {V : Type u} [Category.{v} V]

/-- The composite of two arrows, for an equality of the target of the first one with the source of
the second one. -/
def comp (f g : Arrow V) (h : f.right = g.left) : Arrow V :=
  Arrow.mk (f.hom ≫ eqToHom h ≫ g.hom)

/-- The arrow of a composite is the composite of the arrows. -/
theorem mk_comp {X Y Z : V} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Arrow.mk (f ≫ g) = comp (Arrow.mk f) (Arrow.mk g) rfl := by
  simp [comp]

/-- Equal arrows have equal composites. -/
theorem comp_congr {f g f' g' : Arrow V} (hf : f = f') (hg : g = g') (h : f.right = g.left) :
    comp f g h = comp f' g' (by rw [← hf, ← hg, h]) := by
  subst hf hg
  rfl

/-- Composition of arrows is associative. -/
theorem comp_assoc (f g k : Arrow V) (h : f.right = g.left) (h' : g.right = k.left) :
    comp (comp f g h) k h' = comp f (comp g k h') h := by
  simp [comp]

/-- An identity after an arrow changes nothing. -/
theorem comp_id (f : Arrow V) {X : V} (h : f.right = X) : comp f (Arrow.mk (𝟙 X)) h = f := by
  subst h
  simp [comp]

variable [MonoidalCategory V] [IsStrict V]

attribute [local instance] arrowMonoid

/-- **The interchange law.** -/
theorem comp_mul_comp (f g f' g' : Arrow V) (h : f.right = g.left) (h' : f'.right = g'.left) :
    comp f g h * comp f' g' h' = comp (f * f') (g * g') (congrArg₂ (· ⊗ ·) h h') := by
  obtain ⟨X, Y, f⟩ := f
  obtain ⟨Y', Z, g⟩ := g
  obtain ⟨X', W, f'⟩ := f'
  obtain ⟨W', Z', g'⟩ := g'
  obtain rfl : Y = Y' := h
  obtain rfl : W = W' := h'
  change Arrow.mk ((f ≫ 𝟙 Y ≫ g) ⊗ₘ (f' ≫ 𝟙 W ≫ g')) =
    Arrow.mk ((f ⊗ₘ f') ≫ 𝟙 (Y ⊗ W) ≫ (g ⊗ₘ g'))
  simp

/-- If the targets of the arrows of one row are the sources of those of another one, the product of
the first row ends where the product of the second row starts. -/
theorem left_prod {ι : Type*} {f g : ι → Arrow V} {l : List ι}
    (h : ∀ i ∈ l, (f i).right = (g i).left) : (l.map f).prod.right = (l.map g).prod.left := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    exact congrArg₂ (· ⊗ ·) (h i List.mem_cons_self)
      (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

/-- **The interchange law for rows.** -/
theorem prod_map_comp {ι : Type*} {f g : ι → Arrow V} (h : ∀ i, (f i).right = (g i).left)
    (l : List ι) : (l.map fun i => comp (f i) (g i) (h i)).prod =
      comp (l.map f).prod (l.map g).prod (left_prod fun i _ => h i) := by
  induction l with
  | nil => exact (comp_id _ rfl).symm
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    exact comp_mul_comp _ _ _ _ _ _

end FurtherNotions.KirbyPair
