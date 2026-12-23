import Canon.Lemmas.HigherFusion.Ribbon.Delooping.Grid

/-!
# The two products in a grid

The object of a grid over a pair of intervals is multiplicative in both: along the first
direction by the products of the chains of the first direction, along the second by the products
of the grid.  On a square of four pairs the two orders differ by the exchange of the middle
factors.

## Main definitions

* `HigherFusion.Grid.row h`: the chain of the first direction over an interval of the second.
* `HigherFusion.Grid.value h h'`: the object over a pair of intervals.
* `HigherFusion.Grid.stack`, `HigherFusion.Grid.stackUnit`: product and unit along the second.

## Main results

* `HigherFusion.Grid.interchange`: the exchange of the middle factors on a square.
-/

universe v u

open CategoryTheory MonoidalCategory Simplicial

noncomputable section

namespace HigherFusion

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  {a b : SimplexCategory}

namespace Grid

/-- The chain of the first direction over an interval of the second. -/
abbrev row {k l : Fin (b.len + 1)} (h : k ≤ l) : Grid E a b ⥤ Chain E a :=
  letI := rowMonoidal E a
  Chain.eval (Chain E a) h

/-- The object of a grid over a pair of intervals, the first one in the first direction. -/
abbrev value {i j : Fin (a.len + 1)} {k l : Fin (b.len + 1)} (h : i ≤ j) (h' : k ≤ l) :
    Grid E a b ⥤ E :=
  row h' ⋙ Chain.eval E h

/-- The product of adjacent intervals of the second direction. -/
def stack (X : Grid E a b) {k l n : Fin (b.len + 1)} (h : k ≤ l) (h' : l ≤ n)
    {i j : Fin (a.len + 1)} (g : i ≤ j) :
    (value g h).obj X ⊗ (value g h').obj X ≅ (value g (h.trans h')).obj X :=
  letI := rowMonoidal E a
  (Chain.eval E g).mapIso (X.mul h h')

/-- The unit of the second direction. -/
def stackUnit (X : Grid E a b) (k : Fin (b.len + 1)) {i j : Fin (a.len + 1)} (g : i ≤ j) :
    𝟙_ E ≅ (value g (le_refl k)).obj X :=
  letI := rowMonoidal E a
  (Chain.eval E g).mapIso (X.unit k)

variable {X Y : Grid E a b} {k l n : Fin (b.len + 1)} {i j : Fin (a.len + 1)}

/-- The products of the second direction are natural. -/
theorem stack_naturality (f : X ⟶ Y) (h : k ≤ l) (h' : l ≤ n) (g : i ≤ j) :
    ((value g h).map f ⊗ₘ (value g h').map f) ≫ (stack Y h h' g).hom =
      (stack X h h' g).hom ≫ (value g (h.trans h')).map f :=
  letI := rowMonoidal E a
  (congrArg (fun u : Chain.Hom _ _ => u.app g) (f.mul_app h h')).symm

/-- The units of the second direction are natural. -/
theorem stackUnit_naturality (f : X ⟶ Y) (k : Fin (b.len + 1)) (g : i ≤ j) :
    (stackUnit Y k g).hom = (stackUnit X k g).hom ≫ (value g (le_refl k)).map f :=
  letI := rowMonoidal E a
  (congrArg (fun u : Chain.Hom _ _ => u.app g) (f.unit_app k)).symm

/-- The units of the second direction are left units. -/
theorem stack_left_unit (X : Grid E a b) (h : k ≤ l) (g : i ≤ j) :
    ((stackUnit X k g).hom ⊗ₘ 𝟙 ((value g h).obj X)) ≫ (stack X le_rfl h g).hom =
      (λ_ ((value g h).obj X)).hom :=
  letI := rowMonoidal E a
  congrArg (fun u : Chain.Hom _ _ => u.app g) (X.left_unit h)

/-- The units of the second direction are right units. -/
theorem stack_right_unit (X : Grid E a b) (h : k ≤ l) (g : i ≤ j) :
    (𝟙 ((value g h).obj X) ⊗ₘ (stackUnit X l g).hom) ≫ (stack X h le_rfl g).hom =
      (ρ_ ((value g h).obj X)).hom :=
  letI := rowMonoidal E a
  congrArg (fun u : Chain.Hom _ _ => u.app g) (X.right_unit h)

/-- The exchange by the reversed braiding is undone by the exchange. -/
theorem tensorμ_comp_tensorμ_reverse (x y z w : E) :
    tensorμ x y z w ≫ @tensorμ E _ _ (reverseBraiding E) x z y w = 𝟙 _ :=
  tensorμ_tensorδ x y z w

/-- **On a square of four pairs of intervals the two orders differ by the exchange.** -/
theorem interchange (X : Grid E a b) (h : k ≤ l) (h' : l ≤ n) {m : Fin (a.len + 1)}
    (g : i ≤ j) (g' : j ≤ m) :
    ((((row h).obj X).mul g g').hom ⊗ₘ (((row h').obj X).mul g g').hom) ≫
        (stack X h h' (g.trans g')).hom =
      tensorμ ((value g h).obj X) ((value g' h).obj X) ((value g h').obj X)
          ((value g' h').obj X) ≫
        ((stack X h h' g).hom ⊗ₘ (stack X h h' g').hom) ≫
          (((row (h.trans h')).obj X).mul g g').hom := by
  let := rowMonoidal E a
  have key : (@tensorμ E _ _ (reverseBraiding E) ((value g h).obj X) ((value g h').obj X)
      ((value g' h).obj X) ((value g' h').obj X) ≫
        ((((row h).obj X).mul g g').hom ⊗ₘ (((row h').obj X).mul g g').hom)) ≫
      (stack X h h' (g.trans g')).hom =
        ((stack X h h' g).hom ⊗ₘ (stack X h h' g').hom) ≫
          (((row (h.trans h')).obj X).mul g g').hom :=
    (X.mul h h').hom.mul_app g g'
  refine Eq.trans ?_ (congrArg (tensorμ _ _ _ _ ≫ ·) key)
  exact (congrArg (· ≫ _) (((Category.id_comp _).symm.trans (congrArg (· ≫ _)
    (tensorμ_comp_tensorμ_reverse _ _ _ _).symm)).trans (Category.assoc _ _ _))).trans
      (Category.assoc _ _ _)

end Grid

end HigherFusion

end
