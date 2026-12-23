import Canon.HigherFusion.FusionTwo.ModuleFunctor
import Canon.Lemmas.StatementNotions.Tricategory.OrderedMonoid

/-!
# Module endofunctors of the bicategory of an ordered monoid

A commutative ordered monoid `H` gives a bicategory with one object, the elements of `H` as
1-morphisms and its inequalities as 2-morphisms. Every monoidal 2-category acts on it by the
projection, and every element of `H` is a module transformation from the identity to itself.

## Main definitions

* `HigherFusion.OrderedEndo.trivialAction MC H`: the action by the projection.
* `HigherFusion.OrderedEndo.identity MC H`: its identity module 2-functor.
* `HigherFusion.OrderedEndo.element MC h`: the module transformation with component `h`.
-/

universe w₁ v₁ u₁ w v u a

namespace HigherFusion.OrderedEndo

open CategoryTheory Bicategory StatementNotions
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

variable {H : Type a} [CommMonoid H] [PartialOrder H] [MulLeftMono H] [MulRightMono H]

section Cells

variable {Y : Type u} [Bicategory.{w, v} Y] {F G : Y ⥤ᵖ OrderedDeloop H}

/-- The transformation with component `h` everywhere, between pseudofunctors with equal values on
1-morphisms. -/
def constTrans (h : H) (e : ∀ {x y : Y} (f : x ⟶ y), (show H from F.map f) = G.map f) :
    F ⟶ G where
  app _ := h
  naturality f := eqToIso (by
    show (show H from F.map f) * h = h * (show H from G.map f)
    rw [e f, mul_comm])
  naturality_naturality _ := Subsingleton.elim _ _
  naturality_id _ := Subsingleton.elim _ _
  naturality_comp _ _ := Subsingleton.elim _ _

/-- Pseudofunctors with equal values on 1-morphisms are equivalent. -/
def constEquiv (e : ∀ {x y : Y} (f : x ⟶ y), (show H from F.map f) = G.map f) :
    Bicategory.Equivalence F G :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := constTrans 1 e)
    (g := constTrans 1 fun f => (e f).symm)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => eqToIso (mul_one (1 : H)).symm)
      fun _ => Subsingleton.elim _ _)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => eqToIso (mul_one (1 : H)))
      fun _ => Subsingleton.elim _ _)

end Cells

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] (MC : MonoidalBicategory C)

variable (H) in
/-- The trivial action: the projection. -/
def trivialAction : ModuleTwoCategory MC (OrderedDeloop H) where
  act := (CategoryTheory.Bicategory.Prod.snd C (OrderedDeloop H)).toPseudofunctor
  assoc := constEquiv fun _ => rfl
  unit := constEquiv fun _ => rfl
  pentagonator _ _ _ _ := eqToIso (by show (1 : H) * (1 * 1) = 1 * 1; simp)
  pentagonator_naturality _ _ _ _ := Subsingleton.elim _ _
  lambda _ _ := eqToIso (by show (1 : H) = 1 * 1; simp)
  lambda_naturality _ _ := Subsingleton.elim _ _
  mu _ _ := eqToIso (by show (1 : H) = 1 * 1; simp)
  mu_naturality _ _ := Subsingleton.elim _ _
  associahedron _ _ _ _ _ := Subsingleton.elim _ _
  unitPrism₂ _ _ _ := Subsingleton.elim _ _
  unitPrism₃ _ _ _ := Subsingleton.elim _ _

variable (H) in
/-- The identity commutes with the trivial action. -/
def identity : ModuleTwoFunctor (trivialAction H MC) (trivialAction H MC) where
  toPseudofunctor := Pseudofunctor.id (OrderedDeloop H)
  χ := constTrans 1 fun _ => rfl
  χ_isEquivalence _ := ⟨Bicategory.Equivalence.id _, rfl⟩
  ω _ _ _ := eqToIso (by show (1 : H) * 1 = 1 * (1 * 1); simp)
  ω_naturality _ _ _ := Subsingleton.elim _ _
  γ _ := eqToIso (by show (1 : H) = 1 * 1; simp)
  γ_naturality _ := Subsingleton.elim _ _
  assoc_axiom _ _ _ _ := Subsingleton.elim _ _
  unit_axiom _ _ := Subsingleton.elim _ _

/-- The module transformation with component `h`. -/
def element (h : H) : ModuleTwoFunctor.Transformation (identity H MC) (identity H MC) where
  trans := constTrans h fun _ => rfl
  comparison _ _ := eqToIso (by show (1 : H) * h = h * 1; rw [one_mul, mul_one])
  comparison_naturality _ _ := Subsingleton.elim _ _
  assoc_axiom _ _ _ := Subsingleton.elim _ _
  unit_axiom _ := Subsingleton.elim _ _

end HigherFusion.OrderedEndo
