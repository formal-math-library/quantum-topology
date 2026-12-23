import Canon.Lemmas.Links2.GammaCategory.Swap
import Canon.Published2.GammaSpace.SumDiagram

/-!
# The exchange in a sum diagram

A morphism from a sum diagram to its image under a map of pointed sets that exchanges two disjoint
sets gives morphisms between the objects at these sets. If it is the identity at the union of the
two sets, these morphisms determine the exchange of the two objects.

## Main results

* `Published2.SumDiagram.braiding_eq_tensorHom`: their tensor product is the exchange.
* `Published2.SumDiagram.braiding_self_of_fixed`: the case of a fixed sum diagram.
-/

universe v u

open CategoryTheory MonoidalCategory HigherCat

namespace Published2.SumDiagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {m : ℕ}

/-- In a sum diagram the exchange of the objects at two disjoint sets is the tensor product of two
morphisms that exchange these objects, if they are compatible with the identity at the union. -/
private theorem braiding_eq {X : SumDiagram C m} {S T U S' T' U' : Index m} (h : S.IsSum T U)
    (h' : S'.IsSum T' U') (hS : S' = T) (hT : T' = S) (hU : U' = U) {f : X.obj S ⟶ X.obj S'}
    {g : X.obj T ⟶ X.obj T'} {k : X.obj U ⟶ X.obj U'}
    (e : (X.sum h).hom ≫ k = (f ⊗ₘ g) ≫ (X.sum h').hom)
    (hk : k ≫ eqToHom (congrArg X.obj hU) = 𝟙 _) :
    (β_ (X.obj S) (X.obj T)).hom =
      (f ≫ eqToHom (congrArg X.obj hS)) ⊗ₘ (g ≫ eqToHom (congrArg X.obj hT)) := by
  subst hS hT hU
  simp only [eqToHom_refl, Category.comp_id] at hk ⊢
  rw [← cancel_mono (X.sum h').hom, X.sum_comm h h', ← e, hk, Category.comp_id]

/-- **The exchange in a sum diagram.** A morphism from a sum diagram to its image under a map of
pointed sets that exchanges two disjoint sets gives morphisms between the objects at the two sets.
If it is the identity at the union, their tensor product is the exchange of the two objects. -/
theorem braiding_eq_tensorHom {X : SumDiagram C m} {σ : @Quiver.Hom SegalGamma _ m m}
    (u : X ⟶ (push σ).obj X) {S T U : Index m} (h : S.IsSum T U) (hS : S.pre σ = T)
    (hT : T.pre σ = S) (hU : U.pre σ = U) (hu : u.1 U ≫ eqToHom (congrArg X.obj hU) = 𝟙 _) :
    (β_ (X.obj S) (X.obj T)).hom =
      (u.1 S ≫ eqToHom (congrArg X.obj hS)) ⊗ₘ (u.1 T ≫ eqToHom (congrArg X.obj hT)) :=
  braiding_eq h (h.pre σ) hS hT hU (u.2.2 h) hu

/-- A sum diagram that is fixed by a map of pointed sets which exchanges two disjoint sets has equal
objects at these sets. The exchange of this object with itself is the identity. -/
theorem braiding_self_of_fixed {X : SumDiagram C m} {σ : @Quiver.Hom SegalGamma _ m m}
    (hσ : (push σ).obj X = X) {S T U : Index m} (h : S.IsSum T U) (hS : S.pre σ = T)
    (hT : T.pre σ = S) (hU : U.pre σ = U) {x : C} (hx : X.obj S = x) :
    (β_ x x).hom = 𝟙 (x ⊗ x) := by
  have hX : X.obj T = x := by
    rw [← hx, ← hS]
    exact congrArg (fun X : SumDiagram C m => X.obj S) hσ
  have key {Y : SumDiagram C m} (e : X = Y) (V : Index m) :
      (eqToHom e).1 V = eqToHom (congrArg (fun X : SumDiagram C m => X.obj V) e) := by
    subst e
    rfl
  have e := braiding_eq_tensorHom (eqToHom hσ.symm) h hS hT hU
    (by rw [key]; exact (eqToHom_trans _ _).trans (eqToHom_refl _ _))
  rw [key, key] at e
  have e' : (β_ (X.obj S) (X.obj T)).hom =
      eqToHom (hx.trans hX.symm) ⊗ₘ eqToHom (hX.trans hx.symm) :=
    e.trans (congrArg₂ (· ⊗ₘ ·) (eqToHom_trans _ _) (eqToHom_trans _ _))
  clear e key
  generalize X.obj S = s at hx e'
  generalize X.obj T = t at hX e'
  subst hx hX
  simpa using e'

end Published2.SumDiagram
