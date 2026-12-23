/-
Rebracketings of stacked complexes of tangles.
-/
import Canon.FoamCategories.Kirby.TangleComplex
import Canon.Lemmas.FoamCategories.Kirby.AssociatorIsotopic
import Canon.Lemmas.FoamCategories.Kirby.TowerWhisker

/-!
# Rebracketings of stacked complexes

In a planar algebra the two ways of stacking three diagrams give the same diagram.  For complexes
of tangles they are related by an associativity isomorphism, natural in its three factors and made
of isotopies.

## Main definitions

* `FoamCat.StackRebracketing`: an associativity isomorphism for each three complexes.
* `FoamCat.StackRebracketing.IsNatural`, `FoamCat.StackRebracketing.IsPlanar`: its two laws.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

/-- An associativity isomorphism for each three complexes that can be stacked. -/
abbrev StackRebracketing (k : Type) [CommRing k] : Type 1 :=
  ∀ (a b c d : ℕ) (P : TangleKom k (c + d)) (Q : TangleKom k (b + c)) (R : TangleKom k (a + b)),
    ((P.stack Q).stack R).1 ≅ (P.stack (Q.stack R)).1

variable {k : Type} [CommRing k]

/-- The associativity isomorphisms are natural in the three complexes. -/
def StackRebracketing.IsNatural (α : StackRebracketing k) : Prop :=
  ∀ (a b c d : ℕ) (P P' : TangleKom k (c + d)) (Q Q' : TangleKom k (b + c))
    (R R' : TangleKom k (a + b)) (f : P.1 ⟶ P'.1) (g : Q.1 ⟶ Q'.1) (h : R.1 ⟶ R'.1),
    stackHom (stackHom f g) h ≫ (α a b c d P' Q' R').hom =
      (α a b c d P Q R).hom ≫ stackHom f (stackHom g h)

/-- The associativity isomorphisms only move smoothings by isotopies: between two summands their
entry is zero or an isotopy. -/
def StackRebracketing.IsPlanar (α : StackRebracketing k) : Prop :=
  ∀ (a b c d : ℕ) (P : TangleKom k (c + d)) (Q : TangleKom k (b + c)) (R : TangleKom k (a + b))
    (i : ℤ) (z : (((P.stack Q).stack R).1.X i).ι) (w : ((P.stack (Q.stack R)).1.X i).ι),
    (α a b c d P Q R).hom.f i z w = 0 ∨ IsIsotopy ((α a b c d P Q R).hom.f i z w)

end FoamCat

end
