import Canon.Lemmas.Bicategory.Biadjunction.Pivotal
import Canon.Lemmas.Bicategory.Presemisimple.HomDimUniform
import Canon.Published2.Biadjunction.DoubleDual
import Canon.Published2.PlanarPivotal.Biadjunction

/-!
# Rotations of 2-morphisms and double duals

The rotation by a full turn of a 2-morphism between members of biadjoint pairs is its double dual,
and the biadjoint pair of a 1-morphism and its dual in a planar pivotal 2-category is the official
one.

## Main results

* `Published2.Links.Biadjunction.rotate_eq_doubleDual`,
  `Published2.Links.Biadjunction.coe_rotateLinear`
* `Published2.Links.Biadjunction.planarPivotal_biadjunction_eq`
-/

universe t w v u

open CategoryTheory Bicategory

namespace Published2.Links.Biadjunction

variable {B : Type u} [Bicategory.{w, v} B] {a b : B}

section Rotate

variable {f f' : a ⟶ b} {g g' : b ⟶ a}

/-- The rotation `Biadjunction.rotate` by a full turn of the 2-morphisms between members of
biadjoint pairs is the double dual `Published2.Biadjunction.doubleDual`. -/
theorem rotate_eq_doubleDual (β : Biadjunction f g) (γ : Biadjunction f' g') :
    Biadjunction.rotate β γ = Published2.Biadjunction.doubleDual β γ :=
  rfl

/-- The linear map `Biadjunction.rotateLinear` is the double dual
`Published2.Biadjunction.doubleDual` of 2-morphisms. -/
theorem coe_rotateLinear {k : Type t} [Field k] [∀ a b : B, Preadditive (a ⟶ b)]
    [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B] (β : Biadjunction f g)
    (γ : Biadjunction f' g') :
    ⇑(Biadjunction.rotateLinear k β γ) = Published2.Biadjunction.doubleDual β γ :=
  rfl

end Rotate

/-- The biadjoint pair `PlanarPivotal.biadjunction` of a 1-morphism and its dual in a planar pivotal
2-category is the official one, `Published2.PlanarPivotal.biadjunction`. -/
theorem planarPivotal_biadjunction_eq (P : PlanarPivotal B) (f : a ⟶ b) :
    P.biadjunction f = Published2.PlanarPivotal.biadjunction P f := by
  have key {g h : a ⟶ b} (A : P.dual f ⊣ g) (e : g = h) :
      (A.ofEqRight e).unit = A.unit ≫ eqToHom (congrArg (P.dual f ≫ ·) e) ∧
        (A.ofEqRight e).counit = eqToHom (congrArg (· ≫ P.dual f) e.symm) ≫ A.counit := by
    subst e
    simp [Adjunction.ofEqRight]
  refine congrArg (fun A : P.dual f ⊣ f => Biadjunction.mk A (P.adj f)) ?_
  ext
  · exact (key _ (P.dual_dual f)).1
  · exact (key _ (P.dual_dual f)).2

end Published2.Links.Biadjunction
