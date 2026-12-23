/-
The bar construction of an uncurried Γ-object and the official delooping.
-/
import Canon.CobordismLurie.AnyUniverse.Proofs.Small.Duals
import Canon.Lemmas.HigherCat.GammaSmashSegal

/-!
# The bar construction of a Γ-object

The proofs on the size of universes take the bar construction of a Γ-object that is given as one
diagram of spaces on pairs (`CobordismLurie.AnyUniverse.barAt`). It is the underlying (n+1)-uple
simplicial space of the official connected delooping `HigherCat.delooping`, the value at `⟨1⟩`
(`barAt_obj`), and it treats maps in the same way (`barAt_eq`).
-/

universe u

open CategoryTheory HigherCat CobordismLurie.AnyUniverse

namespace Published2.Links.HigherCat

variable {n : ℕ}

/-- The bar construction of uncurried Γ-objects, as a functor, is the value at `⟨1⟩` of their
delooping: the bar construction of `⟨j⟩ ↦ A(⟨j⟩ ∧ ⟨1⟩)`. -/
theorem barAt_eq : barAt.{u} (n := n) = Functor.curry ⋙
    (Functor.whiskeringLeft _ _ _).obj (SegalGamma.smashRight.obj (1 : ℕ)) ⋙
      deloopingSpaceFunctor n := by
  rw [SegalGamma.smashRight_obj_one]
  rfl

/-- **The bar construction of an uncurried Γ-object is the underlying space of the official
delooping**, its value at `⟨1⟩`. -/
theorem barAt_obj (A : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) :
    barAt.obj A = (delooping (Functor.curry.obj A)).obj (1 : ℕ) :=
  Functor.congr_obj barAt_eq A

end Published2.Links.HigherCat
