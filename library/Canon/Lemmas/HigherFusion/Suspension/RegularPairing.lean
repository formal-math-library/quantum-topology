/-
The product of a braided category as a pairing of its regular module category with itself.
-/
import Canon.Lemmas.TensorCat.Suspension.UnitObject
import Canon.TensorCat.Suspension

/-!
# The regular pairing

For a braided category `B` the tensor product `(a, b) ↦ a ⊗ b` is a crossed pairing of the regular
left module category with itself: an action in the first variable is moved by the associator, one
in the second by the associator and the braiding past the first argument.

## Main definitions

* `HigherFusion.Suspension.mulPairing`: the pairing, with its values on morphisms and its two
  lineators in terms of `B`.
-/

universe w v u

open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalRightAction TensorCat
open TensorCat.Suspension

open scoped MonoidalRightAction

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace HigherFusion.Suspension

variable (k : Type w) [Field k] (B : Type u) [Category.{v} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] [MonoidalPreadditive B] [MonoidalLinear k B] [BraidedCategory B]

attribute [local instance] mopPreadditive mopLinear mopMonoidalPreadditive mopMonoidalLinear

variable [IsMultifusion k Bᴹᵒᵖ]

/-- The regular left module category of `B`. -/
abbrev regularObj : SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ := regular k Bᴹᵒᵖ

/-- The tensor product of `B` as a pairing of the regular module category with itself. -/
abbrev mulPairing : Pairing (regularObj k B) (regularObj k B) (regularObj k B) :=
  leftAct (regularObj k B)

variable {k B}

/-- The regular pairing sends `(f, g)` to `f ⊗ g`. -/
theorem mulPairing_map {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b') :
    (mulPairing k B).functor.map (X := (mop a, mop b)) (Y := (mop a', mop b')) (f.mop, g.mop) =
      (f ⊗ₘ g).mop := by
  refine Quiver.Hom.unmop_inj ?_
  change a ◁ g ≫ f ▷ b' = f ⊗ₘ g
  rw [← tensorHom_def']

/-- An action in the first variable of the regular pairing is moved by the associator. -/
theorem mulPairing_lin_inl (a b c : B) :
    ((mulPairing k B).lin (.inl ()) (mop a, mop b) (mop c)).hom = (α_ c a b).hom.mop :=
  rfl

/-- An action in the second variable of the regular pairing passes the first argument by the
braiding. -/
theorem mulPairing_lin_inr (a b c : B) :
    ((mulPairing k B).lin (.inr ()) (mop a, mop b) (mop c)).hom =
      ((α_ a c b).inv ≫ (β_ a c).hom ▷ b ≫ (α_ c a b).hom).mop := by
  refine Quiver.Hom.unmop_inj ?_
  change (letI := reverseBraiding Bᴹᵒᵖ; (SemisimpleModuleCat.swap (A := Bᴹᵒᵖ)
    (D := (regularObj k B).carrier) (mop b) (mop c) (mop a)).hom).unmop = _
  rw [SemisimpleModuleCat.swap_reverseBraiding, Iso.symm_hom, SemisimpleModuleCat.swap_inv]
  rfl

end HigherFusion.Suspension

end
