/-
The unit laws of the multiplication on chosen products.
-/
import Canon.Lemmas.HigherFusion.Suspension.CellValues
import Canon.Lemmas.TensorCat.Suspension.UnitBox

/-!
# The unit laws of the multiplication

A module functor that takes `a ⊠ b` to `a ⊗ b` agrees with the left unitor of the chosen products
by `a ≅ 1 ⊗ a` at all `1 ⊠ a`, and with the right one by `a ≅ a ⊗ 1` at all `a ⊠ 1`.

## Main definitions

* `HigherFusion.Suspension.mulHomLeftUnit`, `HigherFusion.Suspension.mulHomRightUnit`: the two
  isomorphisms, with values `hasValue_mulHomLeftUnit` and `hasValue_mulHomRightUnit`.
-/

universe w v u

open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalRightAction Bicategory TensorCat
open TensorCat.Suspension

open scoped MonoidalRightAction

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace HigherFusion.Suspension

variable (k : Type w) [Field k] (B : Type u) [Category.{v} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] [MonoidalPreadditive B] [MonoidalLinear k B] [BraidedCategory B]

attribute [local instance] mopPreadditive mopLinear mopMonoidalPreadditive mopMonoidalLinear

variable [IsMultifusion k Bᴹᵒᵖ]

/-- The slice `a ↦ 1 ⊗ a` of the regular pairing is the identity. -/
def mulPairingOneLeft : (mulPairing k B).right (mop (𝟙_ B)) ≅ Multi.leafProbe (regularObj k B) :=
  Multi.isoMk (NatIso.ofComponents (fun x => (λ_ (unmop x)).mop) fun {x y} f =>
      Quiver.Hom.unmop_inj <| by
        change (𝟙_ B ◁ f.unmop ≫ 𝟙 _ ▷ unmop y) ≫ (λ_ (unmop y)).hom =
          (λ_ (unmop x)).hom ≫ f.unmop
        simp) fun s x c => by
    obtain ⟨x⟩ := x
    obtain ⟨c⟩ := c
    change (λ_ (c ⊗ x)).hom.mop ≫ 𝟙 _ =
      ((mulPairing k B).lin (.inr ()) (mop (𝟙_ B), mop x) (mop c)).hom ≫ (c ◁ (λ_ x).hom).mop
    rw [mulPairing_lin_inr]
    refine Quiver.Hom.unmop_inj ?_
    change (λ_ (c ⊗ x)).hom ≫ 𝟙 _ =
      ((α_ (𝟙_ B) c x).inv ≫ (β_ (𝟙_ B) c).hom ▷ x ≫ (α_ c (𝟙_ B) x).hom) ≫ c ◁ (λ_ x).hom
    simp [braiding_tensorUnit_left]

/-- The slice `a ↦ a ⊗ 1` of the regular pairing is the identity. -/
def mulPairingOneRight : (mulPairing k B).left (mop (𝟙_ B)) ≅ Multi.leafProbe (regularObj k B) :=
  Multi.isoMk (NatIso.ofComponents (fun x => (ρ_ (unmop x)).mop) fun {x y} f =>
      Quiver.Hom.unmop_inj <| by
        change (unmop x ◁ 𝟙 (𝟙_ B) ≫ f.unmop ▷ 𝟙_ B) ≫ (ρ_ (unmop y)).hom =
          (ρ_ (unmop x)).hom ≫ f.unmop
        simp) fun s x c => by
    obtain ⟨x⟩ := x
    obtain ⟨c⟩ := c
    change (ρ_ (c ⊗ x)).hom.mop ≫ 𝟙 _ =
      ((mulPairing k B).lin (.inl ()) (mop x, mop (𝟙_ B)) (mop c)).hom ≫ (c ◁ (ρ_ x).hom).mop
    rw [mulPairing_lin_inl]
    refine Quiver.Hom.unmop_inj ?_
    change (ρ_ (c ⊗ x)).hom ≫ 𝟙 _ = (α_ c x (𝟙_ B)).hom ≫ c ◁ (ρ_ x).hom
    simp

variable {k B} {P : Products.{w, v, u} k Bᴹᵒᵖ} (M : MulHom P)

/-- The left unitor is the multiplication. -/
def mulHomLeftUnit : P.leftHom (regularObj k B) ≅ M.hom :=
  (P.isDense_probeLeftUnit (regularObj k B)).liftIso
    (P.leftHomIso (regularObj k B) ≪≫ (mulPairingOneLeft k B).symm ≪≫
      Multi.rightIso M.iso.symm (mop (𝟙_ B)) ≪≫ (Multi.pushRight M.hom _ _).symm)

/-- The right unitor is the multiplication. -/
def mulHomRightUnit : P.rightHom (regularObj k B) ≅ M.hom :=
  (P.isDense_probeRightUnit (regularObj k B)).liftIso
    (P.rightHomIso (regularObj k B) ≪≫ (mulPairingOneRight k B).symm ≪≫
      Multi.leftIso M.iso.symm (mop (𝟙_ B)) ≪≫ (Multi.pushLeft M.hom _ _).symm)

/-- The left unitor sends `1 ⊠ x` to `x`, with the unit written in `B`. -/
instance mapsLeftHomMop {X : SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ} (x : X.carrier) :
    Maps (P.leftHom X) (P.pure (X := regularObj k B) (mop (𝟙_ B)) x) x :=
  ⟨P.boxLeftOne x⟩

/-- The right unitor sends `x ⊠ 1` to `x`, with the unit written in `B`. -/
instance mapsRightHomMop {X : SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ} (x : X.carrier) :
    Maps (P.rightHom X) (P.pure (Y := regularObj k B) x (mop (𝟙_ B))) x :=
  ⟨P.boxRightOne x⟩

/-- The left comparison has the inverse left unitor as value. -/
theorem hasValue_mulHomLeftUnit (a : B) :
    HasValue (y := mop a) (y' := mop (𝟙_ B ⊗ a))
      (P.pure (X := regularObj k B) (Y := regularObj k B) (mop (𝟙_ B)) (mop a))
      (mulHomLeftUnit M).hom (λ_ a).inv.mop := by
  have h : (mulHomLeftUnit M).hom.1.app
        (P.pure (X := regularObj k B) (Y := regularObj k B) (𝟙_ Bᴹᵒᵖ) (mop a)) =
      (P.boxLeftOne (mop a : (regularObj k B).carrier)).hom ≫ (λ_ a).inv.mop ≫
        M.iso.inv.nat.app (mop (𝟙_ B), mop a) ≫ 𝟙 _ :=
    (P.isDense_probeLeftUnit (regularObj k B)).lift_app _ (mop a)
  refine (congrArg (· ≫ _) h).trans ?_
  simp only [Category.assoc, Category.comp_id]
  exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (Multi.inv_hom_app M.iso _)).trans
    (Category.comp_id _))

/-- The right comparison has the inverse right unitor as value. -/
theorem hasValue_mulHomRightUnit (a : B) :
    HasValue (y := mop a) (y' := mop (a ⊗ 𝟙_ B))
      (P.pure (X := regularObj k B) (Y := regularObj k B) (mop a) (mop (𝟙_ B)))
      (mulHomRightUnit M).hom (ρ_ a).inv.mop := by
  have h : (mulHomRightUnit M).hom.1.app
        (P.pure (X := regularObj k B) (Y := regularObj k B) (mop a) (𝟙_ Bᴹᵒᵖ)) =
      (P.boxRightOne (mop a : (regularObj k B).carrier)).hom ≫ (ρ_ a).inv.mop ≫
        M.iso.inv.nat.app (mop a, mop (𝟙_ B)) ≫ 𝟙 _ :=
    (P.isDense_probeRightUnit (regularObj k B)).lift_app _ (mop a)
  refine (congrArg (· ≫ _) h).trans ?_
  simp only [Category.assoc, Category.comp_id]
  exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (Multi.inv_hom_app M.iso _)).trans
    (Category.comp_id _))

end HigherFusion.Suspension

end
