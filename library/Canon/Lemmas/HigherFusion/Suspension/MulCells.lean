/-
The associativity of a module functor given by the tensor product of a braided category.
-/
import Canon.Lemmas.HigherFusion.Suspension.RegularAssoc
import Canon.Lemmas.HigherFusion.Suspension.Value
import Canon.Lemmas.TensorCat.Suspension.Associator

/-!
# Associativity of the multiplication on chosen products

A module functor out of the chosen product of the regular module category with itself that takes
`a ⊠ b` to `a ⊗ b` is associative: the two ways of applying it to three factors differ by the
associator at all pure objects.

## Main definitions

* `HigherFusion.Suspension.MulHom`: such a functor, `mulHomBox` its value on boxes.
* `HigherFusion.Suspension.mulHomAssoc`: the associativity isomorphism, with value the associator
  (`HigherFusion.Suspension.hasValue_mulHomAssoc`).
-/

universe w v u

open CategoryTheory MonoidalCategory MonoidalOpposite Bicategory TensorCat
open TensorCat.Suspension

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace HigherFusion.Suspension

variable {k : Type w} [Field k] {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] [MonoidalPreadditive B] [MonoidalLinear k B] [BraidedCategory B]

attribute [local instance] mopPreadditive mopLinear mopMonoidalPreadditive mopMonoidalLinear

variable [IsMultifusion k Bᴹᵒᵖ]

/-- A module functor out of the chosen product of the regular module category with itself that
takes `a ⊠ b` to `a ⊗ b`, compatibly with both actions. -/
structure MulHom (P : Products.{w, v, u} k Bᴹᵒᵖ) where
  /-- The module functor. -/
  hom : P.obj (regularObj k B) (regularObj k B) ⟶ regularObj k B
  /-- Its values on the pure objects. -/
  iso : Multi.pushObj hom (P.pairing (regularObj k B) (regularObj k B)) ≅ mulPairing k B

variable {P : Products.{w, v, u} k Bᴹᵒᵖ} (M : MulHom P)

/-- Such a functor sends `a ⊠ b` to `a ⊗ b`. -/
instance MulHom.maps (a b : B) : Maps M.hom
    (P.pure (X := regularObj k B) (Y := regularObj k B) (mop a) (mop b)) (mop (a ⊗ b)) :=
  ⟨Multi.appIso M.iso (mop a, mop b)⟩

/-- Such a functor sends `f ⊠ g` to `f ⊗ g`. -/
theorem MulHom.mapsHom {a a' b b' : B} (f : a ⟶ a') (g : b ⟶ b') :
    MapsHom M.hom (P.pureHom (X := regularObj k B) (Y := regularObj k B) f.mop g.mop)
      (f ⊗ₘ g).mop :=
  (M.iso.hom.nat.naturality (X := (mop a, mop b)) (Y := (mop a', mop b'))
    (f.mop, g.mop)).trans
      (congrArg ((Multi.appIso M.iso (mop a, mop b)).hom ≫ ·) (mulPairing_map f g))

variable {Sh₁ Sh₂ : ActionShape.{w, v, u} k Bᴹᵒᵖ}

/-- Such a functor takes a box to the substitution in the regular pairing. -/
def mulHomBox (Φ : Multi Sh₁ (regularObj k B)) (Ψ : Multi Sh₂ (regularObj k B)) :
    Multi.pushObj M.hom (P.boxes Φ Ψ) ≅ (mulPairing k B).box Φ Ψ :=
  Multi.pushBox M.hom _ Φ Ψ ≪≫ Multi.boxIso M.iso Φ Ψ

theorem mulHomBox_app (Φ : Multi Sh₁ (regularObj k B)) (Ψ : Multi Sh₂ (regularObj k B))
    (i : Sh₁.I) (j : Sh₂.I) :
    (mulHomBox M Φ Ψ).hom.nat.app (i, j) =
      M.iso.hom.nat.app (Φ.functor.obj i, Ψ.functor.obj j) :=
  (congrArg (· ≫ _) (Multi.pushBox_hom_app M.hom _ Φ Ψ (i, j))).trans (Category.id_comp _)

variable (k B) in
/-- The regular pairing is the box of the identities in it. -/
def mulPairingLeaf : (mulPairing k B).box (Multi.leafProbe (regularObj k B))
    (Multi.leafProbe (regularObj k B)) ≅ mulPairing k B :=
  Multi.isoMk (NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm) fun s i c => by
    obtain ⟨a, b⟩ := i
    rcases s with ⟨⟩ | ⟨⟩
    · simp only [NatIso.ofComponents_hom_app, Iso.refl_hom, Category.id_comp]
      erw [Multi.box_lin_inl, MonoidalRightAction.id_actionHomLeft, Category.comp_id]
      exact ((mulPairing k B).map_id_comp _ _).symm
    · simp only [NatIso.ofComponents_hom_app, Iso.refl_hom, Category.id_comp]
      erw [Multi.box_lin_inr, MonoidalRightAction.id_actionHomLeft, Category.comp_id]
      exact ((mulPairing k B).map_id_comp _ _).symm

/-- The path through the left bracketing, on all `(a ⊠ b) ⊠ c`. -/
def mulHomLeft :
    Multi.pushObj (P.tensorHom M.hom (𝟙 (regularObj k B)) ≫ M.hom)
        (P.probe₃ (regularObj k B) (regularObj k B) (regularObj k B)) ≅ mulLeft k B :=
  Multi.pushComp _ M.hom _ ≪≫
    Multi.pushIso M.hom (P.tensorBox M.hom (𝟙 _)
      (mulHomBox M (Multi.leafProbe _) (Multi.leafProbe _) ≪≫ mulPairingLeaf k B)
      (Multi.pushId (Multi.leafProbe (regularObj k B)))) ≪≫
    mulHomBox M (mulPairing k B) (Multi.leafProbe _)

/-- The right-hand multiplications, on all `a ⊠ (b ⊠ c)`. -/
def mulHomInner :
    Multi.pushObj (P.tensorHom (𝟙 (regularObj k B)) M.hom ≫ M.hom)
        (P.probe₃' (regularObj k B) (regularObj k B) (regularObj k B)) ≅ mulRight k B :=
  Multi.pushComp _ M.hom _ ≪≫
    Multi.pushIso M.hom (P.tensorBox (𝟙 _) M.hom (Multi.pushId (Multi.leafProbe (regularObj k B)))
      (mulHomBox M (Multi.leafProbe _) (Multi.leafProbe _) ≪≫ mulPairingLeaf k B)) ≪≫
    mulHomBox M (Multi.leafProbe _) (mulPairing k B)

/-- The path through the right bracketing, on all `(a ⊠ b) ⊠ c`. -/
def mulHomRight :
    Multi.pushObj (P.assocHom (regularObj k B) (regularObj k B) (regularObj k B) ≫
        P.tensorHom (𝟙 (regularObj k B)) M.hom ≫ M.hom)
        (P.probe₃ (regularObj k B) (regularObj k B) (regularObj k B)) ≅
      (mulRight k B).reindex (ShapeMap.reassoc _ _ _) :=
  Multi.pushComp _ _ _ ≪≫ Multi.pushIso _ (P.assocHomIso _ _ _) ≪≫
    Multi.pushReindex _ _ _ ≪≫ Multi.reindexIso _ (mulHomInner M)

theorem mulHomLeft_app (a b c : B) :
    (mulHomLeft M).hom.nat.app ((mop a, mop b), mop c) =
      (Maps.iso (F := P.tensorHom M.hom (𝟙 (regularObj k B)) ≫ M.hom)
        (x := P.pure (P.pure (X := regularObj k B) (Y := regularObj k B) (mop a) (mop b))
          (mop c : (regularObj k B).carrier))).hom := by
  rw [mulHomLeft, Multi.trans_app, Multi.trans_app, Multi.pushComp_app, Multi.pushIso_app,
    mulHomBox_app, Products.tensorBox_app, Multi.trans_app, mulHomBox_app]
  erw [Category.id_comp, Category.comp_id]
  rfl

theorem mulHomInner_app (a b c : B) :
    (mulHomInner M).hom.nat.app (mop a, (mop b, mop c)) =
      (Maps.iso (F := P.tensorHom (𝟙 (regularObj k B)) M.hom ≫ M.hom)
        (x := P.pure (mop a : (regularObj k B).carrier)
          (P.pure (X := regularObj k B) (Y := regularObj k B) (mop b) (mop c)))).hom := by
  rw [mulHomInner, Multi.trans_app, Multi.trans_app, Multi.pushComp_app, Multi.pushIso_app,
    mulHomBox_app, Products.tensorBox_app, Multi.trans_app, mulHomBox_app]
  erw [Category.id_comp, Category.comp_id]
  rfl

theorem mulHomRight_app (a b c : B) :
    (mulHomRight M).hom.nat.app ((mop a, mop b), mop c) =
      (Maps.iso (F := P.assocHom (regularObj k B) (regularObj k B) (regularObj k B) ≫
          P.tensorHom (𝟙 (regularObj k B)) M.hom ≫ M.hom)
        (x := P.pure (P.pure (X := regularObj k B) (Y := regularObj k B) (mop a) (mop b))
          (mop c : (regularObj k B).carrier))).hom := by
  rw [mulHomRight, Multi.trans_app, Multi.trans_app, Multi.trans_app, Multi.pushComp_app,
    Multi.pushIso_app, Multi.pushReindex_app, Multi.reindexIso_app]
  erw [mulHomInner_app, Category.id_comp, Category.id_comp]
  rfl

/-- Associativity of such a functor. -/
def mulHomAssoc : P.tensorHom M.hom (𝟙 (regularObj k B)) ≫ M.hom ≅
    P.assocHom (regularObj k B) (regularObj k B) (regularObj k B) ≫
      P.tensorHom (𝟙 (regularObj k B)) M.hom ≫ M.hom :=
  (P.isDense_probe₃ _ _ _).liftIso (mulHomLeft M ≪≫ mulAssoc k B ≪≫ (mulHomRight M).symm)

/-- The associativity isomorphism has the associator as value. -/
theorem hasValue_mulHomAssoc (a b c : B) :
    HasValue (y := mop ((a ⊗ b) ⊗ c)) (y' := mop (a ⊗ (b ⊗ c)))
      (P.pure (P.pure (X := regularObj k B) (Y := regularObj k B) (mop a) (mop b))
        (mop c : (regularObj k B).carrier)) (mulHomAssoc M).hom (α_ a b c).hom.mop := by
  have h : (mulHomAssoc M).hom.1.app (P.pure (P.pure (X := regularObj k B)
      (Y := regularObj k B) (mop a) (mop b)) (mop c : (regularObj k B).carrier)) =
      (mulHomLeft M).hom.nat.app ((mop a, mop b), mop c) ≫ (α_ a b c).hom.mop ≫
        (mulHomRight M).inv.nat.app ((mop a, mop b), mop c) :=
    (P.isDense_probe₃ (regularObj k B) (regularObj k B) (regularObj k B)).lift_app _
      ((mop a, mop b), mop c)
  unfold HasValue
  rw [h, ← mulHomLeft_app, ← mulHomRight_app]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg ((α_ a b c).hom.mop ≫ ·) (Multi.inv_hom_app (mulHomRight M) _)).trans
      (Category.comp_id _))))

end HigherFusion.Suspension

end
