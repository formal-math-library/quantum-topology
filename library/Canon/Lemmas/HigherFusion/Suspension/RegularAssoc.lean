/-
Associativity of the regular pairing.
-/
import Canon.Lemmas.HigherFusion.Suspension.RegularPairing
import Canon.Lemmas.TensorCat.Suspension.Substitution

/-!
# Associativity of the regular pairing

The associator of a braided category `B` identifies the two iterated regular pairings
`(a, b, c) ↦ (a ⊗ b) ⊗ c` and `(a, b, c) ↦ a ⊗ (b ⊗ c)` as functors of three variables commuting
with all three actions; in the last variable this is a hexagon.

## Main definitions

* `HigherFusion.Suspension.mulAssoc`: the isomorphism, with component the associator.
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

omit [Preadditive B] [MonoidalPreadditive B] in
/-- An action passing two factors at once, or one after the other. -/
theorem assoc_braiding_tensor (a b c d : B) :
    ((α_ (a ⊗ b) d c).inv ≫ (β_ (a ⊗ b) d).hom ▷ c ≫ (α_ d (a ⊗ b) c).hom) ≫
        d ◁ (α_ a b c).hom =
      (α_ a b (d ⊗ c)).hom ≫ a ◁ ((α_ b d c).inv ≫ (β_ b d).hom ▷ c ≫ (α_ d b c).hom) ≫
        (α_ a d (b ⊗ c)).inv ≫ (β_ a d).hom ▷ (b ⊗ c) ≫ (α_ d a (b ⊗ c)).hom := by
  rw [BraidedCategory.braiding_tensor_left_hom]
  monoidal

/-- The iterated pairing `(a, b, c) ↦ (a ⊗ b) ⊗ c`. -/
abbrev mulLeft : Multi (((ActionShape.leaf (regularObj k B)).prod
    (ActionShape.leaf (regularObj k B))).prod (ActionShape.leaf (regularObj k B)))
      (regularObj k B) :=
  (mulPairing k B).box (mulPairing k B) (Multi.leafProbe (regularObj k B))

/-- The iterated pairing `(a, b, c) ↦ a ⊗ (b ⊗ c)`, bracketed on the right. -/
abbrev mulRight : Multi ((ActionShape.leaf (regularObj k B)).prod
    ((ActionShape.leaf (regularObj k B)).prod (ActionShape.leaf (regularObj k B))))
      (regularObj k B) :=
  (mulPairing k B).box (Multi.leafProbe (regularObj k B)) (mulPairing k B)

variable {k B}

/-- An action in the first variable of `(a ⊗ b) ⊗ c`. -/
theorem mulLeft_lin_fst (a b c d : B) :
    ((mulLeft k B).lin (.inl (.inl ())) ((mop a, mop b), mop c) (mop d)).hom =
      ((α_ d a b).hom ▷ c ≫ (α_ d (a ⊗ b) c).hom).mop := by
  erw [Multi.box_lin_inl, mulPairing_lin_inl, mulPairing_lin_inl]
  refine Quiver.Hom.unmop_inj ?_
  change (((d ⊗ a) ⊗ b) ◁ 𝟙 c ≫ (α_ d a b).hom ▷ c) ≫ (α_ d (a ⊗ b) c).hom = _
  simp only [Quiver.Hom.unmop_mop, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- An action in the second variable of `(a ⊗ b) ⊗ c`. -/
theorem mulLeft_lin_snd (a b c d : B) :
    ((mulLeft k B).lin (.inl (.inr ())) ((mop a, mop b), mop c) (mop d)).hom =
      (((α_ a d b).inv ≫ (β_ a d).hom ▷ b ≫ (α_ d a b).hom) ▷ c ≫
        (α_ d (a ⊗ b) c).hom).mop := by
  erw [Multi.box_lin_inl, mulPairing_lin_inr, mulPairing_lin_inl]
  refine Quiver.Hom.unmop_inj ?_
  change ((a ⊗ d ⊗ b) ◁ 𝟙 c ≫ ((α_ a d b).inv ≫ (β_ a d).hom ▷ b ≫ (α_ d a b).hom) ▷ c) ≫
    (α_ d (a ⊗ b) c).hom = _
  simp only [Quiver.Hom.unmop_mop, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    MonoidalCategory.comp_whiskerRight, Category.assoc]

/-- An action in the last variable of `(a ⊗ b) ⊗ c`. -/
theorem mulLeft_lin_thd (a b c d : B) :
    ((mulLeft k B).lin (.inr ()) ((mop a, mop b), mop c) (mop d)).hom =
      ((α_ (a ⊗ b) d c).inv ≫ (β_ (a ⊗ b) d).hom ▷ c ≫ (α_ d (a ⊗ b) c).hom).mop := by
  erw [Multi.box_lin_inr, mulPairing_lin_inr]
  refine Quiver.Hom.unmop_inj ?_
  change ((a ⊗ b) ◁ 𝟙 (d ⊗ c) ≫ 𝟙 _ ▷ _) ≫
    ((α_ (a ⊗ b) d c).inv ≫ (β_ (a ⊗ b) d).hom ▷ c ≫ (α_ d (a ⊗ b) c).hom) = _
  simp only [Quiver.Hom.unmop_mop, MonoidalCategory.whiskerLeft_id,
    MonoidalCategory.id_whiskerRight, Category.id_comp, Category.comp_id]

/-- An action in the first variable of `a ⊗ (b ⊗ c)`. -/
theorem mulRight_lin_fst (a b c d : B) :
    ((mulRight k B).lin (.inl ()) (mop a, (mop b, mop c)) (mop d)).hom =
      ((α_ d a (b ⊗ c)).hom).mop := by
  erw [Multi.box_lin_inl, mulPairing_lin_inl]
  refine Quiver.Hom.unmop_inj ?_
  change ((d ⊗ a) ◁ 𝟙 (b ⊗ c) ≫ 𝟙 _ ▷ _) ≫ (α_ d a (b ⊗ c)).hom = _
  simp only [Quiver.Hom.unmop_mop, MonoidalCategory.whiskerLeft_id,
    MonoidalCategory.id_whiskerRight, Category.id_comp, Category.comp_id]

/-- An action in the second variable of `a ⊗ (b ⊗ c)`. -/
theorem mulRight_lin_snd (a b c d : B) :
    ((mulRight k B).lin (.inr (.inl ())) (mop a, (mop b, mop c)) (mop d)).hom =
      (a ◁ (α_ d b c).hom ≫ (α_ a d (b ⊗ c)).inv ≫ (β_ a d).hom ▷ (b ⊗ c) ≫
        (α_ d a (b ⊗ c)).hom).mop := by
  erw [Multi.box_lin_inr, mulPairing_lin_inl, mulPairing_lin_inr]
  refine Quiver.Hom.unmop_inj ?_
  change (a ◁ (α_ d b c).hom ≫ 𝟙 _ ▷ _) ≫
    ((α_ a d (b ⊗ c)).inv ≫ (β_ a d).hom ▷ (b ⊗ c) ≫ (α_ d a (b ⊗ c)).hom) = _
  simp only [Quiver.Hom.unmop_mop, MonoidalCategory.id_whiskerRight, Category.comp_id]

/-- An action in the last variable of `a ⊗ (b ⊗ c)`. -/
theorem mulRight_lin_thd (a b c d : B) :
    ((mulRight k B).lin (.inr (.inr ())) (mop a, (mop b, mop c)) (mop d)).hom =
      (a ◁ ((α_ b d c).inv ≫ (β_ b d).hom ▷ c ≫ (α_ d b c).hom) ≫ (α_ a d (b ⊗ c)).inv ≫
        (β_ a d).hom ▷ (b ⊗ c) ≫ (α_ d a (b ⊗ c)).hom).mop := by
  erw [Multi.box_lin_inr, mulPairing_lin_inr, mulPairing_lin_inr]
  refine Quiver.Hom.unmop_inj ?_
  change (a ◁ ((α_ b d c).inv ≫ (β_ b d).hom ▷ c ≫ (α_ d b c).hom) ≫ 𝟙 _ ▷ _) ≫
    ((α_ a d (b ⊗ c)).inv ≫ (β_ a d).hom ▷ (b ⊗ c) ≫ (α_ d a (b ⊗ c)).hom) = _
  simp only [Quiver.Hom.unmop_mop, MonoidalCategory.id_whiskerRight, Category.comp_id,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- The iterated pairing on morphisms, bracketed on the left. -/
theorem mulLeft_map {a a' b b' c c' : B} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    (mulLeft k B).functor.map (X := ((mop a, mop b), mop c)) (Y := ((mop a', mop b'), mop c'))
      ((f.mop, g.mop), h.mop) = ((f ⊗ₘ g) ⊗ₘ h).mop := by
  erw [Multi.box_map, mulPairing_map]
  change ((a ◁ g ≫ f ▷ b') ⊗ₘ h).mop = _
  rw [← tensorHom_def']

/-- The iterated pairing on morphisms, bracketed on the right. -/
theorem mulRight_map {a a' b b' c c' : B} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    (mulRight k B).functor.map (X := (mop a, (mop b, mop c))) (Y := (mop a', (mop b', mop c')))
      (f.mop, (g.mop, h.mop)) = (f ⊗ₘ (g ⊗ₘ h)).mop := by
  erw [Multi.box_map, mulPairing_map]
  change (f ⊗ₘ (b ◁ h ≫ g ▷ c')).mop = _
  rw [← tensorHom_def']

variable (k B)

/-- The associator as an isomorphism of the underlying functors of the iterated pairings. -/
def mulAssocNat : (mulLeft k B).functor ≅
    ((mulRight k B).reindex (ShapeMap.reassoc _ _ _)).functor :=
  NatIso.ofComponents (fun i => (α_ (unmop i.1.1) (unmop i.1.2) (unmop i.2)).mop) fun {i j} f =>
    (congrArg (· ≫ (α_ (unmop j.1.1) (unmop j.1.2) (unmop j.2)).mop.hom)
      (mulLeft_map f.1.1.unmop f.1.2.unmop f.2.unmop)).trans
    ((Quiver.Hom.unmop_inj (associator_naturality f.1.1.unmop f.1.2.unmop f.2.unmop)).trans
      (congrArg ((α_ (unmop i.1.1) (unmop i.1.2) (unmop i.2)).mop.hom ≫ ·)
        (mulRight_map f.1.1.unmop f.1.2.unmop f.2.unmop).symm))

/-- The associator as an isomorphism of iterated regular pairings. -/
def mulAssoc : mulLeft k B ≅ (mulRight k B).reindex (ShapeMap.reassoc _ _ _) :=
  Multi.isoMk (mulAssocNat k B) fun s i d => by
    obtain ⟨⟨⟨a⟩, ⟨b⟩⟩, ⟨c⟩⟩ := i
    obtain ⟨d⟩ := d
    rcases s with (⟨⟩ | ⟨⟩) | ⟨⟩
    · change (α_ (d ⊗ a) b c).hom.mop ≫
          ((mulRight k B).functor.map (𝟙 (mop (d ⊗ a), (mop b, mop c))) ≫
          ((mulRight k B).lin (.inl ()) (mop a, (mop b, mop c)) (mop d)).hom) =
        ((mulLeft k B).lin (.inl (.inl ())) ((mop a, mop b), mop c) (mop d)).hom ≫
          (d ◁ (α_ a b c).hom).mop
      rw [Multi.map_id_comp, mulRight_lin_fst, mulLeft_lin_fst]
      refine Quiver.Hom.unmop_inj ?_
      change (α_ (d ⊗ a) b c).hom ≫ (α_ d a (b ⊗ c)).hom =
        ((α_ d a b).hom ▷ c ≫ (α_ d (a ⊗ b) c).hom) ≫ d ◁ (α_ a b c).hom
      simp
    · change (α_ a (d ⊗ b) c).hom.mop ≫
          ((mulRight k B).functor.map (𝟙 (mop a, (mop (d ⊗ b), mop c))) ≫
          ((mulRight k B).lin (.inr (.inl ())) (mop a, (mop b, mop c)) (mop d)).hom) =
        ((mulLeft k B).lin (.inl (.inr ())) ((mop a, mop b), mop c) (mop d)).hom ≫
          (d ◁ (α_ a b c).hom).mop
      rw [Multi.map_id_comp, mulRight_lin_snd, mulLeft_lin_snd]
      refine Quiver.Hom.unmop_inj ?_
      change (α_ a (d ⊗ b) c).hom ≫ a ◁ (α_ d b c).hom ≫ (α_ a d (b ⊗ c)).inv ≫
          (β_ a d).hom ▷ (b ⊗ c) ≫ (α_ d a (b ⊗ c)).hom =
        (((α_ a d b).inv ≫ (β_ a d).hom ▷ b ≫ (α_ d a b).hom) ▷ c ≫ (α_ d (a ⊗ b) c).hom) ≫
          d ◁ (α_ a b c).hom
      monoidal
    · change (α_ a b (d ⊗ c)).hom.mop ≫
          ((mulRight k B).functor.map (𝟙 (mop a, (mop b, mop (d ⊗ c)))) ≫
          ((mulRight k B).lin (.inr (.inr ())) (mop a, (mop b, mop c)) (mop d)).hom) =
        ((mulLeft k B).lin (.inr ()) ((mop a, mop b), mop c) (mop d)).hom ≫
          (d ◁ (α_ a b c).hom).mop
      rw [Multi.map_id_comp, mulRight_lin_thd, mulLeft_lin_thd]
      refine Quiver.Hom.unmop_inj ?_
      exact (assoc_braiding_tensor B a b c d).symm

end HigherFusion.Suspension

end
