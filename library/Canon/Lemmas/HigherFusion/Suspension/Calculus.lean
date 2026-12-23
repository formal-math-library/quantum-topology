/-
Rules for reading pastings of the comparison cells at pure objects.
-/
import Canon.Lemmas.HigherFusion.Suspension.Constraints
import Canon.Lemmas.TensorCat.Suspension.TwoUnitors

/-!
# Rules for values at pure objects

A whiskering on the right needs to know where the whiskering functor sends a morphism between
values. This is recorded here for composites, for identities and for morphisms with an identity in
one place, in a form that applies to any morphism between the values.

## Main results

* `HigherFusion.Suspension.MapsHom.map_comp`: composites go to composites.
* `HigherFusion.Suspension.mapsHom_mul`, `HigherFusion.Suspension.mapsHom_act`: the multiplication
  and `a ↦ a ⊗ X` at any morphism.
-/

universe w v u v₁ u₁

open CategoryTheory MonoidalCategory MonoidalOpposite Bicategory TensorCat
open TensorCat.Suspension

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace HigherFusion.Suspension

section General

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  {Y Z : SemisimpleModuleCat.{v, u} k A}

/-- A composite goes to the composite of the images. -/
theorem MapsHom.map_comp {K : Y ⟶ Z} {y y' y'' : Y.carrier} {z z' z'' : Z.carrier}
    [Maps K y z] [g : Maps K y' z'] [Maps K y'' z''] {t : y ⟶ y'} {t' : y' ⟶ y''} {s : z ⟶ z'}
    {s' : z' ⟶ z''} (h : MapsHom K t s) (h' : MapsHom K t' s') :
    MapsHom K (t ≫ t') (s ≫ s') := by
  unfold MapsHom at h h' ⊢
  rw [Functor.map_comp, Category.assoc, h', reassoc_of% h]

/-- A pasting of two squares has the value of the first, moved along the edge after it, followed by
the value of the second. -/
theorem HasValue.pasteNat {a b c a' b' c' : SemisimpleModuleCat.{v, u} k A} {f : a ⟶ a'}
    {g : b ⟶ b'} {h : c ⟶ c'} {x₁ : a ⟶ b} {x₁' : a' ⟶ b'} {x₂ : b ⟶ c} {x₂' : b' ⟶ c'}
    {o : a.carrier} {o' : a'.carrier} {p : b.carrier} {p' q' : b'.carrier} {q : c.carrier}
    {r r₁ r₂ : c'.carrier} [Maps f o o'] [Maps x₁' o' p'] [Maps x₁ o p] [Maps g p q']
    [Maps x₂' p' r] [Maps x₂' q' r₁] [Maps x₂ p q] [Maps h q r₂] {n₁ : f ≫ x₁' ≅ x₁ ≫ g}
    {n₂ : g ≫ x₂' ≅ x₂ ≫ h} {t : p' ⟶ q'} {s : r ⟶ r₁} {t₂ : r₁ ⟶ r₂}
    (h₁ : HasValue o n₁.hom t) (hK : MapsHom x₂' t s) (h₂ : HasValue p n₂.hom t₂) :
    HasValue o (Bicategory.pasteNat n₁ n₂).hom (s ≫ t₂) :=
  ((HasValue.of_carried (carried_associator_inv o f x₁' x₂')).comp ((h₁.whiskerRight hK).comp
    ((HasValue.of_carried (carried_associator o x₁ g x₂')).comp
      (h₂.whiskerLeft.comp
        (HasValue.of_carried (carried_associator_inv o x₁ x₂ h)))))).congr (by simp)

/-- The value of a composite of isomorphisms. -/
theorem HasValue.trans {o : Y.carrier} {o₁ o₂ o₃ : Z.carrier} {F G H : Y ⟶ Z} [Maps F o o₁]
    [Maps G o o₂] [Maps H o o₃] {e : F ≅ G} {e' : G ≅ H} {t : o₁ ⟶ o₂} {t' : o₂ ⟶ o₃}
    (h : HasValue o e.hom t) (h' : HasValue o e'.hom t') :
    HasValue o (e ≪≫ e').hom (t ≫ t') :=
  h.comp h'

/-- The value of an isomorphism whiskered on the left. -/
theorem HasValue.whiskerLeftIso {X : SemisimpleModuleCat.{v, u} k A} {o : X.carrier}
    {o' : Y.carrier}
    {o₁ o₂ : Z.carrier} {K : X ⟶ Y} [Maps K o o'] {F G : Y ⟶ Z} [Maps F o' o₁] [Maps G o' o₂]
    {e : F ≅ G} {t : o₁ ⟶ o₂} (h : HasValue o' e.hom t) :
    HasValue o (Bicategory.whiskerLeftIso K e).hom t :=
  h.whiskerLeft

/-- The value of an isomorphism whiskered on the right. -/
theorem HasValue.whiskerRightIso {X : SemisimpleModuleCat.{v, u} k A} {o : X.carrier}
    {o₁ o₂ : Y.carrier} {o₁' o₂' : Z.carrier} {F G : X ⟶ Y} [Maps F o o₁] [Maps G o o₂]
    {e : F ≅ G} {t : o₁ ⟶ o₂} {K : Y ⟶ Z} [Maps K o₁ o₁'] [Maps K o₂ o₂'] {s : o₁' ⟶ o₂'}
    (h : HasValue o e.hom t) (hK : MapsHom K t s) :
    HasValue o (Bicategory.whiskerRightIso e K).hom s :=
  h.whiskerRight hK

/-- The value of an inverted composite of isomorphisms. -/
theorem HasValue.transInv {o : Y.carrier} {o₁ o₂ o₃ : Z.carrier} {F G H : Y ⟶ Z} [Maps F o o₁]
    [Maps G o o₂] [Maps H o o₃] {e : F ≅ G} {e' : G ≅ H} {t : o₂ ⟶ o₁} {t' : o₃ ⟶ o₂}
    (h' : HasValue o e'.inv t') (h : HasValue o e.inv t) :
    HasValue o (e ≪≫ e').inv (t' ≫ t) :=
  h'.comp h

/-- A reversed isomorphism has the value of the inverse. -/
theorem HasValue.symm {o : Y.carrier} {o₁ o₂ : Z.carrier} {F G : Y ⟶ Z} [Maps F o o₁]
    [Maps G o o₂] {e : F ≅ G} {t : o₂ ⟶ o₁} (h : HasValue o e.inv t) :
    HasValue o e.symm.hom t :=
  h

/-- The inverse of a reversed isomorphism has the value of the isomorphism. -/
theorem HasValue.symmInv {o : Y.carrier} {o₁ o₂ : Z.carrier} {F G : Y ⟶ Z} [Maps F o o₁]
    [Maps G o o₂] {e : F ≅ G} {t : o₁ ⟶ o₂} (h : HasValue o e.hom t) :
    HasValue o e.symm.inv t :=
  h

/-- An isomorphism reversed twice has the same value. -/
theorem HasValue.symm_symm {o : Y.carrier} {o₁ o₂ : Z.carrier} {F G : Y ⟶ Z} [Maps F o o₁]
    [Maps G o o₂] {e : F ≅ G} {t : o₁ ⟶ o₂} (h : HasValue o e.hom t) :
    HasValue o e.symm.symm.hom t :=
  h

/-- The square of an identity has the identity as value. -/
theorem hasValue_idNat (o : Y.carrier) {o' : Z.carrier} (f : Y ⟶ Z) [Maps f o o'] :
    HasValue o (idNat f).hom (𝟙 o') :=
  .of_carried (Products.carried_idNat o f)

/-- The inverted square of an identity has the identity as value. -/
theorem hasValue_idNatInv (o : Y.carrier) {o' : Z.carrier} (f : Y ⟶ Z) [Maps f o o'] :
    HasValue o (idNat f).inv (𝟙 o') :=
  .of_carried (Products.carried_idNat o f).inv

variable [BraidedCategory A] (P : Products.{w, v, u} k A) {X : SemisimpleModuleCat.{v, u} k A}

/-- A product of two squares has the product of their values as value. -/
theorem HasValue.tensorNat {a b a' b' c d c' d' : SemisimpleModuleCat.{v, u} k A} {f : a ⟶ a'}
    {f' : b ⟶ b'} {x : a ⟶ b} {x' : a' ⟶ b'} {g : c ⟶ c'} {g' : d ⟶ d'} {y : c ⟶ d}
    {y' : c' ⟶ d'} {o : a.carrier} {o' : a'.carrier} {p : b.carrier} {p₁ p₂ : b'.carrier}
    {q : c.carrier} {q' : c'.carrier} {r : d.carrier} {r₁ r₂ : d'.carrier} [Maps f o o']
    [Maps x' o' p₁] [Maps x o p] [Maps f' p p₂] [Maps g q q'] [Maps y' q' r₁] [Maps y q r]
    [Maps g' r r₂] {σ : f ≫ x' ≅ x ≫ f'} {τ : g ≫ y' ≅ y ≫ g'} {s : p₁ ⟶ p₂} {t : r₁ ⟶ r₂}
    (hσ : HasValue o σ.hom s) (hτ : HasValue q τ.hom t) :
    HasValue (F := P.tensorHom f g ≫ P.tensorHom x' y')
      (G := P.tensorHom x y ≫ P.tensorHom f' g') (P.pure o q) (P.assocData.tensorNat σ τ).hom
      (P.pureHom s t) :=
  ((HasValue.of_carried (P.carried_tensorComp f x' g y' o q).inv).comp
    ((hσ.tensorHom₂ P hτ).comp
      (HasValue.of_carried (P.carried_tensorComp x f' y g' o q)))).congr (by simp)

/-- A product of two isomorphisms has the product of their values as value. -/
theorem HasValue.tensorHomIso {U V U' V' : SemisimpleModuleCat.{v, u} k A} {f f' : U ⟶ U'}
    {g g' : V ⟶ V'} {e₁ : f ≅ f'} {e₂ : g ≅ g'} {o : U.carrier} {q : V.carrier}
    {o₁ o₂ : U'.carrier} {q₁ q₂ : V'.carrier} [Maps f o o₁] [Maps f' o o₂] [Maps g q q₁]
    [Maps g' q q₂] {s : o₁ ⟶ o₂} {t : q₁ ⟶ q₂} (h₁ : HasValue o e₁.hom s)
    (h₂ : HasValue q e₂.hom t) :
    HasValue (F := P.tensorHom f g) (G := P.tensorHom f' g') (P.pure o q)
      (P.assocData.tensorHomIso e₁ e₂).hom (P.pureHom s t) :=
  h₁.tensorHom₂ P h₂

/-- An inverted product of two isomorphisms has the product of the inverse values as value. -/
theorem HasValue.tensorHomIsoInv {U V U' V' : SemisimpleModuleCat.{v, u} k A} {f f' : U ⟶ U'}
    {g g' : V ⟶ V'} {e₁ : f ≅ f'} {e₂ : g ≅ g'} {o : U.carrier} {q : V.carrier}
    {o₁ o₂ : U'.carrier} {q₁ q₂ : V'.carrier} [Maps f o o₁] [Maps f' o o₂] [Maps g q q₁]
    [Maps g' q q₂] {s : o₂ ⟶ o₁} {t : q₂ ⟶ q₁} (h₁ : HasValue o e₁.inv s)
    (h₂ : HasValue q e₂.inv t) :
    HasValue (F := P.tensorHom f' g') (G := P.tensorHom f g) (P.pure o q)
      (P.assocData.tensorHomIso e₁ e₂).inv (P.pureHom s t) :=
  h₁.tensorHom₂ P h₂

/-- The reassociation at a morphism of `x ⊠ y` in the first place that is an identity. -/
theorem mapsHom_assocHom_id {x : X.carrier} {y : Y.carrier} {z z' : Z.carrier} (s : z ⟶ z') :
    MapsHom (P.assocHom X Y Z) (P.pureHom (𝟙 (P.pure x y)) s)
      (P.pureHom (𝟙 x) (P.pureHom (𝟙 y) s)) := by
  rw [← P.pureHom_id x y]
  exact mapsHom_assocHom P (𝟙 x) (𝟙 y) s

end General

variable {k : Type w} [Field k] {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] [MonoidalPreadditive B] [MonoidalLinear k B] [BraidedCategory B]

attribute [local instance] mopPreadditive mopLinear mopMonoidalPreadditive mopMonoidalLinear

variable [IsMultifusion k Bᴹᵒᵖ] (P : Products.{w, v, u} k Bᴹᵒᵖ)

/-- The naturality cell of the multiplication at the values of the inclusion. -/
abbrev chiCell (X Y : B) :
    P.tensorHom (actByHom (k := k) X) (actByHom (k := k) Y) ≫ (chosenMulHom P).hom ≅
      (chosenMulHom P).hom ≫ actByHom (k := k) (X ⊗ Y) :=
  mulNatIso P (mop X) (mop Y)

/-- Its value is the interchange. -/
theorem hasValue_chiCell (X Y a b : B) :
    HasValue (y := mop ((a ⊗ X) ⊗ (b ⊗ Y))) (y' := mop ((a ⊗ b) ⊗ (X ⊗ Y)))
      (P.pure (X := regularObj k B) (Y := regularObj k B) (mop a) (mop b))
      (chiCell P X Y).hom (tensorμ a X b Y).mop :=
  hasValue_mulNatIso_mop P X Y a b

/-- The comparison of the inclusion at a composite, typed at the values. -/
abbrev actComp (X Y : B) :
    actByHom (k := k) (X ⊗ Y) ≅ actByHom (k := k) X ≫ actByHom (k := k) Y :=
  mulLeftComp (A := Bᴹᵒᵖ) k (mop X) (mop Y)

/-- The value of the inverse interchange. -/
theorem hasValue_chiCellInv (X Y a b : B) :
    HasValue (y := mop ((a ⊗ b) ⊗ (X ⊗ Y))) (y' := mop ((a ⊗ X) ⊗ (b ⊗ Y)))
      (P.pure (X := regularObj k B) (Y := regularObj k B) (mop a) (mop b))
      (chiCell P X Y).inv (tensorδ a X b Y).mop :=
  (hasValue_chiCell P X Y a b).inv (Quiver.Hom.unmop_inj (tensorμ_tensorδ a X b Y))

/-- The value of the inverse left unit cell. -/
theorem hasValue_gammaInv (a : B) :
    HasValue (y := mop ((𝟙_ B ⊗ a) ⊗ 𝟙_ B)) (y' := mop a)
      (P.pure (X := regularObj k B) (Y := regularObj k B) (mop (𝟙_ B)) (mop a))
      (gammaCell P).inv ((ρ_ (𝟙_ B ⊗ a)).hom ≫ (λ_ a).hom).mop :=
  (hasValue_gammaCell P a).inv (Quiver.Hom.unmop_inj (by simp))

/-- The value of the inverse right unit cell. -/
theorem hasValue_deltaInv (a : B) :
    HasValue (y := mop a) (y' := mop ((a ⊗ 𝟙_ B) ⊗ 𝟙_ B))
      (P.pure (X := regularObj k B) (Y := regularObj k B) (mop a) (mop (𝟙_ B)))
      (deltaCell P).inv ((ρ_ a).inv ≫ (ρ_ (a ⊗ 𝟙_ B)).inv).mop :=
  (hasValue_deltaCell P a).inv (Quiver.Hom.unmop_inj (by simp))

/-- The multiplication at any pair of morphisms. -/
theorem mapsHom_mul {a a' b b' : B} (t : mop a ⟶ mop a') (r : mop b ⟶ mop b') :
    MapsHom (chosenMulHom P).hom (P.pureHom (X := regularObj k B) (Y := regularObj k B) t r)
      (t.unmop ⊗ₘ r.unmop).mop :=
  (chosenMulHom P).mapsHom t.unmop r.unmop

omit [BraidedCategory B] in
/-- The functor `a ↦ a ⊗ X` at any morphism. -/
theorem mapsHom_act (X : B) {a a' : B} (t : mop a ⟶ mop a') :
    MapsHom (Y := regularObj k B) (y := mop a) (y' := mop a') (actByHom (k := k) X) t
      (z := mop (a ⊗ X)) (z' := mop (a' ⊗ X)) (t.unmop ▷ X).mop :=
  mapsHom_actBy X t.unmop

omit [BraidedCategory B] in
/-- The value of a comparison with a composite, inverted. -/
theorem hasValue_actByComp_inv (X Y a : B) :
    HasValue (y := mop ((a ⊗ X) ⊗ Y)) (y' := mop (a ⊗ (X ⊗ Y)))
      (mop a : (regularObj k B).carrier)
      (mulLeftComp (A := Bᴹᵒᵖ) k (mop X) (mop Y)).inv (α_ a X Y).hom.mop
      (g := mapsActBy (X ⊗ Y) a)
      (f := mapsComp (actByHom (k := k) X) (actByHom (k := k) Y) (mop a) (mop (a ⊗ X))
        (mop ((a ⊗ X) ⊗ Y))) :=
  (hasValue_actByComp X Y a).inv (by simp)

omit [BraidedCategory B] in
/-- The value of the reversed comparison with a composite. -/
theorem hasValue_actCompInv (X Y a : B) :
    HasValue (y := mop ((a ⊗ X) ⊗ Y)) (y' := mop (a ⊗ (X ⊗ Y)))
      (mop a : (regularObj k B).carrier)
      (mulLeftComp (A := Bᴹᵒᵖ) k (mop X) (mop Y)).symm.hom (α_ a X Y).hom.mop
      (g := mapsActBy (X ⊗ Y) a)
      (f := mapsComp (actByHom (k := k) X) (actByHom (k := k) Y) (mop a) (mop (a ⊗ X))
        (mop ((a ⊗ X) ⊗ Y))) :=
  hasValue_actByComp_inv X Y a

omit [BraidedCategory B] in
/-- An isomorphism gives an isomorphism of the functors `a ↦ a ⊗ X`. -/
abbrev actMapIso {X Y : B} (e : X ≅ Y) : actByHom (k := k) X ≅ actByHom (k := k) Y :=
  (inclusion k B).map₂Iso (a := MonoidalSingleObj.star B) (b := MonoidalSingleObj.star B) e

omit [BraidedCategory B] in
/-- It has value `a ◁ e`. -/
theorem hasValue_actMapIso {X Y : B} (e : X ≅ Y) (a : B) :
    HasValue (y := mop (a ⊗ X)) (y' := mop (a ⊗ Y)) (mop a : (regularObj k B).carrier)
      (actMapIso (k := k) e).hom (a ◁ e.hom).mop :=
  hasValue_actByMap e.hom a

omit [BraidedCategory B] in
/-- The value of the comparison with the identity, inverted. -/
theorem hasValue_actByOne_inv (a : B) :
    HasValue (y := mop a) (y' := mop (a ⊗ 𝟙_ B)) (mop a : (regularObj k B).carrier)
      (mulLeftOne (A := Bᴹᵒᵖ) k).inv (ρ_ a).inv.mop (g := mapsActBy (𝟙_ B) a) :=
  (hasValue_actByOne a).inv (by simp)

omit [BraidedCategory B] in
/-- The value of the reversed comparison with the identity. -/
theorem hasValue_actOneSymm (a : B) :
    HasValue (y := mop a) (y' := mop (a ⊗ 𝟙_ B)) (mop a : (regularObj k B).carrier)
      (mulLeftOne (A := Bᴹᵒᵖ) k).symm.hom (ρ_ a).inv.mop (g := mapsActBy (𝟙_ B) a) :=
  hasValue_actByOne_inv a

/-- Transformations out of `R ⊠ X` agree once they agree at all `1 ⊠ x`. -/
theorem extLeftMop {X T : SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ}
    {F G : P.obj (regularObj k B) X ⟶ T} {η θ : F ⟶ G}
    (h : ∀ x : X.carrier, η.1.app (P.pure (X := regularObj k B) (mop (𝟙_ B)) x) =
      θ.1.app (P.pure (X := regularObj k B) (mop (𝟙_ B)) x)) : η = θ :=
  P.extLeft h

/-- Transformations out of `X ⊠ R` agree once they agree at all `x ⊠ 1`. -/
theorem extRightMop {X T : SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ}
    {F G : P.obj X (regularObj k B) ⟶ T} {η θ : F ⟶ G}
    (h : ∀ x : X.carrier, η.1.app (P.pure (Y := regularObj k B) x (mop (𝟙_ B))) =
      θ.1.app (P.pure (Y := regularObj k B) x (mop (𝟙_ B)))) : η = θ :=
  P.extRight h

/-- The naturality cell of the left unitor is carried. -/
theorem hasValue_leftNatIso {X Y : SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ} (F : X ⟶ Y) (x : X.carrier)
    {y : Y.carrier} [Maps F x y] :
    HasValue (y := y) (y' := y) (P.pure (X := regularObj k B) (mop (𝟙_ B)) x)
      (P.leftNatIso F).hom (𝟙 y) :=
  .of_carried (P.carried_leftNatIso F x)

/-- The naturality cell of the right unitor is carried. -/
theorem hasValue_rightNatIso {X Y : SemisimpleModuleCat.{v, u} k Bᴹᵒᵖ} (F : X ⟶ Y) (x : X.carrier)
    {y : Y.carrier} [Maps F x y] :
    HasValue (y := y) (y' := y) (P.pure (Y := regularObj k B) x (mop (𝟙_ B)))
      (P.rightNatIso F).hom (𝟙 y) :=
  .of_carried (P.carried_rightNatIso F x)

end HigherFusion.Suspension

end
