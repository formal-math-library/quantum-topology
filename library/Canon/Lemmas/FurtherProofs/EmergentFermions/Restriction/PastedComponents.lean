/-
Pasted 2-morphisms between the components of a half-braiding past marked objects.
-/
import Canon.Lemmas.Bicategory.WhiskerEquivalence
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.Parity

/-!
# 2-morphisms between the components at different marks

A half-braiding past marked objects has a component at every mark of an object. 2-morphisms between
the components at two marks commute with the squares at the identity, and those of two objects are
pasted to a unique one at their tensor product.

* `FurtherProofs.EmergentFermions.Restriction.below`: the objects below marked ones.
* `FurtherProofs.EmergentFermions.MarkedBraiding.trans`: a half-braiding past marked objects as a
  transformation.
* `FurtherProofs.EmergentFermions.MarkedBraiding.squareComm_id`
* `FurtherProofs.EmergentFermions.MarkedBraiding.existsUnique_isPasted`
-/

universe x w v u

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M]

/-- Canonical squares at 1-morphisms isomorphic to identities commute with all 2-morphisms. -/
private theorem squareComm_of_canonical {a b : M} {x y : a ⟶ b} {u : a ⟶ a} {v : b ⟶ b}
    (i : u ≅ 𝟙 a) (j : v ≅ 𝟙 b) {n : u ≫ x ≅ x ≫ v} {m : u ≫ y ≅ y ≫ v}
    (hn : n.hom ≫ x ◁ j.hom = i.hom ▷ x ≫ (λ_ x).hom ≫ (ρ_ x).inv)
    (hm : m.hom ≫ y ◁ j.hom = i.hom ▷ y ≫ (λ_ y).hom ≫ (ρ_ y).inv) (η : x ⟶ y) :
    SquareComm n m η η := by
  unfold SquareComm
  rw [← cancel_mono (y ◁ j.hom), Category.assoc, Category.assoc, hm, ← whisker_exchange,
    reassoc_of% hn]
  simp [whisker_exchange_assoc]

/-- Whiskering on both sides with equivalences is a bijection on 2-morphisms. -/
private theorem existsUnique_whisker {a b c d : M} {p : a ⟶ b} {q : c ⟶ d}
    (hp : Bicategory.IsEquivalence p) (hq : Bicategory.IsEquivalence q) {f g : b ⟶ c}
    (θ : p ≫ f ≫ q ⟶ p ≫ g ≫ q) : ∃! η : f ⟶ g, p ◁ η ▷ q = θ := by
  obtain ⟨p', ⟨η⟩, ⟨ε⟩⟩ := hp
  obtain ⟨q', ⟨η'⟩, ⟨ε'⟩⟩ := hq
  let P := (precompEquivalenceOfIso η ε d).fullyFaithfulFunctor
  let Q := (postcompEquivalenceOfIso η' ε' b).fullyFaithfulFunctor
  exact (Q.homEquiv.trans P.homEquiv).bijective.existsUnique θ

variable {MC : MonoidalBicategory M}

/-- The objects and the morphisms below marked ones. -/
def Restriction.below (R : Restriction.{x} MC) : R.Obj ⥤ᵖ M where
  obj := Obj.obj
  map := Hom.hom
  map₂ := Cell.val
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_id _ := rfl
  map₂_comp _ _ := rfl
  map₂_whisker_left f _ _ η := by
    change f.hom ◁ η.val = 𝟙 _ ≫ f.hom ◁ η.val ≫ 𝟙 _
    simp
  map₂_whisker_right η h := by
    change η.val ▷ h.hom = 𝟙 _ ≫ η.val ▷ h.hom ≫ 𝟙 _
    simp
  map₂_associator f g h := by
    change (α_ f.hom g.hom h.hom).hom = 𝟙 _ ≫ 𝟙 _ ▷ _ ≫ _ ≫ _ ◁ 𝟙 _ ≫ 𝟙 _
    simp
  map₂_left_unitor f := by
    change (λ_ f.hom).hom = 𝟙 _ ≫ 𝟙 _ ▷ _ ≫ (λ_ f.hom).hom
    simp
  map₂_right_unitor f := by
    change (ρ_ f.hom).hom = 𝟙 _ ≫ _ ◁ 𝟙 _ ≫ (ρ_ f.hom).hom
    simp

namespace MarkedBraiding

variable {R : Restriction.{x} MC} {a : M} (B : MarkedBraiding R a)

/-- A half-braiding past marked objects as a transformation. -/
def trans : R.below.comp (tensorLeftBy MC.toTensorAssociator a) ⟶
    R.below.comp (tensorRightBy MC.toTensorAssociator a) :=
  transOfSquares (fun Y => B.app Y.mark) (fun f => B.square f.mem)
    (fun {_ _ f g} η => B.naturality f.mem g.mem η.val)
    (fun f g => by
      let F := tensorLeftBy MC.toTensorAssociator a
      let G := tensorRightBy MC.toTensorAssociator a
      have hF : ((R.below.comp F).mapComp f g).inv = (F.mapComp f.hom g.hom).inv :=
        (congrArg (_ ≫ ·) (F.map₂_id _)).trans (Category.comp_id _)
      have hG : ((R.below.comp G).mapComp f g).inv = (G.mapComp f.hom g.hom).inv :=
        (congrArg (_ ≫ ·) (G.map₂_id _)).trans (Category.comp_id _)
      rw [hF, hG]
      exact B.comp f.mem g.mem)

variable {y z : M} {s s' : R.Mark y} {t t' : R.Mark z}

variable (s) in
/-- The square of a half-braiding at an identity is the canonical one. -/
theorem square_id : (B.square (R.id_mem s)).hom ≫
      B.app s ◁ ((tensorRightBy MC.toTensorAssociator a).mapId y).hom =
    ((tensorLeftBy MC.toTensorAssociator a).mapId y).hom ▷ B.app s ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
  let F := tensorLeftBy MC.toTensorAssociator a
  let G := tensorRightBy MC.toTensorAssociator a
  have hF : ((R.below.comp F).mapId ⟨y, s⟩).hom = (F.mapId y).hom :=
    (congrArg (· ≫ _) (F.map₂_id _)).trans (Category.id_comp _)
  have hG : ((R.below.comp G).mapId ⟨y, s⟩).hom = (G.mapId y).hom :=
    (congrArg (· ≫ _) (G.map₂_id _)).trans (Category.id_comp _)
  have h := B.trans.naturality_id ⟨y, s⟩
  rw [hF, hG] at h
  exact h

/-- **2-morphisms between the components at two marks commute with the squares at the identity.** -/
theorem squareComm_id (η : B.app s ⟶ B.app s') :
    SquareComm (B.square (R.id_mem s)) (B.square (R.id_mem s')) η η :=
  squareComm_of_canonical ((tensorLeftBy MC.toTensorAssociator a).mapId y)
    ((tensorRightBy MC.toTensorAssociator a).mapId y) (B.square_id s) (B.square_id s') η

/-- **2-morphisms between components at two marks of two objects are pasted to a unique one.** -/
theorem existsUnique_isPasted (η : B.app s ⟶ B.app s') (θ : B.app t ⟶ B.app t') :
    ∃! ι : B.app (R.tensorMark s t) ⟶ B.app (R.tensorMark s' t'), B.IsPasted η θ ι := by
  have hα (a b d : M) : Bicategory.IsEquivalence (MC.assocApp a b d) :=
    ⟨MC.assocInvApp a b d, ⟨MC.assocUnitIso a b d⟩, ⟨MC.assocCounitIso a b d⟩⟩
  refine (existsUnique_congr fun ι => ?_).2 (existsUnique_whisker (hα a y z) (hα y z a)
    ((B.monoidality s t).hom ≫ (rightMap₂ η z ▷ _ ≫ _ ◁ _ ◁ leftMap₂ y θ) ≫
      (B.monoidality s' t').inv))
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact Iff.rfl

/-- Isomorphisms are pasted to an isomorphism. -/
theorem exists_iso_isPasted (η : B.app s ≅ B.app s') (θ : B.app t ≅ B.app t') :
    ∃ ι : B.app (R.tensorMark s t) ≅ B.app (R.tensorMark s' t'),
      B.IsPasted η.hom θ.hom ι.hom := by
  let S := MC.toTensorAssociator
  let W : MC.tensorHom (B.app s) (𝟙 z) ≫ MC.assocApp y a z ≫ MC.tensorHom (𝟙 y) (B.app t) ≅
      MC.tensorHom (B.app s') (𝟙 z) ≫ MC.assocApp y a z ≫ MC.tensorHom (𝟙 y) (B.app t') :=
    whiskerRightIso ((tensorRightBy S z).map₂Iso η) _ ≪≫
      whiskerLeftIso _ (whiskerLeftIso _ ((tensorLeftBy S y).map₂Iso θ))
  let e := B.monoidality s t ≪≫ W ≪≫ (B.monoidality s' t').symm
  obtain ⟨e₁, h₁⟩ := (whiskerLeftIsoEquiv (MC.assocUnitIso a y z) (MC.assocCounitIso a y z) _
    _).surjective e
  obtain ⟨ι, h₂⟩ := (whiskerRightIsoEquiv (MC.assocUnitIso y z a) (MC.assocCounitIso y z a) _
    _).surjective e₁
  refine ⟨ι, ?_⟩
  have h : MC.assocApp a y z ◁ ι.hom ▷ MC.assocApp y z a = e.hom :=
    (congrArg (fun t => MC.assocApp a y z ◁ Iso.hom t) h₂).trans (congrArg Iso.hom h₁)
  unfold IsPasted
  rw [h]
  simp only [e, Iso.trans_hom, Category.assoc, Iso.symm_hom, Iso.inv_hom_id, Category.comp_id]
  rfl

end MarkedBraiding

end FurtherProofs.EmergentFermions
