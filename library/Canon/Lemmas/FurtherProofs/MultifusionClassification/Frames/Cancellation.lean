/-
Cancellation of transformations of equivalences.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Transformations
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Transport

/-!
# Cancellation of transformations of equivalences

Composition with a transformation whose components are equivalences is fully faithful.  So such a
transformation is isomorphic to the identity when it is idempotent.

## Main definitions

* `ActedFamily.Trans.precompose F W`: composition with `F`, as a functor.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells
open CoherentSections (isEquivalence_precomp isUnit_cell whiskerLeft_injective)

/-- Whiskering by an equivalence is injective, up to the names of the ends. -/
theorem cell_eq_of_left {B : Type*} [Bicategory B] {a b c b' c' : B} {f : a ⟶ b}
    (hf : Bicategory.IsEquivalence f) {g h : b ⟶ c} {g' h' : b' ⟶ c'} {η : g ⟶ h} {η' : g' ⟶ h'}
    (hb : b = b') (hc : c = c') (hg : g ≍ g') (hh : h ≍ h')
    (H : left f (cell η) = left f (cell η')) : cell η = cell η' := by
  subst hb hc
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hh
  rw [left_cell, left_cell, cell_inj] at H
  exact congrArg cell (whiskerLeft_injective hf H)

namespace ActedFamily

variable {k : Type w} [Field k] {ι : Type} {S : Type u} [Quiver.{u} S]
  {M : ActedFamily.{w, u} k ι S} {i j : ι} {U V W : M.Fun i j}

/-- Modifications of composites with a transformation of equivalences are whiskered ones. -/
theorem exists_whiskerLeft_eq (F : Trans U V) (h : ∀ x, Bicategory.IsEquivalence (F.app x))
    {G G' : Trans V W} (Δ : F.comp G ⟶ F.comp G') : ∃ Γ : G ⟶ G', whiskerLeft F Γ = Δ := by
  have H (x : M.hom j) : ∃ γ : G.app x ⟶ G'.app x, F.app x ◁ γ = component Δ x :=
    have := isEquivalence_precomp (h x) (W.obj x)
    (precomp (W.obj x) (F.app x)).map_surjective (component Δ x)
  choose γ hγ using H
  have hγ' (x : M.hom j) : left (F.app x) (cell (γ x)) = cell (component Δ x) :=
    (left_cell _ _).trans (congrArg cell (hγ x))
  refine ⟨⟨γ, mem_modifications (fun {x y} p => ?_) fun r x => ?_⟩,
    Subtype.ext (funext fun x => hγ x)⟩
  · have e' := exchange (F.nat p).hom (γ y)
    rw [left_comp_apply, left_comp_apply, hγ'] at e'
    have e := (congrArg (_ * ·) (F.cell_compNat G' p)).symm.trans
      ((cell_modification Δ p).trans (congrArg (· * _) (F.cell_compNat G p)))
    rw [right_cell, left_cell, ← cell_comp, ← cell_comp]
    refine cell_eq_of_left (h x) rfl rfl .rfl .rfl
      (((isUnit_cell (F.nat p)).map (right (G'.app y))).mul_right_cancel ?_)
    rw [cell_comp, cell_comp, ← right_cell, ← left_cell, map_mul, map_mul, left_right_apply, hγ',
      mul_assoc, mul_assoc, e']
    exact e.trans (mul_assoc _ _ _)
  · refine cell_eq_of_left (h (M.act r x)) (V.obj_act r x) (W.obj_act r x) (G.app_act r x)
      (G'.app_act r x) ?_
    rw [hγ', F.left_app_act]
    exact (cell_modification_act Δ r x).trans ((congrArg _ (hγ' x).symm).trans (mapFun_left _ _ _))

/-- Composition with a transformation. -/
def Trans.precompose (F : Trans U V) (W : M.Fun i j) : Trans V W ⥤ Trans U W where
  obj := F.comp
  map := whiskerLeft F
  map_id G := Subtype.ext (funext fun x => whiskerLeft_id (F.app x) (G.app x))
  map_comp Γ Δ := Subtype.ext (funext fun x =>
    whiskerLeft_comp (F.app x) (component Γ x) (component Δ x))

/-- An idempotent transformation of equivalences is isomorphic to the identity. -/
theorem nonempty_iso_id (F : Trans U U) (h : ∀ x, Bicategory.IsEquivalence (F.app x))
    (e : F.comp F ≅ F) : Nonempty (F ≅ Trans.id U) :=
  have : (F.precompose U).Full := ⟨exists_whiskerLeft_eq F h⟩
  have : (F.precompose U).Faithful := ⟨fun e => Subtype.ext (funext fun x =>
    whiskerLeft_injective (h x) (congrFun (congrArg Subtype.val e) x))⟩
  ⟨(F.precompose U).preimageIso (e ≪≫ eqToIso F.comp_id.symm)⟩

end ActedFamily

end FurtherProofs.MultifusionClassification
