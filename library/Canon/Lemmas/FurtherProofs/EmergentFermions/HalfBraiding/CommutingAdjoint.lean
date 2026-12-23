/-
1-morphisms that commute with endomorphisms of the unit: retracts and adjoints.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Mate
import Canon.Lemmas.Bicategory.HomomorphismUnitTwist
import Canon.Lemmas.Bicategory.Presemisimple.ZeroObject
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.ModificationSquares
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.AdjointNaturality
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.Commuting
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.UnitCell

/-!
# Adjoints of 1-morphisms that commute with endomorphisms of the unit

Consider half-braidings that pass the unit object `I` by the unit constraints. The squares of an
endomorphism `p` of `I`, read along the unit constraints, are 2-cells between two transformations
`- ⊗ I ⟶ I ⊗ -`, and a 1-morphism commutes with `p` when it commutes with these 2-cells. So
retracts and adjoints of 1-morphisms that commute with a class of endomorphisms of `I` commute with
it.

## Main results

* `CommutesWith.natural`: every cell at the unit is natural, if one is.
* `CommutesWith.of_retract`: retracts.
* `CommutesWith.of_adjunction`, `CommutesWith.of_adjunction'`: right and left adjoints.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

open FarTopology.Fusion

/-- A cube of squares in which two opposite faces are compared with isomorphic 1-morphisms, read in
two directions. -/
private theorem squareComm_conj_iff {B : Type u} [Bicategory.{w, v} B] {x x' y y' : B} {u : x ⟶ x}
    {u' : x' ⟶ x'} {s : y ⟶ y} {s' : y' ⟶ y'} {p : x ⟶ x'} {q : y ⟶ y'} {k κ : x ⟶ y}
    {k' κ' : x' ⟶ y'} (φ : k ≅ κ) (φ' : k' ≅ κ') (ν : u ≫ k ≅ k ≫ s) (ν' : u' ≫ k' ≅ k' ≫ s')
    (i : p ≫ u' ≅ u ≫ p) (j : s ≫ q ≅ q ≫ s') (c : p ≫ κ' ≅ κ ≫ q) :
    SquareComm (pasteNat i.symm ν') (pasteNat ν j)
        (whiskerLeftIso p φ' ≪≫ c ≪≫ whiskerRightIso φ.symm q).hom
        (whiskerLeftIso p φ' ≪≫ c ≪≫ whiskerRightIso φ.symm q).hom ↔
      SquareComm (pasteNat i c) (pasteNat c j.symm)
        (whiskerLeftIso u φ.symm ≪≫ ν ≪≫ whiskerRightIso φ s).hom
        (whiskerLeftIso u' φ'.symm ≪≫ ν' ≪≫ whiskerRightIso φ' s').hom := by
  let X := (α_ u p k').symm ≪≫ whiskerRightIso i.symm k' ≪≫ α_ p u' k' ≪≫
    whiskerLeftIso p (whiskerLeftIso u' φ')
  let Y := whiskerRightIso (whiskerRightIso φ.symm s) q ≪≫ α_ k s q ≪≫ whiskerLeftIso k j ≪≫
    (α_ k q s').symm
  unfold SquareComm
  rw [eq_comm (b := Iso.hom _ ≫ _ ▷ q), ← cancel_epi X.hom, ← cancel_mono Y.hom]
  refine Iff.of_eq (congrArg₂ (· = ·) ?_ ?_)
  · simp only [X, Y, pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    rw [associator_inv_naturality_right_assoc, Iso.hom_inv_id_assoc, whisker_exchange_assoc]
    simp
  · simp only [X, Y, pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Bicategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    rw [associator_naturality_left_assoc, Iso.inv_hom_id_assoc, ← whisker_exchange_assoc]
    simp

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M}

variable (MC) in
/-- Every object passes the unit object by the unit constraints. -/
def passUnit : tensorRightBy MC.toTensorAssociator MC.tensorUnit.unit ⟶
    tensorLeftBy MC.toTensorAssociator MC.tensorUnit.unit :=
  MC.tensorUnit.rightUnitor.hom ≫ MC.tensorUnit.leftUnitor.inv

/-- Tensoring all objects with a 1-morphism on the right. -/
def tensorEndRight {a a' : M} (f : a ⟶ a') :
    tensorRightBy MC.toTensorAssociator a ⟶ tensorRightBy MC.toTensorAssociator a' :=
  Pseudofunctor.StrongTrans.postWhisker (sectLMap f) MC.tensor

/-- Tensoring all objects with a 1-morphism on the left. -/
def tensorEndLeft {a a' : M} (f : a ⟶ a') :
    tensorLeftBy MC.toTensorAssociator a ⟶ tensorLeftBy MC.toTensorAssociator a' :=
  Pseudofunctor.StrongTrans.postWhisker (sectRMap f) MC.tensor

variable {N : ObjectProperty (EndMonoidal MC.tensorUnit.unit)} {a a' : M}
  {h : BraidFamily MC.toTensorAssociator a} {h' : BraidFamily MC.toTensorAssociator a'}
  {n : FamilySquares MC.toTensorAssociator h} {n' : FamilySquares MC.toTensorAssociator h'}

/-- The square of an endomorphism of the unit, along the unit constraints. -/
def passUnitSquare (n : FamilySquares MC.toTensorAssociator h)
    (φ : h MC.tensorUnit.unit ≅ (passUnit MC).app a)
    (p : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit) :
    (tensorEndRight p ≫ passUnit MC).app a ≅ (passUnit MC ≫ tensorEndLeft p).app a :=
  whiskerLeftIso (MC.tensorHom (𝟙 a) p) φ.symm ≪≫ n p ≪≫
    whiskerRightIso φ (MC.tensorHom p (𝟙 a))

/-- The cell over a 1-morphism at the unit, from the unit constraints. -/
def passUnitCell (φ : h MC.tensorUnit.unit ≅ (passUnit MC).app a)
    (φ' : h' MC.tensorUnit.unit ≅ (passUnit MC).app a') (f : a ⟶ a') :
    MC.tensorHom f (𝟙 MC.tensorUnit.unit) ≫ h' MC.tensorUnit.unit ≅
      h MC.tensorUnit.unit ≫ MC.tensorHom (𝟙 MC.tensorUnit.unit) f :=
  whiskerLeftIso (MC.tensorHom f (𝟙 _)) φ' ≪≫ (passUnit MC).naturality f ≪≫
    whiskerRightIso φ.symm (MC.tensorHom (𝟙 _) f)

/-- The cell from the unit constraints is natural at `p` when the 1-morphism commutes with the
squares of `p`. -/
theorem passUnitCell_natural_iff (φ : h MC.tensorUnit.unit ≅ (passUnit MC).app a)
    (φ' : h' MC.tensorUnit.unit ≅ (passUnit MC).app a') (f : a ⟶ a')
    (p : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit) :
    SquareComm (pasteNat (MC.tensorInterchange f p).symm (n' p))
        (pasteNat (n p) (MC.tensorInterchange p f)) (passUnitCell φ φ' f).hom
        (passUnitCell φ φ' f).hom ↔
      SquareComm ((tensorEndRight p ≫ passUnit MC).naturality f)
        ((passUnit MC ≫ tensorEndLeft p).naturality f)
        (passUnitSquare n φ p).hom (passUnitSquare n' φ' p).hom := by
  refine (squareComm_conj_iff φ φ' (n p) (n' p) (MC.tensorInterchange f p)
    (MC.tensorInterchange p f) ((passUnit MC).naturality f)).trans ?_
  rw [tensorInterchange_symm_eq, tensorInterchange_eq]
  exact Iff.rfl

/-- A half-braiding that passes the unit by the unit constraints is the transformation `passUnit`
there. -/
theorem nonempty_iso_passUnit
    (e : Nonempty (h MC.tensorUnit.unit ≫ MC.tensorUnit.lApp a ≅ MC.tensorUnit.rApp a)) :
    Nonempty (h MC.tensorUnit.unit ≅ (passUnit MC).app a) := by
  obtain ⟨e⟩ := e
  exact ⟨(ρ_ _).symm ≪≫ whiskerLeftIso _ (MC.tensorUnit.leftUnitor.unitAppIso a) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso e (MC.tensorUnit.leftUnitor.inv.app a)⟩

/-- The law does not depend on the cell at the unit, when `φ` compares the half-braiding there with
the unit constraints. -/
private theorem natural_of_iso (φ : h MC.tensorUnit.unit ≅ (passUnit MC).app a) {f : a ⟶ a'}
    (hf : CommutesWith N n n' f)
    (γ : MC.tensorHom f (𝟙 MC.tensorUnit.unit) ≫ h' MC.tensorUnit.unit ≅
      h MC.tensorUnit.unit ≫ MC.tensorHom (𝟙 MC.tensorUnit.unit) f)
    (p : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit) (hp : N p) :
    SquareComm (pasteNat (MC.tensorInterchange f p).symm (n' p))
      (pasteNat (n p) (MC.tensorInterchange p f)) γ.hom γ.hom := by
  have hh : IsEquivalence (h MC.tensorUnit.unit) := IsEquivalence.of_iso φ.symm <|
    (TensorComparison.isEquivalence_app MC.tensorUnit.rightUnitor a).1.comp
      (TensorComparison.isEquivalence_app MC.tensorUnit.leftUnitor a).2
  obtain ⟨δ, hδ⟩ := hf
  obtain ⟨ε, hε⟩ := hh.exists_whiskerLeft_eq (δ.inv ≫ γ.hom)
  obtain ⟨η, rfl⟩ := (bijective_leftMap₂_unit (C := MC) f f).2 ε
  have h₁ : SquareComm _ _ δ.hom δ.hom := hδ p hp
  have h₂ := h₁.comp ((tensorInterchange_squareComm' p η).whiskerLeft (n p))
  rwa [hε, Iso.hom_inv_id_assoc] at h₂

/-- A 1-morphism commutes with `N` when it commutes with the squares of the endomorphisms in `N`
along the unit constraints. -/
theorem commutesWith_iff (φ : h MC.tensorUnit.unit ≅ (passUnit MC).app a)
    (φ' : h' MC.tensorUnit.unit ≅ (passUnit MC).app a') (f : a ⟶ a') :
    CommutesWith N n n' f ↔ ∀ p : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit, N p →
      SquareComm ((tensorEndRight p ≫ passUnit MC).naturality f)
        ((passUnit MC ≫ tensorEndLeft p).naturality f)
        (passUnitSquare n φ p).hom (passUnitSquare n' φ' p).hom :=
  ⟨fun hf p hp => (passUnitCell_natural_iff φ φ' f p).1 (natural_of_iso φ hf _ p hp),
    fun H => ⟨passUnitCell φ φ' f, fun p hp => (passUnitCell_natural_iff φ φ' f p).2 (H p hp)⟩⟩

variable (e : Nonempty (h MC.tensorUnit.unit ≫ MC.tensorUnit.lApp a ≅ MC.tensorUnit.rApp a))

include e

/-- **The law does not depend on the cell at the unit.** -/
theorem CommutesWith.natural {f : a ⟶ a'} (hf : CommutesWith N n n' f)
    (γ : MC.tensorHom f (𝟙 MC.tensorUnit.unit) ≫ h' MC.tensorUnit.unit ≅
      h MC.tensorUnit.unit ≫ MC.tensorHom (𝟙 MC.tensorUnit.unit) f)
    (p : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit) (hp : N p) :
    MC.tensorHom (𝟙 a) p ◁ γ.hom ≫ (pasteNat (n p) (MC.tensorInterchange p f)).hom =
      (pasteNat (MC.tensorInterchange f p).symm (n' p)).hom ≫ γ.hom ▷ MC.tensorHom p (𝟙 a') := by
  obtain ⟨φ⟩ := nonempty_iso_passUnit e
  exact natural_of_iso φ hf γ p hp

variable (e' : Nonempty (h' MC.tensorUnit.unit ≫ MC.tensorUnit.lApp a' ≅ MC.tensorUnit.rApp a'))

include e'

/-- Retracts of 1-morphisms that commute with `N` commute with `N`. -/
theorem CommutesWith.of_retract {f g : a ⟶ a'} (r : Retract f g) (hg : CommutesWith N n n' g) :
    CommutesWith N n n' f := by
  obtain ⟨φ⟩ := nonempty_iso_passUnit e
  obtain ⟨φ'⟩ := nonempty_iso_passUnit e'
  exact (commutesWith_iff φ φ' f).2 fun p hp =>
    Pseudofunctor.StrongTrans.commutes_of_retract r ((commutesWith_iff φ φ' g).1 hg p hp)

/-- The right adjoint of a 1-morphism that commutes with `N` commutes with `N`. -/
theorem CommutesWith.of_adjunction {f : a ⟶ a'} {g : a' ⟶ a} (adj : f ⊣ g)
    (hf : CommutesWith N n n' f) : CommutesWith N n' n g := by
  obtain ⟨φ⟩ := nonempty_iso_passUnit e
  obtain ⟨φ'⟩ := nonempty_iso_passUnit e'
  exact (commutesWith_iff φ' φ g).2 fun p hp =>
    Pseudofunctor.StrongTrans.commutes_of_adjunction adj ((commutesWith_iff φ φ' f).1 hf p hp)

/-- The left adjoint of a 1-morphism that commutes with `N` commutes with `N`. -/
theorem CommutesWith.of_adjunction' {f : a ⟶ a'} {g : a' ⟶ a} (adj : f ⊣ g)
    (hg : CommutesWith N n' n g) : CommutesWith N n n' f := by
  obtain ⟨φ⟩ := nonempty_iso_passUnit e
  obtain ⟨φ'⟩ := nonempty_iso_passUnit e'
  exact (commutesWith_iff φ φ' f).2 fun p hp =>
    Pseudofunctor.StrongTrans.commutes_of_adjunction' adj ((commutesWith_iff φ' φ g).1 hg p hp)

end FurtherProofs.EmergentFermions
end
