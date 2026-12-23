/-
Monoidal equivalence of linear monoidal 2-categories is symmetric.
-/
import Canon.HigherFusion.FusionTwo.Equivalence
import Canon.CategoryTheory.Bicategory.Linear.Basic
import Canon.Lemmas.Bicategory.LiftAxioms
import Canon.Lemmas.Bicategory.Whitehead
import Canon.Lemmas.Bicategory.IdentityHomomorphism
import Canon.Lemmas.Bicategory.IdentityHomomorphismHTA2

/-!
# Monoidal equivalence is symmetric

The identity lifts along a monoidal equivalence `H` to a monoidal homomorphism in the other
direction.  It is an equivalence, and it is linear when `H` is and whiskering in the target of
`H` is linear; so monoidal equivalence of linear monoidal 2-categories is symmetric
(`HigherFusion.areMonoidallyEquivalent_symm`).
-/

universe w w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory

noncomputable section

/-- The lift of a linear homomorphism along a linear one is linear, if whiskering in the target is
linear. -/
theorem CategoryTheory.Pseudofunctor.Ends.isLinear_lift (k : Type*) [Field k]
    {A : Type u₁} [Bicategory.{w₁, v₁} A] [∀ a b : A, Preadditive (a ⟶ b)]
    [∀ a b : A, Linear k (a ⟶ b)]
    {D : Type u₂} [Bicategory.{w₂, v₂} D] [∀ a b : D, Preadditive (a ⟶ b)]
    [∀ a b : D, Linear k (a ⟶ b)] [Bicategory.LocallyLinear k D]
    {C : Type u₃} [Bicategory.{w₃, v₃} C] [∀ a b : C, Preadditive (a ⟶ b)]
    [∀ a b : C, Linear k (a ⟶ b)] {F : A ⥤ᵖ D} {G : C ⥤ᵖ D}
    [∀ a b : A, (F.mapFunctor a b).IsEquivalence] (E : Pseudofunctor.Ends F G)
    (hF : F.IsLinear k) (hG : G.IsLinear k) : E.lift.IsLinear k := by
  refine ⟨fun a b => ⟨fun {f g η θ} => ?_⟩, fun a b => ⟨fun {f g} η r => ?_⟩⟩
  · have := hF.additive (E.obj a) (E.obj b)
    have := hG.additive a b
    have e₁ : G.map₂ (η + θ) = G.map₂ η + G.map₂ θ := (G.mapFunctor a b).map_add
    refine OverCell.unique (E.isEquivalence a) (E.overCell_map₂ (η + θ)) ?_ e₁
    have e₂ : F.map₂ (E.lift.map₂ η + E.lift.map₂ θ) =
        F.map₂ (E.lift.map₂ η) + F.map₂ (E.lift.map₂ θ) :=
      (F.mapFunctor (E.obj a) (E.obj b)).map_add
    show LegsComm _ _ _ (F.map₂ (E.lift.map₂ η + E.lift.map₂ θ))
    erw [e₂]
    unfold LegsComm
    erw [Bicategory.LocallyLinear.add_whiskerRight (k := k), Preadditive.add_comp, E.overCell_map₂ η,
      E.overCell_map₂ θ, Bicategory.LocallyLinear.whiskerLeft_add (k := k), Preadditive.comp_add]
    rfl
  · have := hF.additive (E.obj a) (E.obj b)
    have := hF.linear (E.obj a) (E.obj b)
    have := hG.additive a b
    have := hG.linear a b
    have e₁ : G.map₂ (r • η) = r • G.map₂ η := (G.mapFunctor a b).map_smul r η
    refine OverCell.unique (E.isEquivalence a) (E.overCell_map₂ (r • η)) ?_ e₁
    have e₂ : F.map₂ (r • E.lift.map₂ η) = r • F.map₂ (E.lift.map₂ η) :=
      (F.mapFunctor (E.obj a) (E.obj b)).map_smul r _
    show LegsComm _ _ _ (F.map₂ (r • E.lift.map₂ η))
    erw [e₂]
    unfold LegsComm
    erw [Bicategory.LocallyLinear.smul_whiskerRight (k := k), Linear.smul_comp, E.overCell_map₂ η,
      Bicategory.LocallyLinear.whiskerLeft_smul (k := k), Linear.comp_smul]
    rfl

namespace HigherFusion

variable (k : Type w) [Field k]
  {B : Type u₁} [Bicategory.{w₁, v₁} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)]
  {B' : Type u₂} [Bicategory.{w₂, v₂} B'] [∀ a b : B', Preadditive (a ⟶ b)]
  [∀ a b : B', Linear k (a ⟶ b)]

/-- Monoidal equivalence of linear monoidal 2-categories is symmetric when whiskering in the
target is linear. -/
theorem areMonoidallyEquivalent_symm [LocallyLinear k B'] {MB : MonoidalBicategory B}
    {MB' : MonoidalBicategory B'} (h : AreMonoidallyEquivalent k MB MB') :
    AreMonoidallyEquivalent k MB' MB := by
  obtain ⟨H, hl, he⟩ := h
  have hb : H.toMonoidalHomomorphismData.toPseudofunctor.IsBiequivalence := he.isBiequivalence
  have := hb.2
  let G := SymBicatId.monoidalId MB'.tensorUnit
  obtain ⟨E⟩ := Pseudofunctor.nonempty_ends hb G.toPseudofunctor
  have hG : G.toPseudofunctor.IsBiequivalence :=
    ⟨fun c => ⟨c, ⟨Bicategory.Equivalence.id c⟩⟩,
      fun a b => inferInstanceAs (𝟭 (a ⟶ b)).IsEquivalence⟩
  have hid : G.toPseudofunctor.IsLinear k :=
    ⟨fun a b => inferInstanceAs (𝟭 (a ⟶ b)).Additive,
      fun a b => inferInstanceAs (Functor.Linear k (𝟭 (a ⟶ b)))⟩
  exact ⟨MonoidalHomomorphism.ofData (MonoidalHomomorphismData.liftData E)
      (MonoidalHomomorphismData.liftData_hta1 E (SymBicatId.monoidalId_hta1 MB') H.hta1)
      (MonoidalHomomorphismData.liftData_hta2 E (SymBicatId.monoidalId_hta2 MB') H.hta2),
    ⟨E.isLinear_lift k hl hid, (E.isBiequivalence_lift hG).isEquivalence⟩⟩

end HigherFusion

end
