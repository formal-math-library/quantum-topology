import Canon.Lemmas.HigherFusion.FusionTwo.EndMonoidal.SignChange

/-!
# Changing the sign of the pentagonator

When whiskering and tensoring of 2-morphisms commute with opposites, the pentagonator of a monoidal
2-category may be replaced by its opposite together with the two outer 2-unitors: each axiom then has
the same number of signs on both sides.

## Main definitions

* `FurtherTheory.negPentagonator`: the structure with the other sign.
* `FurtherTheory.signedPentagonator`: that structure where `End_C(M)` is linear, and the given one
  elsewhere, over the same tensor product and unit.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory MonoidalBicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherTheory

section General

variable {B : Type u₂} [Bicategory.{w₂, v₂} B] [∀ a b : B, Preadditive (a ⟶ b)]

/-- The structure whose pentagonator and outer 2-unitors have the opposite sign. -/
def negPentagonator (MB : MonoidalBicategory B)
    (hl : ∀ {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h), f ◁ (-η) = -(f ◁ η))
    (hr : ∀ {a b c : B} {g h : a ⟶ b} (η : g ⟶ h) (f : b ⟶ c), (-η) ▷ f = -(η ▷ f))
    (ht₁ : ∀ {a a' b b' : B} {f g : a ⟶ a'} {p q : b ⟶ b'} (η : f ⟶ g) (θ : p ⟶ q),
      MB.tensor.map₂ (f := f ×ₘ p) (g := g ×ₘ q) ((-η) ×ₘ θ) =
        -MB.tensor.map₂ (f := f ×ₘ p) (g := g ×ₘ q) (η ×ₘ θ))
    (ht₂ : ∀ {a a' b b' : B} {f g : a ⟶ a'} {p q : b ⟶ b'} (η : f ⟶ g) (θ : p ⟶ q),
      MB.tensor.map₂ (f := f ×ₘ p) (g := g ×ₘ q) (η ×ₘ (-θ)) =
        -MB.tensor.map₂ (f := f ×ₘ p) (g := g ×ₘ q) (η ×ₘ θ)) :
    MonoidalBicategory B where
  toTensorAssociator := MB.toTensorAssociator
  pentagonator :=
    { app := fun X Y Z W => negIso (MB.pentagonator.app X Y Z W)
      naturality := fun f g h k => by
        simp only [negIso, hl, hr, Preadditive.neg_comp, Preadditive.comp_neg,
          MB.pentagonator.naturality] }
  associahedron := fun X Y Z V W => by
    have h := MB.associahedron X Y Z V W
    simp [TensorAssociator.tensorIso3, negIso, bicategoricalComp,
      TensorAssociator.tensorHomIso, hl, hr, ht₁, ht₂] at h ⊢
    exact h
  tensorUnit := MB.tensorUnit
  twoUnitors :=
    { MB.twoUnitors with
      lambda := fun X Y => negIso (MB.twoUnitors.lambda X Y)
      lambda_naturality := fun f g => by
        simp only [negIso, hl, hr, Preadditive.neg_comp, Preadditive.comp_neg,
          MB.twoUnitors.lambda_naturality]
      rho := fun X Y => negIso (MB.twoUnitors.rho X Y)
      rho_naturality := fun f g => by
        simp only [negIso, hl, hr, Preadditive.neg_comp, Preadditive.comp_neg,
          MB.twoUnitors.rho_naturality] }
  unitPrism₂ := fun A C D => by
    have h := MB.unitPrism₂ A C D
    simp [TwoUnitors.middleApp, TwoUnitors.leftApp, negIso, bicategoricalComp,
      TensorAssociator.tensorHomIso, hl, hr, ht₂] at h ⊢
    exact h
  unitPrism₃ := fun A C D => by
    have h := MB.unitPrism₃ A C D
    simp [TwoUnitors.middleApp, TwoUnitors.rightApp, negIso, bicategoricalComp,
      TensorAssociator.tensorHomIso, hr, ht₁] at h ⊢
    exact h

end General

section End

open HigherFusion HigherFusion.LinearModuleEnd

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  (MB : MonoidalBicategory (LinearModuleEnd k A)) (hT : MB.tensor = tensor k A)

/-- The other sign in the pentagonator, from a linear action. -/
noncomputable def negatedPentagonator (h : HasLinearAction k A) :
    MonoidalBicategory (LinearModuleEnd k A) :=
  letI := h.choose
  letI := h.choose_spec.choose
  haveI := h.choose_spec.choose_spec.choose
  haveI := h.choose_spec.choose_spec.choose_spec
  negPentagonator MB (whiskerLeft_neg k A) (neg_whiskerRight k A)
    (fun η θ => by
      obtain ⟨⟨T, a⟩, π, hπ, U, ν, h₂, h₃⟩ := MB
      subst hT
      exact tensor_map₂_neg_left k A η θ)
    (fun η θ => by
      obtain ⟨⟨T, a⟩, π, hπ, U, ν, h₂, h₃⟩ := MB
      subst hT
      exact tensor_map₂_neg_right k A η θ)

/-- A pentagonator with 2-unitors that satisfy the axioms of a monoidal structure. -/
abbrev CoherentCells :=
  {c : Pentagonator MB.toTensorAssociator × TwoUnitors MB.tensorUnit //
    c.1.Associahedron ∧ c.2.UnitPrism₂ c.1 ∧ c.2.UnitPrism₃ c.1}

open Classical in
/-- The pentagonator and outer 2-unitors with the other sign where the action is linear, the given ones
elsewhere. -/
noncomputable def signedCells : CoherentCells k A MB :=
  if h : HasLinearAction k A then
    let N := negatedPentagonator k A MB hT h
    ⟨(N.pentagonator, N.twoUnitors), N.associahedron, N.unitPrism₂, N.unitPrism₃⟩
  else ⟨(MB.pentagonator, MB.twoUnitors), MB.associahedron, MB.unitPrism₂, MB.unitPrism₃⟩

/-- A monoidal structure over composition, with the other sign in its pentagonator and outer 2-unitors
where the action is linear. -/
noncomputable def signedPentagonator : MonoidalBicategory (LinearModuleEnd k A) where
  toTensorAssociator := MB.toTensorAssociator
  pentagonator := (signedCells k A MB hT).1.1
  associahedron := (signedCells k A MB hT).2.1
  tensorUnit := MB.tensorUnit
  twoUnitors := (signedCells k A MB hT).1.2
  unitPrism₂ := (signedCells k A MB hT).2.2.1
  unitPrism₃ := (signedCells k A MB hT).2.2.2

end End

end FurtherTheory
