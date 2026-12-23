/-
The sign of the middle 2-unitor of a monoidal 2-category with additive 2-morphisms.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory
import Canon.HigherFusion.FusionTwo.EndTensor
import Canon.Lemmas.HigherFusion.FusionTwo.EndMonoidal.Coherence

/-!
# Changing the sign of the middle 2-unitor

When whiskering and tensoring of 2-morphisms commute with opposites, the middle 2-unitor of a
monoidal 2-category may be replaced by its opposite: the triangle axioms on units hold again.
The operations of `End_C(M)` commute with opposites when `M` is linear.

## Main definitions

* `CategoryTheory.Bicategory.MonoidalBicategory.negMiddle`: the structure with the other sign.
* `HigherFusion.LinearModuleEnd.signedMiddle`: that structure where `End_C(M)` is linear, and the
  given one elsewhere, over the same tensor product and unit.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory.MonoidalBicategory

variable {B : Type u₂} [Bicategory.{w₂, v₂} B] [∀ a b : B, Preadditive (a ⟶ b)]

/-- The isomorphism with the opposite sign. -/
def negIso {a b : B} {f g : a ⟶ b} (e : f ≅ g) : f ≅ g where
  hom := -e.hom
  inv := -e.inv
  hom_inv_id := by simp
  inv_hom_id := by simp

/-- The structure whose middle 2-unitor has the opposite sign. -/
def negMiddle (MB : MonoidalBicategory B)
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
  pentagonator := MB.pentagonator
  associahedron := MB.associahedron
  tensorUnit := MB.tensorUnit
  twoUnitors :=
    { MB.twoUnitors with
      mu := fun X Y => negIso (MB.twoUnitors.mu X Y)
      mu_naturality := fun f g => by
        simp only [negIso, hl, hr, Preadditive.neg_comp, Preadditive.comp_neg,
          MB.twoUnitors.mu_naturality] }
  unitPrism₂ := fun A C D => by
    have h := MB.unitPrism₂ A C D
    simp [TwoUnitors.middleApp, TwoUnitors.leftApp, negIso, bicategoricalComp,
      TensorAssociator.tensorHomIso, hl, hr, ht₁] at h ⊢
    exact h
  unitPrism₃ := fun A C D => by
    have h := MB.unitPrism₃ A C D
    simp [TwoUnitors.middleApp, TwoUnitors.rightApp, negIso, bicategoricalComp,
      TensorAssociator.tensorHomIso, hl, hr, ht₂] at h ⊢
    exact h

end CategoryTheory.Bicategory.MonoidalBicategory

namespace HigherFusion.LinearModuleEnd

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [LocallyLinear k M]
  (A : ModuleTwoCategory MC M) [A.IsLinear k]

/-- The component of an opposite. -/
theorem app_neg {F G : LinearModuleEnd k A} {T T' : F ⟶ G} (Γ : T ⟶ T') (m : M) :
    (-Γ).hom.1.as.app m = -Γ.hom.1.as.app m := by
  show ((-1 : k) • Γ.hom.1.as.app m) = _
  exact neg_one_smul k _

/-- Left whiskering in `End_C(M)` commutes with opposites. -/
theorem whiskerLeft_neg {F G H : LinearModuleEnd k A} (f : F ⟶ G) {g h : G ⟶ H} (η : g ⟶ h) :
    f ◁ (-η) = -(f ◁ η) :=
  InducedBicategory.hom₂_ext (ModuleTwoFunctor.modification_ext fun m => by
    change f.hom.trans.app m ◁ (-η).hom.1.as.app m = (-(f ◁ η)).hom.1.as.app m
    rw [app_neg, app_neg, ← neg_one_smul k, LocallyLinear.whiskerLeft_smul, neg_one_smul]
    rfl)

/-- Right whiskering in `End_C(M)` commutes with opposites. -/
theorem neg_whiskerRight {F G H : LinearModuleEnd k A} {g h : F ⟶ G} (η : g ⟶ h) (f : G ⟶ H) :
    (-η) ▷ f = -(η ▷ f) :=
  InducedBicategory.hom₂_ext (ModuleTwoFunctor.modification_ext fun m => by
    change (-η).hom.1.as.app m ▷ f.hom.trans.app m = (-(η ▷ f)).hom.1.as.app m
    rw [app_neg, app_neg, ← neg_one_smul k, LocallyLinear.smul_whiskerRight, neg_one_smul]
    rfl)

/-- The tensor product of `End_C(M)` commutes with opposites of the first 2-morphism. -/
theorem tensor_map₂_neg_left {F F' G G' : LinearModuleEnd k A} {f g : F ⟶ F'} {p q : G ⟶ G'}
    (η : f ⟶ g) (θ : p ⟶ q) :
    (tensor k A).map₂ (f := f ×ₘ p) (g := g ×ₘ q) ((-η) ×ₘ θ) =
      -(tensor k A).map₂ (f := f ×ₘ p) (g := g ×ₘ q) (η ×ₘ θ) :=
  InducedBicategory.hom₂_ext (ModuleTwoFunctor.modification_ext fun m => by
    have := G.2.additive (F.1.obj m) (F'.1.obj m)
    have h : G.1.map₂ (-η.hom.1.as.app m) = -G.1.map₂ (η.hom.1.as.app m) :=
      (G.1.toPseudofunctor.mapFunctor _ _).map_neg
    rw [app_neg]
    let T := fun ζ : f.hom.trans.app m ⟶ g.hom.trans.app m =>
      (G.1.map₂ ζ ▷ p.hom.trans.app (F'.1.obj m) ≫
        G.1.map (g.hom.trans.app m) ◁ θ.hom.1.as.app (F'.1.obj m) :
        G.1.map (f.hom.trans.app m) ≫ p.hom.trans.app (F'.1.obj m) ⟶
          G.1.map (g.hom.trans.app m) ≫ q.hom.trans.app (F'.1.obj m))
    have hT : T (-η.hom.1.as.app m) = -T (η.hom.1.as.app m) := by
      simp only [T]
      rw [h, ← neg_one_smul k, LocallyLinear.smul_whiskerRight, neg_one_smul,
        Preadditive.neg_comp]
    show T ((-η).hom.1.as.app m) = -T (η.hom.1.as.app m)
    rw [app_neg]
    exact hT)

/-- The tensor product of `End_C(M)` commutes with opposites of the second 2-morphism. -/
theorem tensor_map₂_neg_right {F F' G G' : LinearModuleEnd k A} {f g : F ⟶ F'} {p q : G ⟶ G'}
    (η : f ⟶ g) (θ : p ⟶ q) :
    (tensor k A).map₂ (f := f ×ₘ p) (g := g ×ₘ q) (η ×ₘ (-θ)) =
      -(tensor k A).map₂ (f := f ×ₘ p) (g := g ×ₘ q) (η ×ₘ θ) :=
  InducedBicategory.hom₂_ext (ModuleTwoFunctor.modification_ext fun m => by
    rw [app_neg]
    let T := fun ζ : p.hom.trans.app (F'.1.obj m) ⟶ q.hom.trans.app (F'.1.obj m) =>
      (G.1.map₂ (η.hom.1.as.app m) ▷ p.hom.trans.app (F'.1.obj m) ≫
        G.1.map (g.hom.trans.app m) ◁ ζ :
        G.1.map (f.hom.trans.app m) ≫ p.hom.trans.app (F'.1.obj m) ⟶
          G.1.map (g.hom.trans.app m) ≫ q.hom.trans.app (F'.1.obj m))
    have hT : T (-θ.hom.1.as.app (F'.1.obj m)) = -T (θ.hom.1.as.app (F'.1.obj m)) := by
      simp only [T]
      rw [← neg_one_smul k, LocallyLinear.whiskerLeft_smul, neg_one_smul,
        Preadditive.comp_neg]
    show T ((-θ).hom.1.as.app (F'.1.obj m)) = -T (θ.hom.1.as.app (F'.1.obj m))
    rw [app_neg]
    exact hT)

end HigherFusion.LinearModuleEnd

namespace HigherFusion.LinearModuleEnd

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)

/-- The action on `M` is linear for some linear structure on `C`. -/
def HasLinearAction : Prop :=
  ∃ (_ : ∀ a b : C, Preadditive (a ⟶ b)) (_ : ∀ a b : C, Linear k (a ⟶ b))
    (_ : LocallyLinear k M), A.IsLinear k

/-- The other sign in the middle 2-unitor, from a linear action. -/
noncomputable def negatedMiddle (h : HasLinearAction k A)
    (MB : MonoidalBicategory (LinearModuleEnd k A)) (hT : MB.tensor = tensor k A) :
    MonoidalBicategory (LinearModuleEnd k A) :=
  letI := h.choose
  letI := h.choose_spec.choose
  haveI := h.choose_spec.choose_spec.choose
  haveI := h.choose_spec.choose_spec.choose_spec
  MB.negMiddle (whiskerLeft_neg k A) (neg_whiskerRight k A)
    (fun η θ => by
      obtain ⟨⟨T, a⟩, π, hπ, U, ν, h₂, h₃⟩ := MB
      subst hT
      exact tensor_map₂_neg_left k A η θ)
    (fun η θ => by
      obtain ⟨⟨T, a⟩, π, hπ, U, ν, h₂, h₃⟩ := MB
      subst hT
      exact tensor_map₂_neg_right k A η θ)

/-- The 2-unitors of a monoidal structure that satisfy both triangle axioms. -/
abbrev PrismUnitors (MB : MonoidalBicategory (LinearModuleEnd k A)) :=
  {ν : TwoUnitors MB.tensorUnit //
    ν.UnitPrism₂ MB.pentagonator ∧ ν.UnitPrism₃ MB.pentagonator}

open Classical in
/-- The 2-unitors with the other sign in the middle where the action is linear, the given ones
elsewhere. -/
noncomputable def signedUnitors (MB : MonoidalBicategory (LinearModuleEnd k A))
    (hT : MB.tensor = tensor k A) : PrismUnitors k A MB :=
  if h : HasLinearAction k A then
    ⟨(negatedMiddle k A h MB hT).twoUnitors, (negatedMiddle k A h MB hT).unitPrism₂,
      (negatedMiddle k A h MB hT).unitPrism₃⟩
  else ⟨MB.twoUnitors, MB.unitPrism₂, MB.unitPrism₃⟩

/-- A monoidal structure over composition, with the other sign in its middle 2-unitor where the
action is linear. -/
noncomputable def signedMiddle (MB : MonoidalBicategory (LinearModuleEnd k A))
    (hT : MB.tensor = tensor k A) : MonoidalBicategory (LinearModuleEnd k A) where
  toTensorAssociator := MB.toTensorAssociator
  pentagonator := MB.pentagonator
  associahedron := MB.associahedron
  tensorUnit := MB.tensorUnit
  twoUnitors := (signedUnitors k A MB hT).1
  unitPrism₂ := (signedUnitors k A MB hT).2.1
  unitPrism₃ := (signedUnitors k A MB hT).2.2

end HigherFusion.LinearModuleEnd
