/-
Formal linear combinations of the morphisms of a ribbon category form a ribbon category.
-/
import Canon.TensorCat.Ribbon
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The linear ribbon category of a ribbon category

Let `k` be a commutative ring and `C` a monoidal category.  The tensor product of morphisms of `C`
extends bilinearly to the category `Free k C` of formal linear combinations.  Braidings, right duals
and twists of `C` are braidings, right duals and twists of `Free k C`.

## Main definitions

* `FurtherNotions.LinearRibbon.monoidalCategory`: the tensor product of linear combinations.
* `FurtherNotions.LinearRibbon.braidedCategory`, `FurtherNotions.LinearRibbon.rightRigidCategory`: the
  braiding and the duals.
* `FurtherNotions.LinearRibbon.twist`: the twist.

## Main results

* `FurtherNotions.LinearRibbon.isRibbon_twist`: the twist of a ribbon category is a ribbon structure.
-/

universe w v u

noncomputable section

open CategoryTheory MonoidalCategory

namespace FurtherNotions.LinearRibbon

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C]

/-- An object of the category of linear combinations as an object of the given category. -/
abbrev un {k : Type w} {C : Type u} (X : Free k C) : C :=
  X

/-- A morphism as a linear combination. -/
def of {X Y : C} (f : X ⟶ Y) : Free.of k X ⟶ Free.of k Y :=
  (Free.embedding k C).map f

variable {k}

/-- Different morphisms are different linear combinations. -/
theorem of_injective [Nontrivial k] {X Y : C} {f g : X ⟶ Y} (h : of k f = of k g) : f = g :=
  Finsupp.single_left_injective one_ne_zero h

/-- The identity as a linear combination is the identity. -/
theorem of_id (X : C) : of k (𝟙 X) = 𝟙 (Free.of k X) :=
  (Free.embedding k C).map_id X

/-- A composition as a linear combination is the composition of the linear combinations. -/
theorem of_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : of k (f ≫ g) = of k f ≫ of k g :=
  (Free.embedding k C).map_comp f g

/-- What holds for zero, for sums and for the multiples of morphisms holds for all linear
combinations. -/
theorem hom_induction {X Y : C} {P : (Free.of k X ⟶ Free.of k Y) → Prop}
    (f : Free.of k X ⟶ Free.of k Y) (zero : P 0) (add : ∀ f g, P f → P g → P (f + g))
    (smul : ∀ (r : k) (f : X ⟶ Y), P (r • of k f)) : P f := by
  refine Finsupp.induction_linear f zero add fun f r => ?_
  have e : r • of k f = (Finsupp.single f r : Free.of k X ⟶ Free.of k Y) :=
    (Finsupp.smul_single r f (1 : k)).trans (by rw [smul_eq_mul, mul_one])
  exact e ▸ smul r f

/-- A map between sets of morphisms, extended to linear combinations. -/
def extend {X Y X' Y' : C} (φ : (X ⟶ Y) → (X' ⟶ Y')) :
    (Free.of k X ⟶ Free.of k Y) →ₗ[k] (Free.of k X' ⟶ Free.of k Y') :=
  Finsupp.lmapDomain k k φ

/-- The extended map has the given values on morphisms. -/
theorem extend_of {X Y X' Y' : C} (φ : (X ⟶ Y) → (X' ⟶ Y')) (f : X ⟶ Y) :
    extend φ (of k f) = of k (φ f) :=
  Finsupp.mapDomain_single

/-- If maps between sets of morphisms respect compositions, so do their extensions. -/
theorem extend_comp {X Y Z X' Y' Z' : C} (φ : (X ⟶ Y) → (X' ⟶ Y')) (ψ : (Y ⟶ Z) → (Y' ⟶ Z'))
    (χ : (X ⟶ Z) → (X' ⟶ Z')) (h : ∀ f g, χ (f ≫ g) = φ f ≫ ψ g) (f : Free.of k X ⟶ Free.of k Y)
    (g : Free.of k Y ⟶ Free.of k Z) : extend χ (f ≫ g) = extend φ f ≫ extend ψ g := by
  induction f using hom_induction with
  | zero => rw [Limits.zero_comp, map_zero, map_zero, Limits.zero_comp]
  | add f₁ f₂ h₁ h₂ => rw [Preadditive.add_comp, map_add, map_add, Preadditive.add_comp, h₁, h₂]
  | smul r f =>
    induction g using hom_induction with
    | zero => rw [Limits.comp_zero, map_zero, map_zero, Limits.comp_zero]
    | add g₁ g₂ h₁ h₂ => rw [Preadditive.comp_add, map_add, map_add, Preadditive.comp_add, h₁, h₂]
    | smul s g =>
      rw [Linear.smul_comp, Linear.comp_smul, map_smul, map_smul, map_smul, map_smul, ← of_comp,
        extend_of, extend_of, extend_of, h, of_comp, Linear.smul_comp, Linear.comp_smul]

/-- A square of maps between sets of morphisms which commutes extends to linear combinations. -/
theorem extend_exchange {X Y X' Y' P Q R S : C} (φ : (X ⟶ Y) → (P ⟶ Q)) (ψ : (X' ⟶ Y') → (Q ⟶ S))
    (φ' : (X ⟶ Y) → (R ⟶ S)) (ψ' : (X' ⟶ Y') → (P ⟶ R)) (h : ∀ f g, φ f ≫ ψ g = ψ' g ≫ φ' f)
    (f : Free.of k X ⟶ Free.of k Y) (g : Free.of k X' ⟶ Free.of k Y') :
    extend φ f ≫ extend ψ g = extend ψ' g ≫ extend φ' f := by
  induction f using hom_induction with
  | zero => rw [map_zero, map_zero, Limits.zero_comp, Limits.comp_zero]
  | add f₁ f₂ h₁ h₂ =>
    rw [map_add, map_add, Preadditive.add_comp, Preadditive.comp_add, h₁, h₂]
  | smul r f =>
    induction g using hom_induction with
    | zero => rw [map_zero, map_zero, Limits.zero_comp, Limits.comp_zero]
    | add g₁ g₂ h₁ h₂ =>
      rw [map_add, map_add, Preadditive.add_comp, Preadditive.comp_add, h₁, h₂]
    | smul s g =>
      rw [map_smul, map_smul, map_smul, map_smul, extend_of, extend_of, extend_of, extend_of,
        Linear.smul_comp, Linear.comp_smul, Linear.smul_comp, Linear.comp_smul, ← of_comp,
        ← of_comp, h, smul_comm]

/-- Composition of maps between sets of morphisms. -/
theorem extend_extend {X Y X' Y' X'' Y'' : C} (φ : (X ⟶ Y) → (X' ⟶ Y'))
    (ψ : (X' ⟶ Y') → (X'' ⟶ Y'')) (f : Free.of k X ⟶ Free.of k Y) :
    extend ψ (extend φ f) = extend (fun g => ψ (φ g)) f :=
  (Finsupp.mapDomain_comp (f := φ) (g := ψ) (v := f)).symm

/-- A natural family of morphisms is natural for linear combinations. -/
theorem extend_comp_of {X Y X' Y' X'' Y'' : C} (φ : (X ⟶ Y) → (X' ⟶ Y'))
    (ψ : (X ⟶ Y) → (X'' ⟶ Y'')) (a : Y' ⟶ Y'') (b : X' ⟶ X'') (h : ∀ f, φ f ≫ a = b ≫ ψ f)
    (f : Free.of k X ⟶ Free.of k Y) : extend φ f ≫ of k a = of k b ≫ extend ψ f := by
  induction f using hom_induction with
  | zero => rw [map_zero, map_zero, Limits.zero_comp, Limits.comp_zero]
  | add f₁ f₂ h₁ h₂ =>
    rw [map_add, map_add, Preadditive.add_comp, Preadditive.comp_add, h₁, h₂]
  | smul r f =>
    rw [map_smul, map_smul, extend_of, extend_of, Linear.smul_comp, Linear.comp_smul, ← of_comp,
      ← of_comp, h]

/-- The extension of the identity is the identity. -/
theorem extend_id {X Y : C} (f : Free.of k X ⟶ Free.of k Y) : extend (fun g => g) f = f :=
  Finsupp.mapDomain_id

variable [MonoidalCategory C]

variable (k C) in
/-- The tensor product of linear combinations, on objects and morphisms. -/
@[reducible] def monoidalStruct : MonoidalCategoryStruct (Free k C) where
  tensorObj X Y := Free.of k (un X ⊗ un Y)
  whiskerLeft X _ _ f := extend (fun g => un X ◁ g) f
  whiskerRight f Y := extend (fun g => g ▷ un Y) f
  tensorUnit := Free.of k (𝟙_ C)
  associator X Y Z :=
    (Free.embedding k C).mapIso (α_ (un X) (un Y) (un Z))
  leftUnitor X := (Free.embedding k C).mapIso (λ_ (un X))
  rightUnitor X := (Free.embedding k C).mapIso (ρ_ (un X))

/-- The tensor product of two linear combinations. -/
def tensor {X₁ Y₁ X₂ Y₂ : C} (f : Free.of k X₁ ⟶ Free.of k Y₁) (g : Free.of k X₂ ⟶ Free.of k Y₂) :
    Free.of k (X₁ ⊗ X₂) ⟶ Free.of k (Y₁ ⊗ Y₂) :=
  extend (fun h => h ▷ X₂) f ≫ extend (fun h => Y₁ ◁ h) g

/-- The tensor product of linear combinations respects compositions. -/
theorem tensor_comp {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : C} (f₁ : Free.of k X₁ ⟶ Free.of k Y₁)
    (f₂ : Free.of k X₂ ⟶ Free.of k Y₂) (g₁ : Free.of k Y₁ ⟶ Free.of k Z₁)
    (g₂ : Free.of k Y₂ ⟶ Free.of k Z₂) :
    tensor f₁ f₂ ≫ tensor g₁ g₂ = tensor (f₁ ≫ g₁) (f₂ ≫ g₂) := by
  simp only [tensor]
  rw [extend_comp _ _ _ fun f g => comp_whiskerRight f g X₂,
    extend_comp _ _ _ fun f g => MonoidalCategory.whiskerLeft_comp Z₁ f g, Category.assoc,
    Category.assoc, ← Category.assoc (extend _ f₂), ← Category.assoc (extend _ g₁),
    extend_exchange _ _ _ _ fun f g => whisker_exchange g f]

/-- The associator is natural for linear combinations. -/
theorem tensor_associator {X₁ Y₁ X₂ Y₂ X₃ Y₃ : C} (f₁ : Free.of k X₁ ⟶ Free.of k Y₁)
    (f₂ : Free.of k X₂ ⟶ Free.of k Y₂) (f₃ : Free.of k X₃ ⟶ Free.of k Y₃) :
    tensor (tensor f₁ f₂) f₃ ≫ of k (α_ Y₁ Y₂ Y₃).hom =
      of k (α_ X₁ X₂ X₃).hom ≫ tensor f₁ (tensor f₂ f₃) := by
  simp only [tensor]
  rw [extend_comp _ _ _ fun f g => comp_whiskerRight f g X₃,
    extend_comp _ _ _ fun f g => MonoidalCategory.whiskerLeft_comp Y₁ f g, extend_extend,
    extend_extend, extend_extend, extend_extend, Category.assoc, Category.assoc,
    extend_comp_of _ _ _ _ fun f => associator_naturality_right Y₁ Y₂ f,
    ← Category.assoc (extend _ f₂),
    extend_comp_of _ _ _ _ fun f => associator_naturality_middle Y₁ f X₃, Category.assoc,
    ← Category.assoc (extend _ f₁),
    extend_comp_of _ _ _ _ fun f => associator_naturality_left f X₂ X₃, Category.assoc]

/-- The tensor product of an object with an identity is an identity. -/
theorem whiskerLeft_id_of (X Y : C) : extend (fun h => X ◁ h) (𝟙 (Free.of k Y)) =
    𝟙 (Free.of k (X ⊗ Y)) := by
  rw [← of_id, ← of_id, extend_of, whiskerLeft_id]

/-- The tensor product of an identity with an object is an identity. -/
theorem id_of_whiskerRight (X Y : C) : extend (fun h => h ▷ Y) (𝟙 (Free.of k X)) =
    𝟙 (Free.of k (X ⊗ Y)) := by
  rw [← of_id, ← of_id, extend_of, id_whiskerRight]

/-- The tensor product of two identities is an identity. -/
theorem tensor_id (X Y : C) : tensor (𝟙 (Free.of k X)) (𝟙 (Free.of k Y)) =
    𝟙 (Free.of k (X ⊗ Y)) := by
  rw [tensor, id_of_whiskerRight, whiskerLeft_id_of, Category.comp_id]

/-- The left unitor is natural for linear combinations. -/
theorem leftUnitor_naturality_of {X Y : C} (f : Free.of k X ⟶ Free.of k Y) :
    extend (fun h => 𝟙_ C ◁ h) f ≫ of k (λ_ Y).hom = of k (λ_ X).hom ≫ f := by
  rw [extend_comp_of _ _ _ _ fun g => leftUnitor_naturality g, extend_id]

/-- The right unitor is natural for linear combinations. -/
theorem rightUnitor_naturality_of {X Y : C} (f : Free.of k X ⟶ Free.of k Y) :
    extend (fun h => h ▷ 𝟙_ C) f ≫ of k (ρ_ Y).hom = of k (ρ_ X).hom ≫ f := by
  rw [extend_comp_of _ _ _ _ fun g => rightUnitor_naturality g, extend_id]

/-- The pentagon commutes for linear combinations. -/
theorem pentagon_of (W X Y Z : C) : extend (fun h => h ▷ Z) (of k (α_ W X Y).hom) ≫
    of k (α_ W (X ⊗ Y) Z).hom ≫ extend (fun h => W ◁ h) (of k (α_ X Y Z).hom) =
      of k (α_ (W ⊗ X) Y Z).hom ≫ of k (α_ W X (Y ⊗ Z)).hom := by
  rw [extend_of, extend_of, ← of_comp, ← of_comp, ← of_comp, pentagon]

/-- The triangle of the unitors commutes for linear combinations. -/
theorem triangle_of (X Y : C) : of k (α_ X (𝟙_ C) Y).hom ≫
    extend (fun h => X ◁ h) (of k (λ_ Y).hom) = extend (fun h => h ▷ Y) (of k (ρ_ X).hom) := by
  rw [extend_of, extend_of, ← of_comp, triangle]

variable (k C) in
/-- The monoidal category of linear combinations of the morphisms of a monoidal category. -/
@[reducible] def monoidalCategory : MonoidalCategory (Free k C) where
  toMonoidalCategoryStruct := monoidalStruct k C
  tensorHom_def _ _ := rfl
  id_tensorHom_id X₁ X₂ := tensor_id (C := C) X₁ X₂
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := tensor_comp (C := C) f₁ f₂ g₁ g₂
  whiskerLeft_id X Y := whiskerLeft_id_of (C := C) X Y
  id_whiskerRight X Y := id_of_whiskerRight (C := C) X Y
  associator_naturality f₁ f₂ f₃ := tensor_associator (C := C) f₁ f₂ f₃
  leftUnitor_naturality f := leftUnitor_naturality_of (C := C) f
  rightUnitor_naturality f := rightUnitor_naturality_of (C := C) f
  pentagon W X Y Z := pentagon_of (C := C) W X Y Z
  triangle X Y := triangle_of (C := C) X Y

attribute [local instance] monoidalCategory

/-- The tensor product of linear combinations is additive in each factor. -/
theorem monoidalPreadditive : MonoidalPreadditive (Free k C) where
  whiskerLeft_zero := map_zero (extend (k := k) (C := C) _)
  zero_whiskerRight := map_zero (extend (k := k) (C := C) _)
  whiskerLeft_add := map_add (extend (k := k) (C := C) _)
  add_whiskerRight := map_add (extend (k := k) (C := C) _)

attribute [local instance] monoidalPreadditive

/-- The tensor product of linear combinations is linear in each factor. -/
theorem monoidalLinear : MonoidalLinear k (Free k C) where
  whiskerLeft_smul _ _ _ := map_smul (extend (k := k) (C := C) _)
  smul_whiskerRight r _ _ f _ := map_smul (extend (k := k) (C := C) _) r f

/-- On morphisms the tensor product with an object on the left is the given one. -/
theorem whiskerLeft_of (X : C) {Y Z : C} (f : Y ⟶ Z) :
    Free.of k X ◁ of k f = of k (X ◁ f) :=
  extend_of _ f

/-- On morphisms the tensor product with an object on the right is the given one. -/
theorem of_whiskerRight {Y Z : C} (f : Y ⟶ Z) (X : C) :
    of k f ▷ Free.of k X = of k (f ▷ X) :=
  extend_of _ f

section Braided

variable [BraidedCategory C]

/-- The first hexagon commutes for linear combinations. -/
theorem hexagon_forward_of (X Y Z : C) : of k (α_ X Y Z).hom ≫ of k (β_ X (Y ⊗ Z)).hom ≫
    of k (α_ Y Z X).hom = extend (fun h => h ▷ Z) (of k (β_ X Y).hom) ≫ of k (α_ Y X Z).hom ≫
      extend (fun h => Y ◁ h) (of k (β_ X Z).hom) := by
  rw [extend_of, extend_of, ← of_comp, ← of_comp, ← of_comp, ← of_comp,
    BraidedCategory.hexagon_forward]

/-- The second hexagon commutes for linear combinations. -/
theorem hexagon_reverse_of (X Y Z : C) : of k (α_ X Y Z).inv ≫ of k (β_ (X ⊗ Y) Z).hom ≫
    of k (α_ Z X Y).inv = extend (fun h => X ◁ h) (of k (β_ Y Z).hom) ≫ of k (α_ X Z Y).inv ≫
      extend (fun h => h ▷ Y) (of k (β_ X Z).hom) := by
  rw [extend_of, extend_of, ← of_comp, ← of_comp, ← of_comp, ← of_comp,
    BraidedCategory.hexagon_reverse]

variable (k C) in
/-- The braiding of linear combinations. -/
@[reducible] def braidedCategory : BraidedCategory (Free k C) where
  braiding X Y := (Free.embedding k C).mapIso (β_ (un X) (un Y))
  braiding_naturality_right X _ _ f := extend_comp_of (C := C) _ _ _ _
    (fun g => BraidedCategory.braiding_naturality_right (un X) g) f
  braiding_naturality_left f Z := extend_comp_of (C := C) _ _ _ _
    (fun g => BraidedCategory.braiding_naturality_left g (un Z)) f
  hexagon_forward X Y Z := hexagon_forward_of (C := C) X Y Z
  hexagon_reverse X Y Z := hexagon_reverse_of (C := C) X Y Z

end Braided

section Duals

/-- The first zigzag of a pairing is an identity for linear combinations. -/
theorem zigzag_left_of (X Y : C) [ExactPairing X Y] :
    extend (fun h => Y ◁ h) (of k (η_ X Y)) ≫ of k (α_ Y X Y).inv ≫
      extend (fun h => h ▷ Y) (of k (ε_ X Y)) = of k (ρ_ Y).hom ≫ of k (λ_ Y).inv := by
  rw [extend_of, extend_of, ← of_comp, ← of_comp, ← of_comp,
    ExactPairing.coevaluation_evaluation]

/-- The second zigzag of a pairing is an identity for linear combinations. -/
theorem zigzag_right_of (X Y : C) [ExactPairing X Y] :
    extend (fun h => h ▷ X) (of k (η_ X Y)) ≫ of k (α_ X Y X).hom ≫
      extend (fun h => X ◁ h) (of k (ε_ X Y)) = of k (λ_ X).hom ≫ of k (ρ_ X).inv := by
  rw [extend_of, extend_of, ← of_comp, ← of_comp, ← of_comp,
    ExactPairing.evaluation_coevaluation]

variable (k) in
/-- A pairing of two objects pairs them in the category of linear combinations. -/
@[reducible] def exactPairing (X Y : C) [ExactPairing X Y] :
    ExactPairing (Free.of k X) (Free.of k Y) where
  coevaluation' := of k (η_ X Y)
  evaluation' := of k (ε_ X Y)
  coevaluation_evaluation' := zigzag_left_of X Y
  evaluation_coevaluation' := zigzag_right_of X Y

variable (k C) in
/-- The duals of a monoidal category are duals for linear combinations. -/
@[reducible] def rightRigidCategory [RightRigidCategory C] : RightRigidCategory (Free k C) where
  rightDual X :=
    { rightDual := Free.of k (un X)ᘁ
      exact := exactPairing k (un X) (un X)ᘁ }

attribute [local instance] rightRigidCategory

/-- On morphisms the transpose is the given one. -/
theorem rightAdjointMate_of [RightRigidCategory C] {X Y : C} (f : X ⟶ Y) :
    rightAdjointMate (X := Free.of k X) (Y := Free.of k Y) (of k f) =
      of k (rightAdjointMate f) := by
  refine Eq.trans (b := of k (ρ_ Yᘁ).inv ≫ extend (fun h => Yᘁ ◁ h) (of k (η_ X Xᘁ)) ≫
    extend (fun h => Yᘁ ◁ h) (extend (fun h => h ▷ Xᘁ) (of k f)) ≫ of k (α_ Yᘁ Y Xᘁ).inv ≫
      extend (fun h => h ▷ Xᘁ) (of k (ε_ Y Yᘁ)) ≫ of k (λ_ Xᘁ).hom) rfl ?_
  simp only [extend_of, ← of_comp]
  rfl

end Duals

section Twist

attribute [local instance] braidedCategory rightRigidCategory

omit [MonoidalCategory C] in
/-- An automorphism of the identity functor is natural for linear combinations. -/
theorem twist_naturality_of (θ : 𝟭 C ≅ 𝟭 C) {X Y : C} (f : Free.of k X ⟶ Free.of k Y) :
    f ≫ of k (θ.hom.app Y) = of k (θ.hom.app X) ≫ f := by
  have h := extend_comp_of (k := k) (fun g : X ⟶ Y => g) (fun g => g) (θ.hom.app Y) (θ.hom.app X)
    (fun g => θ.hom.naturality g) f
  rwa [extend_id] at h

variable (k) in
/-- An automorphism of the identity functor, on linear combinations. -/
def twist (θ : 𝟭 C ≅ 𝟭 C) : 𝟭 (Free k C) ≅ 𝟭 (Free k C) :=
  NatIso.ofComponents (fun X => (Free.embedding k C).mapIso (θ.app (un X)))
    (twist_naturality_of (C := C) θ)

variable [BraidedCategory C]

/-- A twist of a braided category is a twist for linear combinations. -/
theorem isTwist_twist {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsTwist θ) :
    TensorCat.IsTwist (twist k θ) := fun X Y => by
  refine Eq.trans (b := of k (β_ (un X) (un Y)).hom ≫ of k (β_ (un Y) (un X)).hom ≫
    tensor (of k (θ.hom.app (un X))) (of k (θ.hom.app (un Y)))) ?_ rfl
  rw [tensor, extend_of, extend_of, ← of_comp, ← tensorHom_def, ← of_comp, ← of_comp, ← hθ]
  rfl

/-- A ribbon structure is a ribbon structure for linear combinations. -/
theorem isRibbon_twist [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) :
    TensorCat.IsRibbon (twist k θ) :=
  ⟨isTwist_twist hθ.1, fun X => (rightAdjointMate_of (C := C) _).trans
    (congrArg (of k) (hθ.2 (un X)))⟩

end Twist

end FurtherNotions.LinearRibbon
