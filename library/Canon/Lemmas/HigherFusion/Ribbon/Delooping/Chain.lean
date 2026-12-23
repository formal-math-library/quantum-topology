import Mathlib.AlgebraicTopology.SimplexCategory.Defs
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Chains in a monoidal category

A chain of length `n` in a monoidal category `M` is a normal pseudofunctor from the ordinal `⦋n⦌`
to the delooping of `M`: an object over every interval `i ≤ j`, isomorphisms from the unit at
degenerate intervals and from the tensor product of two adjacent intervals to their union,
subject to associativity and unitality.  Chains restrict strictly along operators.  When `M` is
braided they are multiplied pointwise, so that they form a monoidal category again.

## Main definitions

* `HigherFusion.Chain M n`: the category of chains.
* `HigherFusion.Chain.restrict θ`: restriction along an operator.
* `HigherFusion.Chain.monoidalCategory`: the pointwise tensor product.
-/

universe v u

open CategoryTheory MonoidalCategory Simplicial

noncomputable section

namespace HigherFusion

variable (M : Type u) [Category.{v} M] [MonoidalCategory M]

/-- An object over every interval of the ordinal, multiplicative on adjacent intervals. -/
structure Chain (n : SimplexCategory) where
  /-- The object over an interval. -/
  obj : ∀ {i j : Fin (n.len + 1)}, i ≤ j → M
  /-- The unit at a degenerate interval. -/
  unit : ∀ i : Fin (n.len + 1), 𝟙_ M ≅ obj (le_refl i)
  /-- The product of adjacent intervals. -/
  mul : ∀ {i j k : Fin (n.len + 1)} (h : i ≤ j) (h' : j ≤ k),
    obj h ⊗ obj h' ≅ obj (h.trans h')
  /-- The products are associative. -/
  assoc : ∀ {i j k l : Fin (n.len + 1)} (h : i ≤ j) (h' : j ≤ k) (h'' : k ≤ l),
    ((mul h h').hom ▷ obj h'') ≫ (mul (h.trans h') h'').hom =
      (α_ (obj h) (obj h') (obj h'')).hom ≫ (obj h ◁ (mul h' h'').hom) ≫
        (mul h (h'.trans h'')).hom
  /-- The units are left units. -/
  left_unit : ∀ {i j : Fin (n.len + 1)} (h : i ≤ j),
    ((unit i).hom ▷ obj h) ≫ (mul le_rfl h).hom = (λ_ (obj h)).hom
  /-- The units are right units. -/
  right_unit : ∀ {i j : Fin (n.len + 1)} (h : i ≤ j),
    (obj h ◁ (unit j).hom) ≫ (mul h le_rfl).hom = (ρ_ (obj h)).hom

namespace Chain

variable {M} {n : SimplexCategory}

/-- A morphism of chains: a morphism over every interval, commuting with units and products. -/
@[ext]
structure Hom (X Y : Chain M n) where
  /-- The morphism over an interval. -/
  app : ∀ {i j : Fin (n.len + 1)} (h : i ≤ j), X.obj h ⟶ Y.obj h
  /-- It commutes with the units. -/
  unit_app : ∀ i, (X.unit i).hom ≫ app (le_refl i) = (Y.unit i).hom
  /-- It commutes with the products. -/
  mul_app : ∀ {i j k : Fin (n.len + 1)} (h : i ≤ j) (h' : j ≤ k),
    (X.mul h h').hom ≫ app (h.trans h') = (app h ⊗ₘ app h') ≫ (Y.mul h h').hom

/-- The category of chains. -/
instance category : Category (Chain M n) where
  Hom := Hom
  id X :=
    { app := fun _ => 𝟙 _
      unit_app := fun _ => Category.comp_id _
      mul_app := fun _ _ => by simp }
  comp f g :=
    { app := fun h => f.app h ≫ g.app h
      unit_app := fun i => by rw [← Category.assoc, f.unit_app, g.unit_app]
      mul_app := fun h h' => by
        rw [← Category.assoc, f.mul_app, Category.assoc, g.mul_app,
          tensorHom_comp_tensorHom_assoc] }
  id_comp f := Hom.ext (funext fun _ => funext fun _ => funext fun _ => Category.id_comp _)
  comp_id f := Hom.ext (funext fun _ => funext fun _ => funext fun _ => Category.comp_id _)
  assoc f g k :=
    Hom.ext (funext fun _ => funext fun _ => funext fun _ => Category.assoc _ _ _)

/-- Two morphisms of chains with the same components are equal. -/
@[ext]
theorem hom_ext {X Y : Chain M n} {f g : X ⟶ Y}
    (h : ∀ {i j : Fin (n.len + 1)} (h : i ≤ j), f.app h = g.app h) : f = g :=
  Hom.ext (funext fun _ => funext fun _ => funext fun h' => h h')

/-- The values of the identity of a chain are identities. -/
@[simp]
theorem id_app (X : Chain M n) {i j : Fin (n.len + 1)} (h : i ≤ j) :
    (𝟙 X : X ⟶ X).app h = 𝟙 (X.obj h) :=
  rfl

/-- The values of a composite of morphisms of chains are the composites of the values. -/
@[simp]
theorem comp_app {X Y Z : Chain M n} (f : X ⟶ Y) (g : Y ⟶ Z) {i j : Fin (n.len + 1)}
    (h : i ≤ j) : (f ≫ g).app h = f.app h ≫ g.app h :=
  rfl

/-- An isomorphism of chains from isomorphisms over the intervals. -/
@[simps]
def isoMk {X Y : Chain M n} (e : ∀ {i j : Fin (n.len + 1)} (h : i ≤ j), X.obj h ≅ Y.obj h)
    (hu : ∀ i, (X.unit i).hom ≫ (e (le_refl i)).hom = (Y.unit i).hom)
    (hm : ∀ {i j k : Fin (n.len + 1)} (h : i ≤ j) (h' : j ≤ k),
      (X.mul h h').hom ≫ (e (h.trans h')).hom = ((e h).hom ⊗ₘ (e h').hom) ≫ (Y.mul h h').hom) :
    X ≅ Y where
  hom := { app := fun h => (e h).hom, unit_app := hu, mul_app := hm }
  inv :=
    { app := fun h => (e h).inv
      unit_app := fun i => by rw [← hu i, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      mul_app := fun h h' => by
        rw [Iso.comp_inv_eq, Category.assoc, hm, tensorHom_comp_tensorHom_assoc]
        simp }
  hom_inv_id := hom_ext fun h => (e h).hom_inv_id
  inv_hom_id := hom_ext fun h => (e h).inv_hom_id

variable (M) in
/-- The morphism over one interval, as a functor. -/
@[simps]
def eval {i j : Fin (n.len + 1)} (h : i ≤ j) : Chain M n ⥤ M where
  obj X := X.obj h
  map f := f.app h

variable {m : SimplexCategory}

/-- Restriction of chains along an operator. -/
def restrict (θ : m ⟶ n) : Chain M n ⥤ Chain M m where
  obj X :=
    { obj := fun h => X.obj (θ.toOrderHom.monotone h)
      unit := fun i => X.unit (θ.toOrderHom i)
      mul := fun h h' => X.mul _ _
      assoc := fun _ _ _ => X.assoc _ _ _
      left_unit := fun _ => X.left_unit _
      right_unit := fun _ => X.right_unit _ }
  map f :=
    { app := fun h => f.app _
      unit_app := fun i => f.unit_app _
      mul_app := fun _ _ => f.mul_app _ _ }

section Braided

variable [BraidedCategory M]

/-- The exchange of the two middle factors, as an isomorphism. -/
def exchange (a b c d : M) : (a ⊗ b) ⊗ (c ⊗ d) ≅ (a ⊗ c) ⊗ (b ⊗ d) :=
  Functor.Monoidal.μIso (tensor M) (a, b) (c, d)

/-- The exchange is the middle interchange of the braiding. -/
@[simp]
theorem exchange_hom (a b c d : M) : (exchange a b c d).hom = tensorμ a b c d :=
  rfl

/-- The pointwise tensor product of two chains. -/
def tensorObj (X Y : Chain M n) : Chain M n where
  obj h := X.obj h ⊗ Y.obj h
  unit i := (λ_ (𝟙_ M)).symm ≪≫ (X.unit i ⊗ᵢ Y.unit i)
  mul h h' := exchange (X.obj h) (Y.obj h) (X.obj h') (Y.obj h') ≪≫
    (X.mul h h' ⊗ᵢ Y.mul h h')
  assoc {i j k l} h h' h'' := by
    have key := congrArg (fun φ => φ ≫ ((X.obj h ◁ (X.mul h' h'').hom) ≫
      (X.mul h (h'.trans h'')).hom ⊗ₘ (Y.obj h ◁ (Y.mul h' h'').hom) ≫
      (Y.mul h (h'.trans h'')).hom))
      (tensor_associativity (X.obj h) (Y.obj h) (X.obj h') (Y.obj h') (X.obj h'') (Y.obj h''))
    simp only [Category.assoc, tensorHom_comp_tensorHom] at key
    rw [← X.assoc, ← Y.assoc] at key
    simp only [Iso.trans_hom, exchange_hom,
      MonoidalCategory.tensorIso_hom, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
      Category.assoc]
    rw [tensorμ_natural_left_assoc, tensorHom_comp_tensorHom, key,
      tensorμ_natural_right_assoc, tensorHom_comp_tensorHom]
  left_unit {i j} h := by
    simp only [Iso.trans_hom, Iso.symm_hom, exchange_hom,
      MonoidalCategory.tensorIso_hom, comp_whiskerRight, Category.assoc]
    rw [tensor_left_unitality (X.obj h) (Y.obj h),
      tensorμ_natural_left_assoc, tensorHom_comp_tensorHom, X.left_unit, Y.left_unit]
  right_unit {i j} h := by
    simp only [Iso.trans_hom, Iso.symm_hom, exchange_hom,
      MonoidalCategory.tensorIso_hom, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [tensor_right_unitality (X.obj h) (Y.obj h),
      tensorμ_natural_right_assoc, tensorHom_comp_tensorHom, X.right_unit, Y.right_unit]

/-- The unit chain. -/
def tensorUnit : Chain M n where
  obj _ := 𝟙_ M
  unit _ := Iso.refl _
  mul _ _ := λ_ (𝟙_ M)
  assoc _ _ _ := by monoidal
  left_unit _ := by simp
  right_unit _ := by simp only [Iso.refl_hom]; monoidal

/-- The pointwise tensor product of two morphisms of chains. -/
def tensorHom {X X' Y Y' : Chain M n} (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorObj X Y ⟶ tensorObj X' Y' where
  app h := f.app h ⊗ₘ g.app h
  unit_app i := by
    simp [tensorObj, tensorHom_comp_tensorHom, f.unit_app, g.unit_app]
  mul_app h h' := by
    simp only [tensorObj, Iso.trans_hom, exchange_hom,
      MonoidalCategory.tensorIso_hom, Category.assoc, tensorHom_comp_tensorHom, f.mul_app,
      g.mul_app]
    rw [← tensorHom_comp_tensorHom, ← tensorμ_natural_assoc]

/-- Chains in a braided category form a monoidal category under the pointwise product. -/
instance monoidalCategory : MonoidalCategory (Chain M n) :=
  letI : MonoidalCategoryStruct (Chain M n) :=
    { tensorObj := tensorObj
      tensorUnit := tensorUnit
      tensorHom := tensorHom
      whiskerLeft := fun X {_ _} g => tensorHom (𝟙 X) g
      whiskerRight := fun f Y => tensorHom f (𝟙 Y)
      associator := fun X Y Z => isoMk (fun h => α_ (X.obj h) (Y.obj h) (Z.obj h))
        (fun i => by
          simp only [tensorObj, Iso.trans_hom, Iso.symm_hom, MonoidalCategory.tensorIso_hom]
          monoidal)
        (fun {i j k} h h' => by
          simp only [tensorObj, Iso.trans_hom, exchange_hom, MonoidalCategory.tensorIso_hom,
            Category.assoc]
          have e := congrArg
            (· ≫ ((X.mul h h').hom ⊗ₘ ((Y.mul h h').hom ⊗ₘ (Z.mul h h').hom)))
            (associator_monoidal (X.obj h) (Y.obj h) (Z.obj h) (X.obj h') (Y.obj h') (Z.obj h'))
          simp only [Category.assoc] at e
          rw [← associator_naturality, ← tensorHom_id, ← id_tensorHom,
            tensorHom_comp_tensorHom, tensorHom_comp_tensorHom_assoc] at e
          simpa only [Category.id_comp] using e)
      leftUnitor := fun X => isoMk (fun h => λ_ (X.obj h))
        (fun i => by simp [tensorObj, tensorUnit])
        (fun {i j k} h h' => by
          simp only [tensorObj, tensorUnit, Iso.trans_hom, exchange_hom,
            MonoidalCategory.tensorIso_hom, Category.assoc]
          rw [leftUnitor_monoidal, Category.assoc, Category.assoc, ← leftUnitor_naturality,
            ← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id,
            Category.id_comp])
      rightUnitor := fun X => isoMk (fun h => ρ_ (X.obj h))
        (fun i => by simp [tensorObj, tensorUnit, ← unitors_equal])
        (fun {i j k} h h' => by
          simp only [tensorObj, tensorUnit, Iso.trans_hom, exchange_hom,
            MonoidalCategory.tensorIso_hom, Category.assoc]
          rw [rightUnitor_monoidal, Category.assoc, Category.assoc, ← rightUnitor_naturality,
            ← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id,
            Category.id_comp]) }
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X Y => hom_ext fun h => id_tensorHom_id (X.obj h) (Y.obj h))
    (id_tensorHom := fun X _ _ f => rfl)
    (tensorHom_id := fun f Y => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => hom_ext fun h =>
      tensorHom_comp_tensorHom (f₁.app h) (f₂.app h) (g₁.app h) (g₂.app h))
    (associator_naturality := fun f₁ f₂ f₃ => hom_ext fun h =>
      associator_naturality (f₁.app h) (f₂.app h) (f₃.app h))
    (leftUnitor_naturality := fun f => hom_ext fun h => by
      change (𝟙 _ ⊗ₘ f.app h) ≫ (λ_ _).hom = (λ_ _).hom ≫ f.app h
      rw [id_tensorHom, leftUnitor_naturality])
    (rightUnitor_naturality := fun f => hom_ext fun h => by
      change (f.app h ⊗ₘ 𝟙 _) ≫ (ρ_ _).hom = (ρ_ _).hom ≫ f.app h
      rw [tensorHom_id, rightUnitor_naturality])
    (pentagon := fun W X Y Z => hom_ext fun h => by
      change ((α_ (W.obj h) _ _).hom ⊗ₘ 𝟙 (Z.obj h)) ≫ (α_ _ (X.obj h ⊗ Y.obj h) _).hom ≫
        (𝟙 (W.obj h) ⊗ₘ (α_ _ _ _).hom) = _
      rw [tensorHom_id, id_tensorHom]
      exact MonoidalCategory.pentagon (W.obj h) (X.obj h) (Y.obj h) (Z.obj h))
    (triangle := fun X Y => hom_ext fun h => by
      change (α_ (X.obj h) (𝟙_ M) (Y.obj h)).hom ≫ (𝟙 (X.obj h) ⊗ₘ (λ_ (Y.obj h)).hom) =
        (ρ_ (X.obj h)).hom ⊗ₘ 𝟙 (Y.obj h)
      rw [tensorHom_id, id_tensorHom]
      exact MonoidalCategory.triangle (X.obj h) (Y.obj h))

end Braided

end Chain

end HigherFusion
