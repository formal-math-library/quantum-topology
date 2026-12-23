/-
Functors into modules extended by zero.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Extension by zero

A functor into modules that is given on the objects with a property extends to all objects if the
others are zero.

* `FoamCat.ZeroExtension`: the values on the objects with the property.
* `FoamCat.ZeroExtension.functor`: the functor.
* `FoamCat.ZeroExtension.objEquiv`, `FoamCat.ZeroExtension.functor_map_apply`: its values.
-/

universe w v u

open CategoryTheory

noncomputable section

namespace FoamCat

variable {C : Type u} [Category.{v} C] [Preadditive C] {k : Type w} [CommRing k]

/-- A functor into modules given on the objects with the property `P`; the others are zero. -/
structure ZeroExtension (P : C → Prop) (k : Type w) [CommRing k] where
  /-- An object without the property is zero. -/
  isZero {X : C} (h : ¬P X) : Limits.IsZero X
  /-- The value at an object. -/
  obj (X : C) (h : P X) : ModuleCat.{w} k
  /-- The value at a morphism. -/
  map {X Y : C} (hX : P X) (hY : P Y) (f : X ⟶ Y) : obj X hX ⟶ obj Y hY
  /-- Identities give identities. -/
  map_id {X : C} (hX : P X) : map hX hX (𝟙 X) = 𝟙 _
  /-- Composites give composites. -/
  map_comp {X Y Z : C} (hX : P X) (hY : P Y) (hZ : P Z) (f : X ⟶ Y) (g : Y ⟶ Z) :
    map hX hZ (f ≫ g) = map hX hY f ≫ map hY hZ g
  /-- Sums give sums. -/
  map_add {X Y : C} (hX : P X) (hY : P Y) (f g : X ⟶ Y) :
    map hX hY (f + g) = map hX hY f + map hX hY g

namespace ZeroExtension

variable {P : C → Prop} (F : ZeroExtension P k) {X Y Z : C}

theorem map_zero (hX : P X) (hY : P Y) : F.map hX hY 0 = 0 := by
  simpa using F.map_add hX hY 0 0

open scoped Classical in
/-- The map on the families of values over the proofs of the property. -/
def piMap (f : X ⟶ Y) : (∀ h : PLift (P X), F.obj X h.down) →ₗ[k] ∀ h : PLift (P Y), F.obj Y h.down :=
  LinearMap.pi fun hY =>
    if hX : P X then (F.map hX hY.down f).hom ∘ₗ LinearMap.proj ⟨hX⟩ else 0

theorem piMap_apply (hX : P X) (hY : P Y) (f : X ⟶ Y) (q : ∀ h : PLift (P X), F.obj X h.down) :
    F.piMap f q ⟨hY⟩ = F.map hX hY f (q ⟨hX⟩) :=
  LinearMap.congr_fun (dif_pos hX) q

theorem piMap_eq_zero (hX : ¬P X) (f : X ⟶ Y) : F.piMap f = 0 :=
  LinearMap.ext fun q => funext fun _ => LinearMap.congr_fun (dif_neg hX) q

theorem piMap_add (f g : X ⟶ Y) : F.piMap (f + g) = F.piMap f + F.piMap g :=
  LinearMap.ext fun q => funext fun hY => by
    show F.piMap (f + g) q hY = F.piMap f q hY + F.piMap g q hY
    by_cases hX : P X
    · rw [F.piMap_apply hX hY.down, F.piMap_apply hX hY.down, F.piMap_apply hX hY.down, F.map_add]
      rfl
    · rw [F.piMap_eq_zero hX, F.piMap_eq_zero hX, F.piMap_eq_zero hX, LinearMap.zero_apply]
      exact (add_zero _).symm

theorem piMap_eq_smul (c : k) {f g : X ⟶ Y} (h : ∀ hX hY, F.map hX hY g = c • F.map hX hY f) :
    F.piMap g = c • F.piMap f :=
  LinearMap.ext fun q => funext fun hY => by
    show F.piMap g q hY = c • F.piMap f q hY
    by_cases hX : P X
    · rw [F.piMap_apply hX hY.down, F.piMap_apply hX hY.down, h]
      rfl
    · rw [F.piMap_eq_zero hX, F.piMap_eq_zero hX, LinearMap.zero_apply]
      exact (smul_zero c).symm

/-- **The extension by zero.** -/
def functor : C ⥤ ModuleCat.{w} k where
  obj X := ModuleCat.of k (∀ h : PLift (P X), F.obj X h.down)
  map f := ModuleCat.ofHom (F.piMap f)
  map_id X := ModuleCat.hom_ext <| LinearMap.ext fun q => funext fun hX => by
    rw [ModuleCat.hom_ofHom, F.piMap_apply hX.down hX.down, F.map_id]
    rfl
  map_comp {X Y Z} f g := ModuleCat.hom_ext <| LinearMap.ext fun q => funext fun hZ => by
    show F.piMap (f ≫ g) q hZ = F.piMap g (F.piMap f q) hZ
    by_cases hX : P X
    · rw [F.piMap_apply hX hZ.down]
      by_cases hY : P Y
      · rw [F.piMap_apply hY hZ.down, F.piMap_apply hX hY, F.map_comp hX hY hZ.down]
        rfl
      · rw [F.piMap_eq_zero hY, (F.isZero hY).eq_of_tgt f 0, Limits.zero_comp, F.map_zero]
        rfl
    · rw [F.piMap_eq_zero hX, F.piMap_eq_zero hX, LinearMap.zero_apply, LinearMap.zero_apply,
        _root_.map_zero]

instance : F.functor.Additive :=
  ⟨fun {_ _ f g} => ModuleCat.hom_ext (F.piMap_add f g)⟩

/-- The value at an object with the property. -/
def objEquiv (hX : P X) : F.functor.obj X ≃ₗ[k] F.obj X hX where
  toFun q := q ⟨hX⟩
  invFun q _ := q
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The value at a morphism between such objects. -/
theorem objEquiv_map (hX : P X) (hY : P Y) (f : X ⟶ Y) (q : F.functor.obj X) :
    F.objEquiv hY (F.functor.map f q) = F.map hX hY f (F.objEquiv hX q) :=
  F.piMap_apply hX hY f q

/-- If the values of one morphism are multiples of those of another, so is its extension. -/
theorem functor_map_eq_smul (c : k) {f g : X ⟶ Y}
    (h : ∀ hX hY, F.map hX hY g = c • F.map hX hY f) : F.functor.map g = c • F.functor.map f :=
  ModuleCat.hom_ext (F.piMap_eq_smul c h)

/-- If the value at an object is zero, so is the extension. -/
theorem isZero_functor_obj (h : ∀ hX, Subsingleton (F.obj X hX)) :
    Limits.IsZero (F.functor.obj X) :=
  have : Subsingleton (∀ h : PLift (P X), F.obj X h.down) :=
    ⟨fun _ _ => funext fun hX => (h hX.down).elim _ _⟩
  ModuleCat.isZero_of_subsingleton (ModuleCat.of k (∀ h : PLift (P X), F.obj X h.down))

end ZeroExtension

end FoamCat
