/-
Transformations from the identity functor of the category of vector spaces.
-/
import Canon.PrTensor.FramedFieldTheory

/-!
# Transformations from the identity functor of the vector spaces

A linear functor `G` from vector spaces to vector spaces is compared with the identity functor by
the vectors of `G(k)`: a vector `v` gives the transformation that sends `x` in `V` to the image of
`v` under `G` of the map `k ⟶ V` with `1 ↦ x`.  For a bimodule functor `G` this is a bimodule
transformation, as the compatibility with an action needs to be checked at the unit only.

## Main results

* `FurtherNotions.leftLineator_comp_app`, `FurtherNotions.rightLineator_comp_app`: compatibility with a left
  or right action.
* `FurtherNotions.exists_app_eq`: the bimodule transformation with a given vector.
-/

universe u

open CategoryTheory MonoidalCategory PrTensor
open BrTensPresentation.IsScalarValue (unitBimod)
open scoped MonoidalLeftAction MonoidalRightAction TensorProduct

noncomputable section

namespace FurtherNotions

section Action

open Functor.OplaxLeftLinear Functor.OplaxRightLinear

variable {C M N : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Category* N]

/-- A transformation of functors that commute with a left action commutes with it at `c` when the
points of `c` detect the morphisms out of the value there. -/
theorem leftLineator_comp_app [MonoidalLeftAction C M] [MonoidalLeftAction C N] (F G : M ⥤ N)
    [F.LeftLinear C] [G.LeftLinear C] (t : F ⟶ G) {c : C} {m : M}
    (h : ∀ {Z : N} {f g : F.obj (c ⊙ₗ m) ⟶ Z},
      (∀ s : 𝟙_ C ⟶ c, F.map (s ⊵ₗ m) ≫ f = F.map (s ⊵ₗ m) ≫ g) → f = g) :
    δₗ F c m ≫ c ⊴ₗ t.app m = t.app (c ⊙ₗ m) ≫ δₗ G c m := by
  have e (H : M ⥤ N) [H.LeftLinear C] : δₗ H (𝟙_ C) m =
      H.map (λₗ m).hom ≫ (λₗ (H.obj m)).inv := by
    rw [Iso.eq_comp_inv, δₗ_unitality_hom]
  refine h fun s => ?_
  rw [δₗ_naturality_left_assoc, t.naturality_assoc, δₗ_naturality_left,
    ← MonoidalLeftAction.action_exchange, e, e, Category.assoc, Category.assoc,
    ← t.naturality_assoc, MonoidalLeftAction.actionUnitIso_inv_naturality_assoc]

/-- The same for a right action. -/
theorem rightLineator_comp_app [MonoidalRightAction C M] [MonoidalRightAction C N] (F G : M ⥤ N)
    [F.RightLinear C] [G.RightLinear C] (t : F ⟶ G) {c : C} {m : M}
    (h : ∀ {Z : N} {f g : F.obj (m ⊙ᵣ c) ⟶ Z},
      (∀ s : 𝟙_ C ⟶ c, F.map (m ⊴ᵣ s) ≫ f = F.map (m ⊴ᵣ s) ≫ g) → f = g) :
    δᵣ F m c ≫ t.app m ⊵ᵣ c = t.app (m ⊙ᵣ c) ≫ δᵣ G m c := by
  have e (H : M ⥤ N) [H.RightLinear C] : δᵣ H m (𝟙_ C) =
      H.map (ρᵣ m).hom ≫ (ρᵣ (H.obj m)).inv := by
    rw [Iso.eq_comp_inv, δᵣ_unitality_hom]
  refine h fun s => ?_
  rw [δᵣ_naturality_right_assoc, t.naturality_assoc, δᵣ_naturality_right,
    MonoidalRightAction.action_exchange, e, e, Category.assoc, Category.assoc,
    ← t.naturality_assoc, MonoidalRightAction.actionUnitIso_inv_naturality_assoc]

end Action

variable {k : Type u} [Field k]

/-- The linear map from the field that sends `1` to a given vector. -/
abbrev pointHom {V : ModuleCat.{u} k} (x : V) : ModuleCat.of k k ⟶ V :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton k V x)

/-- The transformation from the identity functor that a vector of the value at the field gives. -/
def ofVector (G : ModuleCat.{u} k ⥤ ModuleCat.{u} k) [G.Additive] [G.Linear k]
    (v : G.obj (ModuleCat.of k k)) : 𝟭 (ModuleCat.{u} k) ⟶ G where
  app V := ModuleCat.ofHom
    { toFun x := (G.map (pointHom x)).hom v
      map_add' x y := by
        rw [pointHom, LinearMap.toSpanSingleton_add, ModuleCat.ofHom_add, G.map_add]
        rfl
      map_smul' c x := by
        rw [pointHom, LinearMap.toSpanSingleton_smul]
        exact congrArg (fun t => t.hom v) (G.map_smul c (pointHom x)) }
  naturality V W g := by
    ext x
    have : pointHom (g.hom x) = pointHom x ≫ g := by
      ext
      simp [pointHom]
    exact congrArg (fun t => t.hom v) ((congrArg G.map this).trans (G.map_comp _ _))

/-- Its value at the field sends `1` to the vector. -/
theorem ofVector_app (G : ModuleCat.{u} k ⥤ ModuleCat.{u} k) [G.Additive] [G.Linear k]
    (f : ModuleCat.of k k ⟶ G.obj (ModuleCat.of k k)) :
    (ofVector G (f.hom 1)).app (ModuleCat.of k k) = f := by
  ext
  have : pointHom (1 : k) = 𝟙 (ModuleCat.of k k) := by
    ext
    simp [pointHom]
  exact congrArg (fun t => t.hom (f.hom 1)) ((congrArg G.map this).trans (G.map_id _))

/-- Every linear map from the field to the value at the field of a bimodule endofunctor of the
vector spaces is the value there of a bimodule transformation from the identity. -/
theorem exists_app_eq (g : unitBimod k ⟶ unitBimod k)
    (f : ModuleCat.of k k ⟶ BrTensPresentation.unitValue g) :
    ∃ η : 𝟙 (unitBimod k) ⟶ g, η.1.app (ModuleCat.of k k) = f := by
  let G : ModuleCat.{u} k ⥤ ModuleCat.{u} k := g.toHom.toBimoduleFunctor.toFunctor
  have : G.Additive := g.toHom.toBimoduleFunctor.isRightExactLinear.1
  have : G.Linear k := g.toHom.toBimoduleFunctor.isRightExactLinear.2.1
  have h₁ {V W X : ModuleCat.{u} k} {a b : V ⊗ W ⟶ X}
      (h : ∀ s : 𝟙_ (ModuleCat.{u} k) ⟶ V, s ▷ W ≫ a = s ▷ W ≫ b) : a = b := by
    refine ModuleCat.MonoidalCategory.tensor_ext fun x y => ?_
    have := congrArg (fun t => t.hom ((1 : k) ⊗ₜ[k] y)) (h (pointHom x))
    change a.hom (((1 : k) • x) ⊗ₜ y) = b.hom (((1 : k) • x) ⊗ₜ y) at this
    rwa [one_smul] at this
  have h₂ {V W X : ModuleCat.{u} k} {a b : V ⊗ W ⟶ X}
      (h : ∀ s : 𝟙_ (ModuleCat.{u} k) ⟶ W, V ◁ s ≫ a = V ◁ s ≫ b) : a = b := by
    refine ModuleCat.MonoidalCategory.tensor_ext fun x y => ?_
    have := congrArg (fun t => t.hom (x ⊗ₜ[k] (1 : k))) (h (pointHom y))
    change a.hom (x ⊗ₜ ((1 : k) • y)) = b.hom (x ⊗ₜ ((1 : k) • y)) at this
    rwa [one_smul] at this
  exact ⟨⟨ofVector G (f.hom 1), fun c m => leftLineator_comp_app _ _ _ h₁,
    fun m d => rightLineator_comp_app _ _ _ h₂⟩, ofVector_app G f⟩

end FurtherNotions
