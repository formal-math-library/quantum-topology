/-
Retraction generators from module functors with a trace.
-/
import Canon.Lemmas.TensorCat.ModuleAdjoint.RightAdjointLeft
import Canon.Lemmas.TensorCat.MoritaCentre.RetractGenerator

/-!
# Retraction generators from module functors with a trace

Let `F : M ⥤ C` be a module functor from a module category to `C` with a right adjoint `G`. As `G`
is a module functor, `G x` is the free object `x ⊙ₗ G 𝟙`. A trace of `F` sends morphisms `F m ⟶ F n`
to morphisms `m ⟶ n`, naturally, compatibly with the action and with `𝟙` going to `𝟙`. The unit of
the adjunction and the trace of the counit then make `G 𝟙` a retraction generator of `M`.

* `FurtherTheory.PicardClosure.freeIso`: the isomorphism `x ⊙ₗ G 𝟙 ≅ G x`.
* `FurtherTheory.PicardClosure.retractGeneratorOfTrace`: the retraction generator.
-/

noncomputable section

namespace FurtherTheory.PicardClosure

open TensorCat CategoryTheory MonoidalCategory MonoidalLeftAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

universe w v₁ u₁ v₂ u₂

section Free

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RigidCategory C] {M : Type u₂}
  [Category.{v₂} M] [MonoidalLeftAction C M] {F : M ⥤ C} [F.LeftLinear C] {G : C ⥤ M} (adj : F ⊣ G)

/-- The value at `x` of the right adjoint of a module functor to `C` is a free object. -/
def freeIso (x : C) : x ⊙ₗ G.obj (𝟙_ C) ≅ G.obj x :=
  haveI := isIso_rightAdjointμₗ adj x (xᘁ) (𝟙_ C)
  asIso (rightAdjointμₗ adj x (𝟙_ C)) ≪≫ G.mapIso (ρ_ x)

/-- The isomorphism, unfolded. -/
theorem freeIso_hom (x : C) :
    (freeIso adj x).hom = rightAdjointμₗ adj x (𝟙_ C) ≫ G.map (ρ_ x).hom := rfl

/-- The isomorphism is natural. -/
theorem freeIso_naturality {x y : C} (f : x ⟶ y) :
    f ⊵ₗ G.obj (𝟙_ C) ≫ (freeIso adj y).hom = (freeIso adj x).hom ≫ G.map f := by
  rw [freeIso_hom, freeIso_hom, reassoc_of% rightAdjointμₗ_naturality_left adj f (𝟙_ C),
    Category.assoc, ← G.map_comp, ← G.map_comp]
  congr 2
  exact rightUnitor_naturality f

/-- The isomorphism is compatible with the action. -/
@[reassoc]
theorem freeIso_tensor (c x : C) :
    (αₗ c x (G.obj (𝟙_ C))).inv ≫ (freeIso adj (c ⊗ x)).hom =
      c ⊴ₗ (freeIso adj x).hom ≫ rightAdjointμₗ adj c x := by
  have h1 := rightAdjointμₗ_associativity adj c x (𝟙_ C)
  have h2 := rightAdjointμₗ_naturality_right adj c (ρ_ x).hom
  have h3 : (ρ_ (c ⊗ x)).hom = (αₗ c x (𝟙_ C)).hom ≫ c ⊴ₗ (ρ_ x).hom := by
    change _ = (α_ c x (𝟙_ C)).hom ≫ c ◁ (ρ_ x).hom
    simp
  rw [Iso.inv_comp_eq, freeIso_hom, freeIso_hom, h3, G.map_comp, reassoc_of% h1,
    actionHomRight_comp, Category.assoc]
  congr 2
  exact h2.symm

/-- The unit of the adjunction, as a morphism to a free object. -/
def freeUnit (m : M) : m ⟶ F.obj m ⊙ₗ G.obj (𝟙_ C) := adj.unit.app m ≫ (freeIso adj (F.obj m)).inv

/-- The counit of the adjunction at a free object. -/
def freeCounit (x : C) : F.obj (x ⊙ₗ G.obj (𝟙_ C)) ⟶ x :=
  F.map (freeIso adj x).hom ≫ adj.counit.app x

/-- The triangle identity. -/
theorem map_freeUnit_comp_freeCounit (m : M) :
    F.map (freeUnit adj m) ≫ freeCounit adj (F.obj m) = 𝟙 _ := by
  rw [freeUnit, freeCounit, ← F.map_comp_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact adj.left_triangle_components m

/-- The unit is natural. -/
theorem freeUnit_naturality {m n : M} (f : m ⟶ n) :
    f ≫ freeUnit adj n = freeUnit adj m ≫ F.map f ⊵ₗ G.obj (𝟙_ C) := by
  have h := adj.unit.naturality f
  dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at h
  rw [freeUnit, freeUnit, reassoc_of% h, Category.assoc, ← cancel_mono (freeIso adj (F.obj n)).hom]
  simp [freeIso_naturality]

/-- The counit is natural. -/
theorem freeCounit_naturality {x y : C} (f : x ⟶ y) :
    F.map (f ⊵ₗ G.obj (𝟙_ C)) ≫ freeCounit adj y = freeCounit adj x ≫ f := by
  rw [freeCounit, freeCounit, ← F.map_comp_assoc, freeIso_naturality, F.map_comp, Category.assoc,
    Category.assoc, adj.counit_naturality]

/-- The unit is compatible with the action. -/
theorem freeUnit_action (c : C) (m : M) :
    c ⊴ₗ freeUnit adj m ≫ (αₗ c (F.obj m) (G.obj (𝟙_ C))).inv ≫ μₗ F c m ⊵ₗ G.obj (𝟙_ C) =
      freeUnit adj (c ⊙ₗ m) := by
  have h := unit_comp_map_δₗ adj c m
  rw [← cancel_mono (freeIso adj (F.obj (c ⊙ₗ m))).hom]
  simp only [Category.assoc, freeUnit, Iso.inv_hom_id, Category.comp_id]
  rw [freeIso_naturality]
  refine (congrArg (_ ≫ ·) (freeIso_tensor_assoc adj c (F.obj m) (G.map (μₗ F c m)))).trans ?_
  rw [← actionHomRight_comp_assoc, Category.assoc, Iso.inv_hom_id]
  refine (congrArg (c ⊴ₗ · ≫ _) (Category.comp_id _)).trans ?_
  rw [← reassoc_of% h, ← G.map_comp, δₗ_comp_μₗ, G.map_id]
  exact Category.comp_id _

/-- The counit is compatible with the action. -/
theorem freeCounit_action (c x : C) :
    F.map (αₗ c x (G.obj (𝟙_ C))).inv ≫ freeCounit adj (c ⊗ x) =
      δₗ F c (x ⊙ₗ G.obj (𝟙_ C)) ≫ c ⊴ₗ freeCounit adj x := by
  rw [freeCounit, freeCounit, ← F.map_comp_assoc, freeIso_tensor, F.map_comp, Category.assoc]
  refine (congrArg (F.map _ ≫ ·) (map_rightAdjointμₗ_comp_counit adj c x)).trans ?_
  rw [actionHomRight_comp]
  exact δₗ_naturality_right_assoc F c (freeIso adj x).hom _

end Free

/-- The retraction generator of a module functor to `C` with a right adjoint and a trace. -/
def retractGeneratorOfTrace (k : Type w) [Semiring k] {C : Type u₁} [Category.{v₁} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [RigidCategory C] {M : Type u₂}
    [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M] {F : M ⥤ C}
    [F.LeftLinear C] [F.Additive] [F.Linear k] {G : C ⥤ M} (adj : F ⊣ G)
    (τ : ∀ {m n : M}, (F.obj m ⟶ F.obj n) → (m ⟶ n)) (hid : ∀ m : M, τ (𝟙 (F.obj m)) = 𝟙 m)
    (hl : ∀ {m m' n : M} (f : m ⟶ m') (φ : F.obj m' ⟶ F.obj n), τ (F.map f ≫ φ) = f ≫ τ φ)
    (hr : ∀ {m n n' : M} (φ : F.obj m ⟶ F.obj n) (f : n ⟶ n'), τ (φ ≫ F.map f) = τ φ ≫ f)
    (ha : ∀ (c : C) {m n : M} (φ : F.obj m ⟶ F.obj n),
      τ (δₗ F c m ≫ c ⊴ₗ φ ≫ μₗ F c n) = c ⊴ₗ τ φ) : RetractGenerator k C M where
  p := G.obj (𝟙_ C)
  coord := F
  coord_additive := inferInstance
  coord_linear := inferInstance
  coordIso c m := μₗIso F c m
  incl := freeUnit adj
  proj m := τ (freeCounit adj (F.obj m))
  incl_proj m := by rw [← hl, map_freeUnit_comp_freeCounit, hid]
  incl_naturality f := freeUnit_naturality adj f
  proj_naturality f := by rw [← hl, freeCounit_naturality, hr]
  incl_action c m := freeUnit_action adj c m
  proj_action c m := by
    rw [← hl, ← hl, ← ha]
    refine congrArg τ ?_
    rw [← reassoc_of% freeCounit_action adj c (F.obj m)]
    exact congrArg (F.map (αₗ c (F.obj m) (G.obj (𝟙_ C))).inv ≫ ·)
      (freeCounit_naturality adj (μₗ F c m))

end FurtherTheory.PicardClosure

end
