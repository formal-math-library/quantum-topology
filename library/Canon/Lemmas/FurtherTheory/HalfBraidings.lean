/-
Monoidal functors with half-braidings on their values, and tensoring with central objects.
-/
import Canon.Lemmas.TensorCat.CenterOfBraided

/-!
# Half-braidings on the values of a monoidal functor

* `FurtherTheory.HalfBraidings.interchange`: the isomorphism
  `(x ⊗ z) ⊗ (y ⊗ w) ≅ (x ⊗ y) ⊗ (z ⊗ w)` that moves an object `z` with a half-braiding past `y`.
* `FurtherTheory.HalfBraidings.tensorCenter C`: the functor `(x, z) ↦ x ⊗ z` from `C × Center C`
  to `C`, which is monoidal by these isomorphisms.
* `FurtherTheory.HalfBraidings.lift`: a monoidal functor to `C` with half-braidings on its values
  that are natural and compatible with tensor products is a monoidal functor to the centre.
-/

noncomputable section

namespace FurtherTheory.HalfBraidings

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

universe v u v₁ u₁

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The isomorphism `(x ⊗ z) ⊗ (y ⊗ w) ≅ (x ⊗ y) ⊗ (z ⊗ w)` that moves `z` past `y` by a
half-braiding of `z`. -/
def interchange (x : C) {z : C} (c : HalfBraiding z) (y w : C) :
    (x ⊗ z) ⊗ (y ⊗ w) ≅ (x ⊗ y) ⊗ (z ⊗ w) :=
  α_ x z (y ⊗ w) ≪≫ whiskerLeftIso x ((α_ z y w).symm ≪≫ whiskerRightIso (c.β y) w ≪≫ α_ y z w) ≪≫
    (α_ x y (z ⊗ w)).symm

/-- The interchange isomorphism in terms of associators and the half-braiding. -/
theorem interchange_hom (x : C) {z : C} (c : HalfBraiding z) (y w : C) :
    (interchange x c y w).hom = (α_ x z (y ⊗ w)).hom ≫ x ◁ ((α_ z y w).inv ≫ (c.β y).hom ▷ w ≫
      (α_ y z w).hom) ≫ (α_ x y (z ⊗ w)).inv :=
  rfl

/-- The interchange isomorphism is natural in the first two objects, the second being central. -/
theorem interchange_natural_left {x x' : C} (f : x ⟶ x') {z z' : Center C} (g : z ⟶ z') (y w : C) :
    (f ⊗ₘ g.f) ▷ (y ⊗ w) ≫ (interchange x' z'.2 y w).hom =
      (interchange x z.2 y w).hom ≫ (f ▷ y ⊗ₘ g.f ▷ w) := by
  rw [interchange_hom, interchange_hom, tensorHom_def, tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ f ▷ (z.1 ⊗ y ⊗ w) ⊗≫ x' ◁ (g.f ▷ y ≫ (z'.2.β y).hom) ▷ w ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (f ▷ (z.1 ⊗ y) ≫ x' ◁ (z.2.β y).hom) ▷ w ⊗≫ x' ◁ y ◁ g.f ▷ w ⊗≫ 𝟙 _ := by
      rw [g.comm]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- The interchange isomorphism is natural in the last two objects. -/
theorem interchange_natural_right (x : C) {z : C} (c : HalfBraiding z) {y y' w w' : C} (f : y ⟶ y')
    (g : w ⟶ w') :
    (x ⊗ z) ◁ (f ⊗ₘ g) ≫ (interchange x c y' w').hom =
      (interchange x c y w).hom ≫ (x ◁ f ⊗ₘ z ◁ g) := by
  rw [interchange_hom, interchange_hom, tensorHom_def, tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ x ◁ (z ◁ f) ▷ w ⊗≫ x ◁ ((z ⊗ y') ◁ g ≫ (c.β y').hom ▷ w') ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ x ◁ (z ◁ f ≫ (c.β y').hom) ▷ w ⊗≫ x ◁ (y' ⊗ z) ◁ g ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [c.naturality]; monoidal

/-- The interchange isomorphisms are associative when the half-braiding `c` of `z₁ ⊗ z₂` moves
first `z₂` and then `z₁` past `x₃`. -/
theorem interchange_associativity (x₁ x₂ x₃ : C) {z₁ z₂ : C} (c₁ : HalfBraiding z₁)
    (c₂ : HalfBraiding z₂) (c : HalfBraiding (z₁ ⊗ z₂)) (z₃ : C)
    (h : (c.β x₃).hom = (α_ z₁ z₂ x₃).hom ≫ z₁ ◁ (c₂.β x₃).hom ≫ (α_ z₁ x₃ z₂).inv ≫
      (c₁.β x₃).hom ▷ z₂ ≫ (α_ x₃ z₁ z₂).hom) :
    (interchange x₁ c₁ x₂ z₂).hom ▷ (x₃ ⊗ z₃) ≫ (interchange (x₁ ⊗ x₂) c x₃ z₃).hom ≫
        ((α_ x₁ x₂ x₃).hom ⊗ₘ (α_ z₁ z₂ z₃).hom) =
      (α_ (x₁ ⊗ z₁) (x₂ ⊗ z₂) (x₃ ⊗ z₃)).hom ≫ (x₁ ⊗ z₁) ◁ (interchange x₂ c₂ x₃ z₃).hom ≫
        (interchange x₁ c₁ (x₂ ⊗ x₃) (z₂ ⊗ z₃)).hom := by
  simp only [interchange_hom, HalfBraiding.monoidal, h]
  calc
    _ = 𝟙 _ ⊗≫ x₁ ◁ ((c₁.β x₂).hom ▷ (z₂ ⊗ x₃) ≫ (x₂ ⊗ z₁) ◁ (c₂.β x₃).hom) ▷ z₃ ⊗≫
        x₁ ◁ x₂ ◁ (c₁.β x₃).hom ▷ z₂ ▷ z₃ ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- The interchange isomorphism is unital on the left. -/
theorem interchange_left_unitality (x z : C) (c : HalfBraiding (𝟙_ C))
    (h : (c.β x).hom = (λ_ x).hom ≫ (ρ_ x).inv) :
    (λ_ (x ⊗ z)).hom = (λ_ (𝟙_ C)).inv ▷ (x ⊗ z) ≫ (interchange (𝟙_ C) c x z).hom ≫
      ((λ_ x).hom ⊗ₘ (λ_ z).hom) := by
  rw [interchange_hom, h]
  monoidal

/-- The interchange isomorphism is unital on the right. -/
theorem interchange_right_unitality (x : C) {z : C} (c : HalfBraiding z)
    (h : (c.β (𝟙_ C)).hom = (ρ_ z).hom ≫ (λ_ z).inv) :
    (ρ_ (x ⊗ z)).hom = (x ⊗ z) ◁ (λ_ (𝟙_ C)).inv ≫ (interchange x c (𝟙_ C) (𝟙_ C)).hom ≫
      ((ρ_ x).hom ⊗ₘ (ρ_ z).hom) := by
  rw [interchange_hom, h]
  monoidal

variable (C) in
/-- The functor `(x, z) ↦ x ⊗ z` from `C × Center C` to `C`. -/
def tensorCenter : C × Center C ⥤ C :=
  (𝟭 C).prod (Center.forget C) ⋙ tensor C

/-- Tensoring with central objects is monoidal. -/
@[instance_reducible]
def tensorCenterMonoidal : (tensorCenter C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (λ_ (𝟙_ C)).symm
      μIso := fun X Y => interchange X.1 X.2.2 Y.1 Y.2.1
      μIso_hom_natural_left := fun f Y => interchange_natural_left f.1 f.2 Y.1 Y.2.1
      μIso_hom_natural_right := fun X f => interchange_natural_right X.1 X.2.2 f.1 f.2.f
      associativity := fun X Y Z =>
        interchange_associativity X.1 Y.1 Z.1 X.2.2 Y.2.2 (X.2 ⊗ Y.2).2 Z.2.1 rfl
      left_unitality := fun X => interchange_left_unitality X.1 X.2.1 (𝟙_ (Center C)).2 rfl
      right_unitality := fun X => interchange_right_unitality X.1 X.2.2
        (TensorCat.halfBraiding_unit_hom X.2.2) }

/-- A half-braiding of a unit algebra `z`, an object with an isomorphism from the unit and a
product for which this is a left unit, is trivial as soon as the product carries it. -/
theorem halfBraiding_eq_of_unit {z : C} (c : HalfBraiding z) (i : 𝟙_ C ≅ z) (m : z ⊗ z ⟶ z)
    (hm : i.hom ▷ z ≫ m = (λ_ z).hom) (y : C)
    (h : m ▷ y ≫ (c.β y).hom = (α_ z z y).hom ≫ z ◁ (c.β y).hom ≫ (α_ z y z).inv ≫
      (c.β y).hom ▷ z ≫ (α_ y z z).hom ≫ y ◁ m) :
    i.hom ▷ y ≫ (c.β y).hom = ((λ_ y).hom ≫ (ρ_ y).inv) ≫ y ◁ i.hom := by
  obtain ⟨e, he⟩ : ∃ e : y ≅ y, (c.β y).hom = i.inv ▷ y ≫ (λ_ y).hom ≫ e.hom ≫ (ρ_ y).inv ≫
      y ◁ i.hom := by
    refine ⟨(λ_ y).symm ≪≫ whiskerRightIso i y ≪≫ c.β y ≪≫ whiskerLeftIso y i.symm ≪≫ ρ_ y, ?_⟩
    simp
  have hm' : m = i.inv ▷ z ≫ (λ_ z).hom := by
    rw [← hm, inv_hom_whiskerRight_assoc]
  have h1 : ((i.inv ▷ z ≫ (λ_ z).hom) ▷ y ≫ i.inv ▷ y ≫ (λ_ y).hom) ≫ e.hom ≫
      (ρ_ y).inv ≫ y ◁ i.hom = ((i.inv ▷ z ≫ (λ_ z).hom) ▷ y ≫ i.inv ▷ y ≫ (λ_ y).hom) ≫
        (e.hom ≫ e.hom) ≫ (ρ_ y).inv ≫ y ◁ i.hom := by
    rw [he, hm'] at h
    refine Eq.trans (by simp only [Category.assoc]) (h.trans ?_)
    calc
      _ = 𝟙 _ ⊗≫ z ◁ (i.inv ▷ y ≫ (λ_ y).hom ≫ e.hom ≫ (ρ_ y).inv ≫ y ◁ i.hom) ⊗≫
          (i.inv ▷ y) ▷ z ⊗≫ e.hom ▷ z ⊗≫ y ◁ ((i.hom ≫ i.inv) ▷ z) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (z ◁ (i.inv ▷ y ≫ (λ_ y).hom ≫ e.hom ≫ (ρ_ y).inv ≫ y ◁ i.hom) ≫
          i.inv ▷ (y ⊗ z)) ⊗≫ e.hom ▷ z ⊗≫ 𝟙 _ := by rw [Iso.hom_inv_id]; monoidal
      _ = 𝟙 _ ⊗≫ i.inv ▷ (z ⊗ y) ⊗≫ i.inv ▷ y ⊗≫ e.hom ⊗≫ (y ◁ i.hom ≫ e.hom ▷ z) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = _ := by rw [whisker_exchange]; monoidal
  have h2 : e.hom = 𝟙 y := by
    rw [cancel_epi, cancel_mono] at h1
    rw [← cancel_epi e.hom, ← h1, Category.comp_id]
  rw [he, h2]
  simp

/-- Two monoidal structures on a functor agree when their unit constraints and tensorators do. -/
theorem monoidal_ext {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] {F : A ⥤ C}
    {S T : F.Monoidal} (hε : S.ε = T.ε) (hμ : S.μ = T.μ) : S = T := by
  refine Functor.Monoidal.ext hε hμ ?_ (funext fun a => funext fun b => ?_)
  · have hS := S.ε_η
    rw [hε] at hS
    exact (Category.id_comp _).symm.trans ((congrArg (· ≫ S.η) T.η_ε.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (T.η ≫ ·) hS).trans (Category.comp_id _))))
  · have hS := S.μ_δ a b
    rw [hμ] at hS
    exact (Category.id_comp _).symm.trans ((congrArg (· ≫ S.δ a b) (T.δ_μ a b).symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (T.δ a b ≫ ·) hS).trans (Category.comp_id _))))

section Lift

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] (F : A ⥤ C) [F.Monoidal]
  (c : ∀ a, HalfBraiding (F.obj a))
  (hn : ∀ {a b : A} (g : a ⟶ b) (y : C),
    F.map g ▷ y ≫ ((c b).β y).hom = ((c a).β y).hom ≫ y ◁ F.map g)
  (ht : ∀ (a b : A) (y : C), μ F a b ▷ y ≫ ((c (a ⊗ b)).β y).hom =
    (α_ _ _ _).hom ≫ F.obj a ◁ ((c b).β y).hom ≫ (α_ _ _ _).inv ≫
      ((c a).β y).hom ▷ F.obj b ≫ (α_ _ _ _).hom ≫ y ◁ μ F a b)

/-- The functor to the centre given by natural half-braidings on the values of a functor. -/
def lift : A ⥤ Center C where
  obj a := ⟨F.obj a, c a⟩
  map g := ⟨F.map g, hn g⟩

include hn ht in
/-- The half-braiding of the value at the unit object is trivial. -/
theorem unit_comm (y : C) : ε F ▷ y ≫ ((c (𝟙_ A)).β y).hom =
    ((λ_ y).hom ≫ (ρ_ y).inv) ≫ y ◁ ε F := by
  refine halfBraiding_eq_of_unit (c (𝟙_ A)) (Functor.Monoidal.εIso F)
    (μ F (𝟙_ A) (𝟙_ A) ≫ F.map (λ_ (𝟙_ A)).hom) (left_unitality F (𝟙_ A)).symm y ?_
  rw [comp_whiskerRight, Category.assoc, hn, reassoc_of% (ht (𝟙_ A) (𝟙_ A) y)]
  simp only [MonoidalCategory.whiskerLeft_comp]

/-- The unit constraint of the functor as a morphism of the centre. -/
def liftUnit : 𝟙_ (Center C) ⟶ (lift F c hn).obj (𝟙_ A) :=
  ⟨ε F, unit_comm F c hn ht⟩

/-- The tensorator of the functor as a morphism of the centre. -/
def liftTensor (a b : A) : (lift F c hn).obj a ⊗ (lift F c hn).obj b ⟶ (lift F c hn).obj (a ⊗ b) :=
  ⟨μ F a b, fun y => (ht a b y).trans (by
    change _ = ((α_ _ _ _).hom ≫ F.obj a ◁ ((c b).β y).hom ≫ (α_ _ _ _).inv ≫
      ((c a).β y).hom ▷ F.obj b ≫ (α_ _ _ _).hom) ≫ y ◁ μ F a b
    simp only [Category.assoc])⟩

/-- The functor to the centre is monoidal when the half-braidings are compatible with tensor
products. -/
@[instance_reducible]
def liftMonoidal : (lift F c hn).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := @Center.isoMk _ _ _ _ _ (liftUnit F c hn ht) (inferInstance : IsIso (ε F))
      μIso := fun a b =>
        @Center.isoMk _ _ _ _ _ (liftTensor F c hn ht a b) (inferInstance : IsIso (μ F a b))
      μIso_hom_natural_left := fun f b => Center.ext _ _ (μ_natural_left F f b)
      μIso_hom_natural_right := fun a f => Center.ext _ _ (μ_natural_right F a f)
      associativity := fun a b d => Center.ext _ _ (associativity F a b d)
      left_unitality := fun a => Center.ext _ _ (left_unitality F a)
      right_unitality := fun a => Center.ext _ _ (right_unitality F a) }

end Lift

end FurtherTheory.HalfBraidings
