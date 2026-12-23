/-
Functors on a monoidal category that do not see a cyclic change of the tensor factors.
-/
import Canon.Lemmas.TensorCat.Dual.BalancedData
import Canon.Lemmas.TensorCat.Dual.TwoSidedAction

/-!
# Rotations

A rotation of a functor `h` on a monoidal category `C` is a natural family of isomorphisms
`h (u ⊗ y) ≅ h (y ⊗ u)` that moves a tensor product `u ⊗ v` past `y` by moving `u` and then `v`.
It makes `(m, n) ↦ h (m ⊗ n)` a functor of two variables that is balanced over `C × Cᴹᵒᵖ`, which
acts on `C` from the right by `m ⊙ᵣ (c, d) = (d ⊗ m) ⊗ c` and from the left by
`(c, d) ⊙ₗ n = (c ⊗ n) ⊗ d`.

* `FurtherProofs.TVRT.Rotation`: rotations; `Rotation.iso_unit`: their values at the unit object.
* `FurtherProofs.TVRT.turnedRightAction`: the right action of `C × Cᴹᵒᵖ` on `C`.
* `FurtherProofs.TVRT.Rotation.balancedData`: the balanced functor of two variables.
-/

namespace FurtherProofs.TVRT

open CategoryTheory MonoidalCategory MonoidalOpposite TensorCat

universe v u v' u'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {L : Type u'} [Category.{v'} L]

/-- Isomorphisms `h (u ⊗ y) ≅ h (y ⊗ u)` for a functor `h` on a monoidal category, natural in both
objects, that move a tensor product `u ⊗ v` past `y` by moving `u` and then `v`. -/
structure Rotation (h : C ⥤ L) where
  /-- The isomorphism `h (u ⊗ y) ≅ h (y ⊗ u)`. -/
  iso (u y : C) : h.obj (u ⊗ y) ≅ h.obj (y ⊗ u)
  natural {u u' y y' : C} (f : u ⟶ u') (g : y ⟶ y') :
    h.map (f ⊗ₘ g) ≫ (iso u' y').hom = (iso u y).hom ≫ h.map (g ⊗ₘ f)
  tensor (u v y : C) : (iso (u ⊗ v) y).hom =
    h.map (α_ u v y).hom ≫ (iso u (v ⊗ y)).hom ≫ h.map (α_ v y u).hom ≫
      (iso v (y ⊗ u)).hom ≫ h.map (α_ y u v).hom

namespace Rotation

attribute [reassoc] natural

variable {h : C ⥤ L} (r : Rotation h)

/-- The isomorphisms of a rotation are natural in the object that is passed. -/
@[reassoc]
theorem natural_right (u : C) {y y' : C} (g : y ⟶ y') :
    h.map (u ◁ g) ≫ (r.iso u y').hom = (r.iso u y).hom ≫ h.map (g ▷ u) := by
  simpa using r.natural (𝟙 u) g

/-- The isomorphisms of a rotation are natural in the object that moves. -/
@[reassoc]
theorem natural_left {u u' : C} (f : u ⟶ u') (y : C) :
    h.map (f ▷ y) ≫ (r.iso u' y).hom = (r.iso u y).hom ≫ h.map (y ◁ f) := by
  simpa using r.natural f (𝟙 y)

/-- A rotation at an object isomorphic to `u ⊗ y`, through the isomorphism. -/
theorem iso_hom_eq (u : C) {y y' : C} (g : y ≅ y') :
    (r.iso u y).hom = h.map (u ◁ g.hom) ≫ (r.iso u y').hom ≫ h.map (g.inv ▷ u) := by
  rw [r.natural_right_assoc, ← h.map_comp, hom_inv_whiskerRight, h.map_id, Category.comp_id]

/-- The rotation of the unit object is the composite of the unitors. -/
theorem iso_unit (y : C) : (r.iso (𝟙_ C) y).hom = h.map ((λ_ y).hom ≫ (ρ_ y).inv) := by
  -- the endomorphism `s` of `h y` that the rotation gives is idempotent
  set s : h.obj y ⟶ h.obj y := h.map (λ_ y).inv ≫ (r.iso (𝟙_ C) y).hom ≫ h.map (ρ_ y).hom with hs
  have h0 : (r.iso (𝟙_ C) y).hom = h.map (λ_ y).hom ≫ s ≫ h.map (ρ_ y).inv := by
    simp only [hs, Category.assoc, ← h.map_comp, Iso.hom_inv_id, h.map_id, Category.comp_id]
    rw [← h.map_comp_assoc, Iso.hom_inv_id, h.map_id, Category.id_comp]
  have key := r.natural_left (λ_ (𝟙_ C)).hom y
  rw [r.tensor, r.iso_hom_eq (𝟙_ C) (λ_ y), r.iso_hom_eq (𝟙_ C) (ρ_ y), h0] at key
  have key' : h.map ((λ_ (𝟙_ C)).hom ▷ y ≫ (λ_ y).hom) ≫ s ≫ h.map (ρ_ y).inv =
      h.map ((α_ (𝟙_ C) (𝟙_ C) y).hom ≫ 𝟙_ C ◁ (λ_ y).hom ≫ (λ_ y).hom) ≫ s ≫
        h.map ((ρ_ y).inv ≫ (λ_ y).inv ▷ 𝟙_ C ≫ (α_ (𝟙_ C) y (𝟙_ C)).hom ≫ 𝟙_ C ◁ (ρ_ y).hom ≫
          (λ_ y).hom) ≫ s ≫ h.map ((ρ_ y).inv ≫ (ρ_ y).inv ▷ 𝟙_ C ≫ (α_ y (𝟙_ C) (𝟙_ C)).hom ≫
            y ◁ (λ_ (𝟙_ C)).hom) := by
    simpa only [h.map_comp, Category.assoc] using key
  have e1 : (α_ (𝟙_ C) (𝟙_ C) y).hom ≫ 𝟙_ C ◁ (λ_ y).hom ≫ (λ_ y).hom =
      (λ_ (𝟙_ C)).hom ▷ y ≫ (λ_ y).hom := by monoidal
  have e2 : (ρ_ y).inv ≫ (λ_ y).inv ▷ 𝟙_ C ≫ (α_ (𝟙_ C) y (𝟙_ C)).hom ≫ 𝟙_ C ◁ (ρ_ y).hom ≫
      (λ_ y).hom = 𝟙 y := by monoidal
  have e3 : (ρ_ y).inv ≫ (ρ_ y).inv ▷ 𝟙_ C ≫ (α_ y (𝟙_ C) (𝟙_ C)).hom ≫ y ◁ (λ_ (𝟙_ C)).hom =
      (ρ_ y).inv := by monoidal
  rw [e1, e2, e3, h.map_id, Category.id_comp, cancel_epi] at key'
  have hi : IsIso s := by rw [hs]; infer_instance
  have h1 := (cancel_epi s).1 key'
  have hs1 : s = 𝟙 _ := by
    rw [← cancel_mono (h.map (ρ_ y).inv), Category.id_comp, ← h1]
  rw [h0, hs1, Category.id_comp, h.map_comp]

end Rotation

variable (C) in
/-- The right action of `C × Cᴹᵒᵖ` on a monoidal category `C`, by tensoring on the right with the
first component and on the left with the second: `m ⊙ᵣ (c, d) = (d ⊗ m) ⊗ c`. -/
@[reducible]
def turnedRightAction : MonoidalRightAction (C × Cᴹᵒᵖ) C where
  actionObj m y := (y.2.unmop ⊗ m) ⊗ y.1
  actionHomRight m _ _ f := (f.2.unmop ▷ m) ⊗ₘ f.1
  actionHomLeft g y := (y.2.unmop ◁ g) ▷ y.1
  actionAssocIso m y z := (α_ ((z.2.unmop ⊗ y.2.unmop) ⊗ m) y.1 z.1).symm ≪≫
    whiskerRightIso (whiskerRightIso (α_ z.2.unmop y.2.unmop m) y.1 ≪≫
      α_ z.2.unmop (y.2.unmop ⊗ m) y.1) z.1
  actionUnitIso m := ρ_ (𝟙_ C ⊗ m) ≪≫ λ_ m
  actionHom_def f g := rfl
  actionHomRight_id x m := by simp
  id_actionHomLeft x m := by simp
  actionHom_comp f₁ f₂ g₁ g₂ := by
    dsimp
    simp only [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
      Category.id_comp]
  actionAssocIso_hom_naturality h f g := by
    dsimp
    rw [MonoidalCategory.tensorHom_def' g.2.unmop f.2.unmop,
      MonoidalCategory.tensorHom_def f.1 g.1, comp_whiskerRight, ← tensorHom_comp_tensorHom]
    simp only [Iso.trans_hom, whiskerRightIso_hom,
      MonoidalCategory.tensorHom_def]
    monoidal
  actionUnitIso_hom_naturality f := by
    dsimp
    simp
  actionHomRight_whiskerRight f z m := by
    dsimp
    simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.trans_inv, whiskerRightIso_inv,
      MonoidalCategory.tensorHom_def]
    monoidal
  whiskerRight_actionHomLeft x _ _ f m := by
    dsimp
    simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.trans_inv, whiskerRightIso_inv,
      MonoidalCategory.tensorHom_def]
    monoidal
  actionHom_associator x y z m := by
    dsimp
    simp only [Iso.prod_hom, unmop_hom_associator, Iso.trans_hom, whiskerRightIso_hom,
      MonoidalCategory.tensorHom_def]
    monoidal
  actionHom_leftUnitor x m := by
    dsimp
    simp only [Iso.prod_hom, unmop_hom_leftUnitor, Iso.trans_hom, whiskerRightIso_hom,
      MonoidalCategory.tensorHom_def]
    monoidal
  actionHom_rightUnitor x m := by
    dsimp
    simp only [Iso.prod_hom, unmop_hom_rightUnitor, Iso.trans_hom, whiskerRightIso_hom,
      MonoidalCategory.tensorHom_def]
    monoidal

section Balanced

attribute [local instance] twoSidedLeftAction turnedRightAction

open scoped MonoidalLeftAction MonoidalRightAction

variable {h : C ⥤ L} (r : Rotation h)

/-- The isomorphism `h (((d ⊗ m) ⊗ c) ⊗ n) ≅ h (m ⊗ ((c ⊗ n) ⊗ d))` that moves `d`. -/
def Rotation.balancing (m c d n : C) :
    h.obj (((d ⊗ m) ⊗ c) ⊗ n) ≅ h.obj (m ⊗ ((c ⊗ n) ⊗ d)) :=
  h.mapIso (α_ (d ⊗ m) c n ≪≫ α_ d m (c ⊗ n)) ≪≫ r.iso d (m ⊗ (c ⊗ n)) ≪≫
    h.mapIso (α_ m (c ⊗ n) d)

/-- The balancing given by a rotation, as a composite. -/
theorem Rotation.balancing_hom (m c d n : C) : (r.balancing m c d n).hom =
    h.map ((α_ (d ⊗ m) c n).hom ≫ (α_ d m (c ⊗ n)).hom) ≫ (r.iso d (m ⊗ (c ⊗ n))).hom ≫
      h.map (α_ m (c ⊗ n) d).hom :=
  rfl

/-- The balancing given by a rotation is natural in its four variables. -/
theorem Rotation.balancing_natural {m m' c c' d d' n n' : C} (f : m ⟶ m') (g : c ⟶ c')
    (e : d ⟶ d') (k : n ⟶ n') :
    h.map (((e ⊗ₘ f) ⊗ₘ g) ⊗ₘ k) ≫ (r.balancing m' c' d' n').hom =
      (r.balancing m c d n).hom ≫ h.map (f ⊗ₘ ((g ⊗ₘ k) ⊗ₘ e)) := by
  have e₁ : (((e ⊗ₘ f) ⊗ₘ g) ⊗ₘ k) ≫ (α_ (d' ⊗ m') c' n' ≪≫ α_ d' m' (c' ⊗ n')).hom =
      (α_ (d ⊗ m) c n ≪≫ α_ d m (c ⊗ n)).hom ≫ (e ⊗ₘ (f ⊗ₘ (g ⊗ₘ k))) := by
    rw [Iso.trans_hom, Iso.trans_hom, associator_naturality_assoc, associator_naturality,
      Category.assoc]
  dsimp only [balancing, Iso.trans_hom, Functor.mapIso_hom] at e₁ ⊢
  rw [Category.assoc, Category.assoc, ← h.map_comp_assoc, e₁, h.map_comp_assoc, r.natural_assoc,
    ← h.map_comp, associator_naturality, h.map_comp, h.map_comp]

/-- The balancing given by a rotation is compatible with the composition of two of its
instances. -/
theorem Rotation.balancing_comp (m c c' d d' n : C) :
    (r.balancing ((d ⊗ m) ⊗ c) c' d' n).hom ≫ (r.balancing m c d ((c' ⊗ n) ⊗ d')).hom =
      h.map (((α_ (d' ⊗ ((d ⊗ m) ⊗ c)) c' n).hom ≫ (α_ d' ((d ⊗ m) ⊗ c) (c' ⊗ n)).hom ≫
          d' ◁ ((α_ (d ⊗ m) c (c' ⊗ n)).hom ≫ (α_ d m (c ⊗ (c' ⊗ n))).hom ≫
            d ◁ (m ◁ (α_ c c' n).inv))) ≫ (α_ d' d (m ⊗ ((c ⊗ c') ⊗ n))).inv) ≫
        (r.iso (d' ⊗ d) (m ⊗ ((c ⊗ c') ⊗ n))).hom ≫
          h.map ((α_ m ((c ⊗ c') ⊗ n) (d' ⊗ d)).hom ≫
            m ◁ ((α_ ((c ⊗ c') ⊗ n) d' d).inv ≫ ((α_ c c' n).hom ▷ d' ≫
              (α_ c (c' ⊗ n) d').hom) ▷ d)) := by
  have e₁ := r.iso_hom_eq d' (y := ((d ⊗ m) ⊗ c) ⊗ (c' ⊗ n))
    (α_ (d ⊗ m) c (c' ⊗ n) ≪≫ α_ d m (c ⊗ (c' ⊗ n)) ≪≫
      whiskerLeftIso d (whiskerLeftIso m (α_ c c' n).symm))
  have e₂ := r.iso_hom_eq d (y := m ⊗ (c ⊗ ((c' ⊗ n) ⊗ d')))
    (whiskerLeftIso m ((α_ c (c' ⊗ n) d').symm ≪≫ whiskerRightIso (α_ c c' n).symm d') ≪≫
      (α_ m ((c ⊗ c') ⊗ n) d').symm)
  dsimp only [balancing, Iso.trans_hom, Functor.mapIso_hom]
  rw [e₁, e₂, r.tensor]
  simp only [← h.map_comp_assoc, ← h.map_comp, Category.assoc]
  refine congrArg₂ (· ≫ ·) (congrArg h.map ?_) (congrArg₂ (· ≫ ·) rfl
    (congrArg₂ (· ≫ ·) (congrArg h.map ?_) (congrArg₂ (· ≫ ·) rfl (congrArg h.map ?_))))
  · simp only [whiskerLeftIso_hom, Iso.symm_hom, Iso.trans_hom]
    monoidal
  · simp only [whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom, Iso.trans_hom,
      Iso.trans_inv, whiskerLeftIso_inv, Iso.symm_inv]
    monoidal
  · simp only [Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Iso.symm_inv]
    monoidal

/-- The functor of two variables `(m, n) ↦ h (m ⊗ n)` with the balancing given by a rotation. -/
def Rotation.balancedData : BalancedData (C × Cᴹᵒᵖ) C C L where
  functor := curriedTensor C ⋙ (Functor.whiskeringRight C C L).obj h
  balancing m x n := r.balancing m x.1 x.2.unmop n
  balancing_naturality {m m' x x' n n'} f g k := by
    have key := r.balancing_natural f g.1 g.2.unmop k
    have e₁ : (((x.2.unmop ◁ f) ▷ x.1 ≫ ((g.2.unmop ▷ m') ⊗ₘ g.1)) ▷ n) ≫
        ((x'.2.unmop ⊗ m') ⊗ x'.1) ◁ k = ((g.2.unmop ⊗ₘ f) ⊗ₘ g.1) ⊗ₘ k := by
      simp only [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
        Category.id_comp]
    have e₂ : f ▷ ((x.1 ⊗ n) ⊗ x.2.unmop) ≫ m' ◁ (((g.1 ▷ n) ⊗ₘ g.2.unmop) ≫
        (x'.1 ◁ k) ▷ x'.2.unmop) = f ⊗ₘ ((g.1 ⊗ₘ k) ⊗ₘ g.2.unmop) := by
      simp only [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
        Category.id_comp]
    rw [← e₁, ← e₂] at key
    rw [h.map_comp, h.map_comp, Category.assoc] at key
    exact key
  pentagon m x x' n := by
    change h.map (((α_ ((x'.2.unmop ⊗ x.2.unmop) ⊗ m) x.1 x'.1).symm ≪≫
        whiskerRightIso (whiskerRightIso (α_ x'.2.unmop x.2.unmop m) x.1 ≪≫
          α_ x'.2.unmop (x.2.unmop ⊗ m) x.1) x'.1).hom ▷ n) ≫
        (r.balancing ((x.2.unmop ⊗ m) ⊗ x.1) x'.1 x'.2.unmop n).hom ≫
          (r.balancing m x.1 x.2.unmop ((x'.1 ⊗ n) ⊗ x'.2.unmop)).hom =
      (r.balancing m (x.1 ⊗ x'.1) (x'.2.unmop ⊗ x.2.unmop) n).hom ≫
        h.map (m ◁ ((α_ ((x.1 ⊗ x'.1) ⊗ n) x'.2.unmop x.2.unmop).symm ≪≫
          whiskerRightIso (whiskerRightIso (α_ x.1 x'.1 n) x'.2.unmop ≪≫
            α_ x.1 (x'.1 ⊗ n) x'.2.unmop) x.2.unmop).hom)
    rw [r.balancing_comp]
    dsimp only [Rotation.balancing, Iso.trans_hom, Functor.mapIso_hom]
    simp only [← h.map_comp_assoc, ← h.map_comp, Category.assoc]
    refine congrArg₂ (· ≫ ·) (congrArg h.map ?_) (congrArg₂ (· ≫ ·) rfl (congrArg h.map ?_))
    · simp only [whiskerRightIso_hom, Iso.symm_hom, Iso.trans_hom]
      monoidal
    · simp only [whiskerRightIso_hom, Iso.symm_hom, Iso.trans_hom]
  triangle m n := by
    change (r.balancing m (𝟙_ C) (𝟙_ C) n).hom ≫ h.map (m ◁ (ρ_ (𝟙_ C ⊗ n) ≪≫ λ_ n).hom) =
      h.map ((ρ_ (𝟙_ C ⊗ m) ≪≫ λ_ m).hom ▷ n)
    dsimp only [Rotation.balancing, Iso.trans_hom, Functor.mapIso_hom]
    rw [r.iso_unit]
    simp only [← h.map_comp, Category.assoc]
    refine congrArg h.map ?_
    monoidal

end Balanced

end FurtherProofs.TVRT
