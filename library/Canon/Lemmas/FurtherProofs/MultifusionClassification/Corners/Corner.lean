/-
Corners of a linear Gray monoid cut out by endomorphisms of the identity of its unit.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.QuotientCentral

/-!
# Corners of a linear Gray monoid

A family `e` of endomorphisms of the identity of the unit of a linear Gray monoid `C` cuts out a
linear Gray category: its 2-category of morphisms from `i` to `j` has the objects `x` of `C` with
`e i ⊗ x = x ⊗ e j`, and 2-morphisms are zero that are killed by `e i`.  If the `e i` are orthogonal
idempotents with sum `1` this is `C` written as a category of matrices.

## Main definitions

* `scaled D a f`: the action of an endomorphism `a` of the identity of a unit on a 1-morphism.
* `cornerPart C e`: the objects and 2-morphisms that make up the corners.
* `Framed`: linear Gray monoids with a central functor and endomorphisms of the identity of the
  unit.
* `Framed.corners`: the corners, as a functor.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion LinearTwoCat

namespace FurtherProofs.MultifusionClassification

open Cells
open GrayCategories (TwoIdeal GrayPart)

variable {k : Type w} [Field k] {ι : Type}

section

variable (D : LinearGrayCat.{w, u} k ι) {i j l : ι} (a : 𝟙 (D.unit i) ⟶ 𝟙 (D.unit i))

/-- The action of the identity of a unit is the identity. -/
private theorem actRight_obj_id (x : D.hom i j) : (D.actRight x).obj (𝟙 (D.unit i)) = 𝟙 x :=
  (congrArg (castEnd (D.unit_tensor x)).obj ((D.right x).map_id _)).trans (castEnd_id _)

/-- An endomorphism of the identity of a unit acts on the identity of an object. -/
def scalar (x : D.hom i j) : 𝟙 x ⟶ 𝟙 x :=
  eqToHom (actRight_obj_id D x).symm ≫ (D.actRight x).map a ≫ eqToHom (actRight_obj_id D x)

/-- The element of the action. -/
theorem cell_scalar (x : D.hom i j) : cell (scalar D a x) = tensorRight D x (cell a) := by
  rw [← cell_actRight]
  refine (cell_comp _ _).trans ?_
  rw [cell_eqToHom, one_mul]
  refine (cell_comp _ _).trans ?_
  rw [cell_eqToHom, mul_one]

/-- An endomorphism of the identity of a unit acts on a 1-morphism. -/
def scaled {x y : D.hom i j} (f : x ⟶ y) : f ⟶ f := (λ_ f).inv ≫ scalar D a x ▷ f ≫ (λ_ f).hom

/-- The element of the action. -/
theorem cell_scaled {x y : D.hom i j} (f : x ⟶ y) :
    cell (scaled D a f) = right f (tensorRight D x (cell a)) := by
  rw [scaled, cell_comp, cell_comp, cell_leftUnitor_inv, cell_leftUnitor_hom, one_mul, mul_one,
    ← right_cell, cell_scalar]

/-- The action is natural. -/
theorem scaled_comp {x y : D.hom i j} {f g : x ⟶ y} (θ : f ⟶ g) :
    scaled D a f ≫ θ = θ ≫ scaled D a g := by
  rw [scaled, scaled, Category.assoc, Category.assoc, ← leftUnitor_naturality,
    ← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc]

/-- The action on a composite is the action on the first 1-morphism. -/
theorem scaled_whiskerRight {x y z : D.hom i j} (f : x ⟶ y) (g : y ⟶ z) :
    scaled D a (f ≫ g) = scaled D a f ▷ g := by
  refine cell_injective ?_
  rw [cell_scaled, ← right_cell, cell_scaled, right_comp_apply]

/-- An endomorphism of the identity of a unit acts alike on both ends of a 1-morphism. -/
theorem right_tensorRight {x y : D.hom i j} (f : x ⟶ y) :
    right f (tensorRight D x (cell a)) = left f (tensorRight D y (cell a)) := by
  have h := cross_natural_left D a f
  have e := heq_obj (D.unit_tensor x) (D.unit_tensor y) (D.left_unit x y) f
  rwa [cross_id_left, one_mul, mul_one, right_heq (D.unit_tensor x) (D.unit_tensor y) e,
    left_heq (D.unit_tensor x) (D.unit_tensor y) e] at h

/-- The action on a composite is the action on the second 1-morphism. -/
theorem scaled_whiskerLeft {x y z : D.hom i j} (f : x ⟶ y) (g : y ⟶ z) :
    scaled D a (f ≫ g) = f ◁ scaled D a g := by
  refine cell_injective ?_
  rw [cell_scaled, ← left_cell, cell_scaled, right_comp_apply, right_tensorRight, left_right_apply]

/-- The 2-morphisms that are killed by an endomorphism of the identity of a unit. -/
def killed (j : ι) : TwoIdeal (D.hom i j) where
  mem f g := LinearMap.ker (Linear.leftComp k g (scaled D a f))
  comp_left {x y f g h} θ κ hκ := by
    have hκ : scaled D a g ≫ κ = 0 := hκ
    change scaled D a f ≫ θ ≫ κ = 0
    rw [← Category.assoc, scaled_comp, Category.assoc, hκ, Limits.comp_zero]
  comp_right {x y f g h θ} hθ κ := by
    have hθ : scaled D a f ≫ θ = 0 := hθ
    change scaled D a f ≫ θ ≫ κ = 0
    rw [← Category.assoc, hθ, Limits.zero_comp]
  whiskerLeft {x y z} f {g h θ} hθ := by
    have hθ : scaled D a g ≫ θ = 0 := hθ
    change scaled D a (f ≫ g) ≫ f ◁ θ = 0
    rw [scaled_whiskerLeft, ← whiskerLeft_comp, hθ]
    simpa using LocallyLinear.whiskerLeft_smul (k := k) f (0 : k) (0 : g ⟶ h)
  whiskerRight {x y z f g θ} hθ h := by
    have hθ : scaled D a f ≫ θ = 0 := hθ
    change scaled D a (f ≫ h) ≫ θ ▷ h = 0
    rw [scaled_whiskerRight, ← comp_whiskerRight, hθ]
    simpa using LocallyLinear.smul_whiskerRight (k := k) (0 : k) (0 : f ⟶ g) h

/-- A 2-morphism is killed if its composite with the action is zero. -/
theorem mem_killed {x y : D.hom i j} {f g : x ⟶ y} {θ : f ⟶ g} :
    θ ∈ (killed D a j).mem f g ↔ scaled D a f ≫ θ = 0 := Iff.rfl

end

/-! ### Corners -/

section

variable {ι : Type} (C : LinearGrayCat.{w, u} k (Fin 1)) (e : ι → (𝟙 (C.unit 0) ⟶ 𝟙 (C.unit 0)))

/-- The action on a tensor product with an object on the left. -/
theorem scaled_left {a b : 𝟙 (C.unit 0) ⟶ 𝟙 (C.unit 0)} {o : C.hom 0 0}
    (h : tensorRight C o (cell a) = tensorLeft C o (cell b)) {x y : C.hom 0 0} (f : x ⟶ y) :
    scaled C a (((C.left o).map x y).obj f) = ((C.left o).map x y).map (scaled C b f) := by
  refine cell_injective ?_
  rw [cell_scaled, tensorRight_tensor, h, ← tensorLeft_tensorRight, ← cell_scalar, mapFun_cell,
    ← mapFun_cell, ← mapFun_cell, cell_scaled, ← cell_scalar, mapFun_right]
  rfl

/-- The action on a tensor product with an object on the right. -/
theorem scaled_right (a : 𝟙 (C.unit 0) ⟶ 𝟙 (C.unit 0)) (o : C.hom 0 0) {x y : C.hom 0 0}
    (f : x ⟶ y) :
    scaled C a (((C.right o).map x y).obj f) = ((C.right o).map x y).map (scaled C a f) := by
  refine cell_injective ?_
  rw [cell_scaled, tensorRight_tensor, ← mapFun_cell, cell_scaled, ← cell_scalar, mapFun_right]
  rfl

/-- The corners of a linear Gray monoid. -/
def cornerPart : GrayPart C (fun _ : ι => 0) where
  obj {i j} x := tensorRight C x (cell (e i)) = tensorLeft C x (cell (e j))
  ideal i _ := killed C (e i) 0
  unit i := (tensorRight_unit C _).trans (tensorLeft_unit C _).symm
  tensor {i j l x y} hx hy := by
    rw [tensorRight_tensor, hx, ← tensorLeft_tensorRight, hy, tensorLeft_tensor]
  left {i j l a} ha {x y f g θ} hθ := by
    have := ((C.left a).linear x y).1
    rw [mem_killed] at hθ ⊢
    rw [scaled_left C ha, ← Functor.map_comp, hθ, Functor.map_zero]
  right {i j l b} hb {x y f g θ} hθ := by
    have := ((C.right b).linear x y).1
    rw [mem_killed] at hθ ⊢
    rw [scaled_right, ← Functor.map_comp, hθ, Functor.map_zero]

end

section

variable (k : Type w) [Field k] (ι : Type) (E : Type u₁) [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E]

/-- A linear Gray monoid with a central functor and endomorphisms of the identity of its unit. -/
structure Framed where
  /-- The linear Gray monoid with its central functor. -/
  toCentralCat : CentralCat.{w, u} k (Fin 1) E
  /-- The endomorphisms of the identity of the unit. -/
  frame (i : ι) : 𝟙 (toCentralCat.toGrayCat.unit 0) ⟶ 𝟙 (toCentralCat.toGrayCat.unit 0)

variable {k ι E}

namespace Framed

/-- A morphism respects the endomorphisms of the identity of the unit. -/
def IsMorphism (X Y : Framed.{w, u} k ι E) (Ψ : X.toCentralCat ⟶ Y.toCentralCat) : Prop :=
  ∀ i, mapFun (Ψ.functor.fn 0 0) (cell (X.frame i)) = cell (Y.frame i)

instance : Category (Framed.{w, u} k ι E) where
  Hom X Y := {Ψ : X.toCentralCat ⟶ Y.toCentralCat // IsMorphism X Y Ψ}
  id _ := ⟨𝟙 _, fun _ => rfl⟩
  comp Ψ Ψ' := ⟨Ψ.1 ≫ Ψ'.1, fun i => (congrArg (mapFun (Ψ'.1.functor.fn 0 0)) (Ψ.2 i)).trans
    (Ψ'.2 i)⟩
  id_comp Ψ := Subtype.ext (Category.id_comp Ψ.1)
  comp_id Ψ := Subtype.ext (Category.comp_id Ψ.1)
  assoc Ψ Ψ' Ψ'' := Subtype.ext (Category.assoc Ψ.1 Ψ'.1 Ψ''.1)

/-- The corners. -/
abbrev part (X : Framed.{w, u} k ι E) : GrayPart X.toCentralCat.toGrayCat (fun _ : ι => 0) :=
  cornerPart X.toCentralCat.toGrayCat X.frame

variable {X Y : Framed.{w, u} k ι E} (Ψ : X ⟶ Y)

/-- Morphisms respect the corners. -/
theorem obj_map {i j : ι} (x : X.toCentralCat.toGrayCat.hom 0 0)
    (hx : X.part.obj (i := i) (j := j) x) :
    Y.part.obj (i := i) (j := j) (Ψ.1.functor.obj 0 0 x) := by
  have h := congrArg (mapFun (Ψ.1.functor.fn 0 0)) hx
  rw [mapFun_tensorRight, mapFun_tensorLeft, Ψ.2 i, Ψ.2 j] at h
  exact h

/-- Morphisms respect the actions on 1-morphisms. -/
theorem map_scaled (i : ι) {x y : X.toCentralCat.toGrayCat.hom 0 0} (f : x ⟶ y) :
    ((Ψ.1.functor.fn 0 0).map x y).map (scaled X.toCentralCat.toGrayCat (X.frame i) f) =
      scaled Y.toCentralCat.toGrayCat (Y.frame i) (((Ψ.1.functor.fn 0 0).map x y).obj f) := by
  refine cell_injective ?_
  rw [cell_scaled, ← Ψ.2 i, ← mapFun_tensorRight, ← cell_scalar, ← mapFun_cell, cell_scaled,
    ← cell_scalar, mapFun_right]
  rfl

/-- Morphisms respect the ideals. -/
theorem ideal_map {i j : ι} {x y : X.toCentralCat.toGrayCat.hom 0 0} {f g : x ⟶ y} {θ : f ⟶ g}
    (hθ : θ ∈ (X.part.ideal i j).mem f g) :
    ((Ψ.1.functor.fn 0 0).map x y).map θ ∈ (Y.part.ideal i j).mem _ _ := by
  have := ((Ψ.1.functor.fn 0 0).linear x y).1
  refine (mem_killed _ _).2 ?_
  rw [← map_scaled, ← Functor.map_comp, (mem_killed _ _).1 hθ, Functor.map_zero]

/-- The corners of linear Gray monoids. -/
def corners : Framed.{w, u} k ι E ⥤ CentralCat.{w, u} k ι E where
  obj X := partCat X.part
  map {X Y} Ψ := partHom X.part Y.part Ψ.1 (obj_map Ψ) fun _ _ => ideal_map Ψ
  map_id X := by
    refine centralHom_ext (GrayCategories.functor_ext ?_) fun i e => ?_
    · rintro i j x y f g ⟨θ⟩
      rfl
    · refine (cell_compatIso_partHom _ _ _ _ _ i e).trans ?_
      refine (congrArg _ (cell_compatIso_id X.toCentralCat 0 e)).trans ?_
      exact (map_one _).trans (cell_compatIso_id _ i e).symm
  map_comp {X Y Z} Ψ Ψ' := by
    refine centralHom_ext (GrayCategories.functor_ext ?_) fun i e => ?_
    · rintro i j x y f g ⟨θ⟩
      rfl
    · refine (cell_compatIso_partHom _ _ _ _ _ i e).trans ?_
      refine (congrArg _ (cell_compatIso_comp Ψ.1 Ψ'.1 0 e)).trans ?_
      refine (map_mul _ _ _).trans ?_
      refine Eq.trans ?_ (cell_compatIso_comp _ _ i e).symm
      refine congrArg₂ (· * ·) ?_ (cell_compatIso_partHom _ _ _ _ _ i e).symm
      refine (classes_mapFun Y.part Z.part Ψ'.1 (obj_map Ψ') (fun _ _ => ideal_map Ψ')
        (x := Y.part.toGrayCat.unit i) (y := Y.part.toGrayCat.unit i)
        (compatIso Ψ.1 0 e).hom).trans ?_
      refine congrArg (mapFun _) ?_
      exact (classes_unit Y.part _).symm.trans (cell_compatIso_partHom _ _ _ _ _ i e).symm

end Framed

end

end FurtherProofs.MultifusionClassification
