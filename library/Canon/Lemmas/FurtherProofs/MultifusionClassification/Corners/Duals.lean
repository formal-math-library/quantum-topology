/-
Corners of a linear Gray monoid with duals have duals.
-/
import Canon.HigherFusion.FusionTwo.Classification.WeakEquivalence
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Corner

/-!
# Duals in corners

If an endomorphism `a` of the identity of a unit acts on an object `x` like an endomorphism `b` on
the other side, then `b` and `a` act alike on the duals of `x`. So the corners of a linear Gray
monoid with duals have duals (`hasDuals_corner`).
-/

universe w u

open CategoryTheory Bicategory HigherFusion LinearTwoCat

namespace FurtherProofs.MultifusionClassification

open Cells
open GrayCategories (GrayPart)

variable {k : Type w} [Field k] {ι : Type}

section

variable (D : LinearGrayCat.{w, u} k ι) {i j l : ι}

/-- The action of an endomorphism of the identity of a unit on the right, as a 2-morphism. -/
theorem exists_cell_tensorLeft (x : D.hom i j) (a : 𝟙 (D.unit j) ⟶ 𝟙 (D.unit j)) :
    ∃ α : 𝟙 x ⟶ 𝟙 x, cell α = tensorLeft D x (cell a) := by
  have h : (D.actLeft x).obj (𝟙 (D.unit j)) = 𝟙 x :=
    (congrArg (castEnd (D.tensor_unit x)).obj ((D.left x).map_id _)).trans (castEnd_id _)
  refine ⟨eqToHom h.symm ≫ (D.actLeft x).map a ≫ eqToHom h, ?_⟩
  rw [← cell_actLeft]
  refine (cell_comp _ _).trans ?_
  rw [cell_eqToHom, one_mul]
  refine (cell_comp _ _).trans ?_
  rw [cell_eqToHom, mul_one]

/-- An endomorphism of the identity of a unit on the right acts alike on both ends of a
1-morphism. -/
theorem right_tensorLeft {x y : D.hom i j} (f : x ⟶ y) (a : 𝟙 (D.unit j) ⟶ 𝟙 (D.unit j)) :
    right f (tensorLeft D x (cell a)) = left f (tensorLeft D y (cell a)) := by
  have h := cross_natural_right D f a
  have e := heq_obj (D.tensor_unit x) (D.tensor_unit y) (D.right_unit x y) f
  rw [cross_id_right, one_mul, mul_one, right_heq (D.tensor_unit x) (D.tensor_unit y) e,
    left_heq (D.tensor_unit x) (D.tensor_unit y) e] at h
  exact h.symm

/-- An endomorphism of the identity of an object is determined by its action on a 1-morphism that
is isomorphic to the identity. -/
theorem cell_eq_of_right {B : Type*} [Bicategory B] [Bicategory.Strict B] {x : B} {f : x ⟶ x}
    (θ : f ≅ 𝟙 x) {α β : 𝟙 x ⟶ 𝟙 x} (h : right f (cell α) = right f (cell β)) :
    cell α = cell β := by
  have h1 (γ : 𝟙 x ⟶ 𝟙 x) : cell γ = cell θ.inv * right f (cell γ) * cell θ.hom := by
    have h2 := exchange γ θ.hom
    rw [left_id_cell, right_id_cell] at h2
    rw [mul_assoc, ← h2, ← mul_assoc, ← cell_comp, Iso.inv_hom_id, cell_id, one_mul]
  rw [h1 α, h, ← h1 β]

variable {x : D.hom i j} {y : D.hom j i} {a : 𝟙 (D.unit i) ⟶ 𝟙 (D.unit i)}
  {b : 𝟙 (D.unit j) ⟶ 𝟙 (D.unit j)}

/-- Strict 2-functors preserve the action on the left of a 1-morphism. -/
theorem mapFun_right_tensorRight {B : LinearTwoCat.{w, u} k} {F : D.hom i j → B}
    (Φ : LinearTwoFun (D.hom i j) B F) {x y : D.hom i j} (f : x ⟶ y)
    (a : 𝟙 (D.unit i) ⟶ 𝟙 (D.unit i)) :
    mapFun Φ (right f (tensorRight D x (cell a))) =
      right ((Φ.map x y).obj f) (mapFun Φ (tensorRight D x (cell a))) := by
  rw [← cell_scalar, mapFun_right]
  rfl

/-- Strict 2-functors preserve the action on the right of a 1-morphism. -/
theorem mapFun_right_tensorLeft {B : LinearTwoCat.{w, u} k} {F : D.hom i j → B}
    (Φ : LinearTwoFun (D.hom i j) B F) {x y : D.hom i j} (f : x ⟶ y)
    (a : 𝟙 (D.unit j) ⟶ 𝟙 (D.unit j)) :
    mapFun Φ (right f (tensorLeft D x (cell a))) =
      right ((Φ.map x y).obj f) (mapFun Φ (tensorLeft D x (cell a))) := by
  obtain ⟨α, hα⟩ := exists_cell_tensorLeft D x a
  rw [← hα, mapFun_right]
  rfl

/-- Both actions agree on a 1-morphism to the unit. -/
theorem right_tensorRight_unit {x : D.hom i i} (f : x ⟶ D.unit i) :
    right f (tensorRight D x (cell a)) = right f (tensorLeft D x (cell a)) := by
  rw [right_tensorRight, right_tensorLeft, tensorRight_unit, tensorLeft_unit]

/-- **The actions on a right dual.** -/
theorem tensorRight_eq_of_isDualPair (h : D.IsDualPair x y)
    (hx : tensorRight D x (cell a) = tensorLeft D x (cell b)) :
    tensorRight D y (cell b) = tensorLeft D y (cell a) := by
  obtain ⟨ev, coev, -, ⟨θ⟩⟩ := h
  obtain ⟨α, hα⟩ := exists_cell_tensorLeft D y a
  rw [← hα, ← cell_scalar]
  refine cell_eq_of_right θ ?_
  rw [hα, cell_scalar]
  simp only [right_eqToHom_comp, right_comp_apply, right_comp_eqToHom]
  have h1 := right_tensorRight D b (((D.left y).map _ _).obj coev)
  rw [tensorRight_tensor, tensorRight_unit, tensorRight_tensor, tensorRight_tensor,
    ← tensorRight_tensor D y x] at h1
  have h2 := mapFun_left (D.left y) coev (scalar D a (D.tensor x y))
  rw [← mapFun_cell, cell_scalar, ← right_tensorRight, tensorRight_unit, mapFun_right] at h2
  rw [h1, ← left_right_apply, ← mapFun_right_tensorRight, right_tensorRight_unit,
    mapFun_right_tensorLeft, left_right_apply, tensorLeft_tensor, ← hx, ← tensorLeft_tensorRight,
    ← tensorRight_tensor, ← h2]
  rfl
/-- **The actions on a left dual.** -/
theorem tensorRight_eq_of_isDualPair' (h : D.IsDualPair y x)
    (hx : tensorRight D x (cell a) = tensorLeft D x (cell b)) :
    tensorRight D y (cell b) = tensorLeft D y (cell a) := by
  obtain ⟨ev, coev, ⟨θ⟩, -⟩ := h
  obtain ⟨α, hα⟩ := exists_cell_tensorLeft D y a
  rw [← hα, ← cell_scalar]
  refine (cell_eq_of_right θ ?_).symm
  rw [hα, cell_scalar]
  simp only [right_eqToHom_comp, right_comp_apply, right_comp_eqToHom]
  have h1 := right_tensorLeft D (((D.right y).map _ _).obj coev) a
  rw [tensorLeft_tensor, tensorLeft_unit, tensorLeft_tensor, tensorLeft_tensor,
    ← tensorLeft_tensor D x y] at h1
  obtain ⟨β, hβ⟩ := exists_cell_tensorLeft D (D.tensor y x) b
  have h2 := mapFun_left (D.right y) coev β
  rw [← mapFun_cell, hβ, ← right_tensorLeft, tensorLeft_unit, mapFun_right] at h2
  rw [h1, ← left_right_apply, ← mapFun_right_tensorLeft, ← right_tensorRight_unit,
    mapFun_right_tensorRight, left_right_apply, tensorRight_tensor, hx, tensorLeft_tensorRight,
    ← tensorLeft_tensor, ← h2]
  rfl

end

/-- Dual pairs of objects of a part are dual pairs of the part. -/
theorem isDualPair_part {ι₀ : Type} {D : LinearGrayCat.{w, u} k ι₀} {s : ι → ι₀} (R : GrayPart D s)
    {i j : ι} {x : R.toGrayCat.hom i j} {y : R.toGrayCat.hom j i} (h : D.IsDualPair x.1 y.1) :
    R.toGrayCat.IsDualPair x y := by
  obtain ⟨ev, coev, ⟨θ⟩, ⟨κ⟩⟩ := h
  have h1 {i j : ι} {a b : R.hom i j} (h : a = b) :
      eqToHom h = (R.ideal i j).of (eqToHom (congrArg Subtype.val h)) := by
    subst h
    rfl
  refine ⟨(R.ideal j j).of ev, (R.ideal i i).of coev, ⟨?_⟩, ⟨?_⟩⟩
  · refine eqToIso ?_ ≪≫ R.clsIso θ
    exact congrArg₂ (· ≫ ·) (h1 _) (congrArg (_ ≫ ·) (congrArg₂ (· ≫ ·) (h1 _)
      (congrArg (_ ≫ ·) (h1 _))))
  · refine eqToIso ?_ ≪≫ R.clsIso κ
    exact congrArg₂ (· ≫ ·) (h1 _) (congrArg (_ ≫ ·) (congrArg₂ (· ≫ ·) (h1 _)
      (congrArg (_ ≫ ·) (h1 _))))

/-- **The corners of a linear Gray monoid with duals have duals.** -/
theorem hasDuals_corner {ι : Type} (C : LinearGrayCat.{w, u} k (Fin 1))
    (e : ι → (𝟙 (C.unit 0) ⟶ 𝟙 (C.unit 0))) (hC : C.HasDuals) :
    (cornerPart C e).toGrayCat.HasDuals := by
  rintro i j ⟨x, hx⟩
  obtain ⟨⟨y, hy⟩, z, hz⟩ := hC x
  exact ⟨⟨⟨y, tensorRight_eq_of_isDualPair C hy hx⟩, isDualPair_part _ hy⟩,
    ⟨z, tensorRight_eq_of_isDualPair' C hz hx⟩, isDualPair_part _ hz⟩

end FurtherProofs.MultifusionClassification
