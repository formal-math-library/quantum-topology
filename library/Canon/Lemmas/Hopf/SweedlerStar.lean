/-
An involution of Sweedler's four-dimensional Hopf algebra, in Mathlib's vocabulary.
-/
import Canon.Lemmas.Hopf.SweedlerRMatrix
import Mathlib.Algebra.Star.TensorProduct
import Mathlib.Data.ZMod.Basic

/-!
# An involution of Sweedler's Hopf algebra

Let `α` be an element of a commutative ring `R`. The linear map `σ` of Sweedler's Hopf algebra
with `σ 1 = 1`, `σ g = g`, `σ x = α g x` and `σ (g x) = -α x` reverses products, commutes with the
counit and with the antipode, and reverses the coproduct: `Δ (σ a) = ∑ σ a₂ ⊗ σ a₁`
(`Hopf.Sweedler.comul_starLin`). The order of the factors cannot be kept: the coordinate of
`(σ ⊗ σ)(Δ x)` along `g x ⊗ g` is `α`, that of `Δ (σ x)` is `0`. When `α² = -1` the map is an
involution, and `(σ ⊗ σ)(T_a) = T_{-a}` for the two-tensors `T_a` of the triangular structures.

Over the field with five elements, with the trivial involution of the scalars and `α = 2`, this
makes Sweedler's Hopf algebra a `*`-ring (`Hopf.Sweedler.starRing`) that is neither commutative
nor cocommutative. Its triangular structure `R_0 = 3 T_0` is unitary for `(a ⊗ b)* = b* ⊗ a*`,
and `R_a` is not for `a ≠ 0`. Over the complex numbers with the complex conjugation there is no
such model on this algebra: an involution `x ↦ c g x` would need `-|c|² = 1`.
-/

open TensorProduct

namespace Hopf

namespace Sweedler

variable {R : Type*} [CommRing R]

/-- The linear map `σ` with `σ 1 = 1`, `σ g = g`, `σ x = α g x` and `σ (g x) = -α x`. -/
def starLin (α : R) : Sweedler R →ₗ[R] Sweedler R where
  toFun a := ⟨a.coeffOne, a.coeffG, -(α * a.coeffGX), α * a.coeffX⟩
  map_add' a b := by ext <;> simp <;> ring
  map_smul' r a := by ext <;> simp <;> ring

/-- The map `σ` in coordinates. -/
theorem starLin_apply (α : R) (a : Sweedler R) :
    starLin α a = ⟨a.coeffOne, a.coeffG, -(α * a.coeffGX), α * a.coeffX⟩ := rfl

/-- `σ 1 = 1`. -/
@[simp] theorem starLin_one (α : R) : starLin α (1 : Sweedler R) = 1 := by
  ext <;> simp [starLin_apply]

/-- `σ g = g`. -/
@[simp] theorem starLin_g (α : R) : starLin α (g : Sweedler R) = g := by
  ext <;> simp [starLin_apply]

/-- `σ x = α g x`. -/
@[simp] theorem starLin_x (α : R) : starLin α (x : Sweedler R) = α • gx := by
  ext <;> simp [starLin_apply]

/-- `σ (g x) = -α x`. -/
@[simp] theorem starLin_gx (α : R) : starLin α (gx : Sweedler R) = -(α • x) := by
  ext <;> simp [starLin_apply]

/-- The map `σ` reverses products. -/
theorem starLin_mul (α : R) (a b : Sweedler R) :
    starLin α (a * b) = starLin α b * starLin α a := by
  ext <;> simp [starLin_apply] <;> ring

/-- The map `σ` is an involution when `α² = -1`. -/
theorem starLin_starLin {α : R} (hα : α * α = -1) (a : Sweedler R) :
    starLin α (starLin α a) = a := by
  ext
  · simp [starLin_apply]
  · simp [starLin_apply]
  · simp only [starLin_apply]
    linear_combination (-a.coeffX) * hα
  · simp only [starLin_apply]
    linear_combination (-a.coeffGX) * hα

/-- The map `σ` commutes with the counit. -/
theorem counit_starLin (α : R) (a : Sweedler R) :
    Coalgebra.counit (R := R) (starLin α a) = Coalgebra.counit (R := R) a := by
  simp [starLin_apply]

/-- The map `σ` commutes with the antipode. -/
theorem antipode_starLin (α : R) (a : Sweedler R) :
    HopfAlgebra.antipode R (starLin α a) = starLin α (HopfAlgebra.antipode R a) := by
  ext <;> simp [starLin_apply, antipode_apply]

/-- The map `σ` reverses the coproduct, as an identity of linear maps. -/
theorem comul_comp_starLin (α : R) :
    Coalgebra.comul ∘ₗ starLin α =
      (TensorProduct.comm R (Sweedler R) (Sweedler R)).toLinearMap ∘ₗ
        TensorProduct.map (starLin α) (starLin α) ∘ₗ Coalgebra.comul := by
  ext <;>
  simp [Algebra.TensorProduct.one_def, smul_tmul', tmul_smul, neg_tmul, tmul_neg, smul_add,
    add_comm]

/-- The map `σ` reverses the coproduct: `Δ (σ a) = ∑ σ a₂ ⊗ σ a₁`. -/
theorem comul_starLin (α : R) (a : Sweedler R) :
    Coalgebra.comul (R := R) (starLin α a) =
      TensorProduct.comm R (Sweedler R) (Sweedler R)
        (TensorProduct.map (starLin α) (starLin α) (Coalgebra.comul (R := R) a)) :=
  LinearMap.congr_fun (comul_comp_starLin α) a

/-- `Δ (σ x) = α (g x ⊗ 1 + g ⊗ g x)`. -/
theorem comul_starLin_x (α : R) :
    Coalgebra.comul (R := R) (starLin α (x : Sweedler R)) =
      α • ((gx : Sweedler R) ⊗ₜ[R] (1 : Sweedler R) + (g : Sweedler R) ⊗ₜ[R] gx) := by
  simp

/-- `(σ ⊗ σ)(Δ x) = α (g x ⊗ g + 1 ⊗ g x)`: the factors of `Δ (σ x)` in the other order. -/
theorem map_starLin_comul_x (α : R) :
    TensorProduct.map (starLin α) (starLin α) (Coalgebra.comul (R := R) (x : Sweedler R)) =
      α • ((gx : Sweedler R) ⊗ₜ[R] (g : Sweedler R) + (1 : Sweedler R) ⊗ₜ[R] gx) := by
  simp [smul_tmul', tmul_smul, smul_add]

/-- The order of the factors matters: `(σ ⊗ σ)(Δ x) ≠ Δ (σ x)` when `α ≠ 0`. -/
theorem map_starLin_comul_x_ne {α : R} (hα : α ≠ 0) :
    TensorProduct.map (starLin α) (starLin α) (Coalgebra.comul (R := R) (x : Sweedler R)) ≠
      Coalgebra.comul (R := R) (starLin α (x : Sweedler R)) := by
  intro h
  rw [map_starLin_comul_x, comul_starLin_x] at h
  have h' := congrArg (tensorCoeff coeffGXLin coeffGLin) h
  simp at h'
  exact hα h'

/-- `(σ ⊗ σ)(T_a) = T_{-a}` when `α² = -1`. -/
theorem map_starLin_rTensor {α : R} (hα : α * α = -1) (a : R) :
    TensorProduct.map (starLin α) (starLin α) (rTensor a) = rTensor (-a) := by
  have h1 : ∀ y z : Sweedler R, (α • y) ⊗ₜ[R] (α • z) = -(y ⊗ₜ[R] z) := fun y z => by
    rw [smul_tmul_smul, hα, neg_one_smul]
  simp only [rTensor, map_add, map_sub, map_smul, TensorProduct.map_tmul, starLin_one, starLin_g,
    starLin_x, starLin_gx, neg_tmul, tmul_neg, h1, neg_neg]
  module

/-- The coordinate of `R_a = h T_a` along `x ⊗ x` is `h a`. -/
theorem tensorCoeff_rMatrix (h a : R) :
    tensorCoeff coeffXLin coeffXLin (rMatrix h a) = h * a := by
  simp [rMatrix, rTensor]

/-- `(σ ⊗ σ)(R_0)₂₁ R_0 = 1` when `α² = -1` and `2 h = 1`. -/
theorem comm_map_starLin_rMatrix_mul {α h : R} (hα : α * α = -1) (hh : 2 * h = 1) :
    TensorProduct.comm R (Sweedler R) (Sweedler R)
        (TensorProduct.map (starLin α) (starLin α) (rMatrix h 0)) * rMatrix h 0 = 1 := by
  rw [rMatrix, map_smul, map_starLin_rTensor hα, neg_zero, ← rMatrix]
  exact comm_mul_rMatrix hh 0

/-- `(σ ⊗ σ)(R_a)₂₁ R_a = 1` forces `a = 0` when `α² = -1` and `2 h = 1`. -/
theorem eq_zero_of_comm_map_starLin_rMatrix_mul {α h a : R} (hα : α * α = -1) (hh : 2 * h = 1)
    (H : TensorProduct.comm R (Sweedler R) (Sweedler R)
        (TensorProduct.map (starLin α) (starLin α) (rMatrix h a)) * rMatrix h a = 1) : a = 0 := by
  rw [rMatrix, map_smul, map_starLin_rTensor hα, ← rMatrix] at H
  have h1 : TensorProduct.comm R (Sweedler R) (Sweedler R) (rMatrix h (-a)) =
      TensorProduct.comm R (Sweedler R) (Sweedler R) (rMatrix h a) :=
    left_inv_eq_right_inv H (rMatrix_mul_comm hh a) ▸ rfl
  have h2 := congrArg (tensorCoeff coeffXLin coeffXLin)
    ((TensorProduct.comm R (Sweedler R) (Sweedler R)).injective h1)
  rw [tensorCoeff_rMatrix, tensorCoeff_rMatrix] at h2
  linear_combination (-h2) - a * hh

/-! ### The field with five elements -/

section ZModFive

/-- The trivial involution of the field with five elements. -/
@[reducible] def trivialStarRing : StarRing (ZMod 5) := starRingOfComm

attribute [local instance] trivialStarRing

/-- Sweedler's Hopf algebra over the field with five elements is a `*`-ring for `g* = g`,
`x* = 2 g x` and `(g x)* = -2 x`. -/
@[reducible] def starRing : StarRing (Sweedler (ZMod 5)) where
  star := starLin 2
  star_involutive := starLin_starLin (by decide)
  star_mul := starLin_mul 2
  star_add := map_add _

attribute [local instance] starRing

/-- The involution is `σ` for `α = 2`. -/
theorem star_eq_starLin (a : Sweedler (ZMod 5)) : star a = starLin 2 a := rfl

/-- The involution of Sweedler's Hopf algebra over the field with five elements is linear. -/
theorem starModule : StarModule (ZMod 5) (Sweedler (ZMod 5)) where
  star_smul r a := map_smul (starLin (2 : ZMod 5)) r a

attribute [local instance] starModule

/-- The involution of the tensor square is `σ ⊗ σ`. -/
theorem star_eq_map_starLin (t : Sweedler (ZMod 5) ⊗[ZMod 5] Sweedler (ZMod 5)) :
    star t = TensorProduct.map (starLin (2 : ZMod 5)) (starLin 2) t := by
  induction t using TensorProduct.induction_on with
  | zero => rw [star_zero, map_zero]
  | tmul a b => rfl
  | add s t hs ht => rw [star_add, hs, ht, map_add]

/-- `g* = g`. -/
theorem star_g : star (g : Sweedler (ZMod 5)) = g := starLin_g 2

/-- `x* = 2 g x`. -/
theorem star_x : star (x : Sweedler (ZMod 5)) = (2 : ZMod 5) • gx := starLin_x 2

/-- `(g x)* = -2 x`. -/
theorem star_gx : star (gx : Sweedler (ZMod 5)) = -((2 : ZMod 5) • x) := starLin_gx 2

/-- The counit commutes with the involutions. -/
theorem counit_star (a : Sweedler (ZMod 5)) :
    Coalgebra.counit (R := ZMod 5) (star a) = star (Coalgebra.counit (R := ZMod 5) a) :=
  counit_starLin 2 a

/-- The antipode commutes with the involution. -/
theorem antipode_star (a : Sweedler (ZMod 5)) :
    HopfAlgebra.antipode (ZMod 5) (star a) = star (HopfAlgebra.antipode (ZMod 5) a) :=
  antipode_starLin 2 a

/-- The coproduct of the adjoint is the adjoint of the coproduct for the involution
`(a ⊗ b)* = b* ⊗ a*` of the tensor square. -/
theorem comul_star (a : Sweedler (ZMod 5)) :
    Coalgebra.comul (R := ZMod 5) (star a) =
      TensorProduct.comm (ZMod 5) (Sweedler (ZMod 5)) (Sweedler (ZMod 5))
        (star (Coalgebra.comul (R := ZMod 5) a)) := by
  rw [star_eq_map_starLin]
  exact comul_starLin 2 a

/-- `Δ (x*) = 2 (g x ⊗ 1 + g ⊗ g x)`. -/
theorem comul_star_x :
    Coalgebra.comul (R := ZMod 5) (star (x : Sweedler (ZMod 5))) =
      (2 : ZMod 5) • ((gx : Sweedler (ZMod 5)) ⊗ₜ[ZMod 5] (1 : Sweedler (ZMod 5)) +
        (g : Sweedler (ZMod 5)) ⊗ₜ[ZMod 5] gx) :=
  comul_starLin_x 2

/-- For the involution `(a ⊗ b)* = a* ⊗ b*` of the tensor square, which keeps the order of the
factors, the coproduct of `x*` is not the adjoint of the coproduct of `x`. -/
theorem star_comul_x_ne :
    star (Coalgebra.comul (R := ZMod 5) (x : Sweedler (ZMod 5))) ≠
      Coalgebra.comul (R := ZMod 5) (star (x : Sweedler (ZMod 5))) := by
  rw [star_eq_map_starLin]
  exact map_starLin_comul_x_ne (by decide)

/-- The triangular structure `R_0 = 3 (1 ⊗ 1 + 1 ⊗ g + g ⊗ 1 - g ⊗ g)` is unitary for the
involution `(a ⊗ b)* = b* ⊗ a*` of the tensor square. -/
theorem comm_star_rMatrix_mul :
    TensorProduct.comm (ZMod 5) (Sweedler (ZMod 5)) (Sweedler (ZMod 5))
        (star (rMatrix (3 : ZMod 5) 0)) * rMatrix (3 : ZMod 5) 0 = 1 := by
  rw [star_eq_map_starLin]
  exact comm_map_starLin_rMatrix_mul (by decide) (by decide)

/-- The triangular structure `R_a` is unitary for the involution `(a ⊗ b)* = b* ⊗ a*` of the
tensor square only if `a = 0`. -/
theorem eq_zero_of_comm_star_rMatrix_mul {a : ZMod 5}
    (H : TensorProduct.comm (ZMod 5) (Sweedler (ZMod 5)) (Sweedler (ZMod 5))
        (star (rMatrix (3 : ZMod 5) a)) * rMatrix (3 : ZMod 5) a = 1) : a = 0 := by
  rw [star_eq_map_starLin] at H
  exact eq_zero_of_comm_map_starLin_rMatrix_mul (by decide) (by decide) H

end ZModFive

end Sweedler

end Hopf
