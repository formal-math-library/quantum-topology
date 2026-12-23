/-
The convolution ring of functions on lists.
-/
import Canon.Lemmas.BorderedKnot.CancellationModule
import Mathlib.Data.Matrix.Mul

/-!
# The convolution ring of functions on lists

Functions on lists with values in a ring are multiplied by cutting the list into two parts.  For
lists of elements of a basis of a differential algebra over the field with two elements, and
values in a differential algebra, they carry a differential, which is a derivation.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `FurtherTheory.Convolution`: the ring.
* `FurtherTheory.Convolution.boundary`: its differential for the algebras of slices.

## Main results

* `FurtherTheory.Convolution.boundary_mul`: the differential is a derivation.
-/

namespace FurtherTheory

open BorderedKnot BorderedKnot.Coefficients

/-- Functions on lists of elements of `α` with values in `A`, multiplied by cutting the list. -/
def Convolution (α A : Type*) : Type _ := List α → A

namespace Convolution

variable {α A : Type*} [Ring A]

instance : AddCommGroup (Convolution α A) := inferInstanceAs (AddCommGroup (List α → A))

/-- A convolution product cuts the list. -/
instance : Mul (Convolution α A) := ⟨fun f g as => splitSum (fun u v => f u * g v) as⟩

open Classical in
/-- The unit of convolution is supported on the empty list. -/
noncomputable instance : One (Convolution α A) := ⟨fun as => if as = [] then 1 else 0⟩

/-- The value of a product. -/
theorem mul_apply (f g : Convolution α A) (as : List α) :
    (f * g) as = splitSum (fun u v => f u * g v) as := rfl

/-- The value of a sum. -/
theorem add_apply (f g : Convolution α A) (as : List α) : (f + g) as = f as + g as := rfl

/-- The value of zero. -/
theorem zero_apply (as : List α) : (0 : Convolution α A) as = 0 := rfl

open Classical in
/-- The value of one. -/
theorem one_apply (as : List α) : (1 : Convolution α A) as = if as = [] then 1 else 0 := rfl

/-- Products from the left of a cutting sum. -/
theorem mul_splitSum (a : A) (f : List α → List α → A) (as : List α) :
    a * splitSum f as = splitSum (fun u v => a * f u v) as :=
  map_splitSum (AddMonoidHom.mulLeft a) f as

/-- Products from the right of a cutting sum. -/
theorem splitSum_mul (a : A) (f : List α → List α → A) (as : List α) :
    splitSum f as * a = splitSum (fun u v => f u v * a) as :=
  map_splitSum (AddMonoidHom.mulRight a) f as

noncomputable instance : Ring (Convolution α A) :=
  { (inferInstance : AddCommGroup (Convolution α A)), (inferInstance : Mul (Convolution α A)),
    (inferInstance : One (Convolution α A)) with
    left_distrib := fun f g h => funext fun as => by
      simp only [mul_apply, add_apply, mul_add, splitSum_add]
    right_distrib := fun f g h => funext fun as => by
      simp only [mul_apply, add_apply, add_mul, splitSum_add]
    zero_mul := fun f => funext fun as => by simp [mul_apply, zero_apply]
    mul_zero := fun f => funext fun as => by simp [mul_apply, zero_apply]
    mul_assoc := fun f g h => funext fun as => by
      simp only [mul_apply, splitSum_mul, mul_splitSum, mul_assoc]
      exact (splitSum_assoc (fun u t v => f u * (g t * h v)) as).symm
    one_mul := fun f => funext fun as => by
      rw [mul_apply, splitSum_of_fst _ as fun a u v => by simp [one_apply]]
      simp [one_apply]
    mul_one := fun f => funext fun as => by
      rw [mul_apply, splitSum_of_snd _ as fun u a v => by simp [one_apply]]
      simp [one_apply] }

section Boundary

open SliceAlgebra

variable {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ}

/-- Linear extensions of a sum. -/
theorem extend_add {α P : Type*} [AddCommGroup P] [Module (ZMod 2) P] (f g : List α → P)
    (v : List α →₀ ZMod 2) : Coefficients.extend (fun l => f l + g l) v =
      Coefficients.extend f v + Coefficients.extend g v := by
  simp only [Coefficients.extend, Finsupp.linearCombination_apply, smul_add, Finsupp.sum_add]

/-- The differential of the convolution ring: that of the values and that of the lists. -/
noncomputable def boundary : Convolution (PureElement m₁ k₁ S₁) (SliceAlgebra m₂ k₂ S₂) →+
    Convolution (PureElement m₁ k₁ S₁) (SliceAlgebra m₂ k₂ S₂) :=
  AddMonoidHom.mk' (fun f as => differential (f as) +
    Coefficients.extend f (barD mulCoef diffCoef as)) fun f g => funext fun as =>
      (congrArg₂ (· + ·) (map_add differential (f as) (g as)) (extend_add f g _)).trans
        (add_add_add_comm _ _ _ _)

/-- The value of the differential. -/
theorem boundary_apply (f : Convolution (PureElement m₁ k₁ S₁) (SliceAlgebra m₂ k₂ S₂))
    (as : List (PureElement m₁ k₁ S₁)) :
    boundary f as = differential (f as) + Coefficients.extend f (barD mulCoef diffCoef as) := rfl

/-- The differential is a derivation. -/
theorem boundary_mul (f g : Convolution (PureElement m₁ k₁ S₁) (SliceAlgebra m₂ k₂ S₂)) :
    boundary (f * g) = boundary f * g + f * boundary g := funext fun as => by
  have hl : ∀ (a : SliceAlgebra m₂ k₂ S₂) (h : List (PureElement m₁ k₁ S₁) → SliceAlgebra m₂ k₂ S₂)
      (w : List (PureElement m₁ k₁ S₁) →₀ ZMod 2),
      Coefficients.extend (fun l => a * h l) w = a * Coefficients.extend h w := fun a h w => by
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => simp only [map_add, hv, hw, mul_add]
    | single l c => simp only [Coefficients.extend, Finsupp.linearCombination_single, mul_smul']
  have hr : ∀ (a : SliceAlgebra m₂ k₂ S₂) (h : List (PureElement m₁ k₁ S₁) → SliceAlgebra m₂ k₂ S₂)
      (w : List (PureElement m₁ k₁ S₁) →₀ ZMod 2),
      Coefficients.extend (fun l => h l * a) w = Coefficients.extend h w * a := fun a h w => by
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => simp only [map_add, hv, hw, add_mul]
    | single l c => simp only [Coefficients.extend, Finsupp.linearCombination_single, smul_mul']
  have h1 : differential ((f * g) as) =
      splitSum (fun u v => differential (f u) * g v + f u * differential (g v)) as := by
    rw [mul_apply]
    refine (map_splitSum (differential : SliceAlgebra m₂ k₂ S₂ →ₗ[ZMod 2] _).toAddMonoidHom _ as).trans ?_
    exact splitSum_congr as fun u v => differential_mul _ _
  have h2 : Coefficients.extend (f * g) (barD mulCoef diffCoef as) = splitSum (fun u v =>
      Coefficients.extend f (barD mulCoef diffCoef u) * g v +
        f u * Coefficients.extend g (barD mulCoef diffCoef v)) as := by
    refine (extend_splitSum_barD mulCoef diffCoef (fun u v => f u * g v) as).trans ?_
    exact splitSum_congr as fun u v => congrArg₂ _ (hr _ _ _) (hl _ _ _)
  rw [boundary_apply, h1, h2, add_apply, mul_apply, mul_apply, ← splitSum_add, ← splitSum_add]
  refine splitSum_congr as fun u v => ?_
  rw [boundary_apply, boundary_apply, add_mul, mul_add]
  abel

end Boundary

end Convolution

end FurtherTheory
