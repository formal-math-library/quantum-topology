/-
Fox derivatives at a representation of a free group.
-/
import Mathlib.Data.Matrix.Block
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Fox derivatives at a representation

A representation `ρ` of a free group by square matrices and a word `w` give the Fox derivatives
`∂w/∂xᵢ`, read at `ρ`: the unique crossed homomorphism with `∂xⱼ/∂xᵢ = δᵢⱼ`.  It is the upper
right block of the representation `xᵢ ↦ [ρ xᵢ, Eᵢ; 0, 1]` by block matrices.

* `Gauge.SplittingTorsion.fox`, `Gauge.SplittingTorsion.foxJacobian`,
  `Gauge.SplittingTorsion.foxColumn`.
* `Gauge.SplittingTorsion.foxJacobian_comp`: the chain rule.
* `Gauge.SplittingTorsion.fox_mul_foxColumn`: the fundamental identity.
-/

open Matrix

namespace Gauge.SplittingTorsion

variable {ι κ μ n R : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R]

/-- The columns of the generator `i`: the identity in the block of `i`, zero in the others. -/
def generatorRow (i : ι) : Matrix n (ι × n) R :=
  fun a p => if p.1 = i ∧ a = p.2 then 1 else 0

/-- The value at a generator of the representation by block matrices. -/
def foxUnit (ρ : FreeGroup ι →* Matrix n n R) (i : ι) : (Matrix (n ⊕ ι × n) (n ⊕ ι × n) R)ˣ where
  val := fromBlocks (ρ (.of i)) (generatorRow i) 0 1
  inv := fromBlocks (ρ (.of i)⁻¹) (-(ρ (.of i)⁻¹ * generatorRow i)) 0 1
  val_inv := by
    rw [fromBlocks_multiply, ← fromBlocks_one]
    simp [← map_mul, ← Matrix.mul_assoc]
  inv_val := by
    rw [fromBlocks_multiply, ← fromBlocks_one]
    simp [← map_mul]

/-- The Fox derivatives of `w` at `ρ`, as one row of blocks. -/
def fox (ρ : FreeGroup ι →* Matrix n n R) (w : FreeGroup ι) : Matrix n (ι × n) R :=
  (FreeGroup.lift (foxUnit ρ) w).val.toBlocks₁₂

/-- The Fox Jacobian at `ρ` of a family of words. -/
def foxJacobian (ρ : FreeGroup ι →* Matrix n n R) (w : κ → FreeGroup ι) :
    Matrix (κ × n) (ι × n) R :=
  fun p q => fox ρ (w p.1) p.2 q

/-- The column of the blocks `ρ xᵢ - 1`. -/
def foxColumn (ρ : FreeGroup ι →* Matrix n n R) : Matrix (ι × n) n R :=
  fun p b => (ρ (.of p.1) - 1) p.2 b

variable (ρ : FreeGroup ι →* Matrix n n R)

theorem lift_foxUnit (w : FreeGroup ι) :
    (FreeGroup.lift (foxUnit ρ) w).val = fromBlocks (ρ w) (fox ρ w) 0 1 := by
  suffices ∃ X, (FreeGroup.lift (foxUnit ρ) w).val = fromBlocks (ρ w) X 0 1 by
    obtain ⟨X, hX⟩ := this
    rw [fox, hX, toBlocks_fromBlocks₁₂]
  induction w using FreeGroup.induction_on with
  | C1 => exact ⟨0, by simp [fromBlocks_one]⟩
  | of i => exact ⟨generatorRow i, by simp [foxUnit]⟩
  | inv_of i _ => exact ⟨-(ρ (.of i)⁻¹ * generatorRow i), by simp [foxUnit]⟩
  | mul x y hx hy =>
    obtain ⟨X, hX⟩ := hx
    obtain ⟨Y, hY⟩ := hy
    exact ⟨ρ x * Y + X, by simp [hX, hY, fromBlocks_multiply]⟩

@[simp]
theorem fox_of (i : ι) : fox ρ (.of i) = generatorRow i := by
  simp [fox, foxUnit]

theorem fox_mul (x y : FreeGroup ι) : fox ρ (x * y) = fox ρ x + ρ x * fox ρ y := by
  have h := lift_foxUnit ρ (x * y)
  rw [_root_.map_mul, Units.val_mul, lift_foxUnit, lift_foxUnit, fromBlocks_multiply] at h
  have := congrArg toBlocks₁₂ h
  simp only [toBlocks_fromBlocks₁₂, Matrix.mul_one] at this
  rw [← this, add_comm]

@[simp]
theorem fox_one : fox ρ 1 = 0 := by
  have h := fox_mul ρ 1 1
  rw [one_mul, _root_.map_one, Matrix.one_mul] at h
  simpa using h

theorem fox_inv (x : FreeGroup ι) : fox ρ x⁻¹ = -(ρ x⁻¹ * fox ρ x) := by
  have h := fox_mul ρ x⁻¹ x
  rw [inv_mul_cancel, fox_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- A relator of `ρ` conjugated by `c` has the derivatives of the relator, moved by `ρ c`. -/
theorem fox_conj {r : FreeGroup ι} (c : FreeGroup ι) (hr : ρ r = 1) :
    fox ρ (c * r * c⁻¹) = ρ c * fox ρ r := by
  rw [fox_mul, fox_mul, fox_inv, _root_.map_mul, hr, Matrix.mul_one, Matrix.mul_neg,
    ← Matrix.mul_assoc, ← _root_.map_mul, mul_inv_cancel, _root_.map_one, Matrix.one_mul,
    add_comm (fox ρ c), add_neg_cancel_right]

omit [Fintype ι] [Fintype n] in
@[simp]
theorem generatorRow_apply (i : ι) (a : n) (p : ι × n) :
    generatorRow (R := R) i a p = if p = (i, a) then 1 else 0 := by
  rcases p with ⟨j, b⟩
  simp only [generatorRow, Prod.mk.injEq]
  exact if_congr (and_congr Iff.rfl eq_comm) rfl rfl

theorem generatorRow_mul {m : Type*} (i : ι) (A : Matrix (ι × n) m R) :
    generatorRow (n := n) i * A = A.submatrix (Prod.mk i) id := by
  ext a b
  simp [Matrix.mul_apply]

/-- **The fundamental identity.** -/
theorem fox_mul_foxColumn (w : FreeGroup ι) : fox ρ w * foxColumn ρ = ρ w - 1 := by
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of i => rw [fox_of, generatorRow_mul]; rfl
  | inv_of i h =>
    rw [fox_inv, Matrix.neg_mul, Matrix.mul_assoc, h, Matrix.mul_sub, ← _root_.map_mul,
      inv_mul_cancel, _root_.map_one, Matrix.mul_one, neg_sub]
  | mul x y hx hy =>
    rw [fox_mul, Matrix.add_mul, Matrix.mul_assoc, hx, hy, Matrix.mul_sub, Matrix.mul_one,
      _root_.map_mul, sub_add_sub_cancel']

/-- The Fox Jacobian carries the column of `ρ` to that of the composite. -/
theorem foxJacobian_mul_foxColumn [Fintype κ] [DecidableEq κ] (w : κ → FreeGroup ι) :
    foxJacobian ρ w * foxColumn ρ = foxColumn (ρ.comp (FreeGroup.lift w)) := by
  ext p b
  have h := congrFun₂ (fox_mul_foxColumn ρ (w p.1)) p.2 b
  simpa [foxJacobian, foxColumn, Matrix.mul_apply] using h

/-- **The chain rule** for the derivatives of one word. -/
theorem fox_lift [Fintype κ] [DecidableEq κ] (w : κ → FreeGroup ι) (v : FreeGroup κ) :
    fox ρ (FreeGroup.lift w v) = fox (ρ.comp (FreeGroup.lift w)) v * foxJacobian ρ w := by
  induction v using FreeGroup.induction_on with
  | C1 => simp
  | of i => rw [fox_of, generatorRow_mul, FreeGroup.lift_apply_of]; rfl
  | inv_of i h =>
    rw [_root_.map_inv, fox_inv, h, fox_inv (ρ.comp (FreeGroup.lift w)), Matrix.neg_mul,
      Matrix.mul_assoc]
    simp
  | mul x y hx hy =>
    rw [_root_.map_mul, fox_mul, hx, hy, fox_mul, Matrix.add_mul, Matrix.mul_assoc]
    simp

/-- **The chain rule.** -/
theorem foxJacobian_comp [Fintype κ] [DecidableEq κ] (w : κ → FreeGroup ι)
    (v : μ → FreeGroup κ) :
    foxJacobian ρ (FreeGroup.lift w ∘ v) =
      foxJacobian (ρ.comp (FreeGroup.lift w)) v * foxJacobian ρ w := by
  ext p q
  simpa [foxJacobian, Matrix.mul_apply] using congrFun₂ (fox_lift ρ w (v p.1)) p.2 q

@[simp]
theorem foxJacobian_of : foxJacobian ρ FreeGroup.of = 1 := by
  ext p q
  simp [foxJacobian, Matrix.one_apply, eq_comm]

end Gauge.SplittingTorsion
