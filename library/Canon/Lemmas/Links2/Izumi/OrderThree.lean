import Canon.Lemmas.Links2.Izumi.Family
import Canon.Published2.Haagerup.StructureConstants
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# Izumi's equations for the group of order three

The structure constants lie in the ring `ℤ[d, τ]` with `d² = 3 d + 1` and `τ² = τ - d`, up to the
factor `1 / 3`. Izumi's equations for them are finitely many equations between elements of this
ring.
-/

noncomputable section

open Finset

namespace Published2.Haagerup

/-- The ring `ℤ[d]` with `d² = 3 d + 1`. -/
abbrev DimRing : Type := QuadraticAlgebra ℤ 1 3

/-- The ring `ℤ[d, τ]` with `τ² = τ - d`. -/
abbrev ConstRing : Type := QuadraticAlgebra DimRing ⟨0, -1⟩ 1

/-- The structure constants times `3`. -/
def constTable (h k : ZMod 3) : ConstRing :=
  ⟨⟨-2, 1⟩, 0⟩ * if (h, k) = (0, 0) then ⟨⟨-2, 1⟩, 0⟩ else if (h, k) = (1, 2) then ⟨0, 1⟩
    else if (h, k) = (2, 1) then ⟨1, -1⟩ else -1

theorem constTable_rotate : ∀ h k, constTable (-k) (h - k) = constTable h k := by
  decide +kernel

theorem sum_constTable_zero : ∑ h, constTable h 0 = -(3 * ⟨⟨-3, 1⟩, 0⟩) := by
  decide +kernel

theorem sum_constTable_mul : ∀ h k m, ∑ g, constTable (h + g) m * constTable m (k + g) =
    9 * ((if h = k then 1 else 0) - if m = 0 then ⟨⟨-3, 1⟩, 0⟩ else 0) := by
  decide +kernel

theorem constTable_quartic : ∀ h x z, (if x = 0 then 27 * (⟨⟨-3, 1⟩, 0⟩ * constTable z (-h)) else 0) +
    (if z = 0 then 27 * (⟨⟨-3, 1⟩, 0⟩ * constTable (-h) x) else 0) +
    ∑ a, ∑ b, constTable (a + h) (b + h) * constTable a x * constTable z b *
      constTable (x + b + h) (z + a + h) = 27 * constTable (x + h) (z + h) := by
  decide +kernel

/-! ### The values in the complex numbers -/

theorem dim_eq : Izumi.dim (ZMod 3) = (3 + √13) / 2 := by
  norm_num [Izumi.dim, ZMod.card]

theorem coe_dim_sq : (Izumi.dim (ZMod 3) : ℂ) ^ 2 = 3 * Izumi.dim (ZMod 3) + 1 := by
  have h := Izumi.dim_sq (ZMod 3)
  rw [ZMod.card] at h
  exact_mod_cast h

/-- The ring homomorphism with the value `d`. -/
def evalDim : DimRing →+* ℂ :=
  (QuadraticAlgebra.lift (R := ℤ) (a := 1) (b := 3) ⟨(Izumi.dim (ZMod 3) : ℂ), by
    have := coe_dim_sq
    simp only [one_smul, zsmul_eq_mul, Int.cast_ofNat]
    linear_combination this⟩).toRingHom

theorem evalDim_mk (x y : ℤ) : evalDim ⟨x, y⟩ = x + y * Izumi.dim (ZMod 3) := by
  simp [evalDim, QuadraticAlgebra.lift]

/-- The number `τ`. -/
def tau : ℂ := (1 + Complex.I * √(4 * Izumi.dim (ZMod 3) - 1)) / 2

theorem tau_sq : tau ^ 2 = tau - Izumi.dim (ZMod 3) := by
  have h0 : (0 : ℝ) ≤ 4 * Izumi.dim (ZMod 3) - 1 := by
    have : (0 : ℝ) ≤ √13 := Real.sqrt_nonneg _
    rw [dim_eq]
    linarith
  have h1 : (√(4 * Izumi.dim (ZMod 3) - 1) : ℂ) ^ 2 = 4 * Izumi.dim (ZMod 3) - 1 := by
    exact_mod_cast Real.sq_sqrt h0
  rw [tau]
  linear_combination (√(4 * Izumi.dim (ZMod 3) - 1) : ℂ) ^ 2 / 4 * Complex.I_sq - h1 / 4

/-- The ring homomorphism with the values `d` and `τ`. -/
def evalConst : ConstRing →+* ℂ where
  toFun z := evalDim z.re + evalDim z.im * tau
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_zero' := by simp
  map_add' x y := by
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]
    ring
  map_mul' x y := by
    have h : evalDim ⟨0, -1⟩ = -(Izumi.dim (ZMod 3) : ℂ) := by
      rw [evalDim_mk]
      push_cast
      ring
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_add, map_mul, h, map_one]
    linear_combination -(evalDim x.im * evalDim y.im) * tau_sq

theorem evalConst_mk (x y z w : ℤ) : evalConst ⟨⟨x, y⟩, ⟨z, w⟩⟩ =
    x + y * Izumi.dim (ZMod 3) + (z + w * Izumi.dim (ZMod 3)) * tau := by
  change evalDim ⟨x, y⟩ + evalDim ⟨z, w⟩ * tau = _
  rw [evalDim_mk, evalDim_mk]

theorem dim_sub_one_ne_zero : (Izumi.dim (ZMod 3) - 1 : ℂ) ≠ 0 := fun h => by
  have := coe_dim_sq
  rw [sub_eq_zero.1 h] at this
  norm_num at this

theorem dim_inv : (Izumi.dim (ZMod 3) : ℂ)⁻¹ = Izumi.dim (ZMod 3) - 3 :=
  inv_eq_of_mul_eq_one_right (by linear_combination coe_dim_sq)

theorem dim_sub_one_inv : (Izumi.dim (ZMod 3) - 1 : ℂ)⁻¹ = (Izumi.dim (ZMod 3) - 2) / 3 :=
  inv_eq_of_mul_eq_one_right (by linear_combination coe_dim_sq / 3)

theorem evalConst_dim_inv : evalConst ⟨⟨-3, 1⟩, 0⟩ = (Izumi.dim (ZMod 3) : ℂ)⁻¹ := by
  refine (evalConst_mk (-3) 1 0 0).trans ?_
  rw [dim_inv]
  push_cast
  ring

/-- The structure constants in terms of the table. -/
theorem structureConstant_eq (h k : ZMod 3) : structureConstant h k = evalConst (constTable h k) / 3 := by
  have e1 : evalConst ⟨⟨-2, 1⟩, 0⟩ = Izumi.dim (ZMod 3) - 2 := by
    refine (evalConst_mk (-2) 1 0 0).trans ?_
    push_cast
    ring
  have e2 : evalConst ⟨0, 1⟩ = tau := by
    refine (evalConst_mk 0 0 1 0).trans ?_
    push_cast
    ring
  have e3 : evalConst ⟨1, -1⟩ = 1 - tau := by
    refine (evalConst_mk 1 0 (-1) 0).trans ?_
    push_cast
    ring
  rw [structureConstant, constTable, map_mul, apply_ite evalConst, apply_ite evalConst, apply_ite evalConst,
    e1, e2, e3, map_neg, map_one, dim_sub_one_inv, tau]
  split_ifs <;> ring

theorem star_structureConstant (h k : ZMod 3) :
    star (structureConstant h k) = structureConstant k h := by
  have e1 : ∀ h k : ZMod 3, ((h, k) = (0, 0) ↔ (k, h) = (0, 0)) ∧ ((h, k) = (1, 2) ↔ (k, h) = (2, 1)) ∧
      ((h, k) = (2, 1) ↔ (k, h) = (1, 2)) ∧ ¬ ((h, k) = (1, 2) ∧ (h, k) = (2, 1)) := by
    decide
  obtain ⟨a1, a2, a3, a4⟩ := e1 h k
  rw [structureConstant, structureConstant]
  simp only [a1, a2, a3]
  rw [a2, a3] at a4
  split_ifs with c1 c2 c3
  all_goals first | exact absurd ⟨‹_›, ‹_›⟩ a4 | simp [sub_eq_add_neg]

/-- The structure constants solve Izumi's equations. -/
theorem isSolution_structureConstant : Izumi.IsSolution structureConstant where
  star_apply := star_structureConstant
  rotate h k := by rw [structureConstant_eq, structureConstant_eq, constTable_rotate]
  sum_zero := by
    have h := congrArg evalConst sum_constTable_zero
    rw [map_sum, map_neg, map_mul, evalConst_dim_inv, map_ofNat] at h
    simp only [structureConstant_eq, ← sum_div, h]
    ring
  sum_mul h k m := by
    have h1 := congrArg evalConst (sum_constTable_mul h k m)
    simp only [map_sum, map_mul, map_sub, apply_ite evalConst, map_one, map_zero, evalConst_dim_inv, map_ofNat]
      at h1
    simp only [structureConstant_eq, div_mul_div_comm, ← sum_div, h1]
    ring
  quartic h x z := by
    have h1 := congrArg evalConst (constTable_quartic h x z)
    simp only [map_sum, map_mul, map_add, apply_ite evalConst, map_zero, evalConst_dim_inv, map_ofNat] at h1
    simp only [structureConstant_eq, div_mul_div_comm, ← sum_div]
    split_ifs at h1 ⊢ <;> linear_combination h1 / 81

end Published2.Haagerup
