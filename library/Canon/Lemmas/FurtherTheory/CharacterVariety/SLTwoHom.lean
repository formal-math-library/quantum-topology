/-
Homomorphisms from the special linear group of degree two.
-/
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.LinearCombination

/-!
# Homomorphisms from `SL₂`

Over a field in which every element is a square a homomorphism from `SL₂` to a monoid is given by
its values `x s`, `y t` on the two kinds of transvections: additive families that obey the relations
of a torus `h` and of `w = x 1 * y (-1) * x 1`.

* `FurtherTheory.exists_monoidHom_slTwo`: the homomorphism, by the decomposition of Bruhat.
-/

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace FurtherTheory

variable {K M : Type*} [Field K] [Monoid M]

/-- The matrix `[0, 1; -1, 0]`. -/
def weylMatrix (K : Type*) [Field K] : SL(2, K) :=
  ⟨!![0, 1; -1, 0], by simp⟩

theorem weylMatrix_coe : (weylMatrix K : Matrix (Fin 2) (Fin 2) K) = !![0, 1; -1, 0] :=
  rfl

section Bruhat

variable {x : K → M} {h : K →* M} {w : M}

open scoped Classical in
/-- The value at a matrix of `SL₂` in terms of its decomposition of Bruhat. -/
noncomputable def bruhatValue (x : K → M) (h : K →* M) (w : M) (g : SL(2, K)) : M :=
  if g 1 0 = 0 then h (g 0 0) * x (g 0 1 / g 0 0)
  else x (g 0 0 / g 1 0) * w * h (-g 1 0) * x (g 1 1 / g 1 0)

theorem bruhatValue_one (hx0 : x 0 = 1) : bruhatValue x h w 1 = 1 := by
  simp [bruhatValue, hx0]

variable (hadd : ∀ s t, x (s + t) = x s * x t)
  (hhx : ∀ u s, u ≠ 0 → h u * x s = x (u ^ 2 * s) * h u)
include hadd hhx

theorem bruhatValue_transvection_mul (s : K) (g : SL(2, K)) :
    bruhatValue x h w (transvection zero_ne_one s * g) = x s * bruhatValue x h w g := by
  have e00 : (transvection (zero_ne_one : (0 : Fin 2) ≠ 1) s * g) 0 0 = g 0 0 + s * g 1 0 := by
    simp [transvection_coe, Matrix.mul_apply, Fin.sum_univ_two]
  have e01 : (transvection (zero_ne_one : (0 : Fin 2) ≠ 1) s * g) 0 1 = g 0 1 + s * g 1 1 := by
    simp [transvection_coe, Matrix.mul_apply, Fin.sum_univ_two]
  have e10 : (transvection (zero_ne_one : (0 : Fin 2) ≠ 1) s * g) 1 0 = g 1 0 := by
    simp [transvection_coe, Matrix.mul_apply, Fin.sum_univ_two]
  have e11 : (transvection (zero_ne_one : (0 : Fin 2) ≠ 1) s * g) 1 1 = g 1 1 := by
    simp [transvection_coe, Matrix.mul_apply, Fin.sum_univ_two]
  have hdet := Matrix.det_fin_two g.1
  rw [g.2] at hdet
  rw [bruhatValue, bruhatValue, e00, e01, e10, e11]
  split_ifs with hc
  · have ha : g 0 0 ≠ 0 := fun ha => by simp [ha, hc] at hdet
    have hd : g 1 1 = (g 0 0)⁻¹ := by
      rw [hc, mul_zero, sub_zero] at hdet
      exact eq_inv_of_mul_eq_one_right hdet.symm
    rw [hc, mul_zero, add_zero, ← mul_assoc, add_div, add_comm, hadd, ← mul_assoc, hhx _ _ ha, hd]
    congr 3
    field_simp
  · rw [add_div, mul_div_cancel_right₀ _ hc, add_comm, hadd]
    simp only [mul_assoc]

theorem bruhatValue_weylMatrix_mul (hx0 : x 0 = 1) (hww : w * w = h (-1))
    (hwxw : ∀ s, s ≠ 0 → w * x s * w = x (-s⁻¹) * w * h (-s) * x (-s⁻¹)) (g : SL(2, K)) :
    bruhatValue x h w (weylMatrix K * g) = w * bruhatValue x h w g := by
  have e00 : (weylMatrix K * g) 0 0 = g 1 0 := by
    simp [weylMatrix_coe, Matrix.mul_apply, Fin.sum_univ_two]
  have e01 : (weylMatrix K * g) 0 1 = g 1 1 := by
    simp [weylMatrix_coe, Matrix.mul_apply, Fin.sum_univ_two]
  have e10 : (weylMatrix K * g) 1 0 = -g 0 0 := by
    simp [weylMatrix_coe, Matrix.mul_apply, Fin.sum_univ_two]
  have e11 : (weylMatrix K * g) 1 1 = -g 0 1 := by
    simp [weylMatrix_coe, Matrix.mul_apply, Fin.sum_univ_two]
  have hdet := Matrix.det_fin_two g.1
  rw [g.2] at hdet
  rw [bruhatValue, bruhatValue, e00, e01, e10, e11]
  by_cases hc : g 1 0 = 0
  · have ha : g 0 0 ≠ 0 := fun ha => by simp [ha, hc] at hdet
    rw [if_neg (neg_ne_zero.2 ha), if_pos hc, hc, zero_div, hx0, one_mul, neg_neg, neg_div_neg_eq,
      mul_assoc]
  rw [if_neg hc]
  by_cases ha : g 0 0 = 0
  · rw [if_pos (by rw [ha, neg_zero]), ha, zero_div, hx0, one_mul, ← mul_assoc, ← mul_assoc, hww,
      ← map_mul, neg_one_mul, neg_neg]
  · have e1 : x (-(g 1 0 / g 0 0)) * h (-g 1 0) = h (-g 1 0) * x (-(g 1 0 * g 0 0)⁻¹) := by
      rw [hhx _ _ (neg_ne_zero.2 hc)]
      congr 2
      field_simp
    have e2 : g 0 1 / g 0 0 = -(g 1 0 * g 0 0)⁻¹ + g 1 1 / g 1 0 := by
      field_simp
      linear_combination hdet
    have e3 : h (-(g 0 0 / g 1 0)) * h (-g 1 0) = h (g 0 0) := by
      rw [← map_mul]
      congr 1
      field_simp
    rw [if_neg (neg_ne_zero.2 ha), neg_neg, neg_div_neg_eq, e2, hadd, ← mul_assoc w, ← mul_assoc w,
      ← mul_assoc w, hwxw _ (div_ne_zero ha hc), inv_div, mul_assoc _ (x _) (h _), e1, ← e3, div_neg]
    simp only [mul_assoc]

end Bruhat

theorem transvection_one_zero_eq (t : K) :
    transvection (one_ne_zero : (1 : Fin 2) ≠ 0) t =
      weylMatrix K * (transvection zero_ne_one (-t) *
        (weylMatrix K * (weylMatrix K * weylMatrix K))) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  simp [weylMatrix_coe, transvection_coe, Matrix.mul_apply, Fin.sum_univ_two]

/-- **A homomorphism from `SL₂`** over a field in which every element is a square is given by
additive families `x`, `y` and a torus `h` that obey the relations of `w = x 1 * y (-1) * x 1`. -/
theorem exists_monoidHom_slTwo (hK : ∀ a : K, IsSquare a) {x y : K → M} (h : K →* M)
    (hx0 : x 0 = 1) (hxadd : ∀ s t, x (s + t) = x s * x t)
    (hy0 : y 0 = 1) (hyadd : ∀ s t, y (s + t) = y s * y t)
    (hhx : ∀ u s, u ≠ 0 → h u * x s = x (u ^ 2 * s) * h u)
    (hwx : ∀ s, x 1 * y (-1) * x 1 * x s = y (-s) * (x 1 * y (-1) * x 1))
    (hwh : ∀ u, u ≠ 0 → x 1 * y (-1) * x 1 * h u = h u⁻¹ * (x 1 * y (-1) * x 1)) :
    ∃ φ : SL(2, K) →* M, (∀ s, φ (transvection zero_ne_one s) = x s) ∧
      ∀ t, φ (transvection one_ne_zero t) = y t := by
  set w := x 1 * y (-1) * x 1 with hw
  have hxn : ∀ s, x s * x (-s) = 1 := fun s => by rw [← hxadd, add_neg_cancel, hx0]
  have hxn' : ∀ s, x (-s) * x s = 1 := fun s => by rw [← hxadd, neg_add_cancel, hx0]
  have hyn : y (-1) * y 1 = 1 := by rw [← hyadd, neg_add_cancel, hy0]
  have hww' : w * (x (-1) * y 1 * x (-1)) = 1 := by
    calc w * (x (-1) * y 1 * x (-1)) = x 1 * (y (-1) * (x 1 * x (-1)) * y 1) * x (-1) := by
          simp only [hw, mul_assoc]
      _ = 1 := by rw [hxn, mul_one, hyn, mul_one, hxn]
  have hhh : ∀ u : K, u ≠ 0 → h u * h u⁻¹ = 1 := fun u hu => by
    rw [← map_mul, mul_inv_cancel₀ hu, map_one]
  have hhy : ∀ u s, u ≠ 0 → h u * y s = y ((u ^ 2)⁻¹ * s) * h u := fun u s hu => by
    have e : h u * y s * w = y ((u ^ 2)⁻¹ * s) * h u * w := by
      have e1 := hwx (-s)
      rw [neg_neg] at e1
      have e2 := hwx ((u ^ 2)⁻¹ * -s)
      rw [mul_neg, neg_neg] at e2
      have e3 := hwh u⁻¹ (inv_ne_zero hu)
      rw [inv_inv] at e3
      rw [mul_assoc, ← e1, ← mul_assoc, ← e3, mul_assoc, hhx _ _ (inv_ne_zero hu), inv_pow,
        ← mul_assoc, mul_neg, e2, mul_assoc, e3, mul_assoc]
    calc h u * y s = h u * y s * w * (x (-1) * y 1 * x (-1)) := by rw [mul_assoc, hww', mul_one]
      _ = y ((u ^ 2)⁻¹ * s) * h u := by rw [e, mul_assoc, hww', mul_one]
  have hww : w * w = h (-1) := by
    obtain ⟨i, hi⟩ := hK (-1)
    have hi0 : i ≠ 0 := fun h0 => by simp [h0] at hi
    have hi2 : i ^ 2 = -1 := by rw [pow_two, hi]
    have e1 : h i * w = x (-1) * y 1 * x (-1) * h i := by
      rw [hw, ← mul_assoc, ← mul_assoc, hhx _ _ hi0, mul_assoc (x _) (h i), hhy _ _ hi0,
        ← mul_assoc, mul_assoc _ (h i), hhx _ _ hi0, hi2, mul_one, inv_neg_one, neg_one_mul, neg_neg,
        ← mul_assoc]
    have e2 : h i⁻¹ * (w * w) = h i := by
      rw [← mul_assoc, ← hwh _ hi0, mul_assoc, e1, ← mul_assoc, hww', one_mul]
    calc w * w = h i * (h i⁻¹ * (w * w)) := by rw [← mul_assoc (h i), hhh _ hi0, one_mul]
      _ = h (-1) := by rw [e2, ← map_mul, hi]
  have hh1 : h (-1) * h (-1) = 1 := by rw [← map_mul, neg_mul_neg, one_mul, map_one]
  have hwxw1 : w * x 1 * w = x (-1) * w * h (-1) * x (-1) := by
    have e : y (-1) = x (-1) * w * x (-1) := by
      calc y (-1) = x (-1) * x 1 * y (-1) * (x 1 * x (-1)) := by rw [hxn, hxn', one_mul, mul_one]
        _ = x (-1) * w * x (-1) := by simp only [hw, mul_assoc]
    rw [hwx, e, mul_assoc, hww, mul_assoc _ (h _), hhx _ _ (neg_ne_zero.2 one_ne_zero)]
    simp only [neg_one_sq, one_mul, mul_assoc]
  have hwxw : ∀ s, s ≠ 0 → w * x s * w = x (-s⁻¹) * w * h (-s) * x (-s⁻¹) := fun s hs => by
    obtain ⟨u, rfl⟩ := hK s
    have hu : u ≠ 0 := fun h0 => by simp [h0] at hs
    have hu' := inv_ne_zero hu
    have e1 : x (u * u) = h u * x 1 * h u⁻¹ := by
      rw [hhx _ _ hu, mul_assoc, hhh _ hu, mul_one, mul_one, pow_two]
    have e2 : h u⁻¹ * w = w * h u := (hwh _ hu).symm
    have e3 : h u⁻¹ * x (-1) = x (-(u * u)⁻¹) * h u⁻¹ := by
      rw [hhx _ _ hu', mul_neg_one, inv_pow, pow_two]
    have e4 : x (-1) * h u = h u * x (-(u * u)⁻¹) := by
      rw [hhx _ _ hu, mul_neg, pow_two, mul_inv_cancel₀ hs]
    calc w * x (u * u) * w = w * h u * x 1 * (h u⁻¹ * w) := by rw [e1]; simp only [mul_assoc]
      _ = h u⁻¹ * w * x 1 * (w * h u) := by rw [e2]
      _ = h u⁻¹ * (w * x 1 * w) * h u := by simp only [mul_assoc]
      _ = (h u⁻¹ * x (-1)) * w * h (-1) * (x (-1) * h u) := by
          rw [hwxw1]; simp only [mul_assoc]
      _ = x (-(u * u)⁻¹) * (h u⁻¹ * w) * h (-1) * (h u * x (-(u * u)⁻¹)) := by
          rw [e3, e4]; simp only [mul_assoc]
      _ = x (-(u * u)⁻¹) * w * (h u * (h (-1) * h u)) * x (-(u * u)⁻¹) := by
          rw [e2]; simp only [mul_assoc]
      _ = x (-(u * u)⁻¹) * w * h (-(u * u)) * x (-(u * u)⁻¹) := by
          rw [← map_mul, ← map_mul, neg_one_mul, mul_neg]
  let b : SL(2, K) → M := bruhatValue x h w
  have hb1 : b 1 = 1 := bruhatValue_one hx0
  have hbx : ∀ (s : K) (g : SL(2, K)), b (transvection zero_ne_one s * g) = x s * b g := fun s g =>
    bruhatValue_transvection_mul hxadd hhx s g
  have hbw : ∀ g : SL(2, K), b (weylMatrix K * g) = w * b g := fun g =>
    bruhatValue_weylMatrix_mul hxadd hhx hx0 hww hwxw g
  have hby : ∀ (t : K) (g : SL(2, K)), b (transvection one_ne_zero t * g) = y t * b g := fun t g => by
    rw [transvection_one_zero_eq]
    simp only [mul_assoc, hbw, hbx]
    rw [← mul_assoc w (x _), hwx, neg_neg]
    simp only [← mul_assoc]
    rw [mul_assoc (y t), hww, mul_assoc (y t * h (-1)), hww, mul_assoc (y t), hh1, mul_one]
  refine ⟨{ toFun := b, map_one' := hb1, map_mul' := fun f g => ?_ }, fun s => ?_, fun t => ?_⟩
  · induction f using SL2.transvection_induction generalizing g with
    | htransvec i j hij c =>
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · have e := hbx c 1
        rw [mul_one, hb1, mul_one] at e
        exact (hbx c g).trans (by rw [← e])
      · have e := hby c 1
        rw [mul_one, hb1, mul_one] at e
        exact (hby c g).trans (by rw [← e])
      · exact absurd rfl hij
    | hmul f f' hf hf' => rw [mul_assoc, hf, hf', hf, mul_assoc]
  · have e := hbx s 1
    rwa [mul_one, hb1, mul_one] at e
  · have e := hby t 1
    rwa [mul_one, hb1, mul_one] at e

end FurtherTheory
