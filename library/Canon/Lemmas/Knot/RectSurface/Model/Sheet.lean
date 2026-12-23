/-
The square roots on a chain of circles of a hyperelliptic curve.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Complex.RealDeriv

/-!
# A chain model of the surfaces with one boundary circle: the roots and the sheets

The model surface of genus `g` is cut out of the curve `w ^ 2 = poly g a x` of `ℂ × ℂ`, where the
polynomial has `2 g + 1` given roots `a j` in `[-1, 1]` (`IsRoots`).  Over the strip
`domain g a k` about the segment from `a k` to `a (k + 1)` the product of the other
factors has a square root `sheet g a k`, which is real or imaginary on the real axis.

This file contains lemmas and auxiliary definitions only.
-/

open Set Complex
open scoped ContDiff Real

noncomputable section

namespace Knot.SpineModel

/-- The principal square root, on the non-zero numbers. -/
def sqrtC (z : ℂ) : ℂ := exp (log z / 2)

theorem sqrtC_mul_self {z : ℂ} (hz : z ≠ 0) : sqrtC z * sqrtC z = z := by
  rw [sqrtC, ← exp_add, add_halves, exp_log hz]

theorem sqrtC_ne_zero (z : ℂ) : sqrtC z ≠ 0 := exp_ne_zero _

theorem contDiffAt_sqrtC {z : ℂ} (hz : z ∈ slitPlane) : ContDiffAt ℂ ω sqrtC z :=
  ((contDiffAt_log hz).div_const 2).cexp

theorem mem_slitPlane_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ∈ slitPlane := Or.inl hz

/-- The roots of the model: `2 g + 1` increasing numbers from `-1` to `1`. -/
structure IsRoots (g : ℕ) (a : ℕ → ℝ) : Prop where
  genus_pos : 0 < g
  lt : ∀ {i j}, i < j → j ≤ 2 * g → a i < a j
  left : a 0 = -1
  right : a (2 * g) = 1

namespace IsRoots

variable {g : ℕ} {a : ℕ → ℝ}

theorem le (h : IsRoots g a) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 2 * g) : a i ≤ a j := by
  rcases hij.lt_or_eq with h' | rfl
  exacts [(h.lt h' hj).le, le_rfl]

theorem eq_of_eq (h : IsRoots g a) {i j : ℕ} (hi : i ≤ 2 * g) (hj : j ≤ 2 * g)
    (he : a i = a j) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h' | h'
  exacts [(h.lt h' hj).ne he, (h.lt h' hi).ne' he]

theorem mem_Icc (h : IsRoots g a) {j : ℕ} (hj : j ≤ 2 * g) : a j ∈ Icc (-1 : ℝ) 1 :=
  ⟨h.left ▸ h.le (Nat.zero_le j) hj, h.right ▸ h.le hj le_rfl⟩

end IsRoots

variable {g : ℕ} {a : ℕ → ℝ}

/-- The polynomial of the model. -/
def poly (g : ℕ) (a : ℕ → ℝ) (x : ℂ) : ℂ := ∏ j ∈ Finset.range (2 * g + 1), (x - a j)

/-- The roots away from the segment number `k`. -/
def others (g k : ℕ) : Finset ℕ := ((Finset.range (2 * g + 1)).erase k).erase (k + 1)

theorem poly_eq {k : ℕ} (hk : k < 2 * g) (x : ℂ) :
    poly g a x = (x - a k) * (x - a (k + 1)) * ∏ j ∈ others g k, (x - a j) := by
  rw [poly, others, ← Finset.mul_prod_erase (Finset.range (2 * g + 1)) _
      (Finset.mem_range.2 (by omega : k < 2 * g + 1)),
    ← Finset.mul_prod_erase ((Finset.range (2 * g + 1)).erase k) _
      (Finset.mem_erase.2 ⟨by omega, Finset.mem_range.2 (by omega)⟩ : k + 1 ∈ _)]
  ring

theorem mem_others {g k j : ℕ} : j ∈ others g k ↔ j ≤ 2 * g ∧ (j < k ∨ k + 1 < j) := by
  simp only [others, Finset.mem_erase, Finset.mem_range]
  omega

/-- The strip about the segment number `k`, free of the other roots. -/
def domain (g : ℕ) (a : ℕ → ℝ) (k : ℕ) : Set ℂ :=
  {x | ∀ j ∈ others g k, if j < k then a j < x.re else x.re < a j}

theorem isOpen_domain (g : ℕ) (a : ℕ → ℝ) (k : ℕ) : IsOpen (domain g a k) := by
  have h : domain g a k = ⋂ j ∈ others g k,
      {x : ℂ | if j < k then a j < x.re else x.re < a j} := by
    ext x
    simp [domain]
  rw [h]
  refine isOpen_biInter_finset fun j _ => ?_
  split_ifs
  exacts [isOpen_lt continuous_const continuous_re, isOpen_lt continuous_re continuous_const]

theorem mem_domain_of_re {k : ℕ} (hr : IsRoots g a) (hk : k < 2 * g) {x : ℂ}
    (hx : x.re ∈ Icc (a k) (a (k + 1))) : x ∈ domain g a k := by
  intro j hj
  obtain ⟨hj1, hj2⟩ := mem_others.1 hj
  split_ifs with h
  · exact lt_of_lt_of_le (hr.lt h (by omega)) hx.1
  · exact lt_of_le_of_lt hx.2 (hr.lt (by omega) hj1)

/-- The square root over the segment number `k` of minus the product of the other factors. -/
def sheet (g : ℕ) (a : ℕ → ℝ) (k : ℕ) (x : ℂ) : ℂ :=
  I ^ k * ∏ j ∈ others g k, sqrtC (if j < k then x - a j else a j - x)

theorem re_pos_of_mem_domain {k j : ℕ} {x : ℂ} (hx : x ∈ domain g a k) (hj : j ∈ others g k) :
    0 < (if j < k then x - a j else (a j : ℂ) - x).re := by
  have := hx j hj
  split_ifs with h <;> simp_all

theorem sheet_ne_zero (g : ℕ) (a : ℕ → ℝ) (k : ℕ) (x : ℂ) : sheet g a k x ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ I_ne_zero) (Finset.prod_ne_zero_iff.2 fun _ _ => sqrtC_ne_zero _)

theorem sheet_mul_self {k : ℕ} (hk : k < 2 * g) {x : ℂ} (hx : x ∈ domain g a k) :
    sheet g a k x * sheet g a k x = -∏ j ∈ others g k, (x - a j) := by
  rw [sheet, mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← mul_pow, I_mul_I,
    Finset.prod_congr rfl fun j hj =>
      sqrtC_mul_self (slitPlane_ne_zero (mem_slitPlane_of_re_pos (re_pos_of_mem_domain hx hj))),
    Finset.prod_congr rfl (g := fun j => (if j < k then (1 : ℂ) else -1) * (x - a j))
      (fun j _ => by split_ifs <;> ring),
    Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow,
    one_mul, ← mul_assoc, ← pow_add]
  have hcard : ((others g k).filter fun j => ¬ j < k) = Finset.Ioc (k + 1) (2 * g) := by
    ext j
    simp only [Finset.mem_filter, mem_others, Finset.mem_Ioc]
    omega
  rw [hcard, Nat.card_Ioc, show k + (2 * g - (k + 1)) = 2 * g - 1 by omega,
    Odd.neg_one_pow ⟨g - 1, by omega⟩, neg_one_mul]

theorem contDiffAt_sheet {k : ℕ} {x : ℂ} (hx : x ∈ domain g a k) :
    ContDiffAt ℂ ω (sheet g a k) x := by
  refine contDiffAt_const.mul (contDiffAt_prod fun j hj => ?_)
  show ContDiffAt ℂ ω (fun y => sqrtC (if j < k then y - a j else a j - y)) x
  refine ContDiffAt.comp (g := sqrtC) x
    (contDiffAt_sqrtC (mem_slitPlane_of_re_pos (re_pos_of_mem_domain hx hj))) ?_
  split_ifs
  exacts [contDiffAt_id.sub contDiffAt_const, contDiffAt_const.sub contDiffAt_id]

end Knot.SpineModel

end
