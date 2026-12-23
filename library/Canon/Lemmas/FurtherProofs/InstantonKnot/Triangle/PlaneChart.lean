/-
The solid tori in the projective plane less a torus.
-/
import Canon.Lemmas.Manifold.Pontryagin.PlaneEmbeddingChart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Plane
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# The solid tori in the projective plane less a torus

The complement of the torus has the coordinates `angle` and `tube k` near the line `k`.  They are
charts: the squared lengths of the homogeneous coordinates are given by Heron's formula.

## Main results

* `FurtherProofs.InstantonKnot.Circuit.exists_chart`: the chart near a line.
* `FurtherProofs.InstantonKnot.Circuit.turn_tube`: from one line to the next the solid tori are
  glued by the turn.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set
open Kirby (ProjectivePlane toR4)
open Kirby.ProjectivePlane
open Manifold.PlaneProjection (contDiff_embedding_chartInv)

noncomputable section

namespace FurtherProofs.InstantonKnot.Circuit

theorem contMDiff_pairing (i j : Fin 3) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ fun p => pairing p (i, j) := fun p => by
  have hp := (exists_mem_affine p).choose_spec
  refine ((contDiff_pi.1 (contDiff_pi.1 (contDiff_embedding_chartInv (index p)) i)
    j).contMDiff.contMDiffAt.comp p (contMDiffAt_chartFun hp)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_affine _).mem_nhds hp] with p' hp'
  exact congrArg (pairing · (i, j)) (chartInv_chartFun hp').symm

/-! ### The shares -/

/-- Every point has coordinates of length one. -/
theorem exists_unit (p : ProjectivePlane) :
    ∃ (x : Fin 3 → ℂ) (hx : x ≠ 0), mk ⟨x, hx⟩ = p ∧ ∑ j, ‖x j‖ ^ 2 = 1 := by
  obtain ⟨⟨v, hv⟩, rfl⟩ := surjective_mk p
  have hN : 0 < ∑ j, ‖v j‖ ^ 2 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
    exact Finset.sum_pos' (fun _ _ => by positivity)
      ⟨j, Finset.mem_univ j, pow_pos (norm_pos_iff.2 hj) 2⟩
  have hc : ((√(∑ j, ‖v j‖ ^ 2))⁻¹ : ℂ) ≠ 0 := by simp [Real.sqrt_eq_zero', hN]
  refine ⟨((√(∑ j, ‖v j‖ ^ 2))⁻¹ : ℂ) • v, smul_ne_zero hc hv, mk_eq_mk_iff.2 ⟨_, rfl⟩, ?_⟩
  simp only [Pi.smul_apply, norm_smul, mul_pow, ← Finset.mul_sum]
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt hN.le, inv_mul_cancel₀ hN.ne']

section Unit

variable {x : Fin 3 → ℂ} (hx : x ≠ 0) (h : ∑ j, ‖x j‖ ^ 2 = 1)
include h

theorem pairing_mk (i j : Fin 3) : pairing (mk ⟨x, hx⟩) (i, j) = x i * conj (x j) := by
  have h' : ∑ l, x l * conj (x l) = 1 := by
    rw [← Complex.ofReal_one, ← h]
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  exact (congrArg (x i * conj (x j) / ·) h').trans (div_one _)

theorem share_mk (j : Fin 3) : share j (mk ⟨x, hx⟩) = ‖x j‖ ^ 2 := by
  rw [share, pairing_mk hx h, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

end Unit

theorem share_nonneg (j : Fin 3) (p : ProjectivePlane) : 0 ≤ share j p := by
  obtain ⟨x, hx, rfl, h⟩ := exists_unit p
  exact share_mk hx h j ▸ sq_nonneg _

theorem sum_share (p : ProjectivePlane) : ∑ j, share j p = 1 := by
  obtain ⟨x, hx, rfl, h⟩ := exists_unit p
  simpa only [share_mk hx h] using h

theorem share_le_one (j : Fin 3) (p : ProjectivePlane) : share j p ≤ 1 := by
  rw [← sum_share p]
  exact Finset.single_le_sum (fun i _ => share_nonneg i p) (Finset.mem_univ j)

theorem norm_pairing (p : ProjectivePlane) (i j : Fin 3) :
    ‖pairing p (i, j)‖ = √(share i p) * √(share j p) := by
  obtain ⟨x, hx, rfl, h⟩ := exists_unit p
  simp [share_mk hx h, pairing_mk hx h]

theorem eq_or (k j : Fin 3) : j = k ∨ j = k + 1 ∨ j = k + 2 := by decide +revert

theorem sum_eq (f : Fin 3 → ℝ) (k : Fin 3) : ∑ j, f j = f k + f (k + 1) + f (k + 2) := by
  rw [Fin.sum_univ_three]
  fin_cases k <;> simp <;> ring

theorem prod_eq (f : Fin 3 → ℝ) (k : Fin 3) : f 0 * f 1 * f 2 = f k * f (k + 1) * f (k + 2) := by
  fin_cases k <;> simp <;> ring

/-- The solid tori have one radius. -/
theorem norm_tube (k : Fin 3) (p : ProjectivePlane) :
    ‖(tube k p).2‖ = √(share 0 p * share 1 p * share 2 p) / ‖imbalance p‖ := by
  rw [tube, norm_mul, norm_pairing, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    prod_eq (fun j => share j p) k, mul_assoc, Real.sqrt_mul (share_nonneg _ p),
    Real.sqrt_mul (share_nonneg _ p)]
  ring

theorem direction_real_mul_conj {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) :
    direction (r * conj z) = (direction z)⁻¹ := by
  rw [← direction_real_mul (mul_pos hr (norm_pos_iff.2 hz)) (direction z)⁻¹]
  conv_lhs => rw [← norm_mul_direction z, map_mul, Complex.conj_ofReal, ← Circle.coe_inv_eq_conj]
  rw [Complex.ofReal_mul, mul_assoc]

/-- From one line to the next the solid tori are glued by the turn. -/
theorem turn_tube (k : Fin 3) {p : ProjectivePlane} (hp : ∀ i, share i p ≠ 0)
    (hp' : imbalance p ≠ 0) : turn (tube k p) = tube (k + 1) p := by
  obtain ⟨x, hx, rfl, h⟩ := exists_unit p
  have hx' (j) : x j ≠ 0 := fun h0 => hp j (by rw [share_mk hx h, h0, norm_zero, sq, mul_zero])
  have hN := norm_pos_iff.2 hp'
  have h1 : k + 1 + 1 = k + 2 := by decide +revert
  have h2 : k + 1 + 2 = k := by decide +revert
  simp only [turn, tube, h1, h2, pairing_mk hx h, share_mk hx h, Real.sqrt_sq (norm_nonneg _)]
  refine Prod.ext ?_ ?_
  · have h3 := direction_real_mul_conj (div_pos (norm_pos_iff.2 (hx' (k + 1))) hN)
      (mul_ne_zero (hx' (k + 2)) ((map_ne_zero conj).2 (hx' k)))
    rw [map_mul, Complex.conj_conj, mul_comm (conj _)] at h3
    rw [h3, inv_inv]
  · have h3 := norm_mul_direction (x (k + 1) * conj (x (k + 2)))
    have h4 := Complex.mul_conj' (x (k + 2))
    refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hx' (k + 2)))) ?_
    rw [norm_mul, RCLike.norm_conj] at h3
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]
    push_cast at h3 ⊢
    linear_combination conj (x k) * x (k + 2) / ‖imbalance (mk ⟨x, hx⟩)‖ * h3 +
      x (k + 1) * conj (x k) / ‖imbalance (mk ⟨x, hx⟩)‖ * h4

/-! ### The cube roots of one -/

theorem coe_root (k : Fin 3) :
    (root k : ℂ) = ![1, ⟨-1 / 2, √3 / 2⟩, ⟨-1 / 2, -(√3 / 2)⟩] k := by
  have h (t : ℝ) : (Circle.exp t : ℂ) = ⟨Real.cos t, Real.sin t⟩ := by
    rw [Circle.coe_exp]
    exact Complex.ext (Complex.exp_ofReal_mul_I_re t) (Complex.exp_ofReal_mul_I_im t)
  have h1 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  have h2 : 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi := by ring
  rw [root, h]
  fin_cases k
  · simp
    rfl
  · simp [h1, neg_div]
  · simp [h2, Real.cos_add_pi, Real.sin_add_pi, neg_div]

theorem sum_root : ∑ j, (root j : ℂ) = 0 := by
  apply Complex.ext <;> simp [Fin.sum_univ_three, coe_root]
  norm_num

theorem sum_re_mul_conj_root (z : ℂ) : ∑ j, (z * conj (root j : ℂ)).re = 0 := by
  rw [← Complex.re_sum, ← Finset.mul_sum, ← map_sum, sum_root, map_zero, mul_zero, Complex.zero_re]

theorem sum_sq_re_mul_conj_root (z : ℂ) :
    ∑ j, (z * conj (root j : ℂ)).re ^ 2 = 3 / 2 * ‖z‖ ^ 2 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp [Fin.sum_univ_three, coe_root, Complex.sq_norm, Complex.normSq_apply]
  linear_combination z.im ^ 2 / 2 * h3

theorem sum_re_mul_conj_root_mul (z : ℂ) :
    ∑ j, ((z * conj (root j : ℂ)).re : ℂ) * root j = (3 / 2 : ℝ) * z := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [Fin.sum_univ_three, coe_root]
  · ring
  · linear_combination z.im / 2 * h3

theorem re_sum_mul_conj_root (B : Fin 3 → ℝ) (i : Fin 3) :
    ((∑ j, (B j : ℂ) * root j) * conj (root i : ℂ)).re = (3 * B i - ∑ j, B j) / 2 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> simp [Fin.sum_univ_three, coe_root]
  · ring
  · linear_combination (B 1 - B 2) / 4 * h3
  · linear_combination (B 2 - B 1) / 4 * h3

/-! ### The shares as functions of the coordinates in the solid tori -/

/-- Heron's formula. -/
theorem heron {A : Fin 3 → ℝ} (h : ∑ j, A j = 2) :
    16 * ((1 - A 0) * (1 - A 1) * (1 - A 2)) = (∑ j, A j ^ 2) ^ 2 - 2 * ∑ j, A j ^ 4 := by
  rw [Fin.sum_univ_three] at h
  have h2 : A 2 = 2 - A 0 - A 1 := by linarith
  simp only [Fin.sum_univ_three, h2]
  ring

/-- The height of a point over the tangent of the circle at a root of one. -/
def gap (j : Fin 3) (z w : ℂ) : ℝ := √(1 + 12 * ‖w‖ ^ 2) - (z * conj (root j : ℂ)).re

/-- The sum of the roots of the gaps. -/
def total (z w : ℂ) : ℝ := ∑ j, √(gap j z w)

/-- The shares that belong to a point of a solid torus. -/
def part (j : Fin 3) (z w : ℂ) : ℝ := 1 - 2 * √(gap j z w) / total z w

theorem coe_angle (p : ProjectivePlane) : (‖imbalance p‖ : ℂ) * angle p = -imbalance p := by
  rw [angle, ← norm_neg]
  exact norm_mul_direction _

theorem gap_angle (j k : Fin 3) {p : ProjectivePlane} (hp : imbalance p ≠ 0) :
    gap j (angle p) (tube k p).2 = 3 * (1 - share j p) ^ 2 / (2 * ‖imbalance p‖) := by
  have hN := norm_pos_iff.2 hp
  have hA : ∑ j, (1 - share j p) = 2 := by
    rw [Finset.sum_sub_distrib, sum_share]
    norm_num
  have h1 := heron hA
  have h2 : ∀ i, (imbalance p * conj (root i : ℂ)).re =
    (3 * (1 - share i p) ^ 2 - ∑ j, (1 - share j p) ^ 2) / 2 := re_sum_mul_conj_root _
  have h3 := sum_sq_re_mul_conj_root (imbalance p)
  have h4 : ‖imbalance p‖ * ((angle p : ℂ) * conj (root j : ℂ)).re =
      -(imbalance p * conj (root j : ℂ)).re := by
    rw [← Complex.re_ofReal_mul, ← mul_assoc, coe_angle, neg_mul, Complex.neg_re]
  have h5 : √(1 + 12 * ‖(tube k p).2‖ ^ 2) = (∑ j, (1 - share j p) ^ 2) / (2 * ‖imbalance p‖) := by
    have h6 := mul_nonneg (mul_nonneg (share_nonneg 0 p) (share_nonneg 1 p)) (share_nonneg 2 p)
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), norm_tube, div_pow,
      Real.sq_sqrt h6]
    field_simp
    simp only [h2, Fin.sum_univ_three, sub_sub_cancel] at h1 h3 ⊢
    linear_combination 3 * h1 - 8 / 3 * h3
  rw [gap, h5, eq_div_iff (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
  rw [h2] at h4
  linear_combination -2 * h4

theorem sqrt_gap_angle (j k : Fin 3) {p : ProjectivePlane} (hp : imbalance p ≠ 0) :
    √(gap j (angle p) (tube k p).2) = (1 - share j p) * √(3 / (2 * ‖imbalance p‖)) := by
  rw [gap_angle j k hp, mul_comm 3, mul_div_assoc, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (sub_nonneg.2 (share_le_one j p))]

theorem total_angle (k : Fin 3) {p : ProjectivePlane} (hp : imbalance p ≠ 0) :
    total (angle p) (tube k p).2 = 2 * √(3 / (2 * ‖imbalance p‖)) := by
  simp only [total, sqrt_gap_angle _ k hp, ← Finset.sum_mul, Finset.sum_sub_distrib, sum_share]
  norm_num

theorem part_angle (j k : Fin 3) {p : ProjectivePlane} (hp : imbalance p ≠ 0) :
    part j (angle p) (tube k p).2 = share j p := by
  have hN := norm_pos_iff.2 hp
  rw [part, sqrt_gap_angle j k hp, total_angle k hp, mul_div_mul_left _ _ two_ne_zero,
    mul_div_cancel_right₀ _ (by positivity), sub_sub_cancel]

/-- On a line the function to the circle is given by the shares. -/
theorem re_angle_of_share_eq_zero {i : Fin 3} (j : Fin 3) {p : ProjectivePlane}
    (hp : imbalance p ≠ 0) (hi : share i p = 0) :
    ((angle p : ℂ) * conj (root j : ℂ)).re =
      1 - 3 * (1 - share j p) ^ 2 / ∑ l, (1 - share l p) ^ 2 := by
  have hN := norm_pos_iff.2 hp
  have h0 : (tube 0 p).2 = 0 := by
    rw [← norm_eq_zero, norm_tube]
    fin_cases i <;> simp_all
  have h (l) : ((angle p : ℂ) * conj (root l : ℂ)).re =
      1 - 3 * (1 - share l p) ^ 2 / (2 * ‖imbalance p‖) := by
    have := gap_angle l 0 hp
    rw [h0, gap, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, Real.sqrt_one] at this
    linarith
  have h' := sum_re_mul_conj_root (angle p)
  simp only [h, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum] at h'
  have h2 : ∑ l, (1 - share l p) ^ 2 = 2 * ‖imbalance p‖ := by
    field_simp at h'
    norm_num at h'
    linarith
  rw [h, h2]

/-- Over the arc of a line only this line is met. -/
theorem share_ne_zero_of_angle_mem {k : Fin 3} {p : ProjectivePlane} (hp : imbalance p ≠ 0)
    (hk : angle p ∈ arc k) : share (k + 1) p ≠ 0 ∧ share (k + 2) p ≠ 0 := by
  have hs := sum_share p
  rw [sum_eq _ k] at hs
  have h0 := share_nonneg k p
  have h1 := share_nonneg (k + 1) p
  have h2 := share_nonneg (k + 2) p
  have h3 := mul_nonneg h0 (by linarith : 0 ≤ 2 - share k p)
  refine ⟨fun h => ?_, fun h => ?_⟩
  all_goals
    have hk' : _ < (-1 / 2 : ℝ) := hk
    rw [re_angle_of_share_eq_zero k hp h, sum_eq _ k, h, sub_zero, one_pow, sub_lt_comm,
      lt_div_iff₀ (by positivity)] at hk'
  · linarith [sq_nonneg (1 - share (k + 2) p)]
  · linarith [sq_nonneg (1 - share (k + 1) p)]

/-- Near a line the points of the line lie over the arc. -/
theorem angle_mem_arc {k : Fin 3} {p : ProjectivePlane} (hp : imbalance p ≠ 0)
    (hk : share k p = 0) (h₁ : share (k + 1) p ≠ 0) (h₂ : share (k + 2) p ≠ 0) :
    angle p ∈ arc k := by
  have hs := sum_share p
  rw [sum_eq _ k, hk, zero_add] at hs
  have h3 := mul_pos ((share_nonneg _ p).lt_of_ne' h₁) ((share_nonneg _ p).lt_of_ne' h₂)
  show _ < (-1 / 2 : ℝ)
  rw [re_angle_of_share_eq_zero k hp hk, sum_eq _ k, hk, sub_zero, one_pow, sub_lt_comm,
    lt_div_iff₀ (by positivity)]
  nlinarith

/-! ### The inverse -/

section Inverse

variable {k : Fin 3} {z a : Circle} {w : ℂ}

theorem gap_pos (h : w ≠ 0 ∨ z ∈ arc k) (j : Fin 3) : 0 < gap j z w := by
  have h1 : ((z : ℂ) * conj (root j : ℂ)).re ≤ 1 := by
    simpa [Circle.norm_coe] using Complex.re_le_norm ((z : ℂ) * conj (root j : ℂ))
  rw [gap, sub_pos]
  obtain h | h := h
  · exact h1.trans_lt (Real.lt_sqrt_of_sq_lt (by simp [h]))
  refine lt_of_lt_of_le (h1.lt_of_ne fun hj => ?_) (Real.le_sqrt_of_sq_le (by simp))
  have h3 := sum_re_mul_conj_root z
  have h4 := sum_sq_re_mul_conj_root z
  have hk : _ < (-1 / 2 : ℝ) := h
  rw [sum_eq _ k] at h3 h4
  rw [Circle.norm_coe] at h4
  obtain rfl | rfl | rfl := eq_or k j
  · linarith
  · nlinarith
  · nlinarith

theorem total_pos (h : w ≠ 0 ∨ z ∈ arc k) : 0 < total z w :=
  Finset.sum_pos (fun j _ => Real.sqrt_pos.2 (gap_pos h j)) Finset.univ_nonempty

theorem sum_part (h : w ≠ 0 ∨ z ∈ arc k) : ∑ j, part j z w = 1 := by
  simp only [part, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  rw [← total, mul_div_cancel_right₀ _ (total_pos h).ne']
  norm_num

theorem sum_one_sub_part (h : w ≠ 0 ∨ z ∈ arc k) : ∑ j, (1 - part j z w) = 2 := by
  rw [Finset.sum_sub_distrib, sum_part h]
  norm_num

theorem one_sub_part_sq (h : w ≠ 0 ∨ z ∈ arc k) (j : Fin 3) :
    (1 - part j z w) ^ 2 = 4 * gap j z w / total z w ^ 2 := by
  rw [part, sub_sub_cancel, div_pow, mul_pow, Real.sq_sqrt (gap_pos h j).le]
  norm_num

/-- The length of the coordinates is one. -/
theorem part_mul (h : w ≠ 0 ∨ z ∈ arc k) :
    part 0 z w * part 1 z w * part 2 z w = 36 * ‖w‖ ^ 2 / total z w ^ 4 := by
  have hT := total_pos h
  have h1 := heron (sum_one_sub_part h)
  have h2 (j) : (1 - part j z w) ^ 4 = (4 * gap j z w / total z w ^ 2) ^ 2 := by
    rw [← one_sub_part_sq h]
    ring
  have h3 := sum_re_mul_conj_root z
  have h4 := sum_sq_re_mul_conj_root z
  have h5 : √(1 + 12 * ‖w‖ ^ 2) ^ 2 = 1 + 12 * ‖w‖ ^ 2 := Real.sq_sqrt (by positivity)
  simp only [h2, one_sub_part_sq h, gap, Fin.sum_univ_three, Circle.norm_coe,
    sub_sub_cancel] at h1 h3 h4
  rw [eq_div_iff (by positivity)]
  field_simp at h1
  generalize ((z : ℂ) * conj (root 0 : ℂ)).re = c₀ at h1 h3 h4
  generalize ((z : ℂ) * conj (root 1 : ℂ)).re = c₁ at h1 h3 h4
  generalize ((z : ℂ) * conj (root 2 : ℂ)).re = c₂ at h1 h3 h4
  linear_combination h1 / 16 + 3 * h5 + (c₀ + c₁ + c₂ - 2 * √(1 + 12 * ‖w‖ ^ 2)) * h3 - 2 * h4

theorem part_lt_one (h : w ≠ 0 ∨ z ∈ arc k) (j : Fin 3) : part j z w < 1 := by
  have h1 := total_pos h
  have h2 := Real.sqrt_pos.2 (gap_pos h j)
  rw [part, sub_lt_self_iff]
  positivity

theorem part_pos (h : w ≠ 0 ∨ z ∈ arc k) : 0 < part (k + 1) z w ∧ 0 < part (k + 2) z w := by
  have h1 := sum_part h
  rw [sum_eq _ k] at h1
  have h2 := part_lt_one h k
  have h3 := part_lt_one h (k + 1)
  have h4 := part_lt_one h (k + 2)
  have h5 := total_pos h
  by_cases hw : w = 0
  · have hk : _ < (-1 / 2 : ℝ) := h.resolve_left (not_not.2 hw)
    have h6 := sum_re_mul_conj_root z
    rw [sum_eq _ k] at h6
    have h7 (j) : gap j z w = 1 - ((z : ℂ) * conj (root j : ℂ)).re := by simp [gap, hw]
    have h8 := gap_pos h (k + 1)
    have h9 := gap_pos h (k + 2)
    rw [h7] at h8 h9
    have h10 := Real.sqrt_lt_sqrt (gap_pos h (k + 1)).le
      (show gap (k + 1) z w < gap k z w by rw [h7, h7]; linarith)
    have h11 := Real.sqrt_lt_sqrt (gap_pos h (k + 2)).le
      (show gap (k + 2) z w < gap k z w by rw [h7, h7]; linarith)
    rw [part, part, sub_pos, sub_pos, div_lt_one h5, div_lt_one h5, total, sum_eq _ k]
    have h12 := Real.sqrt_nonneg (gap (k + 1) z w)
    have h13 := Real.sqrt_nonneg (gap (k + 2) z w)
    constructor <;> linarith
  · have h6 : 0 < part k z w * part (k + 1) z w * part (k + 2) z w := by
      rw [← prod_eq (fun j => part j z w) k, part_mul h]
      positivity
    constructor
    · by_contra! h0
      nlinarith [mul_pos (show 0 < part k z w by linarith) (show 0 < part (k + 2) z w by linarith)]
    · by_contra! h0
      nlinarith [mul_pos (show 0 < part k z w by linarith) (show 0 < part (k + 1) z w by linarith)]

/-- Coordinates of length one of the point with the coordinates `q` in the solid tori. -/
def coords (k : Fin 3) (q : ℂ × ℂ × ℂ) (j : Fin 3) : ℂ :=
  ![(6 / (total q.1 q.2.2 ^ 2 * (√(part (k + 1) q.1 q.2.2) * √(part (k + 2) q.1 q.2.2))) : ℝ) *
    q.2.2, √(part (k + 1) q.1 q.2.2) * q.2.1, √(part (k + 2) q.1 q.2.2)] (j - k)

/-- The point with the coordinates `q` in the solid tori. -/
def back (k : Fin 3) (q : ℂ × ℂ × ℂ) : ProjectivePlane :=
  chartInv (k + 2) (toR4 (coords k q ((k + 2).succAbove 0) / coords k q (k + 2),
    coords k q ((k + 2).succAbove 1) / coords k q (k + 2)))

theorem coords_zero (q : ℂ × ℂ × ℂ) : coords k q k = (6 / (total q.1 q.2.2 ^ 2 *
    (√(part (k + 1) q.1 q.2.2) * √(part (k + 2) q.1 q.2.2))) : ℝ) * q.2.2 := by
  simp [coords]

theorem coords_one (q : ℂ × ℂ × ℂ) : coords k q (k + 1) = √(part (k + 1) q.1 q.2.2) * q.2.1 := by
  simp [coords]

theorem coords_two (q : ℂ × ℂ × ℂ) : coords k q (k + 2) = √(part (k + 2) q.1 q.2.2) := by
  simp [coords]

theorem back_eq {q : ℂ × ℂ × ℂ} (h : coords k q (k + 2) ≠ 0) :
    back k q = mk ⟨coords k q, fun h0 => h (congrFun h0 _)⟩ :=
  chartInv_chartFun (i := k + 2)
    (p := mk ⟨coords k q, fun h0 => h (congrFun h0 _)⟩)
    (mk_mem_affine.2 h)

theorem norm_coords_sq (h : w ≠ 0 ∨ z ∈ arc k) (j : Fin 3) :
    ‖coords k (z, a, w) j‖ ^ 2 = part j z w := by
  obtain ⟨h1, h2⟩ := part_pos h
  have hT := total_pos h
  obtain rfl | rfl | rfl := eq_or k j
  · have h3 := part_mul h
    rw [prod_eq (fun i => part i z w) j] at h3
    rw [coords_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
      div_pow, mul_pow, mul_pow, Real.sq_sqrt h1.le, Real.sq_sqrt h2.le]
    field_simp at h3 ⊢
    linear_combination -h3
  · rw [coords_one, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt h1.le]
  · rw [coords_two, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt h2.le]

theorem coords_two_ne_zero (h : w ≠ 0 ∨ z ∈ arc k) : coords k (z, a, w) (k + 2) ≠ 0 := by
  rw [coords_two]
  exact Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (part_pos h).2).ne'

theorem sum_norm_coords_sq (h : w ≠ 0 ∨ z ∈ arc k) : ∑ j, ‖coords k (z, a, w) j‖ ^ 2 = 1 := by
  simp only [norm_coords_sq h, sum_part h]

theorem share_back (h : w ≠ 0 ∨ z ∈ arc k) (j : Fin 3) :
    share j (back k (z, a, w)) = part j z w := by
  rw [back_eq (coords_two_ne_zero h), share_mk _ (sum_norm_coords_sq h), norm_coords_sq h]

theorem imbalance_back (h : w ≠ 0 ∨ z ∈ arc k) :
    imbalance (back k (z, a, w)) = -((6 / total z w ^ 2 : ℝ) * (z : ℂ)) := by
  have h1 := sum_re_mul_conj_root_mul z
  have h2 (j) : (((1 - part j z w) ^ 2 : ℝ) : ℂ) * root j = (4 / total z w ^ 2 : ℝ) *
      (√(1 + 12 * ‖w‖ ^ 2) * (root j : ℂ) - (((z : ℂ) * conj (root j : ℂ)).re : ℂ) * root j) := by
    rw [one_sub_part_sq h, gap, mul_div_right_comm]
    push_cast
    ring
  simp only [imbalance, share_back h, h2, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_root, h1]
  push_cast
  ring

theorem angle_back (h : w ≠ 0 ∨ z ∈ arc k) : angle (back k (z, a, w)) = z := by
  have hT := total_pos h
  rw [angle, imbalance_back h, neg_neg]
  exact direction_real_mul (by positivity) z

theorem tube_back (h : w ≠ 0 ∨ z ∈ arc k) : tube k (back k (z, a, w)) = (a, w) := by
  have hT := total_pos h
  obtain ⟨h1, h2⟩ := part_pos h
  have h3 (i j) : pairing (back k (z, a, w)) (i, j) =
      coords k (z, a, w) i * conj (coords k (z, a, w) j) := by
    rw [back_eq (coords_two_ne_zero h), pairing_mk _ (sum_norm_coords_sq h)]
  have h4 : ‖imbalance (back k (z, a, w))‖ = 6 / total z w ^ 2 := by
    rw [imbalance_back h, norm_neg, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [tube, h3, h3, h4, share_back h, coords_zero, coords_one, coords_two]
  simp only [Complex.conj_ofReal]
  refine Prod.ext ((congrArg direction ?_).trans
    (direction_real_mul (mul_pos (Real.sqrt_pos.2 h1) (Real.sqrt_pos.2 h2)) a)) ?_
  · push_cast
    ring
  · have h5 : √(part (k + 1) z w) ≠ 0 := (Real.sqrt_pos.2 h1).ne'
    have h6 : √(part (k + 2) z w) ≠ 0 := (Real.sqrt_pos.2 h2).ne'
    have h7 : √(part (k + 1) z w) / (6 / total z w ^ 2) * (6 / (total z w ^ 2 *
        (√(part (k + 1) z w) * √(part (k + 2) z w)))) * √(part (k + 2) z w) = 1 := by
      field_simp
    have h8 := congrArg Complex.ofReal h7
    push_cast at h8 ⊢
    linear_combination w * h8

end Inverse

theorem total_angle_sq (k : Fin 3) {p : ProjectivePlane} (hp : imbalance p ≠ 0) :
    total (angle p) (tube k p).2 ^ 2 = 6 / ‖imbalance p‖ := by
  rw [total_angle k hp, mul_pow, Real.sq_sqrt (by positivity), mul_div_assoc', mul_comm 2 ‖_‖,
    ← div_div, div_right_comm]
  norm_num

theorem back_angle {k : Fin 3} {p : ProjectivePlane} (hp : imbalance p ≠ 0)
    (h₁ : share (k + 1) p ≠ 0) (h₂ : share (k + 2) p ≠ 0) :
    back k (angle p, (tube k p).1, (tube k p).2) = p := by
  have hN := norm_pos_iff.2 hp
  obtain ⟨x, hx, rfl, h⟩ := exists_unit p
  rw [share_mk hx h, pow_ne_zero_iff two_ne_zero, norm_ne_zero_iff] at h₁ h₂
  have h3 (j) : √(part j (angle (mk ⟨x, hx⟩))
      (tube k (mk ⟨x, hx⟩)).2) = ‖x j‖ := by
    rw [part_angle _ k hp, share_mk hx h, Real.sqrt_sq (norm_nonneg _)]
  have hN' := Complex.ofReal_ne_zero.2 hN.ne'
  have h₁' := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h₁)
  have h₂' := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h₂)
  rw [back_eq, mk_eq_mk_iff]
  · refine ⟨conj (x (k + 2)) / ‖x (k + 2)‖, funext fun j => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    obtain rfl | rfl | rfl := eq_or k j
    · rw [coords_zero]
      simp only [h3, total_angle_sq _ hp]
      rw [tube, pairing_mk hx h j, share_mk hx h, Real.sqrt_sq (norm_nonneg _)]
      push_cast
      field_simp
    · rw [coords_one, h3, tube, pairing_mk hx h]
      have := norm_mul_direction (x (k + 1) * conj (x (k + 2)))
      rw [norm_mul, RCLike.norm_conj, Complex.ofReal_mul] at this
      rw [div_mul_eq_mul_div, div_eq_iff h₂']
      linear_combination -this
    · rw [coords_two, h3, div_mul_eq_mul_div, Complex.conj_mul']
      field_simp
  · rwa [coords_two, h3]

theorem contMDiff_share (j : Fin 3) : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (share j) :=
  Complex.reCLM.contDiff.contMDiff.comp (contMDiff_pairing j j)

theorem contMDiff_imbalance : ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ imbalance := by
  have h : ContDiff ℝ ∞ fun m : Fin 3 → ℝ => ∑ j, (((1 - m j) ^ 2 : ℝ) : ℂ) * root j :=
    ContDiff.sum fun j _ => (Complex.ofRealCLM.contDiff.comp
      ((contDiff_const.sub (contDiff_apply ℝ ℝ j)).pow 2)).mul contDiff_const
  exact h.contMDiff.comp (contMDiff_pi_space.2 contMDiff_share)

theorem contMDiffAt_chart {k : Fin 3} {p : ProjectivePlane} (hp : imbalance p ≠ 0)
    (h₁ : share (k + 1) p ≠ 0) (h₂ : share (k + 2) p ≠ 0) :
    ContMDiffAt (𝓡 4) ((𝓡 1).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) ∞ (fun p => (angle p, tube k p)) p := by
  have h3 : pairing p (k + 1, k + 2) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_pairing]
    have := Real.sqrt_pos.2 ((share_nonneg _ p).lt_of_ne' h₁)
    have := Real.sqrt_pos.2 ((share_nonneg _ p).lt_of_ne' h₂)
    positivity
  refine ContMDiffAt.prodMk ?_ (ContMDiffAt.prodMk ?_ ?_)
  · exact (contMDiffAt_direction (neg_ne_zero.2 hp)).comp p contMDiff_imbalance.neg.contMDiffAt
  · exact ContMDiffAt.comp (g := direction) p (contMDiffAt_direction h3)
      (contMDiff_pairing _ _).contMDiffAt
  · have h4 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ × ℂ => ((√q.1 / ‖q.2.1‖ : ℝ) : ℂ) * q.2.2)
        (share (k + 1) p, imbalance p, pairing p (k, k + 2)) :=
      (Complex.ofRealCLM.contDiff.contDiffAt.comp _ ((contDiffAt_fst.sqrt h₁).div
        (contDiffAt_snd.fst.norm ℝ hp) (norm_ne_zero_iff.2 hp))).mul contDiffAt_snd.snd
    exact h4.contMDiffAt.comp p ((contMDiff_share _).prodMk_space
      (contMDiff_imbalance.prodMk_space (contMDiff_pairing _ _))).contMDiffAt

private instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩

theorem contMDiff_coe : ContMDiff ((𝓡 1).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) 𝓘(ℝ, ℂ × ℂ × ℂ) ∞
    fun q : Circle × Circle × ℂ => ((q.1 : ℂ), (q.2.1 : ℂ), q.2.2) := by
  have h : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun z : Circle => (z : ℂ) := contMDiff_coe_sphere
  exact (h.comp contMDiff_fst).prodMk_space
    ((h.comp (contMDiff_fst.comp contMDiff_snd)).prodMk_space (contMDiff_snd.comp contMDiff_snd))

theorem contDiff_gap (j : Fin 3) : ContDiff ℝ ∞ fun q : ℂ × ℂ × ℂ => gap j q.1 q.2.2 :=
  ((contDiff_const.add (contDiff_const.mul (contDiff_snd.snd.norm_sq ℝ))).sqrt
    fun q => by positivity).sub
      (Complex.reCLM.contDiff.comp (contDiff_fst.mul contDiff_const))

section

variable {k : Fin 3} {z a : Circle} {w : ℂ}

theorem contDiffAt_sqrt_gap (h : w ≠ 0 ∨ z ∈ arc k) (j : Fin 3) :
    ContDiffAt ℝ ∞ (fun q : ℂ × ℂ × ℂ => √(gap j q.1 q.2.2)) (z, a, w) :=
  (contDiff_gap j).contDiffAt.sqrt (gap_pos h j).ne'

theorem contDiffAt_total (h : w ≠ 0 ∨ z ∈ arc k) :
    ContDiffAt ℝ ∞ (fun q : ℂ × ℂ × ℂ => total q.1 q.2.2) (z, a, w) :=
  ContDiffAt.sum fun j _ => contDiffAt_sqrt_gap h j

theorem contDiffAt_part (h : w ≠ 0 ∨ z ∈ arc k) (j : Fin 3) :
    ContDiffAt ℝ ∞ (fun q : ℂ × ℂ × ℂ => part j q.1 q.2.2) (z, a, w) :=
  contDiffAt_const.sub ((contDiffAt_const.mul (contDiffAt_sqrt_gap h j)).div (contDiffAt_total h)
    (total_pos h).ne')

theorem contDiffAt_coords (h : w ≠ 0 ∨ z ∈ arc k) (j : Fin 3) :
    ContDiffAt ℝ ∞ (fun q : ℂ × ℂ × ℂ => coords k q j) (z, a, w) := by
  obtain ⟨h1, h2⟩ := part_pos h
  have h3 := total_pos h
  have h4 := (contDiffAt_part (a := a) h (k + 1)).sqrt h1.ne'
  have h5 := (contDiffAt_part (a := a) h (k + 2)).sqrt h2.ne'
  obtain rfl | rfl | rfl := eq_or k j
  · simp only [coords_zero]
    refine (Complex.ofRealCLM.contDiff.contDiffAt.comp _ (contDiffAt_const.div
      (((contDiffAt_total h).pow 2).mul (h4.mul h5)) ?_)).mul contDiff_snd.snd.contDiffAt
    have := Real.sqrt_pos.2 h1
    have := Real.sqrt_pos.2 h2
    positivity
  · simp only [coords_one]
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp _ h4).mul contDiff_snd.fst.contDiffAt
  · simp only [coords_two]
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp _ h5

theorem contMDiffAt_back (h : w ≠ 0 ∨ z ∈ arc k) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ × ℂ) (𝓡 4) ∞ (back k) (z, a, w) := by
  have h1 := coords_two_ne_zero (a := a) h
  have h2 (j) : ContDiffAt ℝ ∞ (fun q => coords k q j / coords k q (k + 2)) (z, a, w) := by
    simp only [div_eq_mul_inv]
    exact (contDiffAt_coords h j).mul ((contDiffAt_coords h (k + 2)).inv h1)
  exact (contMDiff_chartInv (k + 2)).contMDiffAt.comp _
    (toR4.contDiff.contDiffAt.comp _ ((h2 _).prodMk (h2 _))).contMDiffAt

end

/-- **The plane less a torus, near a line.** -/
theorem exists_chart (k : Fin 3) :
    ∃ e : PartialDiffeomorph (𝓡 4) ((𝓡 1).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) ProjectivePlane
        (Circle × (Circle × ℂ)) ∞,
      (∀ p, e p = (angle p, tube k p)) ∧
      e.source = {p | share (k + 1) p ≠ 0 ∧ share (k + 2) p ≠ 0 ∧ imbalance p ≠ 0} ∧
      e.target = {q | q.2.2 ≠ 0 ∨ q.1 ∈ arc k} := by
  refine ⟨{
    toFun p := (angle p, tube k p)
    invFun q := back k (q.1, q.2.1, q.2.2)
    source := {p | share (k + 1) p ≠ 0 ∧ share (k + 2) p ≠ 0 ∧ imbalance p ≠ 0}
    target := {q | q.2.2 ≠ 0 ∨ q.1 ∈ arc k}
    map_source' := fun p hp => ?_
    map_target' := fun q hq => ?_
    left_inv' := fun p hp => back_angle hp.2.2 hp.1 hp.2.1
    right_inv' := fun q hq => Prod.ext (angle_back hq) (tube_back hq)
    open_source := ?_
    open_target := ?_
    contMDiffOn_toFun := fun p hp => ?_
    contMDiffOn_invFun := fun q hq => ?_ }, fun _ => rfl, rfl, rfl⟩
  · refine or_iff_not_imp_left.2 fun h => angle_mem_arc hp.2.2 ?_ hp.1 hp.2.1
    have h1 : ‖(tube k p).2‖ = 0 := norm_eq_zero.2 (not_not.1 h)
    have h2 : 0 ≤ share k p * share (k + 1) p * share (k + 2) p :=
      mul_nonneg (mul_nonneg (share_nonneg _ p) (share_nonneg _ p)) (share_nonneg _ p)
    rw [norm_tube, prod_eq (fun j => share j p) k, div_eq_zero_iff, Real.sqrt_eq_zero h2] at h1
    simpa [hp.1, hp.2.1, hp.2.2] using h1
  · refine ⟨?_, ?_, ?_⟩
    · rw [share_back hq]
      exact (part_pos hq).1.ne'
    · rw [share_back hq]
      exact (part_pos hq).2.ne'
    · rw [imbalance_back hq]
      have := total_pos hq
      exact neg_ne_zero.2 (mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)) q.1.coe_ne_zero)
  · exact (((contMDiff_share _).continuous.isOpen_preimage _ isOpen_compl_singleton).inter
      (((contMDiff_share _).continuous.isOpen_preimage _ isOpen_compl_singleton).inter
        (contMDiff_imbalance.continuous.isOpen_preimage _ isOpen_compl_singleton)))
  · have h : IsOpen (arc k) := isOpen_Iio.preimage
      (f := fun z : Circle => ((z : ℂ) * conj (root k : ℂ)).re) (by fun_prop)
    exact (isOpen_compl_singleton.preimage continuous_snd.snd).union (h.preimage continuous_fst)
  · exact (contMDiffAt_chart hp.2.2 hp.1 hp.2.1).contMDiffWithinAt
  · exact ((contMDiffAt_back (a := q.2.1) hq).comp q contMDiff_coe.contMDiffAt).contMDiffWithinAt

end FurtherProofs.InstantonKnot.Circuit
