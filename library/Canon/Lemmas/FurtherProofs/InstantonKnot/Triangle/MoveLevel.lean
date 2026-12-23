/-
Points of the projective plane on another level.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Cut
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Monomial

/-!
# Change of the level

A point of the projective plane goes to another level of the function `angle`, with the same phases
of the homogeneous coordinates, and with the same coordinates in the solid tori.  The levels of the
cube roots of one hold the vertices, where the solid tori have no coordinates; the arcs between them
hold the lines.

## Main definitions

* `FurtherProofs.InstantonKnot.Circuit.moveLevel z p`: the point of the level `z`.

## Main results

* `FurtherProofs.InstantonKnot.Circuit.moveLevel_eq_back`: its coordinates in the solid tori.
* `FurtherProofs.InstantonKnot.Circuit.exists_angle_eq_root`: the points without coordinates.
-/

open Kirby (ProjectivePlane)
open Kirby.ProjectivePlane
open scoped ComplexConjugate
open Set

noncomputable section

namespace FurtherProofs.InstantonKnot.Circuit

variable {p : ProjectivePlane} {z : Circle} {k : Fin 3}

/-- The point of the level `z` with the same coordinates in the solid tori. -/
def moveLevel (z : Circle) (p : ProjectivePlane) : ProjectivePlane :=
  monomial (Equiv.refl _) (fun j => Real.log (part j z (tube 0 p).2 / share j p) / 2) p

/-- The points with the same coordinates in a solid torus have the same phases. -/
theorem exists_back_eq_monomial {z' a : Circle} {w : ℂ} (h : w ≠ 0 ∨ z ∈ arc k)
    (h' : w ≠ 0 ∨ z' ∈ arc k) :
    ∃ r, back k (z', a, w) = monomial (Equiv.refl _) r (back k (z, a, w)) := by
  have h1 {x x' : ℝ} (hx : 0 < x) (hx' : 0 < x') (u : ℂ) :
      ∃ r : ℝ, (x' : ℂ) * u = Real.exp r * (x * u) := by
    refine ⟨Real.log (x' / x), ?_⟩
    rw [Real.exp_log (div_pos hx' hx), ← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hx.ne']
  have h2 (j : Fin 3) : ∃ r : ℝ, coords k (z', a, w) j = Real.exp r * coords k (z, a, w) j := by
    have hp {z : Circle} (h : w ≠ 0 ∨ z ∈ arc k) := part_pos h
    have hs {z : Circle} (h : w ≠ 0 ∨ z ∈ arc k) := Real.sqrt_pos.2 (hp h).1
    have hs' {z : Circle} (h : w ≠ 0 ∨ z ∈ arc k) := Real.sqrt_pos.2 (hp h).2
    obtain rfl | rfl | rfl := eq_or k j
    · rw [coords_zero, coords_zero]
      exact h1 (div_pos (by norm_num) (mul_pos (pow_pos (total_pos h) 2) (mul_pos (hs h) (hs' h))))
        (div_pos (by norm_num) (mul_pos (pow_pos (total_pos h') 2) (mul_pos (hs h') (hs' h')))) w
    · rw [coords_one, coords_one]
      exact h1 (hs h) (hs h') a
    · rw [coords_two, coords_two]
      simpa using h1 (hs' h) (hs' h') 1
  choose r hr using h2
  refine ⟨r, ?_⟩
  rw [back_eq (coords_two_ne_zero h), back_eq (coords_two_ne_zero h')]
  exact congrArg mk (Subtype.ext (funext hr))

/-- Near a line the point is given by the coordinates in the solid tori. -/
theorem moveLevel_eq_back (hp : p ∈ (chart k).source) (hz : (tube k p).2 ≠ 0 ∨ z ∈ arc k) :
    moveLevel z p = back k (z, (tube k p).1, (tube k p).2) := by
  have hp' := (chart k).map_source hp
  rw [chart_apply, chart_target] at hp'
  rw [chart_source] at hp
  obtain ⟨r, hr⟩ := exists_back_eq_monomial (a := (tube k p).1) hp' hz
  rw [back_angle hp.2.2 hp.1 hp.2.1] at hr
  have h1 (j : Fin 3) : share j (monomial (Equiv.refl _) r p) = part j z (tube k p).2 := by
    rw [← hr, share_back hz]
  have h2 (j : Fin 3) : part j z (tube 0 p).2 = part j z (tube k p).2 := by
    simp only [part, total, gap, norm_tube]
  have h3 (j : Fin 3) : Real.exp (Real.log (part j z (tube 0 p).2 / share j p) / 2) ^ 2 *
      share j p = part j z (tube k p).2 := by
    rw [h2]
    rcases eq_or_ne (share j p) 0 with h4 | h4
    · rw [h4, mul_zero, ← h1, eq_comm, share_monomial_eq_zero_iff]
      exact h4
    · have h5 : 0 < part j z (tube k p).2 := by
        rw [← h1]
        exact (share_nonneg _ _).lt_of_ne' (share_monomial_eq_zero_iff.not.2 h4)
      rw [← Real.exp_nat_mul, Nat.cast_two, mul_div_cancel₀ _ two_ne_zero,
        Real.exp_log (div_pos h5 ((share_nonneg j p).lt_of_ne' h4)), div_mul_cancel₀ _ h4]
  rw [hr]
  refine monomial_eq_of_share_eq fun j => ?_
  rw [h1, share_monomial]
  simp only [Equiv.refl_apply, h3, sum_part hz, div_one]

/-- A point lies on its level. -/
theorem moveLevel_angle (hp : imbalance p ≠ 0) : moveLevel (angle p) p = p := by
  have h (j : Fin 3) : Real.log (part j (angle p) (tube 0 p).2 / share j p) / 2 = 0 := by
    rw [part_angle j 0 hp]
    rcases eq_or_ne (share j p) 0 with h4 | h4 <;> simp [h4]
  simp only [moveLevel, h]
  exact monomial_refl

/-- A point in no chart is a vertex, on the level of a cube root of one. -/
theorem exists_angle_eq_root (hp : imbalance p ≠ 0) (h : ∀ k, p ∉ (chart k).source) :
    ∃ j, angle p = root j := by
  simp only [chart_source, mem_ofPred_eq, not_and_or, not_not, or_iff_left hp] at h
  obtain ⟨j, hj⟩ : ∃ j, share j p ≠ 0 := by
    by_contra! h0
    exact one_ne_zero ((sum_share p).symm.trans (Finset.sum_eq_zero fun i _ => h0 i))
  obtain ⟨e1, e2, e3, e4⟩ := (by decide : ∀ j : Fin 3, j + 2 + 1 = j ∧ j + 2 + 2 = j + 1 ∧
    j + 1 + 1 = j + 2 ∧ j + 1 + 2 = j) j
  have h1 := h (j + 2)
  have h2 := h (j + 1)
  rw [e1, e2, or_iff_right hj] at h1
  rw [e3, e4, or_iff_left hj] at h2
  have h3 := sum_share p
  rw [sum_eq _ j, h1, h2, add_zero, add_zero] at h3
  refine ⟨j, ?_⟩
  rw [angle, imbalance_of_share_eq (h1.trans h2.symm), h1, h3, ← neg_mul, ← Complex.ofReal_neg]
  exact direction_real_mul (by norm_num) _

/-- The arcs do not contain the cube roots of one. -/
theorem root_notMem_arc (j k : Fin 3) : root j ∉ arc k := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  show ¬((root j : ℂ) * conj (root k : ℂ)).re < -1 / 2
  fin_cases j <;> fin_cases k <;> simp [coe_root] <;> linarith

/-- The arcs cover the circle less the cube roots of one. -/
theorem exists_eq_root (h : ∀ k, z ∉ arc k) : ∃ j, z = root j := by
  have h0 (k : Fin 3) : -1 / 2 ≤ ((z : ℂ) * conj (root k : ℂ)).re := not_lt.1 (h k)
  have h1 (k : Fin 3) : ((z : ℂ) * conj (root k : ℂ)).re ≤ 1 := by
    simpa [Circle.norm_coe] using Complex.re_le_norm ((z : ℂ) * conj (root k : ℂ))
  have h2 := sum_re_mul_conj_root z
  have h3 := sum_sq_re_mul_conj_root z
  obtain ⟨j, hj⟩ : ∃ j, ((z : ℂ) * conj (root j : ℂ)).re = 1 := by
    by_contra! h4
    have h5 (k : Fin 3) : 0 ≤ (((z : ℂ) * conj (root k : ℂ)).re - -1 / 2) *
        (1 - ((z : ℂ) * conj (root k : ℂ)).re) :=
      mul_nonneg (sub_nonneg.2 (h0 k)) (sub_nonneg.2 (h1 k))
    have h6 : ∑ k, (((z : ℂ) * conj (root k : ℂ)).re - -1 / 2) *
        (1 - ((z : ℂ) * conj (root k : ℂ)).re) = 0 := by
      rw [Circle.norm_coe] at h3
      rw [Fin.sum_univ_three] at h2 h3 ⊢
      linear_combination h2 / 2 - h3
    rw [Finset.sum_eq_zero_iff_of_nonneg fun k _ => h5 k] at h6
    have h7 (k : Fin 3) : ((z : ℂ) * conj (root k : ℂ)).re = -1 / 2 := sub_eq_zero.1
      ((mul_eq_zero.1 (h6 k (Finset.mem_univ k))).resolve_right (sub_ne_zero.2 (h4 k).symm))
    norm_num [h7] at h2
  refine ⟨j, ?_⟩
  have h4 : ((z * (root j)⁻¹ : Circle) : ℂ).re = 1 := by
    rwa [Circle.coe_mul, Circle.coe_inv_eq_conj]
  have h5 := Circle.normSq_coe (z * (root j)⁻¹)
  rw [Complex.normSq_apply, h4] at h5
  refine mul_inv_eq_one.1 (Subtype.ext (Complex.ext h4 ?_))
  exact mul_self_eq_zero.1 (by linarith)

end FurtherProofs.InstantonKnot.Circuit
