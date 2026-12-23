/-
Where the neck lies.
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.Circles

/-!
# Where the neck lies

The points of the neck whose coordinates are large lie in the solid torus, and those whose
coordinates are small lie in the tongue or near its end.

## Main results

* `FurtherProofs.SingularCube.IsNeckMap.norm_snd_le_one`
* `FurtherProofs.SingularCube.IsNeckMap.exists_tonguePoint`
-/

open Filter Function Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

/-- The unit sphere of 3-space. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private theorem norm_tonguePoint_snd (ε : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    ‖(tonguePoint ε p).2‖ = Real.exp (1 / 2 + ε * p 1) := by
  rw [← tonguePoint_smul, norm_tonguePoint]
  rfl

namespace IsNeckMap

variable {K ε : ℝ} {j : Circle × S2 → ℝ × (Circle × ℂ)} {F : ℝ × (Circle × ℂ) → ℝ}
  (hj : IsNeckMap K ε j F)
include hj

private theorem apply_eq_zero (u : Circle × S2) : F (j u) = 0 := hj.preimage_zero.ge ⟨u, rfl⟩

/-- The coordinates of a point of the neck near the tongue. -/
private theorem isNeckPoint_of_eq (hε : 0 < ε) {u : Circle × S2} {x : EuclideanSpace ℝ (Fin 3)}
    {y : ℝ} (h : j u = (x 0, tonguePoint ε !₂[x 1, y, x 2])) : IsNeckPoint ε x u := by
  obtain ⟨h1, h2, c, hc, h3, -⟩ := hj.apply u
  rw [h] at h1 h2 h3
  refine ⟨h2.symm, ((eq_div_iff hε.ne').1 h1 ▸ mul_comm _ _), Real.exp (1 / 2 + ε * y) / c,
    by positivity, ?_⟩
  have h4 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  refine mul_left_cancel₀ h4 (h3.symm.trans ?_)
  simp only [tonguePoint, Matrix.cons_val]
  push_cast
  field_simp
  rw [← Complex.exp_add]
  ring_nf

/-- Away from the ball the neck lies in the solid torus. -/
theorem norm_snd_le_one (hε : 0 < ε) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : 9 + K / (2 * ε) ≤ ρ ^ 2)
    (hK : 0 < K) {u : Circle × S2} (hu : ∀ x, IsNeckPoint ε x u → ρ ≤ ‖x‖) : ‖(j u).2.2‖ ≤ 1 := by
  obtain ⟨-, h | ⟨x, y, h1, h2, h3⟩⟩ := hj.of_nonpos (j u) (hj.apply_eq_zero u).le
  · exact h
  have h4 := pow_le_pow_left₀ hρ (hu x (hj.isNeckPoint_of_eq hε h1)) 2
  have h5 : K * y ≤ -(K / (2 * ε)) := by linarith
  have h6 : ε * y ≤ -(1 / 2) := by
    have h7 : y ≤ -(1 / (2 * ε)) := by
      refine le_of_mul_le_mul_left ?_ hK
      rw [mul_neg, mul_one_div]
      exact h5
    calc ε * y ≤ ε * -(1 / (2 * ε)) := mul_le_mul_of_nonneg_left h7 hε.le
      _ = _ := by field_simp
  rw [h1]
  show ‖(tonguePoint ε !₂[x 1, y, x 2]).2‖ ≤ 1
  rw [norm_tonguePoint_snd, Real.exp_le_one_iff]
  show 1 / 2 + ε * y ≤ 0
  linarith

/-- Near the ball the neck lies in the tongue or near its end. -/
theorem exists_tonguePoint (hε : 0 < ε) (hε' : ε ≤ 1 / 100) (hK : 0 < K) (hK' : K ≤ 1) {σ : ℝ}
    (hσ : ε * σ ≤ 1 / 2) {u : Circle × S2} {x : EuclideanSpace ℝ (Fin 3)} (hx : IsNeckPoint ε x u)
    (hxσ : ‖x‖ ≤ σ) : ∃ p : EuclideanSpace ℝ (Fin 3), (j u).2 = tonguePoint ε p ∧ -(1 / ε) ≤ p 1 ∧
      p 0 ^ 2 + p 2 ^ 2 + K * p 1 ≤ max 9 (σ ^ 2 - K / (2 * ε)) := by
  obtain ⟨h1, h2, c, hc, h3, -⟩ := hj.apply u
  obtain ⟨e1, e2, r, hr, e3⟩ := id hx
  have hcr : 0 < c * r := mul_pos hc hr
  obtain ⟨y, hy⟩ : ∃ y, ε * y = Real.log (c * r) - 1 / 2 :=
    ⟨(Real.log (c * r) - 1 / 2) / ε, mul_div_cancel₀ _ hε.ne'⟩
  have hy' : Real.exp (1 / 2 + ε * y) = c * r := by
    rw [hy, add_sub_cancel, Real.exp_log hcr]
  have hp : (j u).2 = tonguePoint ε !₂[x 1, y, x 2] := by
    refine Prod.ext (h2.trans e1) ?_
    rw [h3, e3]
    show (c * -(r * Complex.exp (ε * x 2 * Complex.I)) : ℂ) =
      -Complex.exp (1 / 2 + ε * (y + x 2 * Complex.I))
    rw [mul_add, ← add_assoc, Complex.exp_add, ← mul_assoc (ε : ℂ) (x 2 : ℂ), mul_neg, ← mul_assoc,
      ← Complex.ofReal_mul, ← hy']
    push_cast
    rfl
  have hn : ‖(j u).2.2‖ = c * r := by rw [hp, norm_tonguePoint_snd, ← hy']; rfl
  have hx0 (i) : |ε * x i| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hε]
    exact (mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le x i).trans hxσ) hε.le).trans hσ
  have hnorm (x : EuclideanSpace ℝ (Fin 3)) : x 1 ^ 2 + x 2 ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    linarith [sq_nonneg (x 0)]
  refine ⟨_, hp, ?_, ?_⟩
  · show -(1 / ε) ≤ y
    have h4 := mt (hj.neg_of_sq_lt (j u)) (hj.apply_eq_zero u).not_lt
    rw [h1, mul_div_cancel₀ _ hε.ne', e2, hn, not_lt] at h4
    have h5 : (ε * x 0) ^ 2 ≤ 1 / 4 := by
      rw [← sq_abs]
      nlinarith [hx0 0, abs_nonneg (ε * x 0)]
    by_contra! h6
    have h7 : ε * y < -1 := by
      have := mul_lt_mul_of_pos_left h6 hε
      rwa [mul_neg, mul_one_div_cancel hε.ne'] at this
    have h8 : c * r < Real.exp (-(1 / 2)) := hy' ▸ Real.exp_lt_exp.2 (by linarith)
    have h9 : Real.exp (-(1 / 2)) ^ 2 = (Real.exp 1)⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]
      norm_num
    have h10 : (Real.exp 1)⁻¹ < 1 / 2 := by
      rw [one_div]
      exact inv_strictAnti₀ two_pos (by linarith [Real.add_one_lt_exp one_ne_zero])
    nlinarith [Real.exp_pos (-(1 / 2))]
  · show x 1 ^ 2 + x 2 ^ 2 + K * y ≤ _
    obtain ⟨-, h | ⟨x', y', h4, h5, h6⟩⟩ := hj.of_nonpos (j u) (hj.apply_eq_zero u).le
    · refine le_max_of_le_right ?_
      rw [hn, ← hy', Real.exp_le_one_iff] at h
      have h5 : K * y ≤ -(K / (2 * ε)) := by
        have : y ≤ -(1 / (2 * ε)) := by
          refine le_of_mul_le_mul_left (a := ε) ?_ hε
          have : ε * -(1 / (2 * ε)) = -(1 / 2) := by field_simp
          linarith
        calc K * y ≤ K * -(1 / (2 * ε)) := mul_le_mul_of_nonneg_left this hK.le
          _ = _ := by ring
      have h6 := pow_le_pow_left₀ (norm_nonneg x) hxσ 2
      linarith [hnorm x]
    · refine le_max_of_le_left ?_
      have h7 := hj.isNeckPoint_of_eq hε h4
      have h8 : (ε * ‖x'‖) ^ 2 ≤ 1 := by
        have h9 : ε ^ 2 * ‖x'‖ ^ 2 ≤ ε ^ 2 * (9 - K * y') :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg ε)
        have h10 : -(ε * K) * (2 * ε * y') ≤ ε * K := by nlinarith [mul_pos hε hK]
        have h11 : ε * K ≤ ε := mul_le_of_le_one_right hε.le hK'
        nlinarith
      have h9 : x' = x := h7.eq hε.ne' hx (fun i => by
        have h10 := (PiLp.norm_apply_le x' i)
        rw [Real.norm_eq_abs] at h10
        rw [abs_mul, abs_of_pos hε]
        have h11 : ε * ‖x'‖ ≤ 1 := (sq_le_one_iff₀ (by positivity)).1 h8
        nlinarith [Real.pi_gt_three]) fun i => (hx0 i).trans_lt (by linarith [Real.pi_gt_three])
      have h10 : y' = y := by
        have h11 : ‖(j u).2.2‖ = Real.exp (1 / 2 + ε * y') := by
          rw [h4]
          exact norm_tonguePoint_snd ε _
        rw [hn, ← hy', Real.exp_eq_exp] at h11
        exact (mul_left_cancel₀ hε.ne' (add_left_cancel h11)).symm
      subst h9 h10
      linarith [hnorm x']

end IsNeckMap

end FurtherProofs.SingularCube
