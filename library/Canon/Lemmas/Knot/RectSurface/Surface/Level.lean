/-
The velocity of the level curves in the parameters of the circles.
-/
import Canon.Lemmas.Knot.RectSurface.SpineMap

/-!
# Level curves near the spine, read in the circles

Where a level curve is read in the parameter of a circle, the square of its velocity is four times
`edgeRatio`, a function of the first coordinate that is positive on the segment of the circle away
from the vertices (`Knot.SpineModel.exists_deriv_level_eq`).  So the velocity is nearly real where
the level is small (`Knot.SpineModel.eventually_fst_level_mem`,
`Knot.SpineModel.abs_im_le_of_mem_sector`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Complex
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace Knot.SpineModel

variable {g : ℕ} {a : ℕ → ℝ} {k : ℕ}

/-- A quarter of the square of the velocity of a level curve in the parameter of the circle `k`. -/
def edgeRatio (g : ℕ) (a : ℕ → ℝ) (k : ℕ) (x : ℂ) : ℂ :=
  (if k = 0 then 1 else (1 + x) / (x - a k)) *
    if k + 1 = 2 * g then 1 else (1 - x) / (a (k + 1) - x)

theorem continuousAt_edgeRatio {x : ℂ} (hl : k = 0 ∨ x ≠ a k)
    (hr : k + 1 = 2 * g ∨ x ≠ a (k + 1)) : ContinuousAt (edgeRatio g a k) x := by
  unfold edgeRatio
  refine ContinuousAt.mul ?_ ?_
  · split_ifs with h
    · exact continuousAt_const
    · exact (continuousAt_const.add continuousAt_id).div (continuousAt_id.sub continuousAt_const)
        (sub_ne_zero.2 (hl.resolve_left h))
  · split_ifs with h
    · exact continuousAt_const
    · exact (continuousAt_const.sub continuousAt_id).div (continuousAt_const.sub continuousAt_id)
        (sub_ne_zero.2 (hr.resolve_left h).symm)

/-- On the segment of the circle, away from the vertices, the ratio is real and positive. -/
theorem exists_pos_edgeRatio (hr : IsRoots g a) (hk : k < 2 * g) {x : ℝ}
    (hx : x ∈ Icc (a k) (a (k + 1))) (hl : k = 0 ∨ x ≠ a k)
    (hr' : k + 1 = 2 * g ∨ x ≠ a (k + 1)) : ∃ r : ℝ, 0 < r ∧ edgeRatio g a k x = r := by
  have h1 : -1 ≤ x := (hr.mem_Icc hk.le).1.trans hx.1
  have h2 : x ≤ 1 := hx.2.trans (hr.mem_Icc (Nat.succ_le_of_lt hk)).2
  refine ⟨(if k = 0 then 1 else (1 + x) / (x - a k)) *
    if k + 1 = 2 * g then 1 else (1 - x) / (a (k + 1) - x), mul_pos ?_ ?_, ?_⟩
  · split_ifs with h
    · exact one_pos
    · have h3 := lt_of_le_of_ne hx.1 (Ne.symm (hl.resolve_left h))
      exact div_pos (by linarith [(hr.mem_Icc hk.le).1]) (sub_pos.2 h3)
  · split_ifs with h
    · exact one_pos
    · have h3 := lt_of_le_of_ne hx.2 (hr'.resolve_left h)
      exact div_pos (by linarith [(hr.mem_Icc (Nat.succ_le_of_lt hk)).2]) (sub_pos.2 h3)
  · rw [edgeRatio]
    split_ifs <;> push_cast <;> rfl

/-- The velocity of a level curve at a point of a circle. -/
theorem exists_deriv_level_eq (hr : IsRoots g a) (hk : k < 2 * g) {u θ : ℝ} (hu : 0 < u) {ζ : ℂ}
    (hζ : ζ ∈ loopDomain g a k) (he : level g a u θ = loop g a k ζ) :
    ∃ c : ℂ, deriv (level g a u) θ = c • deriv (loop g a k) ζ ∧
      (((k = 0 ∨ (level g a u θ).1 ≠ a k) ∧ (k + 1 = 2 * g ∨ (level g a u θ).1 ≠ a (k + 1))) →
        c * c = 4 * edgeRatio g a k (level g a u θ).1) := by
  set q := level g a u θ with hq
  have hd := (((contDiff_level (g := g) (a := a) hu).differentiable (by simp)) θ).hasDerivAt
  have h0 : fderiv ℝ (equation g a) (loop g a k ζ) (deriv (level g a u) θ) = 0 := by
    rw [← he]
    have hz : equation g a ∘ level g a u = fun _ => (0 : ℂ) :=
      funext fun t => level_mem_curve (g := g) hr hu t
    have h1 := (((contDiff_equation g a).differentiable (by simp)) q).hasFDerivAt.comp_hasDerivAt θ
      hd
    rw [hz] at h1
    exact h1.unique (hasDerivAt_const θ (0 : ℂ))
  obtain ⟨c, hc⟩ := exists_smul_deriv_loop hr hk hζ h0
  refine ⟨c, hc, fun hne => ?_⟩
  have h1 : c * (rad a k * sin ζ) = sinh (u + 2 * θ * I) * (2 * I) := by
    rw [← deriv_fst_loop hζ, ← smul_eq_mul, ← Prod.smul_fst, ← hc]
    exact ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt θ hd).unique
      (hasDerivAt_fst_level g a u θ)
  have hx : q.1 = cosh (u + 2 * θ * I) := rfl
  have hx' : q.1 = mid a k - rad a k * cos ζ := by rw [he]; rfl
  have h2 : (rad a k * sin ζ) * (rad a k * sin ζ) = (q.1 - a k) * (a (k + 1) - q.1) := by
    rw [hx']
    simp only [mid, rad]
    push_cast
    linear_combination ((a (k + 1) - a k : ℂ) / 2) ^ 2 * sin_sq_add_cos_sq ζ
  have h3 : c * c * ((q.1 - a k) * (a (k + 1) - q.1)) = 4 * ((1 + q.1) * (1 - q.1)) := by
    rw [← h2, show c * c * (rad a k * sin ζ * (rad a k * sin ζ)) =
      c * (rad a k * sin ζ) * (c * (rad a k * sin ζ)) by ring, h1, hx]
    linear_combination (4 * sinh (u + 2 * θ * I) ^ 2) * I_mul_I +
      4 * cosh_sq (u + 2 * θ * I)
  have hm1 : 1 + q.1 ≠ 0 ∧ 1 - q.1 ≠ 0 := by
    have := sinh_ne_zero_of_re_pos (z := (u : ℂ) + 2 * θ * I) (by rwa [re_level_arg])
    rw [← mul_ne_zero_iff, hx]
    intro h
    exact this (pow_eq_zero_iff two_ne_zero |>.1 (by rw [sinh_sq]; linear_combination -h))
  rcases eq_or_ne k 0 with rfl | h0'
  · rcases eq_or_ne (0 + 1) (2 * g) with h | h
    · omega
    have hb := sub_ne_zero.2 (hne.2.resolve_left h).symm
    simp only [edgeRatio, if_true, h, if_false, one_mul]
    rw [hr.left] at h3
    push_cast at h3
    field_simp
    apply mul_left_cancel₀ hm1.1
    linear_combination h3
  · have ha := sub_ne_zero.2 (hne.1.resolve_left h0')
    simp only [edgeRatio, h0', if_false]
    split_ifs with h
    · rw [h, hr.right] at h3
      push_cast at h3
      field_simp
      apply mul_left_cancel₀ hm1.2
      linear_combination h3
    · have hb := sub_ne_zero.2 (hne.2.resolve_left h).symm
      field_simp
      linear_combination h3

/-- A number whose square lies in a narrow sector about the positive axis is nearly real. -/
theorem abs_im_le_of_mem_sector {c : ℂ} {ε : ℝ} (hre : 0 < (c * c).re)
    (him : |(c * c).im| ≤ 2 * ε * (c * c).re) : c.re ≠ 0 ∧ |c.im| ≤ ε * |c.re| := by
  simp only [mul_re] at hre
  simp only [mul_re, mul_im] at him
  have h0 : c.re ≠ 0 := fun h => by rw [h] at hre; nlinarith
  refine ⟨h0, ?_⟩
  have hpos := abs_pos.2 h0
  have h1 : |c.re * c.im + c.im * c.re| = 2 * |c.re| * |c.im| := by
    rw [show c.re * c.im + c.im * c.re = 2 * c.re * c.im by ring, abs_mul, abs_mul, abs_two]
  rw [h1] at him
  have hε : 0 ≤ ε := by nlinarith [mul_nonneg hpos.le (abs_nonneg c.im)]
  nlinarith [mul_nonneg hε (mul_self_nonneg c.im), abs_mul_abs_self c.re, abs_nonneg c.im,
    mul_pos hpos hpos]

/-- On small levels the first coordinate is uniformly close to the real segment. -/
theorem eventually_fst_level_mem (g : ℕ) (a : ℕ → ℝ) {l r : ℝ} {W : Set ℂ} (hW : IsOpen W)
    (h : ∀ x ∈ Icc l r ∩ Icc (-1 : ℝ) 1, (x : ℂ) ∈ W) :
    ∀ᶠ u in 𝓝 (0 : ℝ), ∀ θ, (level g a u θ).1.re ∈ Icc l r → (level g a u θ).1 ∈ W := by
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ θ ∈ Icc (0 : ℝ) (2 * π),
      (level g a u θ).1.re ∈ Icc l r → (level g a u θ).1 ∈ W := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun θ _ => ?_
    have hc : Continuous fun z : ℝ × ℝ => (level g a z.1 z.2).1 :=
      Complex.continuous_cosh.comp (by fun_prop)
    have hval : (level g a 0 θ).1 = (Real.cos (2 * θ) : ℝ) := by
      show cosh _ = _
      rw [ofReal_zero, zero_add, cosh_mul_I]
      push_cast
      rfl
    by_cases hm : Real.cos (2 * θ) ∈ Icc l r
    · filter_upwards [hc.continuousAt.preimage_mem_nhds
        (hW.mem_nhds (hval ▸ h _ ⟨hm, Real.cos_mem_Icc _⟩))] with z hz _ using hz
    · filter_upwards [(Complex.continuous_re.comp hc).continuousAt.preimage_mem_nhds
        (isClosed_Icc.isOpen_compl.mem_nhds (show (level g a 0 θ).1.re ∈ (Icc l r)ᶜ by
          rw [hval, ofReal_re]; exact hm))] with z hz hz'
      exact absurd hz' hz
  filter_upwards [hev] with u hu θ
  obtain ⟨φ, hφ, e⟩ := (periodic_level g a u).exists_mem_Ico₀ Real.two_pi_pos θ
  rw [e]
  exact hu φ (Ico_subset_Icc_self hφ)

end Knot.SpineModel

end
