/-
The vectors that a straightened map turns into the radial ones.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.RadialPush
import Canon.Lemmas.Lasagna.GlTwo.Coned.Straighten

/-!
# Upward radial vectors

Where the differentials of a map are near its linear part, the straightened map sends to its value
a vector near the point itself.  So if the linear part pulls the value back to a vector well
upward, that vector is upward.

## Main results

* `IsStraightRadius.exists_upward_tangent`.
-/

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter Function

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {G : P × E4 → E4}
  {O : Set (P × E4)} {ρ : P → ℝ}

/-- **The straightened map sends an upward vector to its value.** -/
theorem IsStraightRadius.exists_upward_tangent (h : IsStraightRadius G O ρ) (hO : IsOpen O)
    (hG : ContDiffOn ℝ ∞ G O) {p : P} (h0 : G (p, 0) = 0) {m μ C δ : ℝ} (hm : 0 < m)
    (hμ : 0 ≤ μ) (hA : ∀ w, m * ‖w‖ ≤ ‖linearPart G p w‖)
    (hd : ∀ x, ‖x‖ ≤ ρ p → ∀ w, ‖fderiv ℝ G (p, x) (0, w) - linearPart G p w‖ ≤ μ * m * ‖w‖)
    (hC : ∀ x, |deriv Real.smoothTransition x| ≤ C) (hδ : δ ≤ 1)
    (hκ : μ * (1 + 4 * C) ≤ 1 / 2) (hμδ : μ * (8 + 8 * C) < δ) {v : E4} (hv : ‖v‖ < ρ p)
    (hv0 : v ≠ 0) (hdir : ∀ v', linearPart G p v' = straight G ρ (p, v) → δ * ‖v'‖ ≤ v' 3) :
    ∃ w : E4, 0 < w 3 ∧
      fderiv ℝ (fun x => straight G ρ (p, x)) v w = straight G ρ (p, v) := by
  set A := linearPart G p
  set D := (fderiv ℝ G (p, v)).comp (ContinuousLinearMap.inr ℝ P E4)
  set χ := straightWeight ρ (p, v)
  set d := deriv Real.smoothTransition (4 * ‖v‖ / ρ p - 2)
  have hρ := h.pos p
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hR := h.norm_sub_le hO hG hv.le h0 hd
  set R := G (p, v) - A v
  obtain ⟨hχ0, hχ1⟩ : χ ∈ Icc (0 : ℝ) 1 := straightWeight_mem ρ (p, v)
  have hW : HasFDerivAt (fun x => straightWeight ρ (p, x))
      (d • ((4 / ρ p) • (‖v‖⁻¹ • innerSL ℝ v))) v := by
    have h1 := (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
      (4 * ‖v‖ / ρ p - 2)
    refine h1.hasDerivAt.comp_hasFDerivAt v ?_
    refine ((hasFDerivAt_norm_of_ne hv0).const_mul (4 / ρ p)).sub_const (2 : ℝ)
      |>.congr_of_eventuallyEq ?_
    filter_upwards with x
    ring
  have hS : HasFDerivAt (fun x => straight G ρ (p, x))
      (A + (χ • (D - A) + (d • ((4 / ρ p) • (‖v‖⁻¹ • innerSL ℝ v))).smulRight R)) v :=
    A.hasFDerivAt.add (hW.smul ((h.hasFDerivAt_slice hO hG hv.le).sub A.hasFDerivAt))
  set S' := fderiv ℝ (fun x => straight G ρ (p, x)) v
  have hb : ∀ w, ‖S' w - A w‖ ≤ μ * m * (1 + 4 * C) * ‖w‖ := fun w => by
    have e : S' w - A w = χ • (D w - A w) + (d * (4 / ρ p * (‖v‖⁻¹ * ⟪v, w⟫))) • R := by
      simp [S', hS.fderiv, R]
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hχ0, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos (div_pos four_pos hρ), abs_of_pos (inv_pos.2 hvn)]
    have h1 : χ * ‖D w - A w‖ ≤ μ * m * ‖w‖ :=
      (mul_le_of_le_one_left (norm_nonneg _) hχ1).trans (by simpa [D] using hd v hv.le w)
    have h2 : |d| * (4 / ρ p * (‖v‖⁻¹ * |⟪v, w⟫|)) * ‖R‖ ≤
        C * (4 / ρ p * (‖v‖⁻¹ * (‖v‖ * ‖w‖))) * (μ * m * ρ p) :=
      mul_le_mul (mul_le_mul (hC _) (by gcongr; exact abs_real_inner_le_norm v w) (by positivity)
        hC0) (hR.trans (by gcongr)) (norm_nonneg _) (by positivity)
    have e2 : C * (4 / ρ p * (‖v‖⁻¹ * (‖v‖ * ‖w‖))) * (μ * m * ρ p) =
        μ * m * (4 * C) * ‖w‖ := by
      field_simp
    linarith
  have hinj : Injective S' := fun a b e => by
    refine sub_eq_zero.1 (norm_le_zero_iff.1 ?_)
    have h1 := hb (a - b)
    rw [map_sub S', e, sub_self, zero_sub, norm_neg] at h1
    have h2 := (hA (a - b)).trans h1
    nlinarith [mul_le_mul_of_nonneg_right hκ (mul_nonneg hm.le (norm_nonneg (a - b)))]
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := S'.toLinearMap) rfl).1 hinj (straight G ρ (p, v))
  change S' w = _ at hw
  refine ⟨w, ?_, hw⟩
  have hAinj : Injective A := fun a b e => sub_eq_zero.1 (norm_le_zero_iff.1
    (le_of_mul_le_mul_left (by simpa [e] using hA (a - b)) hm))
  obtain ⟨v', hv'⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := A.toLinearMap) rfl).1 hAinj (straight G ρ (p, v))
  change A v' = _ at hv'
  have h3 := hdir v' hv'
  have hε : ‖straight G ρ (p, v) - A v‖ ≤ μ * m * ‖v‖ := by
    rw [show straight G ρ (p, v) - A v = χ • R by simp [straight, A, χ, R], norm_smul,
      Real.norm_of_nonneg hχ0]
    exact (mul_le_of_le_one_left (norm_nonneg _) hχ1).trans hR
  have e1 : ‖v' - v‖ ≤ μ * ‖v‖ := by
    have h1 := hA (v' - v)
    rw [map_sub, hv'] at h1
    exact le_of_mul_le_mul_left (by linarith) hm
  have e2 : ‖w - v'‖ ≤ μ * (1 + 4 * C) * ‖w‖ := by
    have h1 := hA (w - v')
    rw [map_sub, hv', ← hw, norm_sub_rev (A w)] at h1
    exact le_of_mul_le_mul_left (by linarith [hb w]) hm
  have e3 : ‖w‖ ≤ 2 * ‖v'‖ := by
    have h1 := norm_le_norm_add_norm_sub' w v'
    nlinarith [mul_le_mul_of_nonneg_right hκ (norm_nonneg w)]
  have e4 : 0 < ‖v'‖ := by
    have hμ1 : μ < 1 := by nlinarith
    have h1 := norm_le_norm_add_norm_sub' v v'
    rw [norm_sub_rev] at h1
    nlinarith
  have e5 : v' 3 - w 3 ≤ ‖w - v'‖ := by
    have := (le_abs_self _).trans (PiLp.norm_apply_le (v' - w) 3 |>.trans_eq (norm_sub_rev _ _))
    simpa using this
  nlinarith [mul_le_mul_of_nonneg_left e3 (show 0 ≤ μ * (1 + 4 * C) by positivity),
    mul_lt_mul_of_pos_right hμδ e4]

end Lasagna.GlTwo

end
