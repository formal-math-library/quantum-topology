/-
The Möbius transformations of the upper half-space are continuous at the sphere at infinity.
-/
import Canon.Lemmas.Hyperbolic.AffineMatrix
import Canon.Lemmas.Hyperbolic.IdealVertex
import Canon.Lemmas.Hyperbolic.ShapeParameter

/-!
# Möbius transformations at the sphere at infinity

A matrix `g` of `SL(2, ℂ)` acts on the upper half-space by the Poincaré extension and on the
sphere at infinity `ℂ ∪ {∞}` by the Möbius transformation `z ↦ (a z + b) / (c z + d)`.  The two
actions fit together: a point of the upper half-space that tends to the point at infinity `w`
is sent to a point that tends to `g w` (`tendsto_smul_idealNhds`).  In particular an ideal vertex
`w` of a map from the ideal triangle becomes the ideal vertex `g w` of the moved map
(`HasIdealVertex.smul`).

The proof treats the upper triangular matrices, which act by affine maps, and the inversion
`inversionMatrix`, which acts by `(z, t) ↦ (-z̄, t) / (|z|² + t²)`; a matrix with `c ≠ 0` is a
product of two upper triangular matrices and the inversion (`eq_mul_inversionMatrix_mul`).
-/

open Topology Filter Matrix ComplexConjugate

open scoped OnePoint

namespace Hyperbolic

open UpperHalfSpace Geodesic

/-- An upper triangular matrix of `SL(2, ℂ)` carries the neighbourhoods of a point at infinity to
the neighbourhoods of its image under the Möbius transformation of the matrix. -/
theorem tendsto_smul_idealNhds_of_upper (g : SpecialLinearGroup (Fin 2) ℂ) (hc : g 1 0 = 0)
    (w : OnePoint ℂ) :
    Tendsto (fun p : UpperHalfSpace => g • p) (idealNhds w)
      (idealNhds (SpecialLinearGroup.toGL g • w)) := by
  have hdet := det_eq g
  rw [hc, mul_zero, sub_zero] at hdet
  have hd : g 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hdet
  have hc' : (SpecialLinearGroup.toGL g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := hc
  have e : SpecialLinearGroup.toGL g • w = w.map fun x => (g 0 0 * x + g 0 1) / g 1 1 := by
    induction w using OnePoint.rec with
    | infty => rw [OnePoint.smul_infty_eq_ite, if_pos hc', OnePoint.map_infty]
    | coe x =>
      rw [OnePoint.smul_some_eq_ite, hc', zero_mul, zero_add, if_neg (by exact hd),
        OnePoint.map_some]
      rfl
  rw [e]
  exact tendsto_smul_idealNhds_of_lower_left_eq_zero g hc w

/-- The norm of the coordinates of the image of a point under the inversion: the norm of the
coordinates of the point divided by `|z|² + t²`. -/
theorem norm_inversionMatrix_smul (p : UpperHalfSpace) :
    ‖((inversionMatrix • p).z, (inversionMatrix • p).t)‖ =
      ‖(p.z, p.t)‖ / (Complex.normSq p.z + p.t ^ 2) := by
  have hr : 0 < Complex.normSq p.z + p.t ^ 2 := by
    have := Complex.normSq_nonneg p.z
    have := p.t_pos
    positivity
  rw [Prod.norm_def, Prod.norm_def, inversionMatrix_smul_z p, inversionMatrix_smul_t p,
    norm_div, norm_neg, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hr, max_div_div_right hr.le]

/-- The square of the norm of the coordinates of a point is at most `|z|² + t²`, which is at
most twice that square. -/
theorem norm_sq_le_normSq_add (p : UpperHalfSpace) :
    ‖(p.z, p.t)‖ ^ 2 ≤ Complex.normSq p.z + p.t ^ 2 ∧
      Complex.normSq p.z + p.t ^ 2 ≤ 2 * ‖(p.z, p.t)‖ ^ 2 := by
  have h1 : ‖p.z‖ ≤ ‖(p.z, p.t)‖ := norm_fst_le (p.z, p.t)
  have h2 : ‖p.t‖ ≤ ‖(p.z, p.t)‖ := norm_snd_le (p.z, p.t)
  have h3 : 0 ≤ ‖p.z‖ := norm_nonneg _
  have h4 : 0 ≤ ‖p.t‖ := norm_nonneg _
  have e1 : Complex.normSq p.z = ‖p.z‖ ^ 2 := Complex.normSq_eq_norm_sq _
  have e2 : p.t ^ 2 = ‖p.t‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
  rw [e1, e2]
  constructor
  · rcases le_total ‖p.z‖ ‖p.t‖ with h | h
    · have : ‖(p.z, p.t)‖ = ‖p.t‖ := by rw [Prod.norm_def]; exact max_eq_right h
      rw [this]
      nlinarith
    · have : ‖(p.z, p.t)‖ = ‖p.z‖ := by rw [Prod.norm_def]; exact max_eq_left h
      rw [this]
      nlinarith
  · nlinarith

/-- The norm of the coordinates of a point of the upper half-space is positive. -/
theorem norm_coords_pos (p : UpperHalfSpace) : 0 < ‖(p.z, p.t)‖ :=
  lt_of_lt_of_le (lt_of_lt_of_le p.t_pos (le_abs_self _)) (norm_snd_le (p.z, p.t))

/-- The inversion carries the neighbourhoods of a point at infinity to the neighbourhoods of its
image under `z ↦ -1 / z`. -/
theorem tendsto_inversionMatrix_smul_idealNhds (w : OnePoint ℂ) :
    Tendsto (fun p : UpperHalfSpace => inversionMatrix • p) (idealNhds w)
      (idealNhds (SpecialLinearGroup.toGL inversionMatrix • w)) := by
  have h10 : (SpecialLinearGroup.toGL inversionMatrix : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 1 := by
    show (inversionMatrix : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 1
    simp [inversionMatrix]
  have h11 : (SpecialLinearGroup.toGL inversionMatrix : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 := by
    show (inversionMatrix : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0
    simp [inversionMatrix]
  have h00 : (SpecialLinearGroup.toGL inversionMatrix : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0 := by
    show (inversionMatrix : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 0
    simp [inversionMatrix]
  have h01 : (SpecialLinearGroup.toGL inversionMatrix : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = -1 := by
    show (inversionMatrix : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = -1
    simp [inversionMatrix]
  induction w using OnePoint.rec with
  | infty =>
    rw [OnePoint.smul_infty_eq_ite, h10, h00, if_neg one_ne_zero, zero_div,
      tendsto_idealNhds_coe_iff]
    have h1 : Tendsto (fun p : UpperHalfSpace => ‖(p.z, p.t)‖) (idealNhds ∞) atTop := by
      have h2 : Tendsto (fun p : UpperHalfSpace => (p.z, p.t)) (idealNhds ∞)
          (cocompact (ℂ × ℝ)) := tendsto_idealNhds_infty_iff.mp tendsto_id
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded] at h2
      exact h2
    have h0 : ((0 : ℂ), (0 : ℝ)) = (0 : ℂ × ℝ) := rfl
    rw [h0, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun p => norm_nonneg _) (fun p => ?_) (tendsto_inv_atTop_zero.comp h1)
    have hp := norm_coords_pos p
    have hb := (norm_sq_le_normSq_add p).1
    rw [norm_inversionMatrix_smul, Function.comp_apply,
      div_le_iff₀ (lt_of_lt_of_le (by positivity) hb)]
    calc ‖(p.z, p.t)‖ = ‖(p.z, p.t)‖⁻¹ * ‖(p.z, p.t)‖ ^ 2 := by
          field_simp
      _ ≤ ‖(p.z, p.t)‖⁻¹ * (Complex.normSq p.z + p.t ^ 2) :=
          mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hp.le)
  | coe x =>
    rw [OnePoint.smul_some_eq_ite, h10, h11, h00, h01, one_mul, add_zero, zero_mul, zero_add]
    by_cases hx : x = 0
    · rw [if_pos hx, hx]
      have h1 : Tendsto (fun p : UpperHalfSpace => ‖(p.z, p.t)‖)
          (idealNhds ((0 : ℂ) : OnePoint ℂ)) (𝓝[>] 0) := by
        have h2 : Tendsto (fun p : UpperHalfSpace => (p.z, p.t))
            (idealNhds ((0 : ℂ) : OnePoint ℂ)) (𝓝 ((0 : ℂ), (0 : ℝ))) :=
          tendsto_idealNhds_coe_iff.mp tendsto_id
        have h3 := (continuous_norm.tendsto ((0 : ℂ), (0 : ℝ))).comp h2
        have h0 : ‖((0 : ℂ), (0 : ℝ))‖ = 0 := by simp
        rw [h0] at h3
        exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h3
          (Eventually.of_forall fun p => norm_coords_pos p)
      have h4 : Tendsto (fun r : ℝ => (2 * r)⁻¹) (𝓝[>] 0) atTop := by
        refine tendsto_inv_nhdsGT_zero.comp ?_
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hc : Continuous fun r : ℝ => 2 * r := by fun_prop
          have h5 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
          simpa using h5
        · filter_upwards [self_mem_nhdsWithin] with r hr
          have hr' : (0 : ℝ) < r := hr
          show 0 < 2 * r
          positivity
      rw [tendsto_idealNhds_infty_iff, ← Metric.cobounded_eq_cocompact,
        ← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_atTop_mono (fun p => ?_) (h4.comp h1)
      have hp := norm_coords_pos p
      have hb := (norm_sq_le_normSq_add p).2
      have hr : 0 < Complex.normSq p.z + p.t ^ 2 :=
        lt_of_lt_of_le (by positivity) (norm_sq_le_normSq_add p).1
      rw [norm_inversionMatrix_smul, Function.comp_apply, le_div_iff₀ hr]
      calc (2 * ‖(p.z, p.t)‖)⁻¹ * (Complex.normSq p.z + p.t ^ 2)
          ≤ (2 * ‖(p.z, p.t)‖)⁻¹ * (2 * ‖(p.z, p.t)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (by positivity))
        _ = ‖(p.z, p.t)‖ := by
            field_simp
    · rw [if_neg hx, tendsto_idealNhds_coe_iff]
      have h1 : Tendsto (fun p : UpperHalfSpace => (p.z, p.t)) (idealNhds (x : OnePoint ℂ))
          (𝓝 ((x, 0) : ℂ × ℝ)) := tendsto_idealNhds_coe_iff.mp tendsto_id
      have hn : (Complex.normSq x + (0 : ℝ) ^ 2 : ℝ) ≠ 0 := by
        have := Complex.normSq_pos.mpr hx
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        exact this.ne'
      have hF : ContinuousAt (fun q : ℂ × ℝ =>
          (-conj q.1 / ((Complex.normSq q.1 + q.2 ^ 2 : ℝ) : ℂ),
            q.2 / (Complex.normSq q.1 + q.2 ^ 2))) ((x, 0) : ℂ × ℝ) := by
        have hn' : ((Complex.normSq x + (0 : ℝ) ^ 2 : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast hn
        refine ContinuousAt.prodMk (ContinuousAt.div (by fun_prop) (by fun_prop) hn')
          (ContinuousAt.div (by fun_prop) (by fun_prop) hn)
      have h2 := hF.tendsto.comp h1
      have e : (-conj x / ((Complex.normSq x + (0 : ℝ) ^ 2 : ℝ) : ℂ),
          (0 : ℝ) / (Complex.normSq x + (0 : ℝ) ^ 2)) = ((-1 / x : ℂ), (0 : ℝ)) := by
        refine Prod.ext ?_ (by simp)
        show -conj x / ((Complex.normSq x + (0 : ℝ) ^ 2 : ℝ) : ℂ) = -1 / x
        have hcx : conj x ≠ 0 := (map_ne_zero _).mpr hx
        have e3 : ((Complex.normSq x + (0 : ℝ) ^ 2 : ℝ) : ℂ) = conj x * x := by
          push_cast
          rw [Complex.normSq_eq_conj_mul_self]
          ring
        rw [e3]
        field_simp
      rw [e] at h2
      refine h2.congr fun p => ?_
      simp only [Function.comp_apply, inversionMatrix_smul_z p, inversionMatrix_smul_t p]

/-- A matrix `!![a, b; c, d]` of `SL(2, ℂ)` with `c ≠ 0` is the product of the translation by
`a / c`, the inversion and the upper triangular matrix `!![c, d; 0, 1 / c]`. -/
theorem eq_mul_inversionMatrix_mul (g : SpecialLinearGroup (Fin 2) ℂ) (hc : g 1 0 ≠ 0) :
    ∃ U V : SpecialLinearGroup (Fin 2) ℂ, U 1 0 = 0 ∧ V 1 0 = 0 ∧ g = U * inversionMatrix * V := by
  have hdet := det_eq g
  refine ⟨⟨!![1, g 0 0 / g 1 0; 0, 1], by simp [det_fin_two]⟩,
    ⟨!![g 1 0, g 1 1; 0, 1 / g 1 0], by simp [det_fin_two, hc]⟩, by simp, by simp, ?_⟩
  apply Subtype.ext
  show (g : Matrix (Fin 2) (Fin 2) ℂ) =
    !![1, g 0 0 / g 1 0; 0, 1] * !![0, -1; 1, 0] * !![g 1 0, g 1 1; 0, 1 / g 1 0]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
    field_simp
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
    field_simp
    linear_combination -hdet
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- **The Möbius transformations are continuous at the sphere at infinity.**  A matrix `g` of
`SL(2, ℂ)` carries the neighbourhoods, in the upper half-space, of a point at infinity `w` to
the neighbourhoods of the image of `w` under the Möbius transformation of `g`. -/
theorem tendsto_smul_idealNhds (g : SpecialLinearGroup (Fin 2) ℂ) (w : OnePoint ℂ) :
    Tendsto (fun p : UpperHalfSpace => g • p) (idealNhds w)
      (idealNhds (SpecialLinearGroup.toGL g • w)) := by
  by_cases hc : g 1 0 = 0
  · exact tendsto_smul_idealNhds_of_upper g hc w
  · obtain ⟨U, V, hU, hV, rfl⟩ := eq_mul_inversionMatrix_mul g hc
    have h1 := tendsto_smul_idealNhds_of_upper V hV w
    have h2 := tendsto_inversionMatrix_smul_idealNhds (SpecialLinearGroup.toGL V • w)
    have h3 := tendsto_smul_idealNhds_of_upper U hU
      (SpecialLinearGroup.toGL inversionMatrix • SpecialLinearGroup.toGL V • w)
    have h4 := h3.comp (h2.comp h1)
    rw [map_mul, map_mul, mul_smul, mul_smul]
    refine h4.congr fun p => ?_
    simp only [Function.comp_apply, mul_smul]

/-- A matrix of `SL(2, ℂ)` carries an ideal vertex of a map from the ideal triangle to its image
under the Möbius transformation of the matrix, an ideal vertex of the moved map. -/
theorem HasIdealVertex.smul {h : Surface.idealTriangle → UpperHalfSpace} {i : Fin 3}
    {w : OnePoint ℂ} (hw : HasIdealVertex h i w) (g : SpecialLinearGroup (Fin 2) ℂ) :
    HasIdealVertex (fun y => g • h y) i (SpecialLinearGroup.toGL g • w) :=
  (tendsto_smul_idealNhds g w).comp hw

end Hyperbolic
