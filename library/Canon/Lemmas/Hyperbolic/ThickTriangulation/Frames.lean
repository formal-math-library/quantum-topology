/-
Displacements and distances in the frame of an axis or of a cusp.
-/
import Canon.Lemmas.Hyperbolic.AffineMatrix
import Canon.Lemmas.Hyperbolic.Jorgensen
import Canon.Lemmas.Hyperbolic.SiteCells.HalfSpace
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Frames of axes and cusps

The radius `|z| / t` of a point is the hyperbolic sine of its distance from the vertical axis. A
diagonal matrix moves a point by a distance with hyperbolic cosine `1 + A + B σ²`, `σ` its radius,
and a translation by one with hyperbolic cosine `1 + ‖w‖² / 2t²`.

## Main results

* `Hyperbolic.ThickTriangulation.cosh_dist_diagHom_smul`, `cosh_dist_affineMatrix_smul`: the
  displacements.
* `Hyperbolic.ThickTriangulation.radius_smul_of_isAxial`: matrices preserving the axis preserve
  the radius.
* `Hyperbolic.ThickTriangulation.abs_axisDist_sub_le`, `exists_axisDist_eq`: distances along the
  normals of the axis.
* `Hyperbolic.ThickTriangulation.radial_gap`: near points lie on the same side of the axis.
-/

noncomputable section

open Complex ComplexConjugate Matrix MatrixGroups

namespace Hyperbolic.ThickTriangulation

open Jorgensen SiteCells

/-- The ratio of the modulus of the coordinate to the height: the hyperbolic sine of the distance
from the vertical axis. -/
def radius (p : UpperHalfSpace) : ℝ := ‖p.z‖ / p.t

/-- The distance from the vertical axis. -/
def axisDist (p : UpperHalfSpace) : ℝ := Real.arsinh (radius p)

/-- The radius is not negative. -/
theorem radius_nonneg (p : UpperHalfSpace) : 0 ≤ radius p := div_nonneg (norm_nonneg _) p.t_pos.le

/-- The radius depends continuously on the point. -/
theorem continuous_radius : Continuous radius :=
  ((continuous_fst.comp UpperHalfSpace.continuous_coords).norm).div₀
    (continuous_snd.comp UpperHalfSpace.continuous_coords) fun p => p.t_pos.ne'

/-- The radius is the modulus of the mixed entry of the vector of the point. -/
theorem norm_ofPoint (p : UpperHalfSpace) : ‖(ofPoint p).2.2‖ = radius p := by
  simp [ofPoint, radius, Complex.norm_real, abs_of_pos p.t_pos]

/-- The product of the diagonal entries of the vector of a point exceeds the squared radius by
one. -/
theorem fst_mul_snd_ofPoint (p : UpperHalfSpace) :
    (ofPoint p).1 * (ofPoint p).2.1 = 1 + radius p ^ 2 := by
  have h := quad_ofPoint p
  rw [quad, Complex.normSq_eq_norm_sq, norm_ofPoint] at h
  linarith

/-- The first coefficient of the displacement by a diagonal matrix. -/
def dilationDefect (u : ℂˣ) : ℝ := (‖(u : ℂ)‖ ^ 2 - 1) ^ 2 / (2 * ‖(u : ℂ)‖ ^ 2)

/-- The second coefficient of the displacement by a diagonal matrix. -/
def turnDefect (u : ℂˣ) : ℝ := ‖(u : ℂ) ^ 2 - 1‖ ^ 2 / (2 * ‖(u : ℂ)‖ ^ 2)

/-- The first coefficient is not negative. -/
theorem dilationDefect_nonneg (u : ℂˣ) : 0 ≤ dilationDefect u := by
  unfold dilationDefect
  positivity

/-- The second coefficient is not negative. -/
theorem turnDefect_nonneg (u : ℂˣ) : 0 ≤ turnDefect u := by
  unfold turnDefect
  positivity

/-- The action of a diagonal matrix. -/
theorem diagHom_smul (u : ℂˣ) (p : UpperHalfSpace) :
    (diagHom u • p).z = (u : ℂ) ^ 2 * p.z ∧ (diagHom u • p).t = ‖(u : ℂ)‖ ^ 2 * p.t := by
  obtain ⟨a, b, c, d⟩ := diagHom_apply u
  constructor
  · rw [smul_z_eq, a, b, c, d, zero_mul, zero_add, map_zero, mul_zero, zero_mul, add_zero,
      normSq_zero, zero_mul, add_zero, add_zero, normSq_eq_conj_mul_self]
    have := u.ne_zero
    have hc : conj (u : ℂ)⁻¹ ≠ 0 := (map_ne_zero _).2 (inv_ne_zero this)
    field_simp
  · rw [smul_t_eq, c, d, zero_mul, zero_add, normSq_zero, zero_mul, add_zero, map_inv₀,
      normSq_eq_norm_sq, div_inv_eq_mul, mul_comm]

/-- **The displacement by a diagonal matrix.** -/
theorem cosh_dist_diagHom_smul (u : ℂˣ) (p : UpperHalfSpace) :
    Real.cosh (dist p (diagHom u • p)) =
      1 + (dilationDefect u + turnDefect u * radius p ^ 2) := by
  obtain ⟨hz, ht⟩ := diagHom_smul u p
  have hp := p.t_pos
  have hu : 0 < ‖(u : ℂ)‖ := norm_pos_iff.2 u.ne_zero
  rw [UpperHalfSpace.cosh_dist, hz, ht, normSq_eq_norm_sq,
    show p.z - (u : ℂ) ^ 2 * p.z = -(((u : ℂ) ^ 2 - 1) * p.z) by ring, norm_neg, norm_mul,
    dilationDefect, turnDefect, radius]
  field_simp
  ring

/-- **The displacement by a translation.** -/
theorem cosh_dist_affineMatrix_smul (w : ℂ) (p : UpperHalfSpace) :
    Real.cosh (dist p (affineMatrix 0 w • p)) = 1 + ‖w‖ ^ 2 / (2 * p.t ^ 2) := by
  have hp := p.t_pos
  rw [UpperHalfSpace.cosh_dist, affineMatrix_smul_z, affineMatrix_smul_t, Complex.exp_zero,
    one_mul, Complex.zero_re, Real.exp_zero, one_mul, normSq_eq_norm_sq,
    show p.z - (p.z + w) = -w by ring, norm_neg]
  field_simp
  ring

/-- The matrix preserves the vertical axis. -/
def IsAxial (M : SL(2, ℂ)) : Prop := M 0 1 = 0 ∧ M 1 0 = 0 ∨ M 0 0 = 0 ∧ M 1 1 = 0

/-- A matrix preserving the axis preserves the radius. -/
theorem radius_smul_of_isAxial {M : SL(2, ℂ)} (h : IsAxial M) (p : UpperHalfSpace) :
    radius (M • p) = radius p := by
  have hd := HalfSpaceAux.det_entries M
  have hp := p.t_pos
  rcases h with ⟨h01, h10⟩ | ⟨h00, h11⟩
  · rw [h01, zero_mul, sub_zero] at hd
    have hd0 : M 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hd
    have hn : ‖M 0 0‖ * ‖M 1 1‖ = 1 := by rw [← norm_mul, hd, norm_one]
    have hd1 : 0 < ‖M 1 1‖ := norm_pos_iff.2 hd0
    rw [radius, radius, smul_z_eq, smul_t_eq, h01, h10]
    simp only [map_zero, mul_zero, zero_mul, add_zero, zero_add, norm_div, norm_mul,
      Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, normSq_eq_norm_sq]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ _)]
    field_simp
    linear_combination ‖p.z‖ * hn
  · rw [h00, zero_mul, zero_sub] at hd
    have hn : ‖M 0 1‖ * ‖M 1 0‖ = 1 := by rw [← norm_mul, ← norm_neg, hd, norm_one]
    have hc : 0 < ‖M 1 0‖ := norm_pos_iff.2 fun h0 => by simp [h0] at hd
    rw [radius, radius, smul_z_eq, smul_t_eq, h00, h11]
    simp only [zero_mul, add_zero, zero_add, norm_div, norm_mul, map_mul,
      Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, normSq_eq_norm_sq]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ _)]
    field_simp
    linear_combination ‖p.z‖ * hn

/-- The product of the diagonal entries of two points dominates the product of their radii plus
one, in the mean of the two orders. -/
theorem cosh_add_mul_le (p q : UpperHalfSpace) :
    √((1 + radius p ^ 2) * (1 + radius q ^ 2)) ≤
      Real.cosh (dist p q) + ((ofPoint q).2.2 * conj (ofPoint p).2.2).re := by
  have h := polar_ofPoint p q
  rw [polar_apply] at h
  have hre : ((ofPoint p).2.2 * conj (ofPoint q).2.2).re =
      ((ofPoint q).2.2 * conj (ofPoint p).2.2).re := by simp; ring
  rw [hre] at h
  have ha := (ofPoint_mem_future p).1
  have hb := snd_pos_of_mem_future (ofPoint_mem_future p)
  have ha' := (ofPoint_mem_future q).1
  have hb' := snd_pos_of_mem_future (ofPoint_mem_future q)
  have hs : √((1 + radius p ^ 2) * (1 + radius q ^ 2)) ≤
      ((ofPoint p).1 * (ofPoint q).2.1 + (ofPoint p).2.1 * (ofPoint q).1) / 2 := by
    rw [Real.sqrt_le_iff, ← fst_mul_snd_ofPoint, ← fst_mul_snd_ofPoint]
    refine ⟨by positivity, ?_⟩
    nlinarith [sq_nonneg ((ofPoint p).1 * (ofPoint q).2.1 - (ofPoint p).2.1 * (ofPoint q).1)]
  linarith

/-- **The gap along a ray**: a point at distance with hyperbolic cosine `c` has component at least
`σσ' + 1 - c` in the direction of the first. -/
theorem radial_gap (p q : UpperHalfSpace) :
    radius p * radius q + 1 - Real.cosh (dist p q) ≤
      ((ofPoint q).2.2 * conj (ofPoint p).2.2).re := by
  have h := cosh_add_mul_le p q
  have hs : radius p * radius q + 1 ≤ √((1 + radius p ^ 2) * (1 + radius q ^ 2)) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (radius p - radius q)])
  linarith

/-- The hyperbolic sine of the distance from the axis. -/
theorem sinh_axisDist (p : UpperHalfSpace) : Real.sinh (axisDist p) = radius p :=
  Real.sinh_arsinh _

/-- The hyperbolic cosine of the distance from the axis. -/
theorem cosh_axisDist (p : UpperHalfSpace) : Real.cosh (axisDist p) = √(1 + radius p ^ 2) :=
  Real.cosh_arsinh _

/-- The distance from the axis is not negative. -/
theorem axisDist_nonneg (p : UpperHalfSpace) : 0 ≤ axisDist p :=
  Real.arsinh_nonneg_iff.2 (radius_nonneg p)

/-- The distance from the axis is one-Lipschitz. -/
theorem abs_axisDist_sub_le (p q : UpperHalfSpace) : |axisDist p - axisDist q| ≤ dist p q := by
  rw [← abs_of_nonneg (dist_nonneg (x := p) (y := q)), ← Real.cosh_le_cosh, Real.cosh_sub,
    sinh_axisDist, sinh_axisDist, cosh_axisDist, cosh_axisDist,
    ← Real.sqrt_mul (by positivity)]
  have h := cosh_add_mul_le p q
  have h2 : ((ofPoint q).2.2 * conj (ofPoint p).2.2).re ≤ radius p * radius q := by
    rw [← norm_ofPoint, ← norm_ofPoint, mul_comm ‖_‖]
    exact re_mul_conj_le _ _
  linarith

/-- On the normal of the axis through a point there is a point at each distance from the axis; off
the axis its vector lies on the ray from the axis through the vector of the point. -/
theorem exists_axisDist_eq (p : UpperHalfSpace) {s : ℝ} (hs : 0 ≤ s) :
    ∃ q, axisDist q = s ∧ dist p q = |axisDist p - s| ∧ (radius p ≠ 0 →
      ofPoint q = (Real.cosh s / Real.cosh (axisDist p)) • (((ofPoint p).1, (ofPoint p).2.1,
        (Real.sinh s * Real.cosh (axisDist p) / (radius p * Real.cosh s)) • (ofPoint p).2.2) :
          Space)) := by
  obtain ⟨ζ, hζ, hζp⟩ : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ (ofPoint p).2.2 = (radius p : ℂ) * ζ := by
    by_cases h : radius p = 0
    · exact ⟨1, norm_one, by rw [h, ofReal_zero, zero_mul, ← norm_eq_zero, norm_ofPoint, h]⟩
    · refine ⟨(ofPoint p).2.2 / (radius p : ℂ), ?_, ?_⟩
      · rw [norm_div, norm_ofPoint, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (radius_nonneg p), div_self h]
      · rw [mul_div_cancel₀ _ (ofReal_ne_zero.2 h)]
  set c := Real.cosh (axisDist p)
  have hc : 0 < c := Real.cosh_pos _
  have hab := fst_mul_snd_ofPoint p
  have hc2 : c ^ 2 = 1 + radius p ^ 2 := by
    rw [show c = Real.cosh (axisDist p) from rfl, cosh_axisDist, Real.sq_sqrt (by positivity)]
  set x : Space := ((ofPoint p).1 * (Real.cosh s / c), (ofPoint p).2.1 * (Real.cosh s / c),
    (Real.sinh s : ℂ) * ζ) with hx
  have hq : quad x = 1 := by
    simp only [quad, hx, normSq_eq_norm_sq, norm_mul, Complex.norm_real, Real.norm_eq_abs, hζ,
      mul_one, sq_abs]
    rw [show (ofPoint p).1 * (Real.cosh s / c) * ((ofPoint p).2.1 * (Real.cosh s / c)) =
      (ofPoint p).1 * (ofPoint p).2.1 * Real.cosh s ^ 2 / c ^ 2 by ring, hab, ← hc2,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hc.ne'), Real.cosh_sq]
    ring
  obtain ⟨q, hqx⟩ := exists_ofPoint_eq (x := x)
    ⟨mul_pos (ofPoint_mem_future p).1 (div_pos (Real.cosh_pos s) hc), hq ▸ one_pos⟩ hq
  refine ⟨q, ?_, ?_, fun h0 => ?_⟩
  rotate_left 2
  · rw [hqx, hx]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [Prod.smul_fst, smul_eq_mul]
      ring
    · simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
      ring
    · simp only [Prod.smul_snd, hζp, Complex.real_smul]
      push_cast
      have h1 : (radius p : ℂ) ≠ 0 := ofReal_ne_zero.2 h0
      have h2 : ((Real.cosh s : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.cosh_pos s).ne'
      have h3 : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
      push_cast at h2
      field_simp
  · rw [axisDist, ← norm_ofPoint, hqx]
    show Real.arsinh ‖(Real.sinh s : ℂ) * ζ‖ = s
    rw [norm_mul, hζ, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sinh_nonneg_iff.2 hs), Real.arsinh_sinh]
  · have h := polar_ofPoint p q
    rw [hqx, polar_apply, hζp] at h
    have hre : ((radius p : ℂ) * ζ * conj ((Real.sinh s : ℂ) * ζ)).re =
        radius p * Real.sinh s := by
      rw [map_mul, conj_ofReal, show (radius p : ℂ) * ζ * ((Real.sinh s : ℂ) * conj ζ) =
        (radius p : ℂ) * (Real.sinh s : ℂ) * (ζ * conj ζ) by ring, Complex.mul_conj,
        normSq_eq_norm_sq, hζ, one_pow, ofReal_one, mul_one, ← ofReal_mul, ofReal_re]
    simp only [hx] at h
    rw [hre] at h
    have hd : Real.cosh (dist p q) = Real.cosh (axisDist p - s) := by
      rw [Real.cosh_sub, sinh_axisDist]
      field_simp at h
      refine mul_left_cancel₀ hc.ne' ?_
      linear_combination (-1 / 2 : ℝ) * h + Real.cosh s * (hab - hc2)
    rw [← Real.cosh_abs (axisDist p - s)] at hd
    exact le_antisymm
      (by simpa [abs_of_nonneg dist_nonneg] using Real.cosh_le_cosh.1 hd.le)
      (by simpa [abs_of_nonneg dist_nonneg] using Real.cosh_le_cosh.1 hd.ge)

end Hyperbolic.ThickTriangulation
