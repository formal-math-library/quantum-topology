/-
The action of `SL(2, ℂ)` on the upper half-space in coordinates: fixed points, displacement,
discrete subgroups.
-/
import Canon.Hyperbolic.UpperHalfSpace
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# The Poincaré extension in coordinates

A matrix `g` of `SL(2, ℂ)` with rows `(a, b)` and `(c, d)` acts on the upper half-space by the
Poincaré extension of the Möbius transformation `z ↦ (a z + b) / (c z + d)`. This file records
the coordinates of `g • p` and derives what they say about fixed points and about the
displacement of the point `(0, 1)`.

## Main results

* `Hyperbolic.UpperHalfSpace.smul_t`, `smul_z`: the height and the complex coordinate of `g • p`.
* `Hyperbolic.UpperHalfSpace.normSq_entries_eq`: the squared absolute values of the entries of
  `g` add up to twice the hyperbolic cosine of the distance from `(0, 1)` to its image.
* `Hyperbolic.UpperHalfSpace.exists_smul_eq_self_iff`: `g` has a fixed point exactly when it is
  `1`, `-1`, or has real trace of absolute value less than `2`.
* `Hyperbolic.moebius_eq_one_iff`: `g` acts trivially exactly when it is `1` or `-1`.

For a subgroup `G` of `SL(2, ℂ)`, acting through `Hyperbolic.moebius`:

* `Hyperbolic.discreteTopology_iff_finite_closedBall_inter`: `G` is discrete if and only if every
  closed ball meets only finitely many of its images under `G`.
* `Hyperbolic.forall_fixed_eq_one_iff_forall_not_elliptic`: only the identity isometry of the
  image of `G` has a fixed point if and only if no element of `G` has real trace of absolute
  value less than `2`.
-/

open Matrix Complex

namespace Hyperbolic

namespace UpperHalfSpace

/-- The denominator `|c z + d|² + |c|² t²` of the Poincaré extension of a matrix with second row
`(c, d)` at the point `(z, t)`. -/
noncomputable def denom (g : SpecialLinearGroup (Fin 2) ℂ) (p : UpperHalfSpace) : ℝ :=
  normSq (g 1 0 * p.z + g 1 1) + normSq (g 1 0) * p.t ^ 2

/-- The denominator of the Poincaré extension is positive. -/
theorem denom_pos (g : SpecialLinearGroup (Fin 2) ℂ) (p : UpperHalfSpace) : 0 < denom g p :=
  HalfSpaceAux.den_pos (HalfSpaceAux.det_entries g) p.z p.t_pos

/-- The height of the image of a point under the Poincaré extension. -/
theorem smul_t (g : SpecialLinearGroup (Fin 2) ℂ) (p : UpperHalfSpace) :
    (g • p).t = p.t / denom g p := rfl

/-- The complex coordinate of the image of a point under the Poincaré extension. -/
theorem smul_z (g : SpecialLinearGroup (Fin 2) ℂ) (p : UpperHalfSpace) :
    (g • p).z = ((g 0 0 * p.z + g 0 1) * (starRingEnd ℂ) (g 1 0 * p.z + g 1 1) +
      g 0 0 * (starRingEnd ℂ) (g 1 0) * (p.t : ℂ) ^ 2) / ((denom g p : ℝ) : ℂ) := rfl

/-- If a matrix of `SL(2, ℂ)` fixes a point of the upper half-space, then its trace is the real
number `2 Re (c z + d)` and `|c z + d| ≤ 1`. -/
theorem trace_of_smul_eq_self (g : SpecialLinearGroup (Fin 2) ℂ) (p : UpperHalfSpace)
    (h : g • p = p) :
    g 0 0 + g 1 1 = ((2 * (g 1 0 * p.z + g 1 1).re : ℝ) : ℂ) ∧
      normSq (g 1 0 * p.z + g 1 1) ≤ 1 ∧
      (normSq (g 1 0 * p.z + g 1 1) = 1 → g 1 0 = 0) ∧
      (g 0 0 * p.z + g 0 1) * (starRingEnd ℂ) (g 1 0 * p.z + g 1 1) +
        g 0 0 * (starRingEnd ℂ) (g 1 0) * p.t ^ 2 = p.z := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe
    rwa [Matrix.det_fin_two] at this
  have ht := congrArg UpperHalfSpace.t h
  have hz := congrArg UpperHalfSpace.z h
  rw [smul_t] at ht
  rw [smul_z] at hz
  have hN : denom g p = 1 := by
    have hpos := denom_pos g p
    have htp := p.t_pos
    field_simp at ht
    nlinarith
  rw [hN] at hz
  simp only [div_one, ofReal_one] at hz
  set a := g 0 0
  set b := g 0 1
  set c := g 1 0
  set d := g 1 1
  set u := c * p.z + d with hu
  have hN' : normSq u + normSq c * p.t ^ 2 = 1 := hN
  have hNc : (u * (starRingEnd ℂ) u + c * (starRingEnd ℂ) c * (p.t : ℂ) ^ 2 : ℂ) = 1 := by
    rw [mul_conj, mul_conj]
    exact_mod_cast hN'
  -- a = conj u + c z
  have ha : a = (starRingEnd ℂ) u + c * p.z := by
    have h1 : a * u - c * (a * p.z + b) = 1 := by rw [hu]; linear_combination hdet
    have h2 : a * (u * (starRingEnd ℂ) u + c * (starRingEnd ℂ) c * (p.t : ℂ) ^ 2) =
        (starRingEnd ℂ) u + c * p.z := by
      linear_combination (starRingEnd ℂ) u * h1 + c * hz
    rw [hNc, mul_one] at h2
    exact h2
  refine ⟨?_, ?_, ?_, hz⟩
  · have : a + d = u + (starRingEnd ℂ) u := by rw [ha, hu]; ring
    rw [this, add_conj]
  · nlinarith [normSq_nonneg c, sq_nonneg p.t]
  · intro h1
    have : normSq c * p.t ^ 2 = 0 := by linarith
    have htp := p.t_pos
    have : normSq c = 0 := by
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h) (ne_of_gt htp)
    exact normSq_eq_zero.mp this

/-- A matrix of `SL(2, ℂ)` with trace `2` that fixes a point of the upper half-space is the
identity. -/
theorem eq_one_of_smul_eq_self_of_trace (g : SpecialLinearGroup (Fin 2) ℂ) (p : UpperHalfSpace)
    (h : g • p = p) (htr : g 0 0 + g 1 1 = 2) : g = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := trace_of_smul_eq_self g p h
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe
    rwa [Matrix.det_fin_two] at this
  rw [htr] at h1
  have hre : (g 1 0 * p.z + g 1 1).re = 1 := by
    have := congrArg Complex.re h1
    rw [ofReal_re] at this
    simp only [re_ofNat] at this
    linarith
  have him : (g 1 0 * p.z + g 1 1).im = 0 := by
    rw [normSq_apply, hre] at h2
    nlinarith [mul_self_nonneg (g 1 0 * p.z + g 1 1).im]
  have hu : g 1 0 * p.z + g 1 1 = 1 := Complex.ext (by simpa using hre) (by simpa using him)
  have hc : g 1 0 = 0 := h3 (by rw [hu]; simp)
  have hd : g 1 1 = 1 := by rw [hc] at hu; simpa using hu
  have ha : g 0 0 = 1 := by rw [hd] at htr; linear_combination htr
  have hb : g 0 1 = 0 := by
    rw [hu, hc, ha] at h4
    simpa using h4
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]

/-- A matrix of `SL(2, ℂ)` and its negative act in the same way on the upper half-space. -/
theorem sl_neg_smul (g : SpecialLinearGroup (Fin 2) ℂ) (p : UpperHalfSpace) :
    (-g) • p = g • p := by
  have hden : denom (-g) p = denom g p := by
    simp only [denom, SpecialLinearGroup.coe_neg, Matrix.neg_apply, normSq_neg]
    rw [show -g 1 0 * p.z + -g 1 1 = -(g 1 0 * p.z + g 1 1) by ring, normSq_neg]
  refine UpperHalfSpace.ext ?_ ?_
  · rw [smul_z, smul_z, hden]
    simp only [SpecialLinearGroup.coe_neg, Matrix.neg_apply, map_add, map_mul, map_neg]
    congr 1
    ring
  · rw [smul_t, smul_t, hden]

/-- The base point `(0, 1)` of the upper half-space. -/
noncomputable def basePoint : UpperHalfSpace := UpperHalfSpace.mk 0 1 one_pos

/-- The complex coordinate of the base point. -/
theorem basePoint_z : basePoint.z = 0 := rfl

/-- The height of the base point. -/
theorem basePoint_t : basePoint.t = 1 := rfl

/-- For a matrix of `SL(2, ℂ)` the sum of the squared absolute values of its entries is twice the
hyperbolic cosine of the distance by which it moves the base point. -/
theorem normSq_entries_eq (g : SpecialLinearGroup (Fin 2) ℂ) :
    normSq (g 0 0) + normSq (g 0 1) + normSq (g 1 0) + normSq (g 1 1) =
      2 * Real.cosh (dist basePoint (g • basePoint)) := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe
    rwa [Matrix.det_fin_two] at this
  rw [cosh_dist, smul_t, smul_z]
  have hN := denom_pos g basePoint
  have hNe : denom g basePoint = normSq (g 1 1) + normSq (g 1 0) := by
    simp [denom, basePoint_z, basePoint_t]
  set a := g 0 0
  set b := g 0 1
  set c := g 1 0
  set d := g 1 1
  set N := denom g basePoint with hNdef
  simp only [basePoint_z, basePoint_t, mul_zero, zero_add, one_pow, mul_one, ofReal_one, zero_sub,
    normSq_neg]
  rw [normSq_div, normSq_ofReal]
  -- Lagrange identity
  have hL : normSq (b * (starRingEnd ℂ) d + a * (starRingEnd ℂ) c) + 1 =
      (normSq a + normSq b) * N := by
    have h1 : ((normSq (b * (starRingEnd ℂ) d + a * (starRingEnd ℂ) c) + 1 : ℝ) : ℂ) =
        (((normSq a + normSq b) * N : ℝ) : ℂ) := by
      rw [hNe]
      push_cast
      simp only [← mul_conj, map_add, map_mul, conj_conj]
      have h2 := congrArg (starRingEnd ℂ) hdet
      simp only [map_sub, map_mul, map_one] at h2
      linear_combination (-((starRingEnd ℂ) a * (starRingEnd ℂ) d -
        (starRingEnd ℂ) b * (starRingEnd ℂ) c)) * hdet - h2
    exact_mod_cast h1
  have hNne : N ≠ 0 := ne_of_gt hN
  field_simp
  nlinarith [hL, hNe]

/-- A matrix of `SL(2, ℂ)` whose trace is a real number of absolute value less than `2` fixes a
point of the upper half-space. When the lower left entry `c` is not zero, the point lies above
`(a - d) / (2 c)` at height `√(1 - (tr / 2)²) / |c|`. -/
theorem exists_smul_eq_self_of_trace (g : SpecialLinearGroup (Fin 2) ℂ)
    (him : (g 0 0 + g 1 1).im = 0) (hre : |(g 0 0 + g 1 1).re| < 2) :
    ∃ p : UpperHalfSpace, g • p = p := by
  have hdet := HalfSpaceAux.det_entries g
  set a := g 0 0 with ha
  set b := g 0 1 with hb
  set c := g 1 0 with hc
  set d := g 1 1 with hd
  set r : ℝ := (a + d).re / 2 with hr
  have htr : a + d = ((2 * r : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [ofReal_re, hr]; ring
    · rw [ofReal_im, him]
  have hr1 : r ^ 2 < 1 := by
    have h2 := abs_lt.mp hre
    have : -1 < r ∧ r < 1 := by
      rw [hr]
      constructor <;> linarith [h2.1, h2.2]
    nlinarith [this.1, this.2]
  by_cases hc0 : c = 0
  · -- the matrix is upper triangular: it fixes a vertical line
    have had : a * d = 1 := by rw [hc0] at hdet; linear_combination hdet
    have hd0 : d ≠ 0 := by
      intro h0
      rw [h0] at had
      simp at had
    have hq : d * d - ((2 * r : ℝ) : ℂ) * d + 1 = 0 := by linear_combination d * htr - had
    have hqre := congrArg Complex.re hq
    have hqim := congrArg Complex.im hq
    simp only [sub_re, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, one_re, zero_re,
      sub_im, add_im, mul_im, one_im, add_zero, zero_im] at hqre hqim
    have hnd : normSq d = 1 := by
      rw [normSq_apply]
      have hprod : d.im * (d.re - r) = 0 := by nlinarith
      rcases mul_eq_zero.mp hprod with h | h
      · exfalso
        rw [h] at hqre
        nlinarith [sq_nonneg (d.re - r)]
      · have hx : d.re = r := by linarith
        rw [hx] at hqre ⊢
        nlinarith
    have hconj : (starRingEnd ℂ) d = a := by
      have h1 := Complex.mul_conj d
      rw [hnd, ofReal_one] at h1
      linear_combination a * h1 - (starRingEnd ℂ) d * had
    have hda : d - a ≠ 0 := by
      intro h0
      have hda' : d = a := by linear_combination h0
      rw [hda'] at htr had
      have har : a = (r : ℂ) := by
        have : (2 : ℂ) * a = 2 * (r : ℂ) := by rw [ofReal_mul] at htr; simpa [two_mul] using htr
        exact mul_left_cancel₀ two_ne_zero this
      rw [har] at had
      have : r * r = 1 := by exact_mod_cast had
      nlinarith
    refine ⟨UpperHalfSpace.mk (b / (d - a)) 1 one_pos, ?_⟩
    have hden : denom g (UpperHalfSpace.mk (b / (d - a)) 1 one_pos) = 1 := by
      simp only [denom, mk_z, mk_t, ← hc, ← hd, hc0, zero_mul, zero_add, map_zero, hnd, add_zero]
    refine UpperHalfSpace.ext ?_ ?_
    · rw [smul_z, hden]
      simp only [mk_z, mk_t, ← ha, ← hb, ← hc, ← hd, hc0, zero_mul, zero_add, map_zero, mul_zero,
        add_zero, ofReal_one, div_one, hconj]
      field_simp
      linear_combination b * had
    · rw [smul_t, hden, div_one]
  · -- the generic case: the fixed points form a half-circle
    have hnc : 0 < normSq c := normSq_pos.mpr hc0
    set s2 : ℝ := 1 - r ^ 2 with hs2
    have hs2pos : 0 < s2 := by rw [hs2]; linarith
    set ρ : ℝ := Real.sqrt (s2 / normSq c) with hρ
    have hρpos : 0 < ρ := Real.sqrt_pos.mpr (div_pos hs2pos hnc)
    have hρ2 : ρ ^ 2 = s2 / normSq c := Real.sq_sqrt (div_pos hs2pos hnc).le
    have hu : c * ((a - d) / (2 * c)) + d = (r : ℂ) := by
      have h1 : c * ((a - d) / (2 * c)) = (a - d) / 2 := by field_simp
      rw [h1]
      have h2 : ((2 * r : ℝ) : ℂ) = 2 * (r : ℂ) := by push_cast; ring
      rw [h2] at htr
      linear_combination htr / 2
    refine ⟨UpperHalfSpace.mk ((a - d) / (2 * c)) ρ hρpos, ?_⟩
    have hden : denom g (UpperHalfSpace.mk ((a - d) / (2 * c)) ρ hρpos) = 1 := by
      simp only [denom, mk_z, mk_t, ← hc, ← hd, hu, normSq_ofReal, hρ2]
      field_simp
      rw [hs2]
      ring
    refine UpperHalfSpace.ext ?_ ?_
    · rw [smul_z, hden]
      simp only [mk_z, mk_t, ← ha, ← hb, ← hc, ← hd, hu, conj_ofReal, ofReal_one, div_one]
      have hρc : ((ρ : ℝ) : ℂ) ^ 2 = (s2 : ℂ) / (c * (starRingEnd ℂ) c) := by
        rw [Complex.mul_conj, ← ofReal_pow, hρ2, ofReal_div]
      rw [hρc]
      have hcc : (starRingEnd ℂ) c ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hc0
      have h2 : ((2 * r : ℝ) : ℂ) = 2 * (r : ℂ) := by push_cast; ring
      rw [h2] at htr
      have hs2c : (s2 : ℂ) = 1 - (r : ℂ) ^ 2 := by rw [hs2]; push_cast; ring
      rw [hs2c]
      field_simp
      linear_combination (a * (r : ℂ) + 1) * htr - 2 * (r : ℂ) * hdet
    · rw [smul_t, hden, div_one]

/-- A matrix of `SL(2, ℂ)` fixes a point of the upper half-space if and only if it is the
identity, its negative, or a matrix whose trace is a real number of absolute value less than `2`
(an elliptic element). -/
theorem exists_smul_eq_self_iff (g : SpecialLinearGroup (Fin 2) ℂ) :
    (∃ p : UpperHalfSpace, g • p = p) ↔
      g = 1 ∨ g = -1 ∨ ((g 0 0 + g 1 1).im = 0 ∧ |(g 0 0 + g 1 1).re| < 2) := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨h1, h2, -, -⟩ := trace_of_smul_eq_self g p hp
    set u := g 1 0 * p.z + g 1 1 with hu
    have him : (g 0 0 + g 1 1).im = 0 := by rw [h1, ofReal_im]
    have hre : (g 0 0 + g 1 1).re = 2 * u.re := by rw [h1, ofReal_re]
    have hle : u.re ^ 2 ≤ 1 := by
      rw [normSq_apply] at h2
      nlinarith [mul_self_nonneg u.im]
    by_cases hlt : |(g 0 0 + g 1 1).re| < 2
    · exact Or.inr (Or.inr ⟨him, hlt⟩)
    · have hsq : u.re ^ 2 = 1 := by
        rw [hre, abs_lt, not_and_or] at hlt
        rcases hlt with h | h <;> nlinarith
      have hcases : u.re = 1 ∨ u.re = -1 := by
        have : (u.re - 1) * (u.re + 1) = 0 := by linear_combination hsq
        rcases mul_eq_zero.mp this with h | h
        · left; linarith
        · right; linarith
      rcases hcases with h | h
      · left
        refine eq_one_of_smul_eq_self_of_trace g p hp ?_
        rw [h1, h]
        push_cast
        ring
      · right; left
        have hneg : -g = 1 := by
          refine eq_one_of_smul_eq_self_of_trace (-g) p (by rw [sl_neg_smul, hp]) ?_
          simp only [SpecialLinearGroup.coe_neg, Matrix.neg_apply]
          rw [← neg_add, h1, h]
          push_cast
          ring
        exact neg_eq_iff_eq_neg.mp hneg
  · rintro (rfl | rfl | ⟨him, hre⟩)
    · exact ⟨basePoint, one_smul _ _⟩
    · exact ⟨basePoint, by rw [sl_neg_smul, one_smul]⟩
    · exact exists_smul_eq_self_of_trace g him hre

end UpperHalfSpace

open UpperHalfSpace

/-- The isometry attached to a matrix acts by the Poincaré extension. -/
theorem moebius_apply (g : SpecialLinearGroup (Fin 2) ℂ) (p : UpperHalfSpace) :
    moebius g p = g • p := rfl

/-- A matrix of `SL(2, ℂ)` acts trivially on the upper half-space exactly when it is the
identity or its negative. -/
theorem moebius_eq_one_iff (g : SpecialLinearGroup (Fin 2) ℂ) :
    moebius g = 1 ↔ g = 1 ∨ g = -1 := by
  constructor
  · intro h
    have hfix : ∀ p : UpperHalfSpace, g • p = p := fun p => by
      exact congrArg (fun f : UpperHalfSpace ≃ᵢ UpperHalfSpace => f p) h
    have hdet := HalfSpaceAux.det_entries g
    -- the points (0, 1), (0, 2), (1, 1)
    have h1 := hfix basePoint
    have h2 := hfix (UpperHalfSpace.mk 0 2 two_pos)
    have h3 := hfix (UpperHalfSpace.mk 1 1 one_pos)
    have t1 := congrArg UpperHalfSpace.t h1
    have t2 := congrArg UpperHalfSpace.t h2
    rw [smul_t] at t1 t2
    have d1 : denom g basePoint = 1 := by
      have hp := denom_pos g basePoint
      rw [basePoint_t] at t1
      field_simp at t1
      linarith
    have d2 : denom g (UpperHalfSpace.mk 0 2 two_pos) = 1 := by
      have hp := denom_pos g (UpperHalfSpace.mk 0 2 two_pos)
      rw [mk_t] at t2
      field_simp at t2
      linarith
    simp only [denom, basePoint_z, basePoint_t, mk_z, mk_t, mul_zero, zero_add] at d1 d2
    have hc0 : normSq (g 1 0) = 0 := by nlinarith [normSq_nonneg (g 1 0)]
    have hc : g 1 0 = 0 := normSq_eq_zero.mp hc0
    have hd1 : normSq (g 1 1) = 1 := by rw [hc0] at d1; linarith
    have hd0 : g 1 1 ≠ 0 := by
      intro h0
      rw [h0] at hd1
      simp at hd1
    have z1 := congrArg UpperHalfSpace.z h1
    rw [smul_z] at z1
    simp only [denom, basePoint_z, basePoint_t, mul_zero, zero_add, hc, map_zero, add_zero,
      mul_one, one_pow, hd1, ofReal_one, div_one] at z1
    have hb : g 0 1 = 0 := by
      rcases mul_eq_zero.mp z1 with h | h
      · exact h
      · exact absurd ((map_eq_zero (starRingEnd ℂ)).mp h) hd0
    have had : g 0 0 * g 1 1 = 1 := by rw [hb] at hdet; linear_combination hdet
    have z3 := congrArg UpperHalfSpace.z h3
    rw [smul_z] at z3
    simp only [denom, mk_z, mk_t, hc, hb, zero_add, add_zero, mul_one, map_zero,
      mul_zero, one_pow, hd1, ofReal_one, div_one] at z3
    -- z3 : g 0 0 * conj (g 1 1) = 1
    have hdd : (starRingEnd ℂ) (g 1 1) = g 1 1 := by
      have ha0 : g 0 0 ≠ 0 := by
        intro h0
        rw [h0] at had
        simp at had
      have : g 0 0 * ((starRingEnd ℂ) (g 1 1) - g 1 1) = 0 := by linear_combination z3 - had
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h ha0
      · linear_combination h
    have hsq : g 1 1 * g 1 1 = 1 := by
      have := Complex.mul_conj (g 1 1)
      rw [hdd, hd1] at this
      simpa using this
    have hcases : g 1 1 = 1 ∨ g 1 1 = -1 := by
      have : (g 1 1 - 1) * (g 1 1 + 1) = 0 := by linear_combination hsq
      rcases mul_eq_zero.mp this with h | h
      · left; linear_combination h
      · right; linear_combination h
    rcases hcases with hd | hd
    · left
      have ha : g 0 0 = 1 := by rw [hd] at had; simpa using had
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
    · right
      have ha : g 0 0 = -1 := by rw [hd] at had; linear_combination -had
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
  · rintro (rfl | rfl)
    · exact map_one moebius
    · ext p
      show (-1 : SpecialLinearGroup (Fin 2) ℂ) • p = p
      rw [sl_neg_smul, one_smul]

/-! ### Discrete subgroups -/

open Metric Set

/-- **Free actions and elliptic elements.** Let `G` be a subgroup of `SL(2, ℂ)`. Only the identity
of the group of isometries of the upper half-space defined by `G` has a fixed point if and only
if `G` has no elliptic element, that is, no element whose trace is a real number of absolute
value less than `2`. -/
theorem forall_fixed_eq_one_iff_forall_not_elliptic (G : Subgroup (SpecialLinearGroup (Fin 2) ℂ)) :
    (∀ g ∈ G.map moebius, ∀ p : UpperHalfSpace, g p = p → g = 1) ↔
      ∀ g ∈ G, ¬ ((g 0 0 + g 1 1).im = 0 ∧ |(g 0 0 + g 1 1).re| < 2) := by
  constructor
  · rintro h g hg ⟨him, hre⟩
    obtain ⟨p, hp⟩ := exists_smul_eq_self_of_trace g him hre
    have h1 : moebius g = 1 := h (moebius g) (Subgroup.mem_map_of_mem moebius hg) p hp
    rcases (moebius_eq_one_iff g).mp h1 with rfl | rfl
    · simp at hre
      norm_num at hre
    · simp at hre
      norm_num at hre
  · rintro h _ ⟨g, hg, rfl⟩ p hp
    rcases (exists_smul_eq_self_iff g).mp ⟨p, hp⟩ with h1 | h1 | h1
    · exact (moebius_eq_one_iff g).mpr (Or.inl h1)
    · exact (moebius_eq_one_iff g).mpr (Or.inr h1)
    · exact absurd h1 (h g hg)

/-- The matrices of `SL(2, ℂ)` whose entries have squared absolute values of sum at most `C` form
a compact set. -/
theorem isCompact_setOf_normSq_entries_le (C : ℝ) :
    IsCompact {g : SpecialLinearGroup (Fin 2) ℂ |
      normSq (g 0 0) + normSq (g 0 1) + normSq (g 1 0) + normSq (g 1 1) ≤ C} := by
  set K : Set (Matrix (Fin 2) (Fin 2) ℂ) :=
    {M | normSq (M 0 0) + normSq (M 0 1) + normSq (M 1 0) + normSq (M 1 1) ≤ C} with hK
  have hcont : ∀ i j : Fin 2, Continuous fun M : Matrix (Fin 2) (Fin 2) ℂ => normSq (M i j) :=
    fun i j => Complex.continuous_normSq.comp (continuous_id.matrix_elem i j)
  have hclosed : IsClosed K :=
    isClosed_le ((((hcont 0 0).add (hcont 0 1)).add (hcont 1 0)).add (hcont 1 1)) continuous_const
  have hbox : IsCompact (Set.pi univ fun _ : Fin 2 => Set.pi univ fun _ : Fin 2 =>
      closedBall (0 : ℂ) (Real.sqrt C)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hsub : K ⊆ (Set.pi univ fun _ : Fin 2 => Set.pi univ fun _ : Fin 2 =>
      closedBall (0 : ℂ) (Real.sqrt C)) := by
    intro M hM i _ j _
    rw [mem_closedBall_zero_iff]
    have h4 : normSq (M i j) ≤ C := by
      have hM' : normSq (M 0 0) + normSq (M 0 1) + normSq (M 1 0) + normSq (M 1 1) ≤ C := hM
      have h00 := normSq_nonneg (M 0 0)
      have h01 := normSq_nonneg (M 0 1)
      have h10 := normSq_nonneg (M 1 0)
      have h11 := normSq_nonneg (M 1 1)
      fin_cases i <;> fin_cases j <;> simp <;> linarith
    rw [Complex.norm_def]
    exact Real.sqrt_le_sqrt h4
  have hKc : IsCompact K := hbox.of_isClosed_subset hclosed hsub
  exact SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage hKc

/-- If a matrix `g` of `SL(2, ℂ)` moves some point of the closed ball of centre `c` and radius
`r` to a point of the same ball, then the squared absolute values of its entries have sum at
most `2 cosh (2 d + 2 r)`, where `d` is the distance from `c` to the point `(0, 1)`. -/
theorem normSq_entries_le_of_inter (g : SpecialLinearGroup (Fin 2) ℂ) (c : UpperHalfSpace) (r : ℝ)
    (h : (moebius g '' closedBall c r ∩ closedBall c r).Nonempty) :
    normSq (g 0 0) + normSq (g 0 1) + normSq (g 1 0) + normSq (g 1 1) ≤
      2 * Real.cosh (2 * dist basePoint c + 2 * r) := by
  obtain ⟨_, ⟨x, hx, rfl⟩, hy⟩ := h
  rw [mem_closedBall] at hx hy
  have hy' : dist (g • x) c ≤ r := hy
  have h2 : dist c (g • c) ≤ 2 * r := by
    calc dist c (g • c) ≤ dist c (g • x) + dist (g • x) (g • c) := dist_triangle _ _ _
      _ = dist (g • x) c + dist x c := by rw [dist_smul, dist_comm c (g • x)]
      _ ≤ 2 * r := by linarith
  have h1 : dist basePoint (g • basePoint) ≤ 2 * dist basePoint c + 2 * r := by
    calc dist basePoint (g • basePoint)
        ≤ dist basePoint c + dist c (g • c) + dist (g • c) (g • basePoint) :=
          dist_triangle4 _ _ _ _
      _ = dist basePoint c + dist c (g • c) + dist basePoint c := by
          rw [dist_smul, dist_comm c basePoint]
      _ ≤ 2 * dist basePoint c + 2 * r := by linarith
  rw [normSq_entries_eq]
  have h0 : 0 ≤ dist basePoint (g • basePoint) := dist_nonneg
  have h3 : |dist basePoint (g • basePoint)| ≤ |2 * dist basePoint c + 2 * r| := by
    rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans h1)]
    exact h1
  have := Real.cosh_le_cosh.mpr h3
  linarith

/-- **Discreteness and proper discontinuity.** A subgroup `G` of `SL(2, ℂ)` is discrete if and
only if every closed ball of the upper half-space meets only finitely many of its images under
the isometries defined by the elements of `G`. -/
theorem discreteTopology_iff_finite_closedBall_inter
    (G : Subgroup (SpecialLinearGroup (Fin 2) ℂ)) :
    DiscreteTopology G ↔ ∀ (c : UpperHalfSpace) (r : ℝ),
      {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
        g ∈ G.map moebius ∧ (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite := by
  constructor
  · intro hG c r
    have hK := isCompact_setOf_normSq_entries_le (2 * Real.cosh (2 * dist basePoint c + 2 * r))
    have hGcl : IsClosed (G : Set (SpecialLinearGroup (Fin 2) ℂ)) := Subgroup.isClosed_of_discrete
    have hfin := (hK.inter_left hGcl).finite
      ((SetLike.isDiscrete_iff_discreteTopology.mpr hG).mono inter_subset_left)
    refine (hfin.image moebius).subset ?_
    rintro _ ⟨⟨g, hg, rfl⟩, hne⟩
    exact ⟨g, ⟨hg, normSq_entries_le_of_inter g c r hne⟩, rfl⟩
  · intro h
    have hF := h basePoint 1
    set U : Set (SpecialLinearGroup (Fin 2) ℂ) :=
      {g | normSq (g 0 0) + normSq (g 0 1) + normSq (g 1 0) + normSq (g 1 1) < 2 * Real.cosh 1}
      with hU
    have hUo : IsOpen U := by
      have hc : ∀ i j : Fin 2, Continuous fun g : SpecialLinearGroup (Fin 2) ℂ => normSq (g i j) :=
        fun i j => Complex.continuous_normSq.comp
          ((continuous_id.matrix_elem i j).comp continuous_subtype_val)
      exact isOpen_lt ((((hc 0 0).add (hc 0 1)).add (hc 1 0)).add (hc 1 1)) continuous_const
    have h1U : (1 : SpecialLinearGroup (Fin 2) ℂ) ∈ U := by
      have := Real.one_lt_cosh.mpr (one_ne_zero : (1 : ℝ) ≠ 0)
      simp only [hU, mem_ofPred_eq, SpecialLinearGroup.coe_one, Matrix.one_apply_eq, map_one]
      simp
      linarith
    -- the elements of `G` in `U` are finite in number
    have hVfin : ((G : Set (SpecialLinearGroup (Fin 2) ℂ)) ∩ U).Finite := by
      have hsub : ((G : Set (SpecialLinearGroup (Fin 2) ℂ)) ∩ U) ⊆
          ⋃ φ ∈ {g : UpperHalfSpace ≃ᵢ UpperHalfSpace | g ∈ G.map moebius ∧
            (g '' closedBall basePoint 1 ∩ closedBall basePoint 1).Nonempty},
            {g : SpecialLinearGroup (Fin 2) ℂ | moebius g = φ} := by
        rintro g ⟨hg, hgU⟩
        refine mem_biUnion (x := moebius g) ⟨Subgroup.mem_map_of_mem moebius hg, ?_⟩ rfl
        refine ⟨g • basePoint, ⟨basePoint, mem_closedBall_self zero_le_one, rfl⟩, ?_⟩
        have hgU' : normSq (g 0 0) + normSq (g 0 1) + normSq (g 1 0) + normSq (g 1 1) <
            2 * Real.cosh 1 := hgU
        rw [normSq_entries_eq] at hgU'
        have hlt : Real.cosh (dist basePoint (g • basePoint)) < Real.cosh 1 := by linarith
        have := Real.cosh_lt_cosh.mp hlt
        rw [abs_of_nonneg dist_nonneg, abs_one] at this
        rw [mem_closedBall, dist_comm]
        exact this.le
      refine (Set.Finite.biUnion hF fun φ _ => ?_).subset hsub
      by_cases hne : ∃ g0, moebius g0 = φ
      · obtain ⟨g0, rfl⟩ := hne
        refine ((Set.finite_singleton (-g0)).insert g0).subset ?_
        intro g hg
        have hg' : moebius g = moebius g0 := hg
        have h1 : moebius (g * g0⁻¹) = 1 := by rw [map_mul, map_inv, hg', mul_inv_cancel]
        rcases (moebius_eq_one_iff _).mp h1 with h2 | h2
        · exact Or.inl (mul_inv_eq_one.mp h2)
        · refine Or.inr ?_
          have h3 : g = -1 * g0 := by rw [← h2, inv_mul_cancel_right]
          rw [h3, mem_singleton_iff, neg_mul, one_mul]
      · exact Set.finite_empty.subset fun g hg => hne ⟨g, hg⟩
    refine discreteTopology_iff_isOpen_singleton_one.mpr ?_
    set W : Set G := Subtype.val ⁻¹' U with hW
    have hWo : IsOpen W := hUo.preimage continuous_subtype_val
    have hWf : W.Finite := by
      refine (hVfin.preimage Subtype.val_injective.injOn).subset ?_
      intro g hg
      exact ⟨g.2, hg⟩
    have h1W : (1 : G) ∈ W := h1U
    rw [← sdiff_sdiff_cancel_left (singleton_subset_iff.mpr h1W)]
    exact hWo.sdiff (hWf.subset sdiff_subset).isClosed

end Hyperbolic
