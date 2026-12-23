/-
The readings of a point of the surface of genus two in the two planes without two points.
-/
import Canon.Lemmas.FloerLinks.Greene.Fibre.Curves

/-!
# The two readings of a point of the surface

Both sides of the splitting of the sphere map to the plane without `0` and `1`.  At the image of a
point `q` of the standard surface of genus two the imaginary part of the reading of the first side
has the sign of the height `q₂` and that of the second side the sign of `q₁`.  Where both vanish,
at the six points `±1`, `±1/3`, `±2/3` of the real axis, the readings are real, and their
intervals are computed.

## Main results

* `FloerLinks.Greene.Fibre.exteriorMap_mem_inter`: the surface goes onto both sides.
* `FloerLinks.Greene.Fibre.exists_im_innerMap`, `exists_im_outerMap`: the signs.
* `FloerLinks.Greene.Fibre.innerMap_crossing`, `outerMap_crossing`: the six real values.
-/

open Set Surface.PointPush Manifold3 Manifold3.TunnelOne
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerLinks.Greene.Fibre

attribute [local instance] Knot.SphereTunnel.fact_finrank

open Knot.SphereTunnel (S3)

/-- The surface goes onto both sides. -/
theorem exteriorMap_mem_inter {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ Surface.standard 2) :
    exteriorMap q ∈ sideOne ∧ exteriorMap q ∈ sideTwo := by
  obtain ⟨h2, h1⟩ := exteriorMap_mem_sides (smoothHandlebody_subset_exteriorDomain (le_of_eq hq))
  exact ⟨h1.2 (((Surface.isRegularLevelSet_standard 2).mem_iff q).1 hq).ge, h2.2 (le_of_eq hq)⟩

/-- The coordinates of the image of a point of the domain. -/
theorem exteriorMap_coords {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ exteriorDomain) :
    ∃ N m a : ℝ, 0 < N ∧ 0 < m ∧ 0 < a ∧
      m ^ 2 * Complex.normSq (moebius shift (planePart q)) = N ^ 2 ∧
      (exteriorMap q).1 0 = a * q 2 ∧
      (exteriorMap q).1 1 =
        N * ((9 * level (Complex.normSq (moebius shift (planePart q))) - 5) / 4) ∧
      (exteriorMap q).1 2 = m * (moebius shift (planePart q)).re ∧
      (exteriorMap q).1 3 = m * (moebius shift (planePart q)).im := by
  have hw : planePart q ∈ planeDomain := hq
  obtain ⟨-, hv, hd⟩ := id hw
  set v := moebius shift (planePart q) with hv'
  set p := exteriorParam tunnelFactor q with hp
  have hL : 0 < level (Complex.normSq v) := level_pos hv hd
  have hP : planePart p = radial v := by rw [hp, exteriorParam, planePart_spacePoint]
  have hax : CliffordSplitting.axisDist p = level (Complex.normSq v) := by
    rw [axisDist_eq, hP, normSq_radial hv hd]
  have hS := Real.sqrt_pos.2 (scaleSq_pos exists_tunnelFactor.choose_spec.2.1 hw)
  set N := ‖CliffordSplitting.lift p‖⁻¹ with hN'
  have hN : 0 < N := inv_pos.2 (norm_pos_iff.2 (CliffordSplitting.lift_ne_zero p))
  set ρ := √(level (Complex.normSq v) / Complex.normSq v) with hρ'
  have hρ : 0 < ρ := Real.sqrt_pos.2 (div_pos hL hv)
  have hp0 : p 0 = ρ * v.re := by
    rw [← (planePart_re_im p).1, hP, radial]
    simp [ρ]
  have hp1 : p 1 = ρ * v.im := by
    rw [← (planePart_re_im p).2, hP, radial]
    simp [ρ]
  have hp2 : p 2 = q 2 * √(scaleSq tunnelFactor (planePart q)) := by
    rw [hp, exteriorParam, spacePoint_two]
  refine ⟨N, N * ρ / √(level (Complex.normSq v)),
    N * (9 / 4 * √(scaleSq tunnelFactor (planePart q))), hN, by positivity, by positivity, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [div_pow, mul_pow, Real.sq_sqrt hL.le, hρ', Real.sq_sqrt (div_pos hL hv).le]
    field_simp
  all_goals
    show reorder (N • CliffordSplitting.lift p) _ = _
    simp only [(reorder_apply _).1, (reorder_apply _).2.1, (reorder_apply _).2.2.1,
      (reorder_apply _).2.2.2, PiLp.smul_apply, smul_eq_mul]
    simp [CliffordSplitting.lift, hax, hp0, hp1, hp2]
    try ring

/-- The Möbius transformation keeps the side of the real line. -/
theorem exists_im_moebius {μ : ℝ} (hμ : μ ^ 2 < 1) {w : ℂ} (hw : 1 + (μ : ℂ) * w ≠ 0) :
    ∃ κ : ℝ, 0 < κ ∧ (moebius μ w).im = κ * w.im := by
  refine ⟨(1 - μ ^ 2) / Complex.normSq (1 + (μ : ℂ) * w),
    div_pos (by linarith) (Complex.normSq_pos.2 hw), ?_⟩
  rw [moebius, Complex.div_im, div_mul_eq_mul_div, ← sub_div]
  congr 1
  simp
  ring

/-- **The reading of the second side has the sign of `q₁`.** -/
theorem exists_im_outerMap {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ exteriorDomain)
    (h : exteriorMap q ∈ sideTwo) :
    ∃ κ : ℝ, 0 < κ ∧ (outerMap ⟨exteriorMap q, h⟩ : ℂ).im = κ * q 1 := by
  obtain ⟨N, m, a, hN, hm, -, hn, -, -, h2, h3⟩ := exteriorMap_coords hq
  obtain ⟨κ, hκ, hκ'⟩ := exists_im_moebius
    (show shift ^ 2 < 1 by nlinarith [shift_bounds.1, shift_bounds.2]) hq.1
  set y := exteriorMap q with hy
  have hR : 0 < y.1 2 ^ 2 + y.1 3 ^ 2 := by linarith [(sideTwo_bounds h).1]
  have hk : 0 < (1 + y.1 1 * side) / √(y.1 2 ^ 2 + y.1 3 ^ 2) := by
    refine div_pos ?_ (Real.sqrt_pos.2 hR)
    have hsum := EuclideanSpace.real_norm_sq_eq y.1
    rw [norm_eq_of_mem_sphere, Fin.sum_univ_four] at hsum
    obtain ⟨hs, -, -⟩ := side_spec
    nlinarith [sq_nonneg (y.1 1 + side), sq_nonneg (y.1 0)]
  refine ⟨_, mul_pos (mul_pos hk hm) hκ, ?_⟩
  show (outerValue y).im = _
  rw [outerValue, Complex.im_ofReal_mul]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
    Complex.I_im, zero_mul, mul_one, zero_add, add_zero]
  rw [h3, hκ', (planePart_re_im q).2]
  ring

/-- **The reading of the first side has the sign of the height.** -/
theorem exists_im_innerMap {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ exteriorDomain)
    (h : exteriorMap q ∈ sideOne) :
    ∃ κ : ℝ, 0 < κ ∧ (innerMap ⟨exteriorMap q, h⟩ : ℂ).im = κ * q 2 := by
  obtain ⟨N, m, a, -, -, ha, -, h0, -, -, -⟩ := exteriorMap_coords hq
  set y := exteriorMap q with hy
  have hne : innerPoint (innerArg y) ≠ 0 := fun e =>
    (mem_twicePuncturedPlane.1 (innerMap_mem h)).1 (inv_eq_zero.2 e)
  refine ⟨stretch ‖innerArg y‖ * a / Complex.normSq (innerPoint (innerArg y)),
    div_pos (mul_pos (lt_of_lt_of_le one_pos (stretch_spec _).1) ha) (Complex.normSq_pos.2 hne),
    ?_⟩
  show ((innerPoint (innerArg y))⁻¹).im = _
  rw [Complex.inv_im, div_mul_eq_mul_div]
  congr 1
  rw [innerPoint, innerArg]
  simp [h0]
  ring

/-- A real point of the plane with its height zero. -/
theorem exteriorMap_real {x v : ℝ} (hx : !₂[x, 0, 0] ∈ exteriorDomain)
    (hv : moebiusReal shift x = v) :
    ∃ N : ℝ, 0 < N ∧ N ^ 2 * (1 + ((9 * level (v ^ 2) - 5) / 4) ^ 2) = 1 ∧
      (exteriorMap !₂[x, 0, 0]).1 0 = 0 ∧
      (exteriorMap !₂[x, 0, 0]).1 1 = N * ((9 * level (v ^ 2) - 5) / 4) ∧
      (exteriorMap !₂[x, 0, 0]).1 3 = 0 ∧
      (0 < v → (exteriorMap !₂[x, 0, 0]).1 2 = N) ∧
      (v < 0 → (exteriorMap !₂[x, 0, 0]).1 2 = -N) := by
  obtain ⟨N, m, a, hN, hm, -, hn, h0, h1, h2, h3⟩ := exteriorMap_coords hx
  have hp : moebius shift (planePart !₂[x, 0, 0]) = (v : ℂ) := by
    rw [← hv, moebiusReal, moebius, show planePart !₂[x, 0, 0] = (x : ℂ) by
      apply Complex.ext <;> simp [planePart]]
    push_cast
    rfl
  rw [hp, Complex.normSq_ofReal, ← sq] at hn h1
  rw [hp, Complex.ofReal_re] at h2
  rw [hp, Complex.ofReal_im, mul_zero] at h3
  rw [show (!₂[x, 0, 0] : EuclideanSpace ℝ (Fin 3)) 2 = 0 from rfl, mul_zero] at h0
  have hsum := EuclideanSpace.real_norm_sq_eq (exteriorMap !₂[x, 0, 0]).1
  rw [norm_eq_of_mem_sphere, Fin.sum_univ_four, h0, h1, h2, h3] at hsum
  refine ⟨N, hN, by linear_combination -hsum - hn, h0, h1, h3, fun hv0 => ?_, fun hv0 => ?_⟩
  · rw [h2]
    exact (sq_eq_sq₀ (mul_nonneg hm.le hv0.le) hN.le).1 (by rw [mul_pow, hn])
  · rw [h2]
    have := (sq_eq_sq₀ (neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hm.le hv0.le)) hN.le).1
      (by rw [neg_sq, mul_pow, hn])
    linarith

/-- The real values of the two readings, from the level `l` of the real point. -/
theorem readings_real {x v l : ℝ} (hx : !₂[x, 0, 0] ∈ exteriorDomain)
    (hv : moebiusReal shift x = v) (hl : (9 * level (v ^ 2) - 5) / 4 = l)
    (h1 : exteriorMap !₂[x, 0, 0] ∈ sideOne) (h2 : exteriorMap !₂[x, 0, 0] ∈ sideTwo) :
    ∃ c : ℝ, c ^ 2 * (1 + l ^ 2) = l ^ 2 ∧ (0 < l → 0 < c) ∧ (l < 0 → c < 0) ∧
      (innerMap ⟨_, h1⟩ : ℂ) = (((1 / 2 - stretch |c| * c)⁻¹ : ℝ) : ℂ) ∧
      (0 < v → (outerMap ⟨_, h2⟩ : ℂ) = ((1 + c * side : ℝ) : ℂ)) ∧
      (v < 0 → (outerMap ⟨_, h2⟩ : ℂ) = ((-(1 + c * side) : ℝ) : ℂ)) := by
  obtain ⟨N, hN, hn, e0, e1, e3, ep, en⟩ := exteriorMap_real hx hv
  rw [hl] at hn e1
  set y := exteriorMap !₂[x, 0, 0] with hy
  refine ⟨N * l, by linear_combination l ^ 2 * hn, fun h => mul_pos hN h,
    fun h => mul_neg_of_pos_of_neg hN h, ?_, fun hv0 => ?_, fun hv0 => ?_⟩
  · have e : innerArg y = ((-(N * l) : ℝ) : ℂ) := by
      rw [innerArg, e0, e1]
      push_cast
      ring
    show (innerPoint (innerArg y))⁻¹ = _
    rw [innerPoint, e, Complex.norm_real, Real.norm_eq_abs, abs_neg]
    push_cast
    ring
  · show outerValue y = _
    rw [outerValue, e1, ep hv0, e3, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hN.le]
    push_cast
    have : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hN.ne'
    field_simp
    ring
  · show outerValue y = _
    rw [outerValue, e1, en hv0, e3, zero_pow two_ne_zero, add_zero, neg_sq, Real.sqrt_sq hN.le]
    push_cast
    have : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hN.ne'
    field_simp
    ring

/-- The level at the six crossings. -/
theorem crossing_levels :
    (9 * level (1 : ℝ) - 5) / 4 = 1 ∧ (9 * level (innerRadius ^ 2) - 5) / 4 = -1 ∧
      (-1 / 2 < (9 * level (lowEnd ^ 2) - 5) / 4 ∧ (9 * level (lowEnd ^ 2) - 5) / 4 < 0) ∧
      0 < (9 * level (highEnd ^ 2) - 5) / 4 ∧ (9 * level (highEnd ^ 2) - 5) / 4 < 1 / 2 := by
  obtain ⟨s1, s2⟩ := slope_bounds
  obtain ⟨c1, c2⟩ := holeCentre_bounds
  obtain ⟨l1, l2⟩ := lowEnd_bounds
  obtain ⟨u1, u2⟩ := highEnd_bounds
  obtain ⟨r1, r2⟩ := innerRadius_bounds
  have hd : ∀ s ≤ (1 : ℝ), 0 < denom s := fun s hs => denom_pos_of_le_one hs
  have hl : ∀ s ≤ (1 : ℝ), (9 * level s - 5) / 4 = (s - holeCentre ^ 2) / denom s := fun s hs => by
    have := (hd s hs).ne'
    unfold level
    field_simp
    unfold denom
    ring
  have hden : ∀ s ≤ (1 : ℝ), 34 / 100 ≤ denom s := fun s hs => by
    unfold denom offset
    nlinarith
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · have h := (level_factors (hd 1 le_rfl).ne').1
    rw [sub_self, mul_zero, zero_div] at h
    linarith
  · have h := (level_factors (hd (innerRadius ^ 2) (by nlinarith)).ne').2
    rw [sub_self, mul_zero, zero_div] at h
    linarith
  · rw [hl _ (by nlinarith), lt_div_iff₀ (hd _ (by nlinarith))]
    nlinarith [hden (lowEnd ^ 2) (by nlinarith)]
  · rw [hl _ (by nlinarith)]
    exact div_neg_of_neg_of_pos (by nlinarith) (hd _ (by nlinarith))
  · rw [hl _ (by nlinarith)]
    exact div_pos (by nlinarith) (hd _ (by nlinarith))
  · rw [hl _ (by nlinarith), div_lt_iff₀ (hd _ (by nlinarith))]
    nlinarith [hden (highEnd ^ 2) (by nlinarith)]

/-- The real Moebius shift fixes `1` and `-1`. -/
theorem moebiusReal_ends : moebiusReal shift 1 = 1 ∧ moebiusReal shift (-1) = -1 := by
  obtain ⟨h1, h2⟩ := shift_bounds
  constructor <;> rw [moebiusReal, div_eq_iff (by linarith)] <;> ring

/-- The six real points are on the surface. -/
theorem crossing_mem (x : ℝ)
    (h : x = 1 ∨ x = -1 ∨ x = 1 / 3 ∨ x = -1 / 3 ∨ x = 2 / 3 ∨ x = -2 / 3) :
    !₂[x, 0, 0] ∈ Surface.standard 2 := by
  show (0 : ℝ) ^ 2 = Surface.StandardModel.profile 2 x 0
  rw [profile_two_apply]
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- At level one the height over the middle torus is `1/√2`. -/
theorem side_of_sq {c l : ℝ} (hc : c ^ 2 * (1 + l ^ 2) = l ^ 2) :
    (l = 1 → 0 < c → c = side) ∧ (l = -1 → c < 0 → c = -side) ∧
      (-1 / 2 < l → l < 1 / 2 → |c| < 1 / 2) := by
  obtain ⟨hs, hlo, -⟩ := side_spec
  refine ⟨fun hl h => ?_, fun hl h => ?_, fun h h' => ?_⟩
  · subst hl
    exact (sq_eq_sq₀ h.le (by linarith)).1 (by linarith)
  · subst hl
    have := (sq_eq_sq₀ (neg_nonneg.2 h.le) (show (0 : ℝ) ≤ side by linarith)).1 (by linarith)
    linarith
  · refine abs_lt_of_sq_lt_sq ?_ (by norm_num)
    nlinarith [sq_nonneg (c * l), mul_pos (sub_pos.2 h) (sub_pos.2 h')]

/-- **The real values of the first side**: negative at `±1`, in `(0, 1)` at the ends of the left
hole and past `1` at those of the right one. -/
theorem innerMap_crossing {x : ℝ} {q : EuclideanSpace ℝ (Fin 3)} (hq : q = !₂[x, 0, 0])
    (h : exteriorMap q ∈ sideOne) :
    ((x = 1 ∨ x = -1) → (innerMap ⟨_, h⟩ : ℂ).re < 0) ∧
      ((x = -1 / 3 ∨ x = -2 / 3) →
        0 < (innerMap ⟨_, h⟩ : ℂ).re ∧ (innerMap ⟨_, h⟩ : ℂ).re < 1) ∧
      ((x = 1 / 3 ∨ x = 2 / 3) → 1 < (innerMap ⟨_, h⟩ : ℂ).re) := by
  subst hq
  obtain ⟨e1, er, ⟨el, el'⟩, eh, eh'⟩ := crossing_levels
  obtain ⟨p1, m1⟩ := moebiusReal_ends
  obtain ⟨hs, hlo, hhi⟩ := side_spec
  obtain ⟨-, hst⟩ := stretch_spec side
  have key : ∀ v l : ℝ, moebiusReal shift x = v → (9 * level (v ^ 2) - 5) / 4 = l →
      (x = 1 ∨ x = -1 ∨ x = 1 / 3 ∨ x = -1 / 3 ∨ x = 2 / 3 ∨ x = -2 / 3) →
      (l = 1 → (innerMap ⟨_, h⟩ : ℂ).re < 0) ∧
        (l = -1 → 0 < (innerMap ⟨_, h⟩ : ℂ).re ∧ (innerMap ⟨_, h⟩ : ℂ).re < 1) ∧
        (-1 / 2 < l → l < 1 / 2 → 1 < (innerMap ⟨_, h⟩ : ℂ).re) := by
    intro v l hv hl hx
    have hS := crossing_mem x hx
    obtain ⟨c, hc, hp, hn, e, -, -⟩ := readings_real
      (smoothHandlebody_subset_exteriorDomain (le_of_eq hS)) hv hl h (exteriorMap_mem_inter hS).2
    obtain ⟨c1, c2, c3⟩ := side_of_sq hc
    rw [e, Complex.ofReal_re]
    refine ⟨fun hl1 => ?_, fun hl1 => ?_, fun ha hb => ?_⟩
    · rw [c1 hl1 (hp (by linarith)), abs_of_pos (by linarith), hst]
      norm_num
    · rw [c2 hl1 (hn (by linarith)), abs_neg, abs_of_pos (by linarith), mul_neg, hst]
      norm_num
    · have hc' := c3 ha hb
      rw [stretch, max_eq_left (by linarith), mul_zero, add_zero, one_mul]
      obtain ⟨d1, d2⟩ := abs_lt.1 hc'
      exact one_lt_inv₀ (by linarith) |>.2 (by linarith)
  refine ⟨fun hx => ?_, fun hx => ?_, fun hx => ?_⟩
  · rcases hx with rfl | rfl
    · exact (key 1 1 p1 (by simpa using e1) (by norm_num)).1 rfl
    · exact (key (-1) 1 m1 (by simpa using e1) (by norm_num)).1 rfl
  · rcases hx with rfl | rfl
    · exact (key innerRadius (-1) rfl er (by norm_num)).2.1 rfl
    · exact (key (-innerRadius) (-1) moebiusReal_left (by simpa using er) (by norm_num)).2.1 rfl
  · rcases hx with rfl | rfl
    · exact (key lowEnd _ rfl rfl (by norm_num)).2.2 el (by linarith)
    · exact (key highEnd _ rfl rfl (by norm_num)).2.2 (by linarith) eh'

/-- **The real values of the second side**: negative at `-1` and the far end of the left hole,
in `(0, 1)` at the near ends of the holes and past `1` at the far end of the right one and at
`1`. -/
theorem outerMap_crossing {x : ℝ} {q : EuclideanSpace ℝ (Fin 3)} (hq : q = !₂[x, 0, 0])
    (h : exteriorMap q ∈ sideTwo) :
    ((x = -1 ∨ x = -2 / 3) → (outerMap ⟨_, h⟩ : ℂ).re < 0) ∧
      ((x = -1 / 3 ∨ x = 1 / 3) →
        0 < (outerMap ⟨_, h⟩ : ℂ).re ∧ (outerMap ⟨_, h⟩ : ℂ).re < 1) ∧
      ((x = 1 ∨ x = 2 / 3) → 1 < (outerMap ⟨_, h⟩ : ℂ).re) := by
  subst hq
  obtain ⟨e1, er, ⟨el, el'⟩, eh, eh'⟩ := crossing_levels
  obtain ⟨p1, m1⟩ := moebiusReal_ends
  obtain ⟨hs, hlo, hhi⟩ := side_spec
  obtain ⟨r1, r2⟩ := innerRadius_bounds
  obtain ⟨l1, l2⟩ := lowEnd_bounds
  obtain ⟨u1, u2⟩ := highEnd_bounds
  have key : ∀ v l : ℝ, moebiusReal shift x = v → (9 * level (v ^ 2) - 5) / 4 = l →
      (x = 1 ∨ x = -1 ∨ x = 1 / 3 ∨ x = -1 / 3 ∨ x = 2 / 3 ∨ x = -2 / 3) →
      (v < 0 → (outerMap ⟨_, h⟩ : ℂ).re < 0) ∧
        (0 < v → l < 0 → 0 < (outerMap ⟨_, h⟩ : ℂ).re ∧ (outerMap ⟨_, h⟩ : ℂ).re < 1) ∧
        (0 < v → 0 < l → 1 < (outerMap ⟨_, h⟩ : ℂ).re) := by
    intro v l hv hl hx
    have hS := crossing_mem x hx
    obtain ⟨c, hc, hp, hn, -, ep, en⟩ := readings_real
      (smoothHandlebody_subset_exteriorDomain (le_of_eq hS)) hv hl (exteriorMap_mem_inter hS).1 h
    have hcb : -1 < c * side := by nlinarith [sq_nonneg (c + side), sq_nonneg l]
    refine ⟨fun hv0 => ?_, fun hv0 hl0 => ?_, fun hv0 hl0 => ?_⟩
    · rw [en hv0, Complex.ofReal_re]
      linarith
    · rw [ep hv0, Complex.ofReal_re]
      have := mul_neg_of_neg_of_pos (hn hl0) (show 0 < side by linarith)
      constructor <;> linarith
    · rw [ep hv0, Complex.ofReal_re]
      linarith [mul_pos (hp hl0) (show 0 < side by linarith)]
  refine ⟨fun hx => ?_, fun hx => ?_, fun hx => ?_⟩
  · rcases hx with rfl | rfl
    · exact (key _ _ m1 rfl (by norm_num)).1 (by norm_num)
    · exact (key _ _ moebiusReal_left rfl (by norm_num)).1 (by linarith)
  · rcases hx with rfl | rfl
    · exact (key innerRadius (-1) rfl er (by norm_num)).2.1 (by linarith) (by norm_num)
    · exact (key lowEnd _ rfl rfl (by norm_num)).2.1 (by linarith) el'
  · rcases hx with rfl | rfl
    · exact (key 1 1 p1 (by simpa using e1) (by norm_num)).2.2 one_pos one_pos
    · exact (key highEnd _ rfl rfl (by norm_num)).2.2 (by linarith) eh

end FloerLinks.Greene.Fibre

end
