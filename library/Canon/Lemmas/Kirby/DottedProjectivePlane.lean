/-
The unknot with framing `±1` and no dot presents the complex projective plane.
-/
import Canon.Lemmas.Kirby.DottedBasic
import Canon.Lemmas.Kirby.DottedSphere
import Canon.Lemmas.Kirby.ProjectivePlane
import Canon.Lemmas.Kirby.UnknotTrace
import Canon.Lemmas.Knot.SphereLinkingNumber
import Canon.Lemmas.Knot.SphereTube
import Canon.Lemmas.Surgery.UnknotSurgery

/-!
# The unknot with framing `±1` presents the projective plane

In homogeneous coordinates `[x₀ : x₁ : x₂]` the projective plane is the union of three pieces: the
ball `|x₁|² + |x₂|² ≤ |x₀|²`, the handle `|x₀|² ≤ |x₁|² + |x₂|²`, `|x₂| ≤ |x₁|`, and the rest
`|x₀|² ≤ |x₁|² + |x₂|²`, `|x₁| ≤ |x₂|`.  In the coordinates `(z, w)` of the ball the handle is
attached along the neighbourhood `|w| ≤ |z|` of the circle `w = 0` by
`(a, b) ↦ (a, a b) / √(1 + |b|²)`, the tube with framing `1`.  The rest is a 4-ball, which the flow
`x₂ ↦ eᵗ x₂` carries inwards.  With `w` replaced by its conjugate the framing becomes `-1` and
the orientation is reversed.

* `Kirby.isDottedPresentation_projectivePlane`: the round unknot with framing `1` and no dot
  presents the projective plane with its complex orientation.
* `Kirby.isDottedPresentation_projectivePlane_neg`: with framing `-1` it presents the projective
  plane with the opposite orientation.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Metric Set

noncomputable section

namespace Kirby.DottedProjectivePlane

open ProjectivePlane

/-- The identity of `ℂ` for `true` and the conjugation for `false`. -/
def cj (s : Bool) : ℂ ≃L[ℝ] ℂ :=
  if s then ContinuousLinearEquiv.refl ℝ ℂ else Complex.conjCLE

/-- The twist of the tube: `1` or `-1`. -/
def sgn (s : Bool) : ℤ :=
  if s then 1 else -1

/-- The map is an involution. -/
theorem cj_cj (s : Bool) (z : ℂ) : cj s (cj s z) = z := by
  cases s <;> simp [cj]

/-- The map keeps the modulus. -/
theorem norm_cj (s : Bool) (z : ℂ) : ‖cj s z‖ = ‖z‖ := by
  cases s <;> simp [cj]

/-- The map is multiplicative. -/
theorem cj_mul (s : Bool) (z w : ℂ) : cj s (z * w) = cj s z * cj s w := by
  cases s <;> simp [cj]

/-- The map commutes with real scalars. -/
theorem cj_ofReal (s : Bool) (r : ℝ) : cj s (r : ℂ) = r := by
  cases s <;> simp [cj]

/-- The map commutes with inverses of real scalars. -/
theorem cj_inv_ofReal (s : Bool) (r : ℝ) : cj s ((r : ℂ)⁻¹) = (r : ℂ)⁻¹ := by
  rw [← Complex.ofReal_inv, cj_ofReal]

/-- The affine vector of the first chart. -/
theorem vec_zero (q : ℂ × ℂ) : vec 0 q = ![1, q.1, q.2] := by
  funext k; fin_cases k <;> rfl

/-- The affine vector of the second chart. -/
theorem vec_one (q : ℂ × ℂ) : vec 1 q = ![q.1, 1, q.2] := by
  funext k; fin_cases k <;> rfl

/-- The affine vector of the third chart. -/
theorem vec_two (q : ℂ × ℂ) : vec 2 q = ![q.1, q.2, 1] := by
  funext k; fin_cases k <;> rfl

/-- The affine parametrisations are injective. -/
theorem chartInv_injective (i : Fin 3) : Function.Injective (chartInv i) :=
  Function.LeftInverse.injective (chartFun_chartInv i)

/-- Equal affine points have proportional affine vectors. -/
theorem exists_smul_vec_eq {i j : Fin 3} {q q' : ℂ × ℂ}
    (h : chartInv i (toR4 q) = chartInv j (toR4 q')) : ∃ a : ℂ, a • vec j q' = vec i q := by
  obtain ⟨a, ha⟩ := mk_eq_mk_iff.1 h
  refine ⟨a, ?_⟩
  simpa using ha

/-- Affine points with proportional affine vectors are equal. -/
theorem chartInv_eq_of_smul {i j : Fin 3} {q q' : ℂ × ℂ} (a : ℂ) (h : a • vec j q' = vec i q) :
    chartInv i (toR4 q) = chartInv j (toR4 q') :=
  mk_eq_mk_iff.2 ⟨a, by simpa using h⟩

/-! ### The ball and the handle -/

/-- The reflection `(z, w) ↦ (z, cj w)` of `ℝ⁴`. -/
def reflect (s : Bool) : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  toR4.symm.trans (((ContinuousLinearEquiv.refl ℝ ℂ).prodCongr (cj s)).trans toR4)

/-- The map of the ball, `(z, w) ↦ [1 : z : cj w]`. -/
def ballMap (s : Bool) (x : EuclideanSpace ℝ (Fin 4)) : ProjectivePlane :=
  chartInv 0 (reflect s x)

/-- The map of the ball in complex coordinates. -/
theorem ballMap_toR4 (s : Bool) (q : ℂ × ℂ) :
    ballMap s (toR4 q) = chartInv 0 (toR4 (q.1, cj s q.2)) := by
  simp [ballMap, reflect, ContinuousLinearEquiv.prodCongr_apply]

/-- The map of the ball is injective. -/
theorem ballMap_injective (s : Bool) : Function.Injective (ballMap s) :=
  (chartInv_injective 0).comp (reflect s).injective

/-- The coordinates `(a, b) ↦ (√(1 + |b|²) ā, cj b)` of the handle in the second chart. -/
def handleCoords (s : Bool) (q : ℂ × ℂ) : ℂ × ℂ :=
  (√(1 + ‖q.2‖ ^ 2) • conj q.1, cj s q.2)

/-- The inverse of the coordinates of the handle. -/
def handleCoordsInv (s : Bool) (q : ℂ × ℂ) : ℂ × ℂ :=
  ((√(1 + ‖q.2‖ ^ 2))⁻¹ • conj q.1, cj s q.2)

/-- The map of the handle, `(a, b) ↦ [√(1 + |b|²) ā : 1 : cj b]`. -/
def handleMap (s : Bool) (q : ℂ × ℂ) : ProjectivePlane :=
  chartInv 1 (toR4 (handleCoords s q))

/-- The square root is positive. -/
theorem root_pos (b : ℂ) : 0 < √(1 + ‖b‖ ^ 2) :=
  Real.sqrt_pos.2 (by positivity)

/-- The square of the square root. -/
theorem sq_root (b : ℂ) : √(1 + ‖b‖ ^ 2) ^ 2 = 1 + ‖b‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- The inverse undoes the coordinates of the handle. -/
theorem handleCoordsInv_handleCoords (s : Bool) (q : ℂ × ℂ) :
    handleCoordsInv s (handleCoords s q) = q := by
  have h := (root_pos q.2).ne'
  simp [handleCoordsInv, handleCoords, norm_cj, cj_cj, h]

/-- The coordinates of the handle undo their inverse. -/
theorem handleCoords_handleCoordsInv (s : Bool) (q : ℂ × ℂ) :
    handleCoords s (handleCoordsInv s q) = q := by
  have h := (root_pos q.2).ne'
  simp [handleCoordsInv, handleCoords, norm_cj, cj_cj, h]

/-- The coordinates of the handle and their inverse are smooth. -/
theorem contDiff_handleCoords (s : Bool) :
    ContDiff ℝ ∞ (handleCoords s) ∧ ContDiff ℝ ∞ (handleCoordsInv s) := by
  have hr : ContDiff ℝ ∞ fun q : ℂ × ℂ => √(1 + ‖q.2‖ ^ 2) :=
    ContDiff.sqrt (contDiff_const.add ((contDiff_norm_sq ℝ).comp contDiff_snd)) fun q => by
      positivity
  have hc : ContDiff ℝ ∞ fun q : ℂ × ℂ => conj q.1 :=
    Complex.conjCLE.contDiff.comp contDiff_fst
  have hb : ContDiff ℝ ∞ fun q : ℂ × ℂ => cj s q.2 := (cj s).contDiff.comp contDiff_snd
  exact ⟨(hr.smul hc).prodMk hb, ((hr.inv fun q => (root_pos q.2).ne').smul hc).prodMk hb⟩

/-- The map of the handle is injective. -/
theorem handleMap_injective (s : Bool) : Function.Injective (handleMap s) :=
  ((chartInv_injective 1).comp toR4.injective).comp
    (Function.LeftInverse.injective (handleCoordsInv_handleCoords s))

/-- The map of the handle is smooth. -/
theorem contMDiff_handleMap (s : Bool) :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) (𝓡 4) ∞ (handleMap s) :=
  (contMDiff_chartInv 1).comp (toR4.contDiff.comp (contDiff_handleCoords s).1).contMDiff

/-- The map of the handle has bijective differential. -/
theorem bijective_mfderiv_handleMap (s : Bool) (q : ℂ × ℂ) :
    Function.Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (handleMap s) q) := by
  refine Manifold.bijective_mfderiv_of_leftInverse
    (g := fun p => handleCoordsInv s (toR4.symm (chartFun 1 p)))
    ((contMDiff_handleMap s q).mdifferentiableAt (by simp)) ?_
    (Filter.Eventually.of_forall fun y => ?_) ?_
  · exact ((((contDiff_handleCoords s).2.comp toR4.symm.contDiff).contMDiff _).comp
      (handleMap s q) (contMDiffAt_chartFun (chartInv_mem_affine 1 _))).mdifferentiableAt (by simp)
  · simp only [handleMap, chartFun_chartInv, ContinuousLinearEquiv.symm_apply_apply,
      handleCoordsInv_handleCoords]
  · rw [Module.finrank_prod, Complex.finrank_real_complex, finrank_euclideanSpace_fin]

/-- The attaching map: the tube of the great circle twisted `±1` times. -/
def att (s : Bool) (j : Fin 1) (p : Circle × closedBall (0 : ℂ) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  attachingMap (Knot.SphereTube.tube (sgn s)) j p

/-- The attaching map in complex coordinates: `(a, cj a b) / √(1 + |b|²)`. -/
theorem coe_att (s : Bool) (j : Fin 1) (a : Circle) (b : closedBall (0 : ℂ) 1) :
    (att s j (a, b) : EuclideanSpace ℝ (Fin 4)) =
      toR4 ((√(1 + ‖(b : ℂ)‖ ^ 2))⁻¹ • (a : ℂ),
        (√(1 + ‖(b : ℂ)‖ ^ 2))⁻¹ • (cj s a * (b : ℂ))) := by
  show Knot.SphereTube.tubeFun (sgn s) (Complex.arg (a : ℂ), (b : ℂ)) = _
  have ha : ‖(a : ℂ)‖ = 1 := a.norm_coe
  have hexp : Complex.exp ((Complex.arg (a : ℂ) : ℂ) * Complex.I) = a := by
    have h := Complex.norm_mul_exp_arg_mul_I (a : ℂ)
    rwa [ha, Complex.ofReal_one, one_mul] at h
  have htw : Knot.SphereTube.twist (sgn s) (Complex.arg (a : ℂ), (b : ℂ)) = cj s a * (b : ℂ) := by
    cases s
    · have hneg : Complex.exp (-((Complex.arg (a : ℂ) : ℂ) * Complex.I)) = conj (a : ℂ) := by
        rw [Complex.exp_neg, hexp, Complex.inv_def, Circle.normSq_coe]
        simp
      simp [Knot.SphereTube.twist, sgn, cj, hneg]
    · simp [Knot.SphereTube.twist, sgn, cj, hexp]
  have h0 : (a : ℂ) ≠ 0 := fun h => by simp [h] at ha
  unfold Knot.SphereTube.tubeFun
  rw [htw, Complex.cos_arg h0, Complex.sin_arg, ha]
  ext i
  fin_cases i <;>
    simp [toR4_apply, Knot.SphereTube.rho, Complex.real_smul, Complex.mul_re, Complex.mul_im]

/-- The attaching map is injective. -/
theorem att_injective (s : Bool) (i j : Fin 1) (p q : Circle × closedBall (0 : ℂ) 1)
    (h : att s i p = att s j q) : i = j ∧ p = q :=
  Trace.tube_arg_injective (Knot.SphereTube.tube (sgn s)) i j p q h

/-- The exterior of the attaching map: the points of the 3-sphere with `|w|² ≥ 1/2`. -/
theorem mem_exterior_att_iff (s : Bool) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ Trace.exterior (att s) ↔ 1 / 2 ≤ ‖(toR4.symm x.1).2‖ ^ 2 := by
  have h : Trace.exterior (att s) = (Knot.SphereTube.tube (sgn s)).exterior :=
    Trace.exterior_tube_arg (Knot.SphereTube.tube (sgn s))
  rw [h, Manifold3.UnknotSurgery.mem_exterior_tube_iff, toR4_symm_apply, Complex.sq_norm,
    Complex.normSq_apply]
  constructor <;> intro h' <;> nlinarith

/-- On the attaching region the handle and the ball agree. -/
theorem ballMap_att (s : Bool) (j : Fin 1) (a : Circle) (b : closedBall (0 : ℂ) 1) :
    ballMap s (att s j (a, b)) = handleMap s ((a : ℂ), (b : ℂ)) := by
  rw [coe_att, ballMap_toR4, handleMap]
  set c := √(1 + ‖(b : ℂ)‖ ^ 2)
  have hc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (root_pos (b : ℂ)).ne'
  have ha : (a : ℂ) * conj (a : ℂ) = 1 := by
    rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  refine chartInv_eq_of_smul ((a : ℂ) / c) ?_
  rw [vec_zero, vec_one]
  funext k
  fin_cases k
  · simp [handleCoords, Complex.real_smul]
    field_simp
    linear_combination (√(1 + ‖(b : ℂ)‖ ^ 2) : ℂ) * ha
  · simp [handleCoords, Complex.real_smul]
    ring
  · simp [handleCoords, Complex.real_smul, cj_mul, cj_cj, cj_inv_ofReal]
    ring

/-- The ball and the handle meet only in the attaching region. -/
theorem eq_att_of_ballMap_eq_handleMap {s : Bool} {x : EuclideanSpace ℝ (Fin 4)} {a b : ℂ}
    (hx : ‖x‖ ≤ 1) (ha : ‖a‖ ≤ 1) (h : ballMap s x = handleMap s (a, b)) :
    ‖a‖ = 1 ∧ x = toR4 ((√(1 + ‖b‖ ^ 2))⁻¹ • a, (√(1 + ‖b‖ ^ 2))⁻¹ • (cj s a * b)) := by
  obtain ⟨⟨z, w⟩, rfl⟩ := toR4.surjective x
  rw [ballMap_toR4, handleMap] at h
  obtain ⟨t, ht⟩ := exists_smul_vec_eq h
  rw [vec_zero, vec_one] at ht
  have e0 := congrFun ht 0
  have e1 := congrFun ht 1
  have e2 := congrFun ht 2
  simp [handleCoords, Complex.real_smul] at e0 e1 e2
  set c := √(1 + ‖b‖ ^ 2)
  have hc0 : 0 < c := root_pos b
  have hc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc0.ne'
  rw [e1] at e0 e2
  have n0 := congrArg norm e0
  have n2 := congrArg norm e2
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0, Complex.norm_conj,
    norm_one, norm_cj] at n0 n2
  have hn : ‖z‖ ^ 2 + ‖w‖ ^ 2 ≤ 1 := by
    have h' := norm_toR4_sq (z, w)
    nlinarith [norm_nonneg (toR4 (z, w))]
  have hz : ‖z‖ ^ 2 * c ^ 2 ≤ 1 := by
    rw [sq_root, ← n2] at *
    nlinarith
  have ha1 : ‖a‖ = 1 := by
    refine le_antisymm ha ?_
    nlinarith [mul_nonneg (norm_nonneg z) hc0.le, norm_nonneg a]
  refine ⟨ha1, ?_⟩
  have haa : a * conj a = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ha1]
    simp
  have hz' : z = (c : ℂ)⁻¹ * a := by
    field_simp
    linear_combination a * e0 - z * c * haa
  congr 1
  refine Prod.ext ?_ ?_
  · simpa [Complex.real_smul] using hz'
  · have hw : w = cj s z * b := by
      have h' := congrArg (cj s) e2
      rw [cj_mul, cj_cj, cj_cj] at h'
      exact h'.symm
    rw [hw, hz', cj_mul, cj_inv_ofReal]
    simp [Complex.real_smul]
    ring

/-! ### The closing ball -/

/-- The gauge `max (|q|, √(|p|² - |q|²))` of the closing piece in the third chart. -/
def gauge (y : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  max ‖(toR4.symm y).2‖ √(‖(toR4.symm y).1‖ ^ 2 - ‖(toR4.symm y).2‖ ^ 2)

/-- The closing piece in the third chart. -/
theorem gauge_le_one_iff (y : EuclideanSpace ℝ (Fin 4)) :
    gauge y ≤ 1 ↔ ‖(toR4.symm y).2‖ ≤ 1 ∧
      ‖(toR4.symm y).1‖ ^ 2 ≤ ‖(toR4.symm y).2‖ ^ 2 + 1 := by
  rw [gauge, max_le_iff, Real.sqrt_le_one, sub_le_iff_le_add, add_comm]

/-- The norm is at most twice the gauge. -/
theorem norm_le_two_mul_gauge (y : EuclideanSpace ℝ (Fin 4)) : ‖y‖ ≤ 2 * gauge y := by
  have h1 : ‖(toR4.symm y).2‖ ≤ gauge y := le_max_left _ _
  have h2 : √(‖(toR4.symm y).1‖ ^ 2 - ‖(toR4.symm y).2‖ ^ 2) ≤ gauge y := le_max_right _ _
  have h0 : 0 ≤ gauge y := (norm_nonneg _).trans h1
  have h3 := norm_toR4_sq (toR4.symm y)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h3
  rw [Real.sqrt_le_left h0] at h2
  nlinarith [norm_nonneg y, norm_nonneg (toR4.symm y).2]

/-- The gauge is not negative. -/
theorem gauge_nonneg (y : EuclideanSpace ℝ (Fin 4)) : 0 ≤ gauge y :=
  (norm_nonneg _).trans (le_max_left _ _)

/-- The gauge is positive off the origin. -/
theorem gauge_pos {y : EuclideanSpace ℝ (Fin 4)} (hy : y ≠ 0) : 0 < gauge y := by
  linarith [norm_le_two_mul_gauge y, norm_pos_iff.2 hy]

/-- The gauge is positively homogeneous. -/
theorem gauge_smul {c : ℝ} (hc : 0 ≤ c) (y : EuclideanSpace ℝ (Fin 4)) :
    gauge (c • y) = c * gauge y := by
  simp only [gauge, map_smul, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hc, mul_max_of_nonneg _ _ hc]
  congr 1
  rw [mul_pow, mul_pow, ← mul_sub, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- The gauge is continuous. -/
theorem continuous_gauge : Continuous gauge := by
  unfold gauge
  fun_prop

/-- The homeomorphism of the unit ball onto the closing piece, along the rays. -/
def radial (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  (‖x‖ / gauge x) • x

/-- The gauge of a stretched point is the norm of the point. -/
theorem gauge_radial (x : EuclideanSpace ℝ (Fin 4)) : gauge (radial x) = ‖x‖ := by
  rw [radial, gauge_smul (div_nonneg (norm_nonneg x) (gauge_nonneg x))]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [div_mul_cancel₀ _ (gauge_pos hx).ne']

/-- Every point is stretched from one with norm equal to its gauge. -/
theorem exists_radial_eq (y : EuclideanSpace ℝ (Fin 4)) : ∃ x, ‖x‖ = gauge y ∧ radial x = y := by
  rcases eq_or_ne y 0 with rfl | hy
  · exact ⟨0, by simp [gauge], by simp [radial]⟩
  have hg := gauge_pos hy
  have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
  refine ⟨(gauge y / ‖y‖) • y, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hg hn), div_mul_cancel₀ _ hn.ne']
  · rw [radial, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hg hn),
      gauge_smul (div_pos hg hn).le, smul_smul]
    rw [show gauge y / ‖y‖ * ‖y‖ / (gauge y / ‖y‖ * gauge y) * (gauge y / ‖y‖) = 1 by field_simp,
      one_smul]

/-- Stretching is injective. -/
theorem radial_injective : Function.Injective radial := by
  intro x x' h
  have hn : ‖x‖ = ‖x'‖ := by rw [← gauge_radial, h, gauge_radial]
  rcases eq_or_ne x 0 with rfl | hx
  · exact (norm_eq_zero.1 (hn.symm.trans norm_zero)).symm
  have hx' : x' ≠ 0 := fun h0 => hx (norm_eq_zero.1 (by rw [hn, h0, norm_zero]))
  have hc : 0 < ‖x‖ / gauge x := div_pos (norm_pos_iff.2 hx) (gauge_pos hx)
  have hc' : 0 < ‖x'‖ / gauge x' := div_pos (norm_pos_iff.2 hx') (gauge_pos hx')
  have hcc : ‖x‖ / gauge x = ‖x'‖ / gauge x' := by
    have h1 := congrArg norm h
    rw [radial, radial, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hc,
      abs_of_pos hc', hn] at h1
    rw [hn]
    exact mul_right_cancel₀ (norm_pos_iff.2 hx').ne' h1
  rw [radial, radial, ← hcc] at h
  exact smul_right_injective _ hc.ne' h

/-- Stretching is continuous. -/
theorem continuous_radial : Continuous radial := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · have h0 : radial 0 = 0 := by simp [radial]
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (a := fun y => 2 * ‖y‖) (fun y => ?_) ?_
    · rcases eq_or_ne y 0 with rfl | hy
      · simp [radial]
      · rw [radial, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (norm_nonneg y) (gauge_nonneg y)), div_mul_eq_mul_div,
          div_le_iff₀ (gauge_pos hy)]
        nlinarith [norm_le_two_mul_gauge y, norm_nonneg y]
    · simpa using (continuous_norm.const_mul (2 : ℝ)).tendsto (0 : EuclideanSpace ℝ (Fin 4))
  · exact ((continuous_norm.continuousAt.div continuous_gauge.continuousAt
      (gauge_pos hx).ne').smul continuousAt_id)

/-! ### The flow -/

/-- The rates of the flow `x₂ ↦ eᵗ x₂` on the three homogeneous coordinates. -/
def rate : Fin 3 → ℝ :=
  ![0, 0, 1]

/-- The flow `[x₀ : x₁ : x₂] ↦ [x₀ : x₁ : eᵗ x₂]`. -/
def flow (t : ℝ) (p : ProjectivePlane) : ProjectivePlane :=
  Projectivization.lift (fun v : { v : Fin 3 → ℂ // v ≠ 0 } =>
    mk ⟨fun k => (Real.exp (t * rate k) : ℂ) * v.1 k, fun h => v.2 (funext fun k =>
      (mul_eq_zero.1 (congrFun h k)).resolve_left
        (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'))⟩)
    (fun a b c h => mk_eq_mk_iff.2 ⟨c, funext fun k => by
      simp only [Pi.smul_apply, smul_eq_mul, h]
      ring⟩) p

/-- The flow in a chart. -/
theorem flow_chartInv (i : Fin 3) (t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    flow t (chartInv i x) = chartInv i (toR4
      (Real.exp (t * rate (i.succAbove 0) - t * rate i) • (toR4.symm x).1,
        Real.exp (t * rate (i.succAbove 1) - t * rate i) • (toR4.symm x).2)) := by
  refine mk_eq_mk_iff.2 ⟨(Real.exp (t * rate i) : ℂ), funext fun k => ?_⟩
  simp only [ContinuousLinearEquiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul]
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
  · simp [vec_self]
  · rw [vec_succAbove, vec_succAbove]
    fin_cases j <;>
      simp [Complex.real_smul, ← mul_assoc] <;> left <;> rw [← Complex.exp_add] <;> ring_nf

/-- In the third chart the flow is a contraction. -/
theorem flow_chartInv_two (t : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    flow t (chartInv 2 x) = chartInv 2 (Real.exp (-t) • x) := by
  have hr : ∀ j, t * rate ((2 : Fin 3).succAbove j) - t * rate 2 = -t := by
    intro j
    fin_cases j <;> simp [rate, Fin.succAbove]
  rw [flow_chartInv, hr, hr, ← Prod.smul_mk, map_smul, Prod.mk.eta, toR4.apply_symm_apply]

/-- The flow is smooth. -/
theorem contMDiff_flow :
    ContMDiff (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞ fun q : ℝ × ProjectivePlane => flow q.1 q.2 := by
  rintro ⟨t₀, p₀⟩
  obtain ⟨i, hi⟩ := exists_mem_affine p₀
  let G : ℝ × EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun q =>
    toR4 (Real.exp (q.1 * rate (i.succAbove 0) - q.1 * rate i) • (toR4.symm q.2).1,
      Real.exp (q.1 * rate (i.succAbove 1) - q.1 * rate i) • (toR4.symm q.2).2)
  have hG : ContDiff ℝ ∞ G := by
    refine toR4.contDiff.comp ?_
    have h : ∀ r : ℝ, ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 4) =>
        Real.exp (q.1 * r - q.1 * rate i) := fun r =>
      Real.contDiff_exp.comp ((contDiff_fst.mul contDiff_const).sub
        (contDiff_fst.mul contDiff_const))
    have hy := toR4.symm.contDiff.comp (contDiff_snd (𝕜 := ℝ) (n := ∞) (E := ℝ)
      (F := EuclideanSpace ℝ (Fin 4)))
    exact ((h _).smul (contDiff_fst.comp hy)).prodMk ((h _).smul (contDiff_snd.comp hy))
  have hcoord : ContMDiffAt (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞
      (fun q : ℝ × ProjectivePlane => chartFun i q.2) (t₀, p₀) :=
    ContMDiffAt.comp (g := chartFun i) (f := Prod.snd) (t₀, p₀) (contMDiffAt_chartFun hi)
      contMDiffAt_snd
  have h : ContMDiffAt (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞
      (fun q : ℝ × ProjectivePlane => chartInv i (G (q.1, chartFun i q.2))) (t₀, p₀) :=
    ((contMDiff_chartInv i).comp hG.contMDiff).contMDiffAt.comp (t₀, p₀)
      (contMDiffAt_fst.prodMk_space hcoord)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [((isOpen_affine i).preimage continuous_snd).mem_nhds hi] with q hq
  conv_lhs => rw [← chartInv_chartFun hq, flow_chartInv]

/-! ### The decomposition -/

/-- The map of the disjoint union of the ball and the handle. -/
def preMap (s : Bool) (x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ⊕
    Fin 1 × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) : ProjectivePlane :=
  Sum.elim (fun p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 => ballMap s p.1)
    (fun q : Fin 1 × closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 =>
      handleMap s ((q.2.1 : ℂ), (q.2.2 : ℂ))) x

/-- The map of the trace into the projective plane. -/
def traceMap (s : Bool) : Trace (att s) → ProjectivePlane :=
  Quot.lift (preMap s) fun x y h => by
    obtain ⟨i, a, b, rfl, rfl⟩ := h
    exact ballMap_att s i a b

/-- The map of the trace is continuous. -/
theorem continuous_traceMap (s : Bool) : Continuous (traceMap s) :=
  (Trace.isQuotientMap_mk (att s)).continuous_iff.2
    (Continuous.sumElim (((continuous_chartInv 0).comp (reflect s).continuous).comp
        continuous_subtype_val)
      ((contMDiff_handleMap s).continuous.comp
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))))

/-- The map of the trace is injective. -/
theorem traceMap_injective (s : Bool) : Function.Injective (traceMap s) := by
  intro x y he
  have key : ∀ (p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) (i : Fin 1)
      (q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1),
      ballMap s p = handleMap s ((q.1 : ℂ), (q.2 : ℂ)) →
        Trace.ball (att s) p = Trace.handle (att s) i q := fun p i q h => by
    obtain ⟨ha, hp⟩ := eq_att_of_ballMap_eq_handleMap (mem_closedBall_zero_iff.1 p.2)
      (mem_closedBall_zero_iff.1 q.1.2) h
    exact (Trace.ball_eq_handle_iff_exists (att s)).2
      ⟨ha, hp.trans (coe_att s i ⟨q.1, mem_sphere_zero_iff_norm.2 ha⟩ q.2).symm⟩
  rcases Trace.exists_ball_or_handle (att s) x with ⟨p, rfl⟩ | ⟨i, q, rfl⟩ <;>
    rcases Trace.exists_ball_or_handle (att s) y with ⟨p', rfl⟩ | ⟨j, q', rfl⟩
  · rw [Subtype.ext (ballMap_injective s he)]
  · exact key p j q' he
  · exact (key p' i q he.symm).symm
  · have h := handleMap_injective s he
    rw [Subsingleton.elim i j, show q = q' from Prod.ext (Subtype.ext (Prod.mk.inj h).1)
      (Subtype.ext (Prod.mk.inj h).2)]

/-- The union of the ball and the handle in homogeneous coordinates. -/
theorem exists_traceMap_eq (s : Bool) (v : { v : Fin 3 → ℂ // v ≠ 0 })
    (h : ‖v.1 1‖ ^ 2 + ‖v.1 2‖ ^ 2 ≤ ‖v.1 0‖ ^ 2 ∨
      (‖v.1 0‖ ^ 2 ≤ ‖v.1 1‖ ^ 2 + ‖v.1 2‖ ^ 2 ∧ ‖v.1 2‖ ≤ ‖v.1 1‖)) :
    ∃ x, traceMap s x = mk v := by
  rcases h with h | ⟨h, h21⟩
  · have h0 : v.1 0 ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at h
      have h1 : v.1 1 = 0 := norm_eq_zero.1 (by nlinarith [norm_nonneg (v.1 1)])
      have h2 : v.1 2 = 0 := norm_eq_zero.1 (by nlinarith [norm_nonneg (v.1 2)])
      exact v.2 (funext fun k => by fin_cases k <;> assumption)
    have hn : ‖toR4 (v.1 1 / v.1 0, cj s (v.1 2 / v.1 0))‖ ≤ 1 := by
      refine (sq_le_one_iff₀ (norm_nonneg _)).1 ?_
      rw [norm_toR4_sq]
      simp only [norm_cj, norm_div, div_pow, ← add_div]
      exact (div_le_one (by positivity)).2 h
    refine ⟨Trace.ball (att s) ⟨_, mem_closedBall_zero_iff.2 hn⟩, ?_⟩
    show ballMap s (toR4 _) = _
    rw [ballMap_toR4, cj_cj]
    refine mk_eq_mk_iff.2 ⟨(v.1 0)⁻¹, ?_⟩
    funext k
    simp only [ContinuousLinearEquiv.symm_apply_apply, vec_zero]
    fin_cases k <;> simp [h0, inv_mul_eq_div]
  · have h1 : v.1 1 ≠ 0 := fun h1 => by
      rw [h1, norm_zero] at h21 h
      have h2 : v.1 2 = 0 := norm_le_zero_iff.1 h21
      rw [h2, norm_zero] at h
      have h0 : v.1 0 = 0 := norm_eq_zero.1 (by nlinarith [norm_nonneg (v.1 0)])
      exact v.2 (funext fun k => by fin_cases k <;> assumption)
    set q := handleCoordsInv s (v.1 0 / v.1 1, v.1 2 / v.1 1) with hq
    have hb : ‖q.2‖ ≤ 1 := by
      rw [hq, handleCoordsInv, norm_cj, norm_div]
      exact (div_le_one (norm_pos_iff.2 h1)).2 h21
    have ha : ‖q.1‖ ≤ 1 := by
      refine (sq_le_one_iff₀ (norm_nonneg _)).1 ?_
      rw [hq, handleCoordsInv, norm_smul, mul_pow, Complex.norm_conj, norm_inv,
        Real.norm_eq_abs, inv_pow, sq_abs, sq_root]
      rw [inv_mul_le_iff₀ (by positivity), mul_one]
      simp only [norm_div, div_pow]
      rw [one_add_div (by positivity)]
      gcongr
    refine ⟨Trace.handle (att s) 0
      (⟨q.1, mem_closedBall_zero_iff.2 ha⟩, ⟨q.2, mem_closedBall_zero_iff.2 hb⟩), ?_⟩
    show handleMap s (q.1, q.2) = _
    rw [handleMap, hq, handleCoords_handleCoordsInv]
    refine mk_eq_mk_iff.2 ⟨(v.1 1)⁻¹, ?_⟩
    funext k
    simp only [ContinuousLinearEquiv.symm_apply_apply, vec_one]
    fin_cases k <;> simp [h1, inv_mul_eq_div]

/-- The closing piece in homogeneous coordinates. -/
theorem exists_gauge_le_one (v : { v : Fin 3 → ℂ // v ≠ 0 })
    (h : ‖v.1 0‖ ^ 2 ≤ ‖v.1 1‖ ^ 2 + ‖v.1 2‖ ^ 2) (h12 : ‖v.1 1‖ ≤ ‖v.1 2‖) :
    ∃ y, gauge y ≤ 1 ∧ chartInv 2 y = mk v := by
  have h2 : v.1 2 ≠ 0 := fun h2 => by
    rw [h2, norm_zero] at h12 h
    have h1 : v.1 1 = 0 := norm_le_zero_iff.1 h12
    rw [h1, norm_zero] at h
    have h0 : v.1 0 = 0 := norm_eq_zero.1 (by nlinarith [norm_nonneg (v.1 0)])
    exact v.2 (funext fun k => by fin_cases k <;> assumption)
  refine ⟨toR4 (v.1 0 / v.1 2, v.1 1 / v.1 2), (gauge_le_one_iff _).2 ?_,
    mk_eq_mk_iff.2 ⟨(v.1 2)⁻¹, ?_⟩⟩
  · simp only [ContinuousLinearEquiv.symm_apply_apply, norm_div, div_pow]
    refine ⟨(div_le_one (norm_pos_iff.2 h2)).2 h12, ?_⟩
    rw [div_add_one (by positivity)]
    gcongr
  · funext k
    simp only [ContinuousLinearEquiv.symm_apply_apply, vec_two]
    fin_cases k <;> simp [h2, inv_mul_eq_div]

/-- The trace meets the closing piece only in the boundaries. -/
theorem mem_boundary_of_traceMap_eq (s : Bool) {x : Trace (att s)} {y : EuclideanSpace ℝ (Fin 4)}
    (hy : gauge y ≤ 1) (h : traceMap s x = chartInv 2 y) :
    x ∈ Trace.surgeredSphere (att s) ∧ gauge y = 1 := by
  obtain ⟨hq1, hp1⟩ := (gauge_le_one_iff y).1 hy
  rcases Trace.exists_ball_or_handle (att s) x with ⟨⟨x, hx⟩, rfl⟩ | ⟨i, ⟨⟨a, ha⟩, ⟨b, hb⟩⟩, rfl⟩
  · obtain ⟨⟨z, w⟩, rfl⟩ := toR4.surjective x
    obtain ⟨⟨p, q⟩, rfl⟩ := toR4.surjective y
    change ballMap s (toR4 (z, w)) = _ at h
    rw [ballMap_toR4] at h
    obtain ⟨t, ht⟩ := exists_smul_vec_eq h
    rw [vec_zero, vec_two] at ht
    have e0 := congrArg norm (congrFun ht 0)
    have e1 := congrArg norm (congrFun ht 1)
    have e2 := congrArg norm (congrFun ht 2)
    simp [norm_cj] at e0 e1 e2
    simp only [ContinuousLinearEquiv.symm_apply_apply] at hq1 hp1
    rw [e2] at e0 e1
    have hzw : ‖z‖ ≤ ‖w‖ := by nlinarith [norm_nonneg w]
    have hn := norm_toR4_sq (z, w)
    have hx1 := mem_closedBall_zero_iff.1 hx
    have hwp : ‖w‖ ^ 2 * ‖p‖ ^ 2 = 1 := by rw [← mul_pow, e0, one_pow]
    have hwq : ‖w‖ ^ 2 * ‖q‖ ^ 2 = ‖z‖ ^ 2 := by rw [← mul_pow, e1]
    have hge : 1 ≤ ‖z‖ ^ 2 + ‖w‖ ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left hp1 (sq_nonneg ‖w‖), mul_add (‖w‖ ^ 2) (‖q‖ ^ 2) 1]
    have hone : ‖toR4 (z, w)‖ = 1 := by nlinarith [norm_nonneg (toR4 (z, w))]
    refine ⟨(Trace.ball_mem_boundary_iff (att s) (att_injective s)
      ⟨_, mem_sphere_zero_iff_norm.2 hone⟩).2 ((mem_exterior_att_iff s _).2 ?_), ?_⟩
    · simp only [ContinuousLinearEquiv.symm_apply_apply]
      nlinarith [norm_nonneg z]
    · refine le_antisymm hy (le_max_of_le_right ?_)
      simp only [ContinuousLinearEquiv.symm_apply_apply]
      rw [Real.one_le_sqrt]
      have hw : 0 < ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
      refine le_of_mul_le_mul_left (a := ‖w‖ ^ 2) ?_ hw
      rw [hone, one_pow] at hn
      simp only at hn
      linarith [mul_sub (‖w‖ ^ 2) (‖p‖ ^ 2) (‖q‖ ^ 2)]
  · obtain ⟨⟨p, q⟩, rfl⟩ := toR4.surjective y
    change handleMap s (a, b) = _ at h
    rw [handleMap] at h
    obtain ⟨t, ht⟩ := exists_smul_vec_eq h
    rw [vec_one, vec_two] at ht
    have e1 := congrArg norm (congrFun ht 1)
    have e2 := congrArg norm (congrFun ht 2)
    simp [handleCoords, norm_cj] at e1 e2
    simp only [ContinuousLinearEquiv.symm_apply_apply] at hq1 hp1
    rw [e2] at e1
    have hb1 : ‖b‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hb) (by nlinarith [norm_nonneg b])
    refine ⟨(Trace.handle_mem_boundary_iff (att s) (att_injective s)).2 hb1,
      le_antisymm hy (le_max_of_le_left ?_)⟩
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    nlinarith

/-- The boundary of the trace lies in the closing piece. -/
theorem exists_gauge_of_mem_boundary (s : Bool) {x : Trace (att s)}
    (hx : x ∈ Trace.surgeredSphere (att s)) :
    ∃ y, gauge y ≤ 1 ∧ chartInv 2 y = traceMap s x := by
  rcases Trace.exists_ball_or_handle (att s) x with ⟨⟨x, hx1⟩, rfl⟩ | ⟨i, ⟨⟨a, ha⟩, ⟨b, hb⟩⟩, rfl⟩
  · have hn : ‖x‖ = 1 := by
      by_contra hne
      exact Trace.ball_notMem_boundary_of_norm_lt (att s) (x := ⟨x, hx1⟩)
        (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hx1) hne) hx
    let u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨x, mem_sphere_zero_iff_norm.2 hn⟩
    have hu : u ∈ Trace.exterior (att s) :=
      (Trace.ball_mem_boundary_iff (att s) (att_injective s) u).1 hx
    have hw : 1 / 2 ≤ ‖(toR4.symm x).2‖ ^ 2 := (mem_exterior_att_iff s u).1 hu
    clear hu hx
    obtain ⟨⟨z, w⟩, rfl⟩ := toR4.surjective x
    simp only [ContinuousLinearEquiv.symm_apply_apply] at hw
    have h2 := norm_toR4_sq (z, w)
    rw [hn] at h2
    show ∃ y, gauge y ≤ 1 ∧ chartInv 2 y = ballMap s (toR4 (z, w))
    rw [ballMap_toR4]
    refine exists_gauge_le_one ⟨_, vec_ne_zero 0 _⟩ ?_ ?_ <;>
      simp only [ContinuousLinearEquiv.symm_apply_apply, vec_zero] <;> simp [norm_cj] <;>
      nlinarith [norm_nonneg z, norm_nonneg w]
  · have hb1 : ‖b‖ = 1 := (Trace.handle_mem_boundary_iff (att s) (att_injective s)).1 hx
    show ∃ y, gauge y ≤ 1 ∧ chartInv 2 y = handleMap s (a, b)
    rw [handleMap]
    refine exists_gauge_le_one ⟨_, vec_ne_zero 1 _⟩ ?_ ?_ <;>
      simp only [ContinuousLinearEquiv.symm_apply_apply, vec_one, handleCoords] <;>
      simp [norm_cj, hb1]
    have ha1 := mem_closedBall_zero_iff.1 ha
    rw [mul_pow, sq_abs, Real.sq_sqrt (by norm_num)]
    nlinarith [norm_nonneg a]

/-- The boundary of the closing piece lies in the image of the trace. -/
theorem exists_traceMap_eq_of_gauge (s : Bool) {y : EuclideanSpace ℝ (Fin 4)} (hy : gauge y = 1) :
    ∃ x, traceMap s x = chartInv 2 y := by
  obtain ⟨hq, hp⟩ := (gauge_le_one_iff y).1 hy.le
  refine exists_traceMap_eq s ⟨_, vec_ne_zero 2 _⟩ ?_
  simp only [vec_two]
  simp
  rcases max_choice ‖(toR4.symm y).2‖ √(‖(toR4.symm y).1‖ ^ 2 - ‖(toR4.symm y).2‖ ^ 2) with h | h
  · exact Or.inr ⟨hp, by rw [← h]; exact hy.ge⟩
  · left
    have h1 : √(‖(toR4.symm y).1‖ ^ 2 - ‖(toR4.symm y).2‖ ^ 2) = 1 := h.symm.trans hy
    rw [Real.sqrt_eq_one] at h1
    linarith

/-- The closing piece is a smooth copy of the ball. -/
theorem isSmoothCopy_closing :
    IsSmoothCopy (𝓡 4) (chartInv 2 '' {y | gauge y ≤ 1}) (hollowBall ∅ 1) := by
  rw [DottedSphere.hollowBall_empty]
  set k : EuclideanSpace ℝ (Fin 4) → ProjectivePlane := fun x => chartInv 2 ((1 / 2 : ℝ) • x)
  have hopen : ∀ U : Set (EuclideanSpace ℝ (Fin 4)), IsOpen U → IsOpen (chartInv 2 '' U) :=
    fun U hU => (chart 2).symm.isOpen_image_of_subset_source hU (subset_univ _)
  have hh : ContMDiff (𝓡 4) (𝓡 4) ∞ k :=
    (contMDiff_chartInv 2).comp (contDiff_id.const_smul (1 / 2 : ℝ)).contMDiff
  refine ⟨k, flow, fun p _ => hh p, fun p _ => ?_, ?_, contMDiff_flow, fun x => ?_,
    fun a b x => ?_, fun t ht => ?_, fun t ht => ?_, ?_, 2, ?_⟩
  · refine Manifold.bijective_mfderiv_of_leftInverse
      (g := fun q => (2 : ℝ) • chartFun 2 q) ((hh p).mdifferentiableAt (by simp)) ?_
      (Filter.Eventually.of_forall fun y => ?_) rfl
    · exact (((contDiff_id.const_smul (2 : ℝ)).contMDiff _).comp (k p)
        (contMDiffAt_chartFun (chartInv_mem_affine 2 _))).mdifferentiableAt (by simp)
    · simp [k, chartFun_chartInv, smul_smul]
  · exact fun p _ q _ h => smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0)
      (chartInv_injective 2 h)
  · obtain ⟨i, hi⟩ := exists_mem_affine x
    rw [← chartInv_chartFun hi, flow_chartInv]
    simp
  · obtain ⟨i, hi⟩ := exists_mem_affine x
    rw [← chartInv_chartFun hi, flow_chartInv, flow_chartInv, flow_chartInv]
    simp only [ContinuousLinearEquiv.symm_apply_apply, smul_smul, ← Real.exp_add]
    ring_nf
  · rintro _ ⟨y, hy, rfl⟩
    refine interior_maximal (image_mono fun z (hz : gauge z < 1) => hz.le)
      (hopen _ (isOpen_lt continuous_gauge continuous_const)) ⟨Real.exp (-t) • y, ?_, ?_⟩
    · show gauge _ < 1
      rw [gauge_smul (Real.exp_pos _).le]
      have he : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
      exact lt_of_le_of_lt (mul_le_of_le_one_right (Real.exp_pos _).le hy) he
    · rw [flow_chartInv_two]
  · rintro _ ⟨x, hx, rfl⟩
    refine interior_maximal (t := chartInv 2 '' ball 0 (1 / 2)) ?_ (hopen _ isOpen_ball)
      ⟨Real.exp (-t) • (1 / 2 : ℝ) • x, ?_, (flow_chartInv_two t _).symm⟩
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨(2 : ℝ) • z, ?_, by simp [k, smul_smul]⟩
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_two]
      rw [mem_ball_zero_iff] at hz
      linarith
    · rw [mem_ball_zero_iff, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have he : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
      nlinarith [mem_closedBall_zero_iff.1 hx, Real.exp_pos (-t), norm_nonneg x]
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨(1 / 2 : ℝ) • x, ?_, rfl⟩
    rw [mem_closedBall_zero_iff] at hx
    rw [mem_ofPred_eq, gauge_smul (by norm_num)]
    have h1 := norm_toR4_sq (toR4.symm x)
    rw [ContinuousLinearEquiv.apply_symm_apply] at h1
    have hg : gauge x ≤ 1 := by
      rw [gauge_le_one_iff]
      constructor <;> nlinarith [norm_nonneg x, norm_nonneg (toR4.symm x).2,
        norm_nonneg (toR4.symm x).1]
    linarith
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨(2 : ℝ) • Real.exp (-(2 : ℝ)) • y, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_two, abs_of_pos (Real.exp_pos _)]
      have he : Real.exp (-(2 : ℝ)) ≤ 1 / 4 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num), one_div, inv_inv,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        nlinarith [Real.exp_one_gt_d9]
      nlinarith [norm_le_two_mul_gauge y, norm_nonneg y, show gauge y ≤ 1 from hy,
        Real.exp_pos (-(2 : ℝ))]
    · rw [flow_chartInv_two]
      simp [k, smul_smul]

/-- The orientation that the twisted tube presents. -/
def sideOrientation (s : Bool) : Manifold.Orientation (𝓡 4) ProjectivePlane :=
  if s then orientation else -orientation

/-- The determinant of the reflection. -/
theorem det_reflect (s : Bool) :
    LinearMap.det ((reflect s).toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] _) =
      if s then 1 else -1 := by
  have h : ((reflect s).toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] _) =
      (toR4.toLinearEquiv : (ℂ × ℂ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) ∘ₗ
        (LinearMap.id.prodMap ((cj s).toLinearEquiv : ℂ →ₗ[ℝ] ℂ)) ∘ₗ
          (toR4.toLinearEquiv.symm : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℂ × ℂ) := rfl
  rw [h, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, one_mul]
  cases s
  · exact Complex.det_conjAe
  · exact LinearMap.det_id

/-- The map of the ball carries the standard orientation to the orientation of its side. -/
theorem preservesAt_ballMap (s : Bool) (x : EuclideanSpace ℝ (Fin 4)) :
    (Manifold.Orientation.euclidean 4).PreservesAt (sideOrientation s) (ballMap s) x := by
  set j := index (ballMap s x)
  have hmem : chartInv 0 (reflect s x) ∈ affine j := (exists_mem_affine (ballMap s x)).choose_spec
  have hd : MDifferentiableAt (𝓡 4) (𝓡 4) (ballMap s) x :=
    (((contMDiff_chartInv 0).comp (reflect s).contDiff.contMDiff) x).mdifferentiableAt (by simp)
  have hD : mfderiv (𝓡 4) (𝓡 4) (ballMap s) x =
      (fderiv ℝ (chartFun j ∘ chartInv 0) (reflect s x)).comp
        (reflect s : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) := by
    rw [hd.mfderiv]
    simp only [writtenInExtChartAt, mfld_simps, fderivWithin_univ]
    exact ((((contDiffAt_chartFun_chartInv hmem).differentiableAt (by simp)).hasFDerivAt).comp x
      (reflect s).hasFDerivAt).fderiv
  have hdet := det_fderiv_chartFun_chartInv_pos hmem
  have hprod := det_reflect s
  cases s
  · refine Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg rfl (orientation_toFun _) hD ?_
    rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    rw [if_neg Bool.false_ne_true] at hprod
    exact mul_neg_of_pos_of_neg hdet (hprod.trans_lt (by norm_num))
  · refine Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl (orientation_toFun _) hD ?_
    rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    rw [if_pos rfl] at hprod
    exact mul_pos hdet (hprod.symm ▸ one_pos)

/-- The unknot with framing `±1` presents the projective plane with either orientation. -/
theorem isDottedPresentation_greatCircle (s : Bool) :
    IsDottedPresentation (⟨Knot.SphereTube.greatCircle, fun _ => sgn s⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) ∅
      ProjectivePlane (sideOrientation s) := by
  have hS : (fun _ : Fin 1 => (0 : ℂ)) '' (∅ : Set (Fin 1)) = ∅ := image_empty _
  have hdot : IsDotConfiguration (∅ : Set ℂ) 1 :=
    ⟨finite_empty, one_pos, fun _ h => (notMem_empty _ h).elim,
      fun _ h => (notMem_empty _ h).elim⟩
  refine IsDottedPresentation.of_closed ⟨Knot.SphereTube.tube (sgn s), fun _ => 0, 1, 1,
    Function.Embedding.refl _, ∅, 1, hS ▸ hdot, hdot, ?_,
    fun i hi => (notMem_empty _ hi).elim, fun i _ => ?_, ?_⟩
  · rw [compl_empty, Function.Embedding.coe_refl, range_id]
  · rw [Fin.fin_one_eq_zero i]
    exact Knot.SphereTube.sphereLinkingNumber_corePair_tube (sgn s)
  rw [hS]
  have hhollow : Trace.hollow (att s) ∅ 1 = univ := by
    refine eq_univ_of_forall fun x p _ => ?_
    rw [DottedSphere.hollowBall_empty]
    exact p.2
  have hmem : ∀ x : Trace (att s), x ∈ Trace.hollow (att s) ∅ 1 := fun x => hhollow ▸ mem_univ x
  have hbdry : Trace.hollowBoundary (att s) ∅ 1 = Trace.surgeredSphere (att s) := by
    unfold Trace.hollowBoundary
    rw [hhollow, univ_inter]
    simp
  have : CompactSpace ↥(Trace.hollow (att s) ∅ 1) := isCompact_iff_compactSpace.1
    (Trace.isCompact_hollow _ _ _ fun i p => ⟨(mem_sphere_zero_iff_norm.1 (att s i p).2).le,
      fun a ha => (notMem_empty a ha).elim⟩)
  have : CompactSpace ↥(hollowBall ∅ 1) :=
    isCompact_iff_compactSpace.1 (isCompact_hollowBall _ _)
  let φ : Trace.hollow (att s) ∅ 1 → ProjectivePlane := fun x => traceMap s x.1
  let ψ : hollowBall ∅ 1 → ProjectivePlane := fun p => chartInv 2 (radial p)
  have hrange : range ψ = chartInv 2 '' {y | gauge y ≤ 1} := by
    ext p
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      exact ⟨radial x, (gauge_radial x).trans_le hx.1, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := exists_radial_eq y
      exact ⟨⟨x, by rw [hx]; exact hy, fun a ha => (notMem_empty a ha).elim⟩, rfl⟩
  have hφc : Continuous φ := (continuous_traceMap s).comp continuous_subtype_val
  have hψc : Continuous ψ :=
    (continuous_chartInv 2).comp (continuous_radial.comp continuous_subtype_val)
  refine ⟨φ, ψ, ballMap s, fun _ => handleMap s,
    hφc.isClosedEmbedding ((traceMap_injective s).comp Subtype.val_injective),
    hψc.isClosedEmbedding ((chartInv_injective 2).comp
      (radial_injective.comp Subtype.val_injective)), ?_, ?_, ?_, ?_,
    fun p _ => ((contMDiff_chartInv 0).comp (reflect s).contDiff.contMDiff) p,
    fun p _ => preservesAt_ballMap s p, ?_, fun _ q _ => contMDiff_handleMap s q,
    fun _ q _ => bijective_mfderiv_handleMap s q, hrange ▸ isSmoothCopy_closing⟩
  · refine eq_univ_of_forall fun p => ?_
    obtain ⟨v, rfl⟩ := surjective_mk p
    by_cases h : ‖v.1 1‖ ^ 2 + ‖v.1 2‖ ^ 2 ≤ ‖v.1 0‖ ^ 2 ∨
        (‖v.1 0‖ ^ 2 ≤ ‖v.1 1‖ ^ 2 + ‖v.1 2‖ ^ 2 ∧ ‖v.1 2‖ ≤ ‖v.1 1‖)
    · obtain ⟨x, hx⟩ := exists_traceMap_eq s v h
      exact Or.inl ⟨⟨x, hmem x⟩, hx⟩
    · push Not at h
      rw [hrange]
      exact Or.inr (exists_gauge_le_one v h.1.le (h.2 h.1.le).le)
  · ext p
    constructor
    · rintro ⟨⟨x, rfl⟩, hp⟩
      rw [hrange] at hp
      obtain ⟨y, hy, he⟩ := hp
      refine ⟨x, ?_, rfl⟩
      rw [mem_ofPred_eq]
      change _ ∈ Trace.hollowBoundary (att s) ∅ 1
      rw [hbdry]
      exact (mem_boundary_of_traceMap_eq s hy he.symm).1
    · rintro ⟨x, hx, rfl⟩
      rw [mem_ofPred_eq] at hx
      change _ ∈ Trace.hollowBoundary (att s) ∅ 1 at hx
      rw [hbdry] at hx
      rw [hrange]
      exact ⟨⟨x, rfl⟩, exists_gauge_of_mem_boundary s hx⟩
  · ext p
    constructor
    · rintro ⟨⟨x, rfl⟩, ⟨⟨y, hy⟩, he⟩⟩
      refine ⟨⟨y, hy⟩, ⟨hy, Or.inl ?_⟩, he⟩
      rw [← gauge_radial]
      exact (mem_boundary_of_traceMap_eq s ((gauge_radial y).trans_le hy.1) he.symm).2
    · rintro ⟨⟨y, hy⟩, hp, rfl⟩
      obtain ⟨x, hx⟩ := exists_traceMap_eq_of_gauge s (y := radial y)
        ((gauge_radial y).trans (hp.2.resolve_right (by simp)))
      exact ⟨⟨⟨x, hmem x⟩, hx⟩, ⟨_, rfl⟩⟩
  · intro p x hx
    show ballMap s p = traceMap s x.1
    rw [hx]
    rfl
  · intro j q x hx
    show handleMap s _ = traceMap s x.1
    rw [hx]
    rfl

end Kirby.DottedProjectivePlane

namespace Kirby

/-- **The unknot with framing `1` presents the complex projective plane.**  The round unknot
with framing `1` and no dot presents the projective plane with its complex orientation: a
2-handle attached to the 4-ball, closed up by a 4-handle. -/
theorem isDottedPresentation_projectivePlane :
    IsDottedPresentation (⟨Knot.unknot.toSphere, fun _ => 1⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) ∅
      ProjectivePlane ProjectivePlane.orientation := by
  rw [← Surgery.Unknot.greatCircle_eq_unknot_toSphere]
  exact DottedProjectivePlane.isDottedPresentation_greatCircle true

/-- The round unknot with framing `-1` and no dot presents the projective plane with the
opposite orientation. -/
theorem isDottedPresentation_projectivePlane_neg :
    IsDottedPresentation (⟨Knot.unknot.toSphere, fun _ => -1⟩ :
      Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) ∅
      ProjectivePlane (-ProjectivePlane.orientation) := by
  rw [← Surgery.Unknot.greatCircle_eq_unknot_toSphere]
  exact DottedProjectivePlane.isDottedPresentation_greatCircle false

end Kirby
