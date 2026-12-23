/-
Vertical lines, half-circles and the distance to them in the upper half-space.
-/
import Canon.Lemmas.Hyperbolic.HalfSpaceGeodesic
import Canon.Lemmas.Hyperbolic.Rigidity.HalfSpacePoint

/-!
# The lines of the upper half-space and nearness to them

For a point `p` the number `axisCosh p = |p| / t` is the hyperbolic cosine of its distance to the
vertical axis and `logNorm p = log |p|` is its foot. The half-circle with end points `u`, `v` is
taken to the axis by an isometry under which `axisCosh` becomes `|p - u| |p - v| / (t |u - v|)`.

* `Hyperbolic.HalfSpaceModel.cosh_logNorm_sub_le`: the projection onto the axis contracts.
* `Hyperbolic.HalfSpaceModel.dist_le_logNorm_add`: the distance of two points near the axis.
* `Hyperbolic.HalfSpaceModel.halfCircleToAxis`: the isometry of a half-circle onto the axis.
* `Hyperbolic.HalfSpaceModel.exists_halfCircle_through`: the half-circle through two points.
-/

open Real
open scoped RealInnerProductSpace

noncomputable section

namespace Hyperbolic.HalfSpaceModel

variable {n : ℕ}

/-- The Euclidean distance of a point of the upper half-space to a point of the boundary. -/
def rad (u : EuclideanSpace ℝ (Fin n)) (p : HalfSpaceModel n) : ℝ :=
  ‖p.1 - joinCoord u 0‖

/-- The hyperbolic cosine of the distance to the vertical axis. -/
def axisCosh (p : HalfSpaceModel n) : ℝ :=
  ‖p.1‖ / p.height

/-- The position of the foot of a point on the vertical axis. -/
def logNorm (p : HalfSpaceModel n) : ℝ :=
  log ‖p.1‖

@[simp] theorem joinCoord_zero_zero : joinCoord (0 : EuclideanSpace ℝ (Fin n)) 0 = 0 := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

theorem joinCoord_sub (a b : EuclideanSpace ℝ (Fin n)) (r s : ℝ) :
    joinCoord a r - joinCoord b s = joinCoord (a - b) (r - s) := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

theorem coe_eq_joinCoord (p : HalfSpaceModel n) : p.1 = joinCoord (horiz p) p.height := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [horiz, height]

theorem norm_joinCoord_sq (a : EuclideanSpace ℝ (Fin n)) (r : ℝ) : ‖joinCoord a r‖ ^ 2 = ‖a‖ ^ 2 +
    r ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp

theorem norm_joinCoord_zero (a : EuclideanSpace ℝ (Fin n)) : ‖joinCoord a (0 : ℝ)‖ = ‖a‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by rw [norm_joinCoord_sq]; ring)

theorem rad_sq (u : EuclideanSpace ℝ (Fin n)) (p : HalfSpaceModel n) :
    rad u p ^ 2 = ‖horiz p - u‖ ^ 2 + p.height ^ 2 := by
  rw [rad, coe_eq_joinCoord, joinCoord_sub, norm_joinCoord_sq, sub_zero]

theorem rad_zero (p : HalfSpaceModel n) : rad (0 : EuclideanSpace ℝ (Fin n)) p = ‖p.1‖ := by simp
    [rad]

theorem height_le_rad (u : EuclideanSpace ℝ (Fin n)) (p : HalfSpaceModel n) : p.height ≤ rad u p :=
  le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
    (by rw [rad_sq]; nlinarith [sq_nonneg ‖horiz p - u‖])

theorem norm_horiz_sub_le_rad (u : EuclideanSpace ℝ (Fin n)) (p : HalfSpaceModel n) : ‖horiz p - u‖
    ≤ rad u p :=
  le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
    (by rw [rad_sq]; nlinarith [sq_nonneg p.height])

theorem rad_pos (u : EuclideanSpace ℝ (Fin n)) (p : HalfSpaceModel n) : 0 < rad u p :=
  (height_pos' p).trans_le (height_le_rad u p)

theorem norm_sub_le_rad_add (u v : EuclideanSpace ℝ (Fin n)) (p : HalfSpaceModel n) :
    ‖u - v‖ ≤ rad u p + rad v p := by
  have h := norm_sub_le_norm_sub_add_norm_sub u (horiz p) v
  rw [norm_sub_rev u (horiz p)] at h
  linarith [norm_horiz_sub_le_rad u p, norm_horiz_sub_le_rad v p]

theorem abs_rad_sub_rad_le (u v : EuclideanSpace ℝ (Fin n)) (p : HalfSpaceModel n) :
    |rad u p - rad v p| ≤ ‖u - v‖ := by
  refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
  rw [sub_sub_sub_cancel_left, norm_sub_rev, joinCoord_sub, sub_zero, norm_joinCoord_zero]

theorem abs_rad_sub_rad_le' (u : EuclideanSpace ℝ (Fin n)) (p q : HalfSpaceModel n) :
    |rad u p - rad u q| ≤ ‖p.1 - q.1‖ := by
  refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
  rw [sub_sub_sub_cancel_right]

theorem one_le_axisCosh (p : HalfSpaceModel n) : 1 ≤ axisCosh p := by
  rw [axisCosh, le_div_iff₀ (height_pos' p), one_mul, ← rad_zero]
  exact height_le_rad 0 p

theorem axisCosh_pos (p : HalfSpaceModel n) : 0 < axisCosh p :=
  zero_lt_one.trans_le (one_le_axisCosh p)

/-- The hyperbolic cosine of the distance grows at least like the projection to the axis times
the two cosines of the distances to the axis. -/
theorem cosh_logNorm_sub_le (p q : HalfSpaceModel n) :
    axisCosh p * axisCosh q * (cosh (logNorm p - logNorm q) - 1) ≤ cosh (dist p q) - 1 := by
  have hp := norm_coe_pos p
  have hq := norm_coe_pos q
  have ht := height_pos' p
  have hs := height_pos' q
  rw [cosh_dist, cosh_eq, exp_neg, logNorm, logNorm, exp_sub, exp_log hp, exp_log hq, inv_div,
    axisCosh, axisCosh]
  have h := sq_le_sq' (a := ‖p.1‖ - ‖q.1‖) (b := ‖p.1 - q.1‖)
    (by have := norm_sub_norm_le q.1 p.1; rw [norm_sub_rev] at this; linarith)
    (norm_sub_norm_le p.1 q.1)
  field_simp
  nlinarith

/-- The point of the vertical axis at the height `exp s`. -/
def axisExp (n : ℕ) (s : ℝ) : HalfSpaceModel n :=
  mk' 0 (exp s) (exp_pos s)

@[simp] theorem height_axisExp (s : ℝ) : (axisExp n s).height = exp s := height_mk' _ _ _

@[simp] theorem horiz_axisExp (s : ℝ) : horiz (axisExp n s) = 0 := horiz_mk' _ _ _

/-- The distance of two points of the axis. -/
theorem dist_axisExp (r s : ℝ) : dist (axisExp n r) (axisExp n s) = |r - s| := by
  have h : cosh (dist (axisExp n r) (axisExp n s)) = cosh |r - s| := by
    rw [cosh_dist_horiz, cosh_abs, cosh_eq, exp_neg, exp_sub]
    simp only [horiz_axisExp, height_axisExp, sub_self, norm_zero]
    have := exp_pos r
    have := exp_pos s
    field_simp
    ring
  exact (cosh_strictMonoOn.eq_iff_eq (Set.mem_Ici.2 dist_nonneg) (Set.mem_Ici.2 (abs_nonneg _))).1 h

/-- The distance to the foot on the axis is given by `axisCosh`. -/
theorem cosh_dist_foot (p : HalfSpaceModel n) :
    cosh (dist p (axisExp n (logNorm p))) = axisCosh p := by
  have hp := norm_coe_pos p
  have ht := height_pos' p
  have h : ‖p.1‖ ^ 2 = ‖horiz p‖ ^ 2 + p.height ^ 2 := by
    rw [coe_eq_joinCoord, norm_joinCoord_sq]
  rw [cosh_dist_horiz, axisCosh, horiz_axisExp, sub_zero, height_axisExp, logNorm, exp_log hp]
  field_simp
  nlinarith

/-- Every point of the axis is at least as far as the axis. -/
theorem axisCosh_le_cosh_dist (p : HalfSpaceModel n) (s : ℝ) :
    axisCosh p ≤ cosh (dist p (axisExp n s)) := by
  have ht := height_pos' p
  have hs := exp_pos s
  have h : ‖p.1‖ ^ 2 = ‖horiz p‖ ^ 2 + p.height ^ 2 := by
    rw [coe_eq_joinCoord, norm_joinCoord_sq]
  rw [cosh_dist_horiz, axisCosh, horiz_axisExp, sub_zero, height_axisExp]
  field_simp
  nlinarith [sq_nonneg (‖p.1‖ - exp s)]

theorem dist_foot_le {p : HalfSpaceModel n} {A : ℝ} (hA : 0 ≤ A) (h : axisCosh p ≤ cosh A) :
    dist p (axisExp n (logNorm p)) ≤ A :=
  (cosh_strictMonoOn.le_iff_le (Set.mem_Ici.2 dist_nonneg) (Set.mem_Ici.2 hA)).1
      (by rwa [cosh_dist_foot])

/-- Two points near the axis are nearly as close as their feet. -/
theorem dist_le_logNorm_add {p q : HalfSpaceModel n} {A : ℝ} (hA : 0 ≤ A)
    (hp : axisCosh p ≤ cosh A) (hq : axisCosh q ≤ cosh A) :
    dist p q ≤ |logNorm p - logNorm q| + 2 * A := by
  have h1 := dist_foot_le hA hp
  have h2 := dist_foot_le hA hq
  have h3 := dist_triangle4_right p q (axisExp n (logNorm p)) (axisExp n (logNorm q))
  rw [← dist_axisExp (n := n)]
  linarith [dist_triangle p (axisExp n (logNorm p)) q,
    dist_triangle (axisExp n (logNorm p)) (axisExp n (logNorm q)) q,
    dist_comm (axisExp n (logNorm q)) q]

/-- The translation parallel to the boundary by a vector of `ℝⁿ`. -/
def horizTranslation (a : EuclideanSpace ℝ (Fin n)) : HalfSpaceModel n ≃ᵢ HalfSpaceModel n :=
  translation (joinCoord a 0) (joinCoord_last a 0)

theorem horizTranslation_coe (a : EuclideanSpace ℝ (Fin n)) (p : HalfSpaceModel n) :
    (horizTranslation a p).1 = p.1 + joinCoord a 0 := rfl

theorem height_horizTranslation (a : EuclideanSpace ℝ (Fin n)) (p : HalfSpaceModel n) :
    (horizTranslation a p).height = p.height := by
  simp [height, horizTranslation_coe]

theorem horiz_horizTranslation (a : EuclideanSpace ℝ (Fin n)) (p : HalfSpaceModel n) :
    horiz (horizTranslation a p) = horiz p + a := by
  ext i
  simp [horiz, horizTranslation_coe]

theorem rad_horizTranslation (a u : EuclideanSpace ℝ (Fin n)) (p : HalfSpaceModel n) :
    rad u (horizTranslation a p) = rad (u - a) p := by
  rw [rad, rad, horizTranslation_coe, show joinCoord (u - a) (0 : ℝ) = joinCoord u 0 - joinCoord a 0
    by rw [joinCoord_sub, sub_zero]]
  congr 1
  abel

theorem axisCosh_horizTranslation (a : EuclideanSpace ℝ (Fin n)) (p : HalfSpaceModel n) :
    axisCosh (horizTranslation (-a) p) = rad a p / p.height := by
  rw [axisCosh, ← rad_zero, rad_horizTranslation, zero_sub, neg_neg, height_horizTranslation]

/-- The isometry that takes the half-circle with end points `u` and `v` onto the axis: `u` goes to
the origin and `v` to infinity. -/
def halfCircleToAxis (u v : EuclideanSpace ℝ (Fin n)) : HalfSpaceModel n ≃ᵢ HalfSpaceModel n :=
  ((horizTranslation (-v)).trans inversion).trans
    (horizTranslation (-((‖u - v‖ ^ 2)⁻¹ • (u - v))))

theorem height_inversion (p : HalfSpaceModel n) :
    (inversion p).height = p.height / ‖p.1‖ ^ 2 := by
  change (inversion p).1 (Fin.last n) = p.1 (Fin.last n) / _
  rw [inversion_apply_coe, PiLp.smul_apply, smul_eq_mul, div_eq_inv_mul]

theorem height_halfCircleToAxis (u v : EuclideanSpace ℝ (Fin n)) (p : HalfSpaceModel n) :
    (halfCircleToAxis u v p).height = p.height / rad v p ^ 2 := by
  rw [halfCircleToAxis]
  simp only [IsometryEquiv.trans_apply]
  rw [height_horizTranslation, height_inversion, height_horizTranslation, ← rad_zero,
    rad_horizTranslation, zero_sub, neg_neg]

theorem norm_inv_smul_sub_inv_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖(‖x‖ ^ 2)⁻¹ • x - (‖y‖ ^ 2)⁻¹ • y‖ = ‖x - y‖ / (‖x‖ * ‖y‖) := by
  have hx' := norm_pos_iff.2 hx
  have hy' := norm_pos_iff.2 hy
  have hsq : ‖(‖x‖ ^ 2)⁻¹ • x - (‖y‖ ^ 2)⁻¹ • y‖ ^ 2 = (‖x - y‖ / (‖x‖ * ‖y‖)) ^ 2 := by
    rw [div_pow, norm_sub_sq_real, norm_sub_sq_real]
    simp only [norm_smul, norm_inv, norm_pow, norm_norm, real_inner_smul_left,
      real_inner_smul_right]
    field_simp
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 hsq

theorem norm_halfCircleToAxis {u v : EuclideanSpace ℝ (Fin n)} (huv : u ≠ v) (p : HalfSpaceModel n)
    :
    ‖(halfCircleToAxis u v p).1‖ = rad u p / (rad v p * ‖u - v‖) := by
  set w : EuclideanSpace ℝ (Fin (n + 1)) := joinCoord (u - v) 0 with hw
  have hwn : ‖w‖ = ‖u - v‖ := norm_joinCoord_zero _
  have hw0 : w ≠ 0 := by
    rw [← norm_ne_zero_iff, hwn, norm_ne_zero_iff, sub_ne_zero]
    exact huv
  have h1 : (halfCircleToAxis u v p).1 =
      (‖(horizTranslation (-v) p).1‖ ^ 2)⁻¹ • (horizTranslation (-v) p).1 - (‖w‖ ^ 2)⁻¹ • w := by
    rw [halfCircleToAxis]
    simp only [IsometryEquiv.trans_apply]
    rw [horizTranslation_coe, inversion_apply_coe, hwn, sub_eq_add_neg _ ((‖u - v‖ ^ 2)⁻¹ • w)]
    congr 1
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [hw]
  have h2 : (horizTranslation (-v) p).1 = p.1 - joinCoord v 0 := by
    rw [horizTranslation_coe, sub_eq_add_neg]
    congr 1
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  have h3 : p.1 - joinCoord v 0 - w = p.1 - joinCoord u 0 := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [hw]
  rw [h1, norm_inv_smul_sub_inv_smul (norm_pos_iff.1 (norm_coe_pos _)) hw0, h2, h3, hwn]
  rfl

/-- Nearness to a half-circle. -/
theorem axisCosh_halfCircleToAxis {u v : EuclideanSpace ℝ (Fin n)} (huv : u ≠ v)
    (p : HalfSpaceModel n) :
    axisCosh (halfCircleToAxis u v p) = rad u p * rad v p / (p.height * ‖u - v‖) := by
  have h1 := rad_pos v p
  have h2 : 0 < ‖u - v‖ := norm_pos_iff.2 (sub_ne_zero.2 huv)
  have h3 := height_pos' p
  rw [axisCosh, norm_halfCircleToAxis huv, height_halfCircleToAxis]
  field_simp

/-- Two points with different horizontal coordinates lie on a half-circle: each point `x` of it
satisfies `|x - u| |x - v| = t |u - v|`. -/
theorem exists_halfCircle_through {p q : HalfSpaceModel n} (h : horiz p ≠ horiz q) :
    ∃ u v : EuclideanSpace ℝ (Fin n), u ≠ v ∧ rad u p * rad v p = p.height * ‖u - v‖ ∧
      rad u q * rad v q = q.height * ‖u - v‖ := by
  set d := ‖horiz q - horiz p‖ with hd
  have hd0 : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm h))
  set e : (EuclideanSpace ℝ (Fin n)) := d⁻¹ • (horiz q - horiz p) with he
  have hen : ‖e‖ = 1 := by
    rw [he, norm_smul, norm_inv, norm_of_nonneg hd0.le, ← hd, inv_mul_cancel₀ hd0.ne']
  have hq : horiz q = horiz p + d • e := by
    rw [he, smul_inv_smul₀ hd0.ne']
    abel
  set l := (d ^ 2 + q.height ^ 2 - p.height ^ 2) / (2 * d) with hl
  set R := √(l ^ 2 + p.height ^ 2) with hR
  have ht := height_pos' p
  have hR0 : 0 < R := sqrt_pos.2 (by positivity)
  have hR2 : R ^ 2 = l ^ 2 + p.height ^ 2 := sq_sqrt (by positivity)
  have hR2' : R ^ 2 = (l - d) ^ 2 + q.height ^ 2 := by
    rw [hR2, hl]
    field_simp
    ring
  refine ⟨horiz p + (l - R) • e, horiz p + (l + R) • e, ?_, ?_⟩
  · intro he'
    have : (2 * R) • e = 0 := by
      have := sub_eq_zero.2 he'.symm
      rw [← this]
      module
    rcases smul_eq_zero.1 this with h' | h'
    · linarith
    · simp [h'] at hen
  have huv : ‖horiz p + (l - R) • e - (horiz p + (l + R) • e)‖ = 2 * R := by
    rw [show horiz p + (l - R) • e - (horiz p + (l + R) • e) = (-(2 * R)) • e by module,
      norm_smul, hen, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
  rw [huv]
  have key : ∀ (x : HalfSpaceModel n) (m : ℝ), horiz x = horiz p + m • e →
      R ^ 2 = (l - m) ^ 2 + x.height ^ 2 →
      rad (horiz p + (l - R) • e) x * rad (horiz p + (l + R) • e) x = x.height * (2 * R) := by
    intro x m hx hxR
    have hr : ∀ c : ℝ, rad (horiz p + c • e) x ^ 2 = (m - c) ^ 2 + x.height ^ 2 := fun c => by
      rw [rad_sq, hx, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hen, mul_one,
        Real.norm_eq_abs, sq_abs]
    have h0 : 0 < x.height := height_pos' x
    refine (sq_eq_sq₀ (mul_pos (rad_pos _ _) (rad_pos _ _)).le (by positivity)).1 ?_
    rw [mul_pow, hr, hr]
    linear_combination ((m - l) ^ 2 + x.height ^ 2 - R ^ 2) * (hxR.symm)
  exact ⟨key p 0 (by simp) (by rw [hR2]; ring), key q d hq (by rw [hR2'])⟩

end Hyperbolic.HalfSpaceModel

end
