import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.BranchBox
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.PseudoGradient

/-!
# Bending the stable disc of a linear zero

In coordinates in which the field is linear with rate `-1` on the first `j` axes and `1` on the
others, the stable disc is the span of the first `j` axes.  The product of the length of the
stable part and the unstable part is constant along the orbits.  A correction supported in a thin
shell around a sphere of the stable disc turns the points at which this invariant has a given
small value into points of the stable set.  This generalises `Canon.MorseDynamics.pushField`,
which bends the two branches of a saddle of index one.

## Main definitions

* `stablePart j`, `unstablePart j`: the two projections;
* `tubeInvariant j y`: the invariant;
* `tubeShell j x₀ x₁ δ`: the shell;
* `tubePush j x₀ x₁ hδ b`: the correction;
* `tubeCurve x₀ x₁ x₂ s b`: the bent orbit through `x₂ • s + x₂⁻¹ • b`.
-/

noncomputable section

open Set Filter Function Real Canon Canon.MorseDynamics
open scoped Topology ContDiff

namespace HandleCalculus.GeneralPosition

variable {n : ℕ}

/-- The first `j` coordinates of a vector, the others set to zero. -/
def stablePart (j : ℕ) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => WithLp.toLp 2 fun l => if (l : ℕ) < j then y l else 0
      map_add' := fun y z => by ext l; by_cases h : (l : ℕ) < j <;> simp [h]
      map_smul' := fun c y => by ext l; by_cases h : (l : ℕ) < j <;> simp [h] }

/-- The coordinates from `j` on, the others set to zero. -/
def unstablePart (j : ℕ) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearMap.id ℝ _ - stablePart j

variable {j : ℕ}

/-- A coordinate of the stable part. -/
@[simp]
theorem stablePart_apply (y : EuclideanSpace ℝ (Fin n)) (l : Fin n) :
    stablePart j y l = if (l : ℕ) < j then y l else 0 := rfl

/-- A coordinate of the unstable part. -/
@[simp]
theorem unstablePart_apply (y : EuclideanSpace ℝ (Fin n)) (l : Fin n) :
    unstablePart j y l = if (l : ℕ) < j then 0 else y l := by
  simp only [unstablePart, sub_apply, ContinuousLinearMap.coe_id', id_eq, PiLp.sub_apply,
    stablePart_apply]
  split_ifs <;> simp

/-- A vector is the sum of its two parts. -/
theorem stablePart_add_unstablePart (y : EuclideanSpace ℝ (Fin n)) :
    stablePart j y + unstablePart j y = y := by
  ext l
  by_cases h : (l : ℕ) < j <;> simp [h]

/-- The stable part is idempotent. -/
theorem stablePart_stablePart (y : EuclideanSpace ℝ (Fin n)) :
    stablePart j (stablePart j y) = stablePart j y := by
  ext l
  by_cases h : (l : ℕ) < j <;> simp [h]

/-- The stable part of an unstable vector vanishes. -/
theorem stablePart_unstablePart (y : EuclideanSpace ℝ (Fin n)) :
    stablePart j (unstablePart j y) = 0 := by
  ext l
  by_cases h : (l : ℕ) < j <;> simp [h]

/-- The unstable part of a stable vector vanishes. -/
theorem unstablePart_stablePart (y : EuclideanSpace ℝ (Fin n)) :
    unstablePart j (stablePart j y) = 0 := by
  ext l
  by_cases h : (l : ℕ) < j <;> simp [h]

/-- A vector without stable part is its unstable part. -/
theorem unstablePart_eq_self {y : EuclideanSpace ℝ (Fin n)} (h : stablePart j y = 0) :
    unstablePart j y = y := by
  simpa [h] using stablePart_add_unstablePart (j := j) y

/-- Each coordinate is bounded by the lengths of the two parts. -/
theorem abs_apply_le (y : EuclideanSpace ℝ (Fin n)) (l : Fin n) :
    |y l| ≤ max ‖stablePart j y‖ ‖unstablePart j y‖ := by
  by_cases h : (l : ℕ) < j
  · refine le_max_of_le_left ?_
    simpa [h] using PiLp.norm_apply_le (stablePart j y) l
  · refine le_max_of_le_right ?_
    simpa [h] using PiLp.norm_apply_le (unstablePart j y) l

/-- The linear field is the unstable part less the stable part. -/
theorem linField_eq (y : EuclideanSpace ℝ (Fin n)) :
    linField j y = unstablePart j y - stablePart j y := by
  ext l
  by_cases h : (l : ℕ) < j <;> simp [linField_apply, morseSign, h]

/-- The stable part along the linear flow. -/
theorem stablePart_linFlow (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    stablePart j (linFlow j t y) = exp (-t) • stablePart j y := by
  ext l
  by_cases h : (l : ℕ) < j <;> simp [morseSign, h]

/-- The unstable part along the linear flow. -/
theorem unstablePart_linFlow (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    unstablePart j (linFlow j t y) = exp t • unstablePart j y := by
  ext l
  by_cases h : (l : ℕ) < j <;> simp [morseSign, h]

/-- The length of the stable part times the unstable part. -/
def tubeInvariant (j : ℕ) (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ‖stablePart j y‖ • unstablePart j y

/-- The invariant is constant along the linear flow. -/
theorem tubeInvariant_linFlow (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    tubeInvariant j (linFlow j t y) = tubeInvariant j y := by
  rw [tubeInvariant, tubeInvariant, stablePart_linFlow, unstablePart_linFlow, norm_smul,
    Real.norm_eq_abs, abs_exp, smul_smul]
  congr 1
  rw [mul_right_comm, ← exp_add, neg_add_cancel, exp_zero, one_mul]

/-- The invariant is smooth where the stable part does not vanish. -/
theorem contDiffAt_tubeInvariant {y : EuclideanSpace ℝ (Fin n)} (hy : stablePart j y ≠ 0) :
    ContDiffAt ℝ ∞ (tubeInvariant j) y :=
  ((stablePart j).contDiff.contDiffAt.norm ℝ hy).smul (unstablePart j).contDiff.contDiffAt

/-- The shell around the spheres of the stable disc of radii between `x₀` and `x₁`. -/
def tubeShell (j : ℕ) (x₀ x₁ δ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ‖stablePart j y‖ ∈ Icc x₀ x₁ ∧ ‖unstablePart j y‖ ≤ δ}

/-- The correction that bends the stable disc towards the offset `b`. -/
def tubePush (j : ℕ) (x₀ x₁ : ℝ) {δ : ℝ} (hδ : 0 < δ) (b y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (-deriv (ramp x₀ x₁) ‖stablePart j y‖ *
    (⟨δ / 2, δ, by linarith, by linarith⟩ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)))
      (unstablePart j y)) • b

/-- The bent orbit through `x₂ • s + x₂⁻¹ • b`, for a unit stable vector `s`. -/
def tubeCurve (x₀ x₁ x₂ : ℝ) (s b : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  (x₂ * exp (-t)) • s + (ramp x₀ x₁ (x₂ * exp (-t)) / (x₂ * exp (-t))) • b

variable {x₀ x₁ x₂ δ : ℝ} {s b : EuclideanSpace ℝ (Fin n)}

/-- The shell is compact. -/
theorem isCompact_tubeShell : IsCompact (tubeShell j x₀ x₁ δ : Set (EuclideanSpace ℝ (Fin n))) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_Icc.preimage (continuous_norm.comp (stablePart j).continuous)).inter
      (isClosed_le (continuous_norm.comp (unstablePart j).continuous) continuous_const)
  · refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n))) (r := x₁ + δ)).subset
      fun y hy => ?_
    rw [mem_closedBall_zero_iff, ← stablePart_add_unstablePart (j := j) y]
    exact (norm_add_le _ _).trans (add_le_add hy.1.2 hy.2)

/-- The correction vanishes off the shell. -/
theorem tubePush_eq_zero (h : x₀ < x₁) (hδ : 0 < δ) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∉ tubeShell j x₀ x₁ δ) :
    tubePush j x₀ x₁ hδ b y = 0 := by
  rw [tubePush]
  by_cases hI : ‖stablePart j y‖ ∈ Icc x₀ x₁
  · rw [ContDiffBump.zero_of_le_dist, mul_zero, zero_smul]
    rw [dist_zero_right]
    exact (not_le.1 fun h' => hy ⟨hI, h'⟩).le
  · rw [deriv_ramp_eq_zero h hI, neg_zero, zero_mul, zero_smul]

/-- The correction is smooth. -/
theorem contDiff_tubePush (h0 : 0 < x₀) (h : x₀ < x₁) (hδ : 0 < δ) :
    ContDiff ℝ ∞ (tubePush j x₀ x₁ hδ b) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : stablePart j y = 0
  · refine contDiffAt_const.congr_of_eventuallyEq (f := fun _ => (0 : EuclideanSpace ℝ (Fin n)))
      ?_
    filter_upwards [((continuous_norm.comp (stablePart j).continuous).tendsto y).eventually
      (gt_mem_nhds (show ‖stablePart j y‖ < x₀ by simpa [hy] using h0))] with z hz
    exact tubePush_eq_zero h hδ fun hz' => absurd hz'.1.1 (not_le.2 hz)
  · have hd : ContDiff ℝ ∞ (deriv (ramp x₀ x₁)) := (contDiff_infty_iff_deriv.1 contDiff_ramp).2
    exact ((hd.contDiffAt.comp y ((stablePart j).contDiff.contDiffAt.norm ℝ hy)).neg.mul
      ((ContDiffBump.contDiff _).comp (unstablePart j).contDiff).contDiffAt).smul contDiffAt_const

/-- The correction is bounded by a multiple of the offset. -/
theorem exists_norm_tubePush_le (h : x₀ < x₁) :
    ∃ C, 0 ≤ C ∧ ∀ (j : ℕ) {δ : ℝ} (hδ : 0 < δ) (b y : EuclideanSpace ℝ (Fin n)),
      ‖tubePush j x₀ x₁ hδ b y‖ ≤ C * ‖b‖ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc x₀ x₁)
    ((contDiff_ramp (x₀ := x₀) (x₁ := x₁)).continuous_deriv (by simp)).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun j δ hδ b y => ?_⟩
  rw [tubePush, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_nonneg (ContDiffBump.nonneg _)]
  refine mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right (abs_nonneg _) (ContDiffBump.le_one _)).trans ?_) (norm_nonneg _)
  by_cases hI : ‖stablePart j y‖ ∈ Icc x₀ x₁
  · exact (Real.norm_eq_abs _ ▸ hC _ hI).trans (le_max_left _ _)
  · rw [deriv_ramp_eq_zero h hI, abs_zero]
    exact le_max_right _ _

/-- The stable part of the bent orbit. -/
theorem stablePart_tubeCurve (hs : stablePart j s = s) (hb : stablePart j b = 0) (t : ℝ) :
    stablePart j (tubeCurve x₀ x₁ x₂ s b t) = (x₂ * exp (-t)) • s := by
  simp [tubeCurve, map_add, map_smul, hs, hb]

/-- The unstable part of the bent orbit. -/
theorem unstablePart_tubeCurve (hs : stablePart j s = s) (hb : stablePart j b = 0) (t : ℝ) :
    unstablePart j (tubeCurve x₀ x₁ x₂ s b t) =
      (ramp x₀ x₁ (x₂ * exp (-t)) / (x₂ * exp (-t))) • b := by
  have hs' : unstablePart j s = 0 := hs ▸ unstablePart_stablePart s
  simp [tubeCurve, map_add, map_smul, hs', unstablePart_eq_self hb]

/-- The bent orbit stays within `‖b‖ / x₀` of the stable disc. -/
theorem norm_ramp_div_smul_le (h : x₀ < x₁) (h0 : 0 < x₀) (h2 : 0 < x₂) (t : ℝ) :
    ‖(ramp x₀ x₁ (x₂ * exp (-t)) / (x₂ * exp (-t))) • b‖ ≤ ‖b‖ / x₀ := by
  have hu : 0 < x₂ * exp (-t) := mul_pos h2 (exp_pos _)
  rw [norm_smul, norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hu]
  rcases le_or_gt (x₂ * exp (-t)) x₀ with hle | hgt
  · rw [ramp_eq_zero h hle]; simp; positivity
  · rw [div_mul_eq_mul_div, div_le_div_iff₀ hu h0]
    exact mul_le_mul (mul_le_of_le_one_left (norm_nonneg b) (abs_ramp_le_one _)) hgt.le h0.le
      (norm_nonneg b)

/-- The bent orbit, plus a small growing unstable vector, follows the corrected field. -/
theorem hasDerivAt_tubeCurve_add {c : EuclideanSpace ℝ (Fin n)} (hs : stablePart j s = s)
    (hs1 : ‖s‖ = 1) (hb : stablePart j b = 0) (hc : stablePart j c = 0) (h : x₀ < x₁)
    (h0 : 0 < x₀) (h2 : 0 < x₂) (hδ : 0 < δ) (t : ℝ)
    (hbδ : ‖b‖ / x₀ + exp t * ‖c‖ ≤ δ / 2) :
    HasDerivAt (fun u => tubeCurve x₀ x₁ x₂ s b u + exp u • c)
      (linField j (tubeCurve x₀ x₁ x₂ s b t + exp t • c) +
        tubePush j x₀ x₁ hδ b (tubeCurve x₀ x₁ x₂ s b t + exp t • c)) t := by
  have hS : stablePart j (tubeCurve x₀ x₁ x₂ s b t + exp t • c) = (x₂ * exp (-t)) • s := by
    rw [map_add, map_smul, hc, smul_zero, add_zero, stablePart_tubeCurve hs hb]
  have hU : unstablePart j (tubeCurve x₀ x₁ x₂ s b t + exp t • c) =
      (ramp x₀ x₁ (x₂ * exp (-t)) / (x₂ * exp (-t))) • b + exp t • c := by
    rw [map_add, map_smul, unstablePart_eq_self hc, unstablePart_tubeCurve hs hb]
  have hsmall := (norm_add_le ((ramp x₀ x₁ (x₂ * exp (-t)) / (x₂ * exp (-t))) • b)
    (exp t • c)).trans (add_le_add (norm_ramp_div_smul_le h h0 h2 t)
      (le_of_eq (by rw [norm_smul, Real.norm_eq_abs, abs_exp])))
  set x := x₂ * exp (-t) with hx
  have hx0 : 0 < x := mul_pos h2 (exp_pos _)
  have hxd : HasDerivAt (fun u => x₂ * exp (-u)) (-x) t := by
    simpa [hx] using ((hasDerivAt_neg t).exp).const_mul x₂
  have hr : HasDerivAt (ramp x₀ x₁) (deriv (ramp x₀ x₁) x) x :=
    ((contDiff_ramp).differentiable (by simp) x).hasDerivAt
  have hd := ((hxd.smul_const s).add (((hr.comp t hxd).div hxd hx0.ne').smul_const b)).add
    ((Real.hasDerivAt_exp t).smul_const c)
  have hp : tubePush j x₀ x₁ hδ b (tubeCurve x₀ x₁ x₂ s b t + exp t • c) =
      (-deriv (ramp x₀ x₁) x) • b := by
    rw [tubePush, hS, hU, norm_smul, hs1, mul_one, Real.norm_eq_abs, abs_of_pos hx0,
      ContDiffBump.one_of_mem_closedBall _ (mem_closedBall_zero_iff.2 (hsmall.trans hbδ)), mul_one]
  refine hd.congr_deriv ?_
  rw [hp, linField_eq, hS, hU]
  simp only [Function.comp_apply, ← hx]
  match_scalars <;> field_simp
  ring

/-- At time zero the bent orbit is at the chosen point. -/
theorem tubeCurve_zero (h : x₀ < x₁) (h2 : x₁ ≤ x₂) :
    tubeCurve x₀ x₁ x₂ s b 0 = x₂ • s + x₂⁻¹ • b := by
  simp [tubeCurve, ramp_eq_one h h2]

/-- Where the stable radius is at most `x₀` the bent orbit is on the stable disc. -/
theorem tubeCurve_of_le (h : x₀ < x₁) {t : ℝ} (ht : x₂ * exp (-t) ≤ x₀) :
    tubeCurve x₀ x₁ x₂ s b t = (x₂ * exp (-t)) • s := by
  simp [tubeCurve, ramp_eq_zero h ht]

end HandleCalculus.GeneralPosition

end
