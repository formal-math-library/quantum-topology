/-
A small 1-handle near the feet of a given one.
-/
import Canon.Lemmas.FurtherNotions.KirbySlide.RadialCable

/-!
# A small 1-handle over the feet of a standard handle

Over each foot of a standard handle `χ` lies a foot of a small new handle `φ`, so that some of the
rays that leave the feet of `χ` enter those of `φ` radially.

## Main definitions

* `FurtherNotions.RelativeHandlebody.plug σ d T ε e`: the new foot in the coordinates of the given one.
  Its centre has the slopes `(d, 0)` and the distance `2 ^ T`.

## Main results

* `FurtherNotions.RelativeHandlebody.plug_radialPoint`: rays that enter the new foot radially.
-/

open Set Function Metric Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-! ### Pressing space into a half-space -/

/-- A smooth positive function of `z` that decreases and is `-z` for `z ≤ -1 / 4`. -/
def depth (z : ℝ) : ℝ :=
  (1 - Real.smoothTransition (8 * z + 2)) * -z +
    Real.smoothTransition (8 * z + 2) * (8 * (1 + Real.exp z))⁻¹

/-- The function is `-z` for `z ≤ -1 / 4`. -/
theorem depth_of_le {z : ℝ} (h : z ≤ -(1 / 4)) : depth z = -z := by
  rw [depth, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- The function `depth` is smooth. -/
theorem contDiff_depth : ContDiff ℝ ∞ depth := by
  have h : ContDiff ℝ ∞ fun z : ℝ => Real.smoothTransition (8 * z + 2) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)
  exact ((contDiff_const.sub h).mul contDiff_id.neg).add (h.mul
    ((contDiff_const.mul (contDiff_const.add contDiff_id.exp)).inv fun z => by positivity))

/-- The function `depth` is positive. -/
theorem depth_pos (z : ℝ) : 0 < depth z := by
  have h1 := Real.smoothTransition.nonneg (8 * z + 2)
  have h2 : 0 < (8 * (1 + Real.exp z))⁻¹ := by positivity
  obtain h | h := (Real.smoothTransition.le_one (8 * z + 2)).lt_or_eq
  · have h3 : z < -(1 / 8) := by
      by_contra hle
      exact h.ne (Real.smoothTransition.one_of_one_le (by linarith [not_lt.1 hle]))
    exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (by linarith)) (mul_nonneg h1 h2.le)
  · rw [depth, h]
    simpa using h2

/-- The function `depth` has a negative derivative. -/
theorem exists_hasDerivAt_depth (z : ℝ) : ∃ d < 0, HasDerivAt depth d z := by
  have hτ : HasDerivAt (fun z : ℝ => Real.smoothTransition (8 * z + 2))
      (deriv (fun z : ℝ => Real.smoothTransition (8 * z + 2)) z) z := by
    refine DifferentiableAt.hasDerivAt ?_
    exact (Real.smoothTransition.contDiffAt.comp z ((contDiffAt_const.mul contDiffAt_id).add
      contDiffAt_const)).differentiableAt (n := ∞) (by simp)
  have hτ0 : 0 ≤ deriv (fun z : ℝ => Real.smoothTransition (8 * z + 2)) z :=
    Monotone.deriv_nonneg fun a b h => Real.smoothTransition.monotone (by linarith)
  have hτ1 : -(1 / 8) < z → deriv (fun z : ℝ => Real.smoothTransition (8 * z + 2)) z = 0 :=
    fun h => by
      have he : (fun z : ℝ => Real.smoothTransition (8 * z + 2)) =ᶠ[𝓝 z] fun _ => 1 :=
        (eventually_gt_nhds h).mono fun s hs => Real.smoothTransition.one_of_one_le (by linarith)
      exact he.deriv_eq.trans (deriv_const _ _)
  set τ' := deriv (fun z : ℝ => Real.smoothTransition (8 * z + 2)) z
  have he := Real.exp_pos z
  have hg : HasDerivAt (fun z : ℝ => (8 * (1 + Real.exp z))⁻¹)
      (-(8 * Real.exp z) / (8 * (1 + Real.exp z)) ^ 2) z :=
    (((Real.hasDerivAt_exp z).const_add 1).const_mul 8).inv (by positivity)
  have hg0 : -(8 * Real.exp z) / (8 * (1 + Real.exp z)) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (by linarith) (by positivity)
  refine ⟨_, ?_, ((hτ.const_sub 1).mul (hasDerivAt_neg z)).add (hτ.mul hg)⟩
  have h1 := Real.smoothTransition.nonneg (8 * z + 2)
  have h2 := Real.smoothTransition.le_one (8 * z + 2)
  have h3 : 0 ≤ τ' * (-z - (8 * (1 + Real.exp z))⁻¹) := by
    rcases lt_or_ge (-(1 / 8)) z with h | h
    · rw [hτ1 h, zero_mul]
    · refine mul_nonneg hτ0 ?_
      have : (8 * (1 + Real.exp z))⁻¹ ≤ 8⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      linarith
  have h4 : (1 - Real.smoothTransition (8 * z + 2)) * -1 + Real.smoothTransition (8 * z + 2) *
      (-(8 * Real.exp z) / (8 * (1 + Real.exp z)) ^ 2) < 0 := by
    rcases h2.lt_or_eq with h2 | h2
    · exact add_neg_of_neg_of_nonpos (by linarith) (mul_nonpos_of_nonneg_of_nonpos h1 hg0.le)
    · rw [h2]
      linarith
  linarith

/-- The function `depth` is injective. -/
theorem injective_depth : Injective depth :=
  StrictAnti.injective (strictAnti_of_deriv_neg fun z => by
    obtain ⟨d, hd, h⟩ := exists_hasDerivAt_depth z
    rwa [h.deriv])

/-- Space pressed into the lower half-space. -/
def press (w : Space) : Space :=
  !₂[w 0, w 1, -depth (w 2)]

/-- Points with `z ≤ -1 / 4` stay where they are. -/
theorem press_of_le {w : Space} (h : w 2 ≤ -(1 / 4)) : press w = w := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · exact (congrArg Neg.neg (depth_of_le h)).trans (neg_neg _)

/-- The map `press` is smooth. -/
theorem contDiff_press : ContDiff ℝ ∞ press := by
  have h : ∀ i : Fin 3, ContDiff ℝ ∞ (fun v : Space => v i) := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact h 0
  · exact h 1
  · exact (contDiff_depth.comp (h 2)).neg

/-- The map `press` is injective. -/
theorem injective_press : Injective press := fun v w h => by
  ext i
  fin_cases i
  · exact (congrArg (fun v : Space => v 0) h :)
  · exact (congrArg (fun v : Space => v 1) h :)
  · exact injective_depth (neg_injective (congrArg (fun v : Space => v 2) h :))

/-- The map `press` has injective differentials. -/
theorem injective_fderiv_press (w : Space) : Injective (fderiv ℝ press w) := by
  have hd := (contDiff_press.differentiable (by simp) w).hasFDerivAt
  have hc : ∀ i : Fin 3, HasFDerivAt (fun w => press w i)
      ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp (fderiv ℝ press w)) w := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp w hd
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h0 := DFunLike.congr_fun
    ((hc 0).unique (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).hasFDerivAt) v
  have h1 := DFunLike.congr_fun
    ((hc 1).unique (EuclideanSpace.proj 1 : Space →L[ℝ] ℝ).hasFDerivAt) v
  obtain ⟨d, hd0, hd'⟩ := exists_hasDerivAt_depth (w 2)
  have h3 : HasFDerivAt (fun w => press w 2) (-(d • (EuclideanSpace.proj 2 : Space →L[ℝ] ℝ))) w :=
    (HasDerivAt.comp_hasFDerivAt (h₂ := depth) w hd'
      (EuclideanSpace.proj 2 : Space →L[ℝ] ℝ).hasFDerivAt).neg
  have h2 := DFunLike.congr_fun ((hc 2).unique h3) v
  ext i
  fin_cases i
  · simpa [hv] using h0.symm
  · simpa [hv] using h1.symm
  · simpa [hv, hd0.ne] using h2.symm

/-! ### The new foot -/

/-- The radial coordinates of a point pressed into the lower half-space. -/
def pressCoord (w : Space) : (ℝ × ℝ) × ℝ :=
  radialCoord (-1) (press w)

/-- The pressed points lie in the lower half-space. -/
theorem neg_press_pos (w : Space) : 0 < -1 * press w 2 := by
  simpa [press] using depth_pos (w 2)

/-- The coordinates of the pressed point are smooth. -/
theorem contDiff_pressCoord : ContDiff ℝ ∞ pressCoord :=
  contDiff_iff_contDiffAt.2 fun w =>
    (contDiffAt_radialCoord (neg_press_pos w)).comp w contDiff_press.contDiffAt

/-- The point with the coordinates of the pressed point. -/
theorem radialPoint_pressCoord (w : Space) : radialPoint (-1) (pressCoord w) = press w :=
  radialPoint_radialCoord (by norm_num) (neg_press_pos w)

/-- The coordinates of the pressed point determine the point. -/
theorem injective_pressCoord : Injective pressCoord := fun v w h =>
  injective_press (by rw [← radialPoint_pressCoord, h, radialPoint_pressCoord])

/-- The coordinates of the pressed point have injective differentials. -/
theorem injective_fderiv_pressCoord (w : Space) : Injective (fderiv ℝ pressCoord w) := by
  have h1 := (contDiffAt_radialCoord (neg_press_pos w)).differentiableAt (by simp)
  have h2 := contDiff_press.differentiable (by simp) w
  have hn : ∀ᶠ v in 𝓝 (press w), 0 < -1 * v 2 :=
    (continuous_const.mul
      (EuclideanSpace.proj 2 : Space →L[ℝ] ℝ).continuous).continuousAt.eventually
      (lt_mem_nhds (neg_press_pos w))
  rw [show pressCoord = radialCoord (-1) ∘ press from rfl, fderiv_comp w h1 h2]
  exact (injective_fderiv_of_leftInverse h1 ((contDiff_radialPoint (-1)).differentiable (by simp) _)
    (hn.mono fun v hv => radialPoint_radialCoord (by norm_num) hv)).comp (injective_fderiv_press w)

/-- The coordinates of a point that is not moved by `press`. -/
theorem pressCoord_radialPoint {q : (ℝ × ℝ) × ℝ} (h : 1 / 4 ≤ 2 ^ q.2 / slant q.1) :
    pressCoord (radialPoint (-1) q) = q := by
  have h1 := mul_radialPoint_apply_two (σ := -1) (by norm_num) q
  rw [pressCoord, press_of_le (by linarith), radialCoord_radialPoint (by norm_num)]

/-- The coordinates of the new foot: its centre has the slopes `(d, 0)` and the distance `2 ^ T`,
its size is given by `ε`. -/
def plugCoord (d T ε e : ℝ) (q : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  ((d + e * (ε * q.1.1), ε * q.1.2), T - ε * q.2)

/-- A small new foot over a given one, in the coordinates of the latter: its centre has the slopes
`(d, 0)` and the distance `2 ^ T`, its size is given by `ε`, and the sign `e` serves to choose its
orientation. -/
def plug (σ d T ε e : ℝ) (w : Space) : Space :=
  radialPoint σ (plugCoord d T ε e (pressCoord w))

variable {σ d T ε e : ℝ}

/-- The change of coordinates is smooth. -/
theorem contDiff_plugCoord : ContDiff ℝ ∞ (plugCoord d T ε e) := by
  unfold plugCoord
  fun_prop

/-- The new foot is a smooth map. -/
theorem contDiff_plug (σ d T ε e : ℝ) : ContDiff ℝ ∞ (plug σ d T ε e) :=
  (contDiff_radialPoint σ).comp (contDiff_plugCoord.comp contDiff_pressCoord)

/-- The change of coordinates is injective. -/
theorem injective_plugCoord (hε : ε ≠ 0) (he : e ^ 2 = 1) : Injective (plugCoord d T ε e) :=
  fun q q' h => by
    have he0 : e ≠ 0 := fun h => by simp [h] at he
    have h0 := congrArg (fun q : (ℝ × ℝ) × ℝ => q.1.1) h
    have h1 := congrArg (fun q : (ℝ × ℝ) × ℝ => q.1.2) h
    have h2 := congrArg (fun q : (ℝ × ℝ) × ℝ => q.2) h
    simp only [plugCoord, add_right_inj, sub_right_inj] at h0 h1 h2
    exact Prod.ext (Prod.ext (mul_left_cancel₀ hε (mul_left_cancel₀ he0 h0))
      (mul_left_cancel₀ hε h1)) (mul_left_cancel₀ hε h2)

/-- The new foot is an injective map. -/
theorem injective_plug (hσ : σ ^ 2 = 1) (hε : ε ≠ 0) (he : e ^ 2 = 1) :
    Injective (plug σ d T ε e) :=
  (injective_radialPoint hσ).comp ((injective_plugCoord hε he).comp injective_pressCoord)

/-- The new foot has injective differentials. -/
theorem injective_fderiv_plug (hσ : σ ^ 2 = 1) (hε : ε ≠ 0) (he : e ^ 2 = 1) (w : Space) :
    Injective (fderiv ℝ (plug σ d T ε e) w) := by
  have h1 := contDiff_pressCoord.differentiable (by simp) w
  have h2 := (contDiff_plugCoord (d := d) (T := T) (ε := ε) (e := e)).differentiable (by simp)
    (pressCoord w)
  have h3 := (contDiff_radialPoint σ).differentiable (by simp)
    (plugCoord d T ε e (pressCoord w))
  have h4 : Injective (fderiv ℝ (plugCoord d T ε e) (pressCoord w)) := by
    have hg : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ =>
        ((e * (q.1.1 - d) / ε, q.1.2 / ε), (T - q.2) / ε) := by fun_prop
    refine injective_fderiv_of_leftInverse h2 (hg.differentiable (by simp) _)
      (Eventually.of_forall fun q => ?_)
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simp only [plugCoord]
      field_simp
      linear_combination ε * q.1.1 * he
    · simp only [plugCoord]
      field_simp
    · simp only [plugCoord]
      field_simp
      ring
  rw [show plug σ d T ε e = radialPoint σ ∘ plugCoord d T ε e ∘ pressCoord from rfl,
    fderiv_comp w h3 (h2.comp w h1), fderiv_comp w h2 h1]
  exact (injective_fderiv_radialPoint hσ _).comp (h4.comp (injective_fderiv_pressCoord w))

/-- Rays in the plane of the two centres enter the new foot radially. -/
theorem plug_radialPoint {y u : ℝ} (h : 1 / 4 ≤ 2 ^ u / slant (0, y)) :
    plug σ d T ε e (radialPoint (-1) ((0, y), u)) = radialPoint σ ((d, ε * y), T - ε * u) := by
  rw [plug, pressCoord_radialPoint h]
  simp [plugCoord]

/-- The orientation of the new foot may be chosen. -/
theorem exists_det_plug_pos (hσ : σ ^ 2 = 1) (hε : ε ≠ 0) (d T : ℝ) :
    ∃ e : ℝ, e ^ 2 = 1 ∧ ∀ w, 0 < (fderiv ℝ (plug σ d T ε e) w).det := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have h0 : ∀ w, (fderiv ℝ (plug σ d T ε 1) w).det ≠ 0 := fun w h =>
    (LinearMap.bot_lt_ker_of_det_eq_zero h).ne'
      (LinearMap.ker_eq_bot.2 (injective_fderiv_plug hσ hε (one_pow 2) w))
  have hc : Continuous fun w => (fderiv ℝ (plug σ d T ε 1) w).det :=
    ContinuousLinearMap.continuous_det.comp ((contDiff_plug σ d T ε 1).continuous_fderiv hn)
  by_cases h : ∀ w, 0 < (fderiv ℝ (plug σ d T ε 1) w).det
  · exact ⟨1, one_pow 2, h⟩
  obtain ⟨w₀, hw₀⟩ := not_forall.1 h
  have h1 : ∀ w, (fderiv ℝ (plug σ d T ε 1) w).det < 0 := fun w => by
    by_contra hw
    obtain ⟨v, hv⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨w₀, not_lt.1 hw₀⟩ ⟨w, not_lt.1 hw⟩
    exact h0 v hv
  let ρ : Space →L[ℝ] Space := (8 : ℝ) • (footLinear true).toContinuousLinearMap
  have hρ : plug σ d T ε (-1) = plug σ d T ε 1 ∘ ρ := funext fun w => by
    have h2 : ρ w = !₂[-w 0, w 1, w 2] := by
      ext j
      fin_cases j <;> simp [ρ, footLinear] <;> ring
    have h3 : pressCoord (ρ w) = ((-(pressCoord w).1.1, (pressCoord w).1.2), (pressCoord w).2) := by
      rw [h2]
      simp [pressCoord, radialCoord, press, EuclideanSpace.norm_eq, Fin.sum_univ_three, neg_div]
    rw [comp_apply, plug, plug, h3]
    simp [plugCoord]
  have hρd : ρ.det = -1 := by
    have h2 : ρ.det = LinearMap.det ((8 : ℝ) • footLinear true) := rfl
    rw [h2, LinearMap.det_smul, det_footLinear]
    norm_num
  refine ⟨-1, by norm_num, fun w => ?_⟩
  rw [hρ, fderiv_comp w ((contDiff_plug σ d T ε 1).differentiable hn _) ρ.differentiableAt,
    ρ.fderiv]
  have e : ((fderiv ℝ (plug σ d T ε 1) (ρ w)).comp ρ).det =
    (fderiv ℝ (plug σ d T ε 1) (ρ w)).det * ρ.det := LinearMap.det_comp _ _
  rw [e, hρd]
  linarith [h1 (ρ w)]

/-- The new foot is as small as one likes. -/
theorem eventually_plug_mem {N : Set Space} (hN : N ∈ 𝓝 (radialPoint σ ((d, 0), T))) (e : ℝ) :
    ∀ᶠ ε in 𝓝 0, ∀ w ∈ closedBall (0 : Space) 2, plug σ d T ε e w ∈ N := by
  refine (isCompact_closedBall (0 : Space) 2).eventually_forall_of_forall_eventually fun w _ => ?_
  have h : Continuous fun z : ℝ × Space => plug σ d T z.1 e z.2 := by
    have h' : Continuous fun z : ℝ × Space => pressCoord z.2 :=
      contDiff_pressCoord.continuous.comp continuous_snd
    exact (contDiff_radialPoint σ).continuous.comp (((continuous_const.add (continuous_const.mul
      (continuous_fst.mul h'.fst.fst))).prodMk (continuous_fst.mul h'.fst.snd)).prodMk
        (continuous_const.sub (continuous_fst.mul h'.snd)))
  refine h.continuousAt.preimage_mem_nhds ?_
  simpa [plug, plugCoord] using hN

end FurtherNotions.RelativeHandlebody

end
