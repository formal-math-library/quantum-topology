/-
The surface of revolution that joins the strips of a chain.
-/
import Canon.Lemmas.Knot.AlexanderOne.Chain.Strip

/-!
# Caps of chains

Outside its strips a chain is a surface of revolution about its axis, a tube of radius one closed
by two caps, written in the coordinates of the unit sphere.  Its two fields continue those of the
strips: one climbs and one is normal to the surface.

## Main definitions

* `Knot.AlexanderOne.Chain.planePart`, `Knot.AlexanderOne.Chain.CapData`, its `map`.

## Main results

* `Knot.AlexanderOne.Chain.CapData.eq_zero_of_fderiv_map_eq_zero`
* `Knot.AlexanderOne.Chain.StripData.map_eq_capMap`
-/

open scoped ContDiff InnerProductSpace Topology
open Set Real Function Filter

noncomputable section

namespace Knot.AlexanderOne.Chain

/-- The first two coordinates. -/
def planePart : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (0 : Fin 3)).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
    (EuclideanSpace.proj (1 : Fin 3)).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

/-- The horizontal part. -/
def flatPart : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.proj (0 : Fin 3)).smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
    (EuclideanSpace.proj (1 : Fin 3)).smulRight (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))

/-- The coordinates of the first two coordinates. -/
theorem planePart_apply (u : EuclideanSpace ℝ (Fin 3)) : planePart u = !₂[u 0, u 1] := by
  ext i
  fin_cases i <;> simp [planePart]

/-- The coordinates of the horizontal part. -/
theorem flatPart_apply (u : EuclideanSpace ℝ (Fin 3)) : flatPart u = !₂[u 0, u 1, 0] := by
  ext i
  fin_cases i <;> simp [flatPart]

/-- A point of the unit sphere at third coordinate `u 2` is at distance `√(1 - (u 2) ^ 2)` from
the axis. -/
theorem norm_planePart {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) :
    ‖planePart u‖ = √(1 - u 2 ^ 2) := by
  have h := EuclideanSpace.norm_sq_eq u
  rw [hu, Fin.sum_univ_three] at h
  simp only [Real.norm_eq_abs, sq_abs, one_pow] at h
  rw [EuclideanSpace.norm_eq, planePart_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  rw [show u 0 ^ 2 + u 1 ^ 2 = 1 - u 2 ^ 2 by linarith]

/-- Every nonzero point of the plane is given in polar coordinates. -/
theorem exists_polarPoint_eq {w : EuclideanSpace ℝ (Fin 2)} (hw : w ≠ 0) :
    polarPoint ‖w‖ (toComplex w).arg = w := by
  have hz := toComplex_ne_zero hw
  have hn : ‖toComplex w‖ = ‖w‖ := by
    rw [EuclideanSpace.norm_eq, Complex.norm_def, Fin.sum_univ_two]
    simp [toComplex, Complex.normSq_apply, Real.norm_eq_abs, sq]
  have hre := Complex.norm_mul_cos_arg (toComplex w)
  have him := Complex.norm_mul_sin_arg (toComplex w)
  rw [hn] at hre him
  have e0 : (toComplex w).re = w 0 := by simp [toComplex]
  have e1 : (toComplex w).im = w 1 := by simp [toComplex]
  ext i
  fin_cases i
  · simpa [polarPoint] using hre.trans e0
  · simpa [polarPoint] using him.trans e1

/-- The data of the tube and caps of a chain. -/
structure CapData where
  /-- The foot of the axis. -/
  axis : EuclideanSpace ℝ (Fin 3)
  /-- The height at time zero. -/
  base : ℝ
  /-- The slope of the height. -/
  slope : ℝ
  /-- Stretching of levels against the third coordinate of the sphere. -/
  scale : ℝ
  /-- The middle level. -/
  middle : ℝ
  /-- The tube reaches up to this third coordinate. -/
  reach : ℝ
  /-- The caps are round beyond this third coordinate. -/
  turn : ℝ
  /-- The slope is positive. -/
  slope_pos : 0 < slope
  /-- The scale is positive. -/
  scale_pos : 0 < scale
  /-- The tube has positive length. -/
  reach_nonneg : 0 ≤ reach
  /-- It turns after its end. -/
  reach_lt_turn : reach < turn
  /-- It turns before the poles. -/
  turn_lt_one : turn < 1

namespace CapData

variable (C : CapData)

/-- The level of a third coordinate. -/
def level (z : ℝ) : ℝ := C.scale * z + C.middle

/-- The radial factor. -/
def factor : ℝ → ℝ := capFactor C.reach C.turn

/-- The vertical part of the normal field. -/
def tilt (z : ℝ) : ℝ := C.factor z * z - deriv C.factor z * (1 - z ^ 2)

/-- The tube and caps with their two fibre coordinates. -/
def map (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) × ℝ :=
  ((C.axis + C.factor (x.1 2) • flatPart x.1 + C.level (x.1 2) • vert) +
      (x.2 0 * -levelSpeed (C.level (x.1 2))) • vert +
        x.2 1 • (C.scale • flatPart x.1 + C.tilt (x.1 2) • vert),
    C.base + C.slope * levelTime (C.level (x.1 2)) + x.2 0 * C.slope)

/-- The radial factor is smooth. -/
theorem contDiff_factor : ContDiff ℝ ∞ C.factor :=
  contDiff_capFactor C.reach_nonneg C.reach_lt_turn C.turn_lt_one

/-- The tube and caps are smooth. -/
theorem contDiff_map : ContDiff ℝ ∞ C.map := by
  have hz : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) => x.1 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_fst
  have hv : ∀ i, ContDiff ℝ ∞
      fun x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) => x.2 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  have hl : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) =>
      C.level (x.1 2) := (contDiff_const.mul hz).add contDiff_const
  have hf : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) =>
      flatPart x.1 := flatPart.contDiff.comp contDiff_fst
  have ht : ContDiff ℝ ∞ C.tilt :=
    (C.contDiff_factor.mul contDiff_id).sub
      ((contDiff_infty_iff_deriv.1 C.contDiff_factor).2.mul
        (contDiff_const.sub (contDiff_id.pow 2)))
  refine ContDiff.prodMk ?_ ((contDiff_const.add (contDiff_const.mul
    (contDiff_levelTime.comp hl))).add ((hv 0).mul contDiff_const))
  exact (((contDiff_const.add ((C.contDiff_factor.comp hz).smul hf)).add
    (hl.smul contDiff_const)).add (((hv 0).mul
      (((contDiff_sin.comp (contDiff_const.mul hl)).neg).mul contDiff_const).neg).smul
        contDiff_const)).add
    ((hv 1).smul ((hf.const_smul C.scale).add ((ht.comp hz).smul contDiff_const)))

/-- The differential of the tube and caps at a core point. -/
theorem fderiv_map_core (u ξ : EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ C.map (u, 0) (ξ, w) =
      ((ξ 2 * deriv C.factor (u 2)) • flatPart u + C.factor (u 2) • flatPart ξ +
          (ξ 2 * C.scale) • vert + (w 0 * -levelSpeed (C.level (u 2))) • vert +
            w 1 • (C.scale • flatPart u + C.tilt (u 2) • vert),
        C.slope * (ξ 2 * C.scale * levelSpeed (C.level (u 2))) + w 0 * C.slope) := by
  have hd := (C.contDiff_map.differentiable (by simp) (u, 0)).hasFDerivAt
  have hline := hd.comp_hasDerivAt_of_eq (f := fun s : ℝ => (u + s • ξ, s • w)) (0 : ℝ)
    ((((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add u).prodMk
      ((hasDerivAt_id (0 : ℝ)).smul_const w)) (by simp)
  have hs : HasDerivAt (fun s : ℝ => u 2 + s * ξ 2) (ξ 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ξ 2)).const_add (u 2)
  have hflat : HasDerivAt (fun s : ℝ => flatPart u + s • flatPart ξ) (flatPart ξ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (flatPart ξ)).const_add (flatPart u)
  have hfac : HasDerivAt (fun s : ℝ => C.factor (u 2 + s * ξ 2))
      (deriv C.factor (u 2) * ξ 2) 0 :=
    (C.contDiff_factor.differentiable (by simp) (u 2)).hasDerivAt.comp_of_eq 0 hs (by simp)
  have hlev : HasDerivAt (fun s : ℝ => C.level (u 2 + s * ξ 2)) (C.scale * ξ 2) 0 :=
    (hs.const_mul C.scale).add_const C.middle
  have htime : HasDerivAt (fun s : ℝ => levelTime (C.level (u 2 + s * ξ 2)))
      (levelSpeed (C.level (u 2)) * (C.scale * ξ 2)) 0 :=
    (hasDerivAt_levelTime (C.level (u 2))).comp_of_eq 0 hlev (by simp)
  have ht : DifferentiableAt ℝ (fun s : ℝ => C.tilt (u 2 + s * ξ 2)) 0 := by
    have hc : ContDiff ℝ ∞ C.tilt :=
      (C.contDiff_factor.mul contDiff_id).sub
        ((contDiff_infty_iff_deriv.1 C.contDiff_factor).2.mul
          (contDiff_const.sub (contDiff_id.pow 2)))
    exact (hc.differentiable (by simp) _).comp 0 hs.differentiableAt
  have hk : DifferentiableAt ℝ (fun s : ℝ => -levelSpeed (C.level (u 2 + s * ξ 2))) 0 :=
    ((((differentiable_sin.differentiableAt).comp 0
      (hlev.differentiableAt.const_mul π)).neg).mul_const π).neg
  have h1 := ((((hfac.smul hflat).add (hlev.smul_const vert)).const_add C.axis).add
    ((((hasDerivAt_id (0 : ℝ)).mul_const (w 0)).mul hk.hasDerivAt).smul_const vert)).add
    (((hasDerivAt_id (0 : ℝ)).mul_const (w 1)).smul
      ((hflat.const_smul C.scale).add (ht.hasDerivAt.smul_const vert)))
  have h2 := ((htime.const_mul C.slope).const_add C.base).add
    (((hasDerivAt_id (0 : ℝ)).mul_const (w 0)).mul_const C.slope)
  have key := h1.prodMk h2
  simp only [id_eq, zero_mul, add_zero, zero_add, one_mul, zero_smul] at key
  simp only [one_smul] at hline
  refine hline.unique ((key.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall
    fun s => ?_))
  · simp only [Pi.add_apply, Pi.smul_apply, zero_mul, add_zero, zero_smul]
    exact Prod.ext (by module) (by ring)
  · simp [map, add_assoc]

/-- **Injectivity at the points of the unit sphere.** -/
theorem eq_zero_of_fderiv_map_eq_zero {u ξ : EuclideanSpace ℝ (Fin 3)}
    {w : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (hξ : ⟪u, ξ⟫_ℝ = 0)
    (h : fderiv ℝ C.map (u, 0) (ξ, w) = 0) : ξ = 0 ∧ w = 0 := by
  rw [fderiv_map_core] at h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h1
  have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h1
  have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h1
  simp [flatPart_apply, vert] at e0 e1 e2
  simp only [Prod.snd_zero] at h2
  rw [inner_eq_three] at hξ
  have hn := EuclideanSpace.norm_sq_eq u
  rw [hu, Fin.sum_univ_three] at hn
  simp only [Real.norm_eq_abs, sq_abs, one_pow] at hn
  set l := C.factor (u 2)
  set dl := deriv C.factor (u 2)
  set k := levelSpeed (C.level (u 2))
  have hl : 0 < l := capFactor_pos C.reach_nonneg C.reach_lt_turn C.turn_lt_one _
  set Ω := C.tilt (u 2)
  have hΩ : Ω = l * u 2 - dl * (1 - u 2 ^ 2) := rfl
  set α := C.scale
  have hw0 : w 0 = -(ξ 2 * α * k) := by
    have h' : (ξ 2 * α * k + w 0) * C.slope = 0 := by linear_combination h2
    linarith [(mul_eq_zero.1 h').resolve_right C.slope_pos.ne']
  rw [hw0] at e2
  have hs0 : 0 ≤ 1 - u 2 ^ 2 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  -- the vertical and the radial part of the relation
  have A : ξ 2 * (α * (1 + k ^ 2)) + w 1 * Ω = 0 := by linear_combination e2
  have B : -Ω * ξ 2 + w 1 * (α * (1 - u 2 ^ 2)) = 0 := by
    rw [hΩ]
    linear_combination u 0 * e0 + u 1 * e1 - l * hξ + (ξ 2 * dl + w 1 * α) * hn
  have hdet : 0 < α ^ 2 * (1 + k ^ 2) * (1 - u 2 ^ 2) + Ω ^ 2 := by
    have hα2 : 0 < α ^ 2 := by have := C.scale_pos; positivity
    rcases hs0.eq_or_lt with hs | hs
    · have : Ω ≠ 0 := by
        rw [hΩ, ← hs, mul_zero, sub_zero]
        exact mul_ne_zero hl.ne' fun hu2 => by rw [hu2] at hs; norm_num at hs
      rw [← hs, mul_zero, zero_add]
      positivity
    · positivity
  have hξ2 : ξ 2 = 0 := by
    have : ξ 2 * (α ^ 2 * (1 + k ^ 2) * (1 - u 2 ^ 2) + Ω ^ 2) = 0 := by
      linear_combination α * (1 - u 2 ^ 2) * A - Ω * B
    exact (mul_eq_zero.1 this).resolve_right hdet.ne'
  have hw1 : w 1 = 0 := by
    have : w 1 * (α ^ 2 * (1 + k ^ 2) * (1 - u 2 ^ 2) + Ω ^ 2) = 0 := by
      linear_combination Ω * A + α * (1 + k ^ 2) * B
    exact (mul_eq_zero.1 this).resolve_right hdet.ne'
  rw [hξ2, hw1] at e0 e1
  simp [hl.ne'] at e0 e1
  refine ⟨PiLp.ext fun i => ?_, PiLp.ext fun i => ?_⟩
  · fin_cases i <;> simp [hξ2, e0, e1]
  · fin_cases i <;> simp [hw0, hw1, hξ2]

end CapData

/-- **Agreement.** Before time `-3/8` a strip that ends at the circle of its place on the axis is
the tube. -/
theorem StripData.map_eq_capMap (S : StripData) (C : CapData) (hb : S.base = C.base)
    (hsl : S.slope = C.slope) (hsc : S.scale = C.scale) (hmid : S.middle = C.middle)
    (hΓ : S.curve 1 = axisCircle (C.axis + S.shift • vert)) (hW : S.field 1 = fun _ => vert)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) (hr : |u 2| < C.reach)
    (hc : levelTime (C.level (u 2)) < -3 / 8) (v : EuclideanSpace ℝ (Fin 2)) :
    S.map (‖planePart u‖, (toComplex (planePart u)).arg, u 2, v) = C.map (u, v) := by
  set ρ := ‖planePart u‖ with hρdef
  set t := (toComplex (planePart u)).arg with htdef
  have hz1 : |u 2| < 1 := hr.trans (C.reach_lt_turn.trans C.turn_lt_one)
  have hpos : 0 < 1 - u 2 ^ 2 := by nlinarith [sq_abs (u 2), abs_nonneg (u 2)]
  have hρ : ρ = √(1 - u 2 ^ 2) := norm_planePart hu
  have hρ0 : 0 < ρ := hρ ▸ sqrt_pos.2 hpos
  have hlev : S.level (u 2) = C.level (u 2) := by rw [StripData.level, CapData.level, hsc, hmid]
  set c := levelTime (C.level (u 2)) with hcdef
  set a := C.level (u 2) - S.shift with hadef
  have hplace : S.place (u 2) t = (a, c, t) := by simp [StripData.place, hlev, a, c]
  have hsheet : ∀ c' t', c' ≤ -3 / 8 →
      S.sheet (a, c', t') = C.axis + S.shift • vert + circleCurve 1 t' + a • vert := by
    intro c' t' h'
    show branch _ _ _ _ _ _ = _
    rw [branch_of_le h', hΓ, hW]
    rfl
  have hU : fderiv ℝ S.sheet (a, c, t) (0, 1, 0) = 0 := by
    have h := (S.contDiff_sheet.differentiable (by simp) (a, c, t)).hasFDerivAt.comp_hasDerivAt
      (f := fun u : ℝ => (a, u, t)) c
      ((hasDerivAt_const c a).prodMk ((hasDerivAt_id c).prodMk (hasDerivAt_const c t)))
    refine h.unique ((hasDerivAt_const c (C.axis + S.shift • vert + circleCurve 1 t + a • vert)
      ).congr_of_eventuallyEq ?_)
    filter_upwards [eventually_lt_nhds hc] with c' hc' using hsheet c' t hc'.le
  have hX : fderiv ℝ S.sheet (a, c, t) (0, 0, 1) = !₂[-sin t, cos t, 0] := by
    rw [S.fderiv_sheet_angle]
    have : branch S.curve S.field S.perturb a c =
        fun t' => C.axis + S.shift • vert + circleCurve 1 t' + a • vert :=
      funext fun t' => hsheet c t' hc.le
    rw [this]
    simpa using ((hasDerivAt_circleCurve 1 t).const_add (C.axis + S.shift • vert)).add_const
      (a • vert) |>.deriv
  have hWc : S.field (moveTime c) t = vert := by rw [moveTime_of_le hc.le, hW]
  have hh : deriv (height S.base S.slope S.raise) c = C.slope ∧
      height S.base S.slope S.raise c = C.base + C.slope * c := by
    refine ⟨?_, by rw [height_of_le (by linarith), hb, hsl]⟩
    have : height S.base S.slope S.raise =ᶠ[𝓝 c] fun x => S.base + S.slope * x := by
      filter_upwards [eventually_lt_nhds (show c < 1 / 2 by linarith)] with x hx
        using height_of_le hx.le
    rw [this.deriv_eq, hsl]
    simp
  have hfac : C.factor (u 2) = ρ⁻¹ := by
    rw [CapData.factor, capFactor_of_abs_le C.reach_nonneg C.reach_lt_turn hr.le, hρ]
  have htilt : C.tilt (u 2) = 0 := by
    rw [CapData.tilt, CapData.factor,
      (hasDerivAt_capFactor C.reach_nonneg C.reach_lt_turn C.turn_lt_one hr).deriv]
    field_simp
    ring
  have hu0 : ρ * cos t = u 0 ∧ ρ * sin t = u 1 := by
    have hne : planePart u ≠ 0 := fun h => by
      rw [hρdef, h, norm_zero] at hρ0
      exact hρ0.false
    have h := exists_polarPoint_eq hne
    constructor
    · simpa [polarPoint, planePart_apply, ρ, t] using
        congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h
    · simpa [polarPoint, planePart_apply, ρ, t] using
        congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h
  simp only [StripData.map, StripData.core, StripData.climb, StripData.side, hplace, CapData.map,
    hlev, ← hcdef, hU, hX, hWc, hh.1, hh.2, hfac, htilt, hsheet c t hc.le, zero_sub,
    hsc, flatPart_apply, ← hu0.1, ← hu0.2]
  refine Prod.ext ?_ ?_
  · ext i
    fin_cases i <;> simp [cross, vert, circleCurve, a] <;> field_simp
  · simp

end Knot.AlexanderOne.Chain
