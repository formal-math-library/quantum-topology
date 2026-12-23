/-
The part of a chain of movies that runs through one movie.
-/
import Canon.Lemmas.Knot.AlexanderOne.Chain.Profile
import Canon.Lemmas.Knot.AlexanderOne.Chain.ThickFamily
import Canon.Lemmas.Knot.AlexanderOne.PolarMap

/-!
# Strips of chains

A strip runs through one movie: at the level `h` it is the branch of offset `a = h - 2 p` at the
time `cos (π h)`, at the height of that time.  It comes with two fields, one that climbs while it
follows the movie and one across the surface.  At core points the differential in angle, level and
the two fibre coordinates is injective.

## Main definitions

* `Knot.AlexanderOne.Chain.StripData`, its `core`, `climb`, `side` and `map`.

## Main results

* `Knot.AlexanderOne.Chain.StripData.eq_zero_of_fderiv_map_eq_zero`
-/

open scoped ContDiff InnerProductSpace Topology
open Set Real Function Filter

noncomputable section

namespace Knot.AlexanderOne.Chain

/-- The time at a level. -/
def levelTime (h : ℝ) : ℝ := cos (π * h)

/-- The speed of time at a level. -/
def levelSpeed (h : ℝ) : ℝ := -sin (π * h) * π

/-- Time depends smoothly on the level. -/
theorem contDiff_levelTime : ContDiff ℝ ∞ levelTime :=
  contDiff_cos.comp (contDiff_const.mul contDiff_id)

/-- The speed of time. -/
theorem hasDerivAt_levelTime (h : ℝ) : HasDerivAt levelTime (levelSpeed h) h := by
  have hl : HasDerivAt (fun u : ℝ => π * u) π h := by
    simpa using (hasDerivAt_id h).const_mul π
  exact hl.cos

/-- One movie with its place in a chain. -/
structure StripData where
  /-- The curves. -/
  curve : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)
  /-- The fields. -/
  field : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)
  /-- The perturbation. -/
  perturb : Fin 3 → EuclideanSpace ℝ (Fin 3)
  /-- The height at time zero. -/
  base : ℝ
  /-- The slope of the height. -/
  slope : ℝ
  /-- The raise of the height at time one. -/
  raise : ℝ
  /-- Level `h` is read as offset `h - shift`. -/
  shift : ℝ
  /-- Stretching of levels against the third coordinate of the sphere. -/
  scale : ℝ
  /-- The middle level. -/
  middle : ℝ
  /-- The family is thick. -/
  thick : IsThickFamily curve field
  /-- The perturbed family is thick. -/
  cross_ne : ∀ c t a : ℝ, |a| ≤ 1 →
    cross (deriv (branch curve field perturb a c) t) (field (moveTime c) t) ≠ 0
  /-- The slope is positive. -/
  slope_pos : 0 < slope
  /-- The raise is not negative. -/
  raise_nonneg : 0 ≤ raise
  /-- The scale is positive. -/
  scale_pos : 0 < scale

/-- The cross product is homogeneous in its first factor. -/
theorem cross_smul_one (a : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    cross (a • x) y = a • cross x y := by
  simpa using cross_smul_smul a 1 x y

namespace StripData

variable (S : StripData)

/-- The branches as a map of offset, time and angle. -/
def sheet (p : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  branch S.curve S.field S.perturb p.1 p.2.1 p.2.2

/-- The branches are smooth in offset, time and angle. -/
theorem contDiff_sheet : ContDiff ℝ ∞ S.sheet := by
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
  have ht : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
  have hs := (contDiff_moveTime.comp hc).prodMk ht
  exact ((S.thick.contDiff_curve.comp hs).add ((contDiff_moveWeight.comp hc).smul
    ((contDiff_const.add ((contDiff_cos.comp ht).smul contDiff_const)).add
      ((contDiff_sin.comp ht).smul contDiff_const)))).add
    (contDiff_fst.smul (S.thick.contDiff_field.comp hs))

/-- The branches at given offset and time are closed. -/
theorem sheet_add_two_pi (a c t : ℝ) : S.sheet (a, c, t + 2 * π) = S.sheet (a, c, t) :=
  periodic_branch S.thick a c t

/-- The partial derivative of the branches in the offset is the field. -/
theorem fderiv_sheet_offset (a c t : ℝ) :
    fderiv ℝ S.sheet (a, c, t) (1, 0, 0) = S.field (moveTime c) t := by
  have h := (S.contDiff_sheet.differentiable (by simp) (a, c, t)).hasFDerivAt.comp_hasDerivAt
    (f := fun u : ℝ => (u, c, t)) a ((hasDerivAt_id a).prodMk (hasDerivAt_const a (c, t)))
  refine h.unique ?_
  simpa [sheet, branch, Function.comp_def] using
    ((hasDerivAt_id a).smul_const (S.field (moveTime c) t)).const_add
      (movieCurve S.curve S.perturb c t)

/-- The partial derivative of the branches in the angle is the velocity. -/
theorem fderiv_sheet_angle (a c t : ℝ) :
    fderiv ℝ S.sheet (a, c, t) (0, 0, 1) = deriv (branch S.curve S.field S.perturb a c) t := by
  have h := (S.contDiff_sheet.differentiable (by simp) (a, c, t)).hasFDerivAt.comp_hasDerivAt
    (f := fun u : ℝ => (a, c, u)) t
    ((hasDerivAt_const t a).prodMk ((hasDerivAt_const t c).prodMk (hasDerivAt_id t)))
  exact h.deriv.symm

/-- The partial derivatives are periodic in the angle. -/
theorem fderiv_sheet_add_two_pi (a c t : ℝ) :
    fderiv ℝ S.sheet (a, c, t + 2 * π) = fderiv ℝ S.sheet (a, c, t) := by
  have e : (fun p : ℝ × ℝ × ℝ => S.sheet (p + (0, 0, 2 * π))) = S.sheet :=
    funext fun p => by
      obtain ⟨x, y, z⟩ := p
      simpa using S.sheet_add_two_pi x y z
  have h := fderiv_comp_add_right (𝕜 := ℝ) (f := S.sheet) (x := (a, c, t))
    ((0, 0, 2 * π) : ℝ × ℝ × ℝ)
  rw [e] at h
  simpa using h.symm

/-- The level of a third coordinate. -/
def level (z : ℝ) : ℝ := S.scale * z + S.middle

/-- Offset, time and angle at a third coordinate and angle. -/
def place (z t : ℝ) : ℝ × ℝ × ℝ := (S.level z - S.shift, levelTime (S.level z), t)

/-- The core of the strip. -/
def core (z t : ℝ) : EuclideanSpace ℝ (Fin 3) × ℝ :=
  (S.sheet (S.place z t), height S.base S.slope S.raise (levelTime (S.level z)))

/-- The climbing field. -/
def climb (z t : ℝ) : EuclideanSpace ℝ (Fin 3) × ℝ :=
  (fderiv ℝ S.sheet (S.place z t) (0, 1, 0) -
      levelSpeed (S.level z) • S.field (moveTime (levelTime (S.level z))) t,
    deriv (height S.base S.slope S.raise) (levelTime (S.level z)))

/-- The field across the surface at distance `ρ` from the axis of the sphere. -/
def side (ρ z t : ℝ) : EuclideanSpace ℝ (Fin 3) × ℝ :=
  ((S.scale * ρ) • cross (fderiv ℝ S.sheet (S.place z t) (0, 0, 1))
    (S.field (moveTime (levelTime (S.level z))) t), 0)

/-- The strip in polar coordinates of the sphere, with its two fibre coordinates. -/
def map (x : ℝ × ℝ × ℝ × EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) × ℝ :=
  S.core x.2.2.1 x.2.1 + x.2.2.2 0 • S.climb x.2.2.1 x.2.1 +
    x.2.2.2 1 • S.side x.1 x.2.2.1 x.2.1

/-- Places depend smoothly on the coordinates. -/
theorem contDiff_place : ContDiff ℝ ∞ (uncurry S.place) :=
  ((contDiff_const.mul contDiff_fst).add contDiff_const).sub contDiff_const |>.prodMk
    ((contDiff_levelTime.comp ((contDiff_const.mul contDiff_fst).add contDiff_const)).prodMk
      contDiff_snd)

/-- The core is smooth. -/
theorem contDiff_core : ContDiff ℝ ∞ (uncurry S.core) :=
  (S.contDiff_sheet.comp S.contDiff_place).prodMk (contDiff_height.comp
    (contDiff_levelTime.comp ((contDiff_const.mul contDiff_fst).add contDiff_const)))

/-- The climbing field is smooth. -/
theorem contDiff_climb : ContDiff ℝ ∞ (uncurry S.climb) := by
  have hl : ContDiff ℝ ∞ fun p : ℝ × ℝ => S.level p.1 :=
    (contDiff_const.mul contDiff_fst).add contDiff_const
  have hf : ContDiff ℝ ∞ fun p : ℝ × ℝ => S.field (moveTime (levelTime (S.level p.1))) p.2 :=
    S.thick.contDiff_field.comp ((contDiff_moveTime.comp (contDiff_levelTime.comp hl)).prodMk
      contDiff_snd)
  have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ => fderiv ℝ S.sheet (S.place p.1 p.2) (0, 1, 0) :=
    ((S.contDiff_sheet.fderiv_right le_rfl).comp S.contDiff_place).clm_apply contDiff_const
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => levelSpeed (S.level p.1) :=
    ((contDiff_sin.comp (contDiff_const.mul hl)).neg).mul contDiff_const
  have hd : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      deriv (height S.base S.slope S.raise) (levelTime (S.level p.1)) :=
    (contDiff_infty_iff_deriv.1 contDiff_height).2.comp (contDiff_levelTime.comp hl)
  exact (hu.sub (hs.smul hf)).prodMk hd

/-- The field across is smooth. -/
theorem contDiff_side :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => S.side p.1 p.2.1 p.2.2 := by
  have hl : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => S.level p.2.1 :=
    (contDiff_const.mul (contDiff_fst.comp contDiff_snd)).add contDiff_const
  have hf : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
      S.field (moveTime (levelTime (S.level p.2.1))) p.2.2 :=
    S.thick.contDiff_field.comp ((contDiff_moveTime.comp (contDiff_levelTime.comp hl)).prodMk
      (contDiff_snd.comp contDiff_snd))
  have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
      fderiv ℝ S.sheet (S.place p.2.1 p.2.2) (0, 0, 1) :=
    ((S.contDiff_sheet.fderiv_right le_rfl).comp
      (S.contDiff_place.comp contDiff_snd)).clm_apply contDiff_const
  exact ((contDiff_const.mul contDiff_fst).smul (contDiff_cross hu hf)).prodMk contDiff_const

/-- The strip is smooth. -/
theorem contDiff_map : ContDiff ℝ ∞ S.map := by
  have hzt : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ × EuclideanSpace ℝ (Fin 2) => (x.2.2.1, x.2.1) :=
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).prodMk (contDiff_fst.comp contDiff_snd)
  have hv : ∀ i, ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ × EuclideanSpace ℝ (Fin 2) => x.2.2.2 i :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
  exact ((S.contDiff_core.comp hzt).add ((hv 0).smul (S.contDiff_climb.comp hzt))).add
    ((hv 1).smul (S.contDiff_side.comp (contDiff_fst.prodMk hzt)))

/-- The strip is periodic in the angle. -/
theorem periodic_map (ρ : ℝ) (w : ℝ × EuclideanSpace ℝ (Fin 2)) :
    Periodic (fun t => S.map (ρ, t, w)) (2 * π) := fun t => by
  simp [map, core, climb, side, place, fderiv_sheet_add_two_pi, sheet_add_two_pi,
    S.thick.periodic_field _ t]

/-- The velocity of the core in the third coordinate. -/
theorem hasDerivAt_core (z t : ℝ) : HasDerivAt (fun u => S.core u t)
    (S.scale • (S.field (moveTime (levelTime (S.level z))) t +
        levelSpeed (S.level z) • fderiv ℝ S.sheet (S.place z t) (0, 1, 0)),
      S.scale * levelSpeed (S.level z) *
        deriv (height S.base S.slope S.raise) (levelTime (S.level z))) z := by
  have hl : HasDerivAt S.level S.scale z := by
    exact (((hasDerivAt_id z).const_mul S.scale).add_const S.middle).congr_deriv (mul_one _)
  have hc := (hasDerivAt_levelTime (S.level z)).comp z hl
  have hp : HasDerivAt (fun u => S.place u t) (S.scale, levelSpeed (S.level z) * S.scale, 0) z :=
    (hl.sub_const _).prodMk (hc.prodMk (hasDerivAt_const z t))
  have h1 := (S.contDiff_sheet.differentiable (by simp) (S.place z t)).hasFDerivAt.comp_hasDerivAt
    z hp
  have h2 := ((contDiff_height (m := S.base) (A := S.slope) (K := S.raise)).differentiable
    (by simp) (levelTime (S.level z))).hasDerivAt.comp z hc
  refine (h1.prodMk h2).congr_deriv (Prod.ext ?_ ?_)
  · show fderiv ℝ S.sheet (S.place z t) (S.scale, levelSpeed (S.level z) * S.scale, 0) = _
    rw [show ((S.scale, levelSpeed (S.level z) * S.scale, 0) : ℝ × ℝ × ℝ) =
      S.scale • (1, 0, 0) + (levelSpeed (S.level z) * S.scale) • (0, 1, 0) by simp,
      map_add, map_smul, map_smul, place, fderiv_sheet_offset, mul_comm, mul_smul, smul_add]
  · show deriv _ _ * (levelSpeed (S.level z) * S.scale) = _
    ring

/-- The velocity of the core in the angle. -/
theorem hasDerivAt_core_angle (z t : ℝ) : HasDerivAt (fun u => S.core z u)
    (fderiv ℝ S.sheet (S.place z t) (0, 0, 1), 0) t := by
  have h1 := (S.contDiff_sheet.differentiable (by simp) (S.place z t)).hasFDerivAt.comp_hasDerivAt
    (f := fun u : ℝ => S.place z u) t
    ((hasDerivAt_const t _).prodMk ((hasDerivAt_const t _).prodMk (hasDerivAt_id t)))
  exact h1.prodMk (hasDerivAt_const t _)

/-- The differential of the strip at a core point. -/
theorem fderiv_map_core (ρ z t dρ dt dz : ℝ) (dv : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ S.map (ρ, t, z, 0) (dρ, dt, dz, dv) =
      dz • deriv (fun u => S.core u t) z + dt • deriv (fun u => S.core z u) t +
        dv 0 • S.climb z t + dv 1 • S.side ρ z t := by
  have hd := (S.contDiff_map.differentiable (by simp) (ρ, t, z, 0)).hasFDerivAt
  have e : ((dρ, dt, dz, dv) : ℝ × ℝ × ℝ × EuclideanSpace ℝ (Fin 2)) =
      dρ • (1, 0, 0, 0) + dz • (0, 0, 1, 0) + dt • (0, 1, 0, 0) + (0, 0, 0, dv) := by simp
  have hρ := hd.comp_hasDerivAt (f := fun u : ℝ => (u, t, z, (0 : EuclideanSpace ℝ (Fin 2)))) ρ
    ((hasDerivAt_id ρ).prodMk (hasDerivAt_const ρ _))
  have hz := hd.comp_hasDerivAt (f := fun u : ℝ => (ρ, t, u, (0 : EuclideanSpace ℝ (Fin 2)))) z
    ((hasDerivAt_const z _).prodMk ((hasDerivAt_const z _).prodMk
      ((hasDerivAt_id z).prodMk (hasDerivAt_const z _))))
  have ht := hd.comp_hasDerivAt (f := fun u : ℝ => (ρ, u, z, (0 : EuclideanSpace ℝ (Fin 2)))) t
    ((hasDerivAt_const t _).prodMk ((hasDerivAt_id t).prodMk (hasDerivAt_const t _)))
  have hv := hd.comp_hasDerivAt_of_eq (f := fun u : ℝ => (ρ, t, z, u • dv)) (0 : ℝ)
    ((hasDerivAt_const (0 : ℝ) ρ).prodMk ((hasDerivAt_const (0 : ℝ) t).prodMk
      ((hasDerivAt_const (0 : ℝ) z).prodMk ((hasDerivAt_id (0 : ℝ)).smul_const dv))))
    (by simp)
  have hlin : HasDerivAt (fun u : ℝ => S.map (ρ, t, z, u • dv))
      (dv 0 • S.climb z t + dv 1 • S.side ρ z t) 0 := by
    have := ((((hasDerivAt_id (0 : ℝ)).mul_const (dv 0)).smul_const (S.climb z t)).const_add
      (S.core z t)).add (((hasDerivAt_id (0 : ℝ)).mul_const (dv 1)).smul_const (S.side ρ z t))
    simpa [map, Pi.add_def] using this
  have hρ0 : HasDerivAt (fun u : ℝ => S.map (u, t, z, (0 : EuclideanSpace ℝ (Fin 2)))) 0 ρ := by
    simpa [map] using hasDerivAt_const ρ (S.core z t)
  rw [e, map_add, map_add, map_add, map_smul, map_smul, map_smul]
  have eρ : fderiv ℝ S.map (ρ, t, z, 0) (1, 0, 0, 0) = 0 := hρ.unique hρ0
  have ev := hv.unique hlin
  have ez : fderiv ℝ S.map (ρ, t, z, 0) (0, 0, 1, 0) = deriv (fun u => S.core u t) z :=
    hz.deriv.symm.trans (congrArg (fun f => deriv f z) (funext fun u => by simp [map]))
  have et : fderiv ℝ S.map (ρ, t, z, 0) (0, 1, 0, 0) = deriv (fun u => S.core z u) t :=
    ht.deriv.symm.trans (congrArg (fun f => deriv f t) (funext fun u => by simp [map]))
  simp only [one_smul] at ev
  rw [ez, et, eρ, ev, smul_zero, zero_add]
  abel

/-- **Injectivity at core points off the axis.** -/
theorem eq_zero_of_fderiv_map_eq_zero {ρ z t dρ dt dz : ℝ} {dv : EuclideanSpace ℝ (Fin 2)}
    (hρ : 0 < ρ) (ha : |S.level z - S.shift| ≤ 1)
    (h : fderiv ℝ S.map (ρ, t, z, 0) (dρ, dt, dz, dv) = 0) : dt = 0 ∧ dz = 0 ∧ dv = 0 := by
  rw [fderiv_map_core, (S.hasDerivAt_core z t).deriv, (S.hasDerivAt_core_angle z t).deriv] at h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero,
    add_zero, climb, side, Prod.fst_zero, Prod.snd_zero] at h1 h2
  set U := fderiv ℝ S.sheet (S.place z t) (0, 1, 0)
  set X := fderiv ℝ S.sheet (S.place z t) (0, 0, 1)
  set W := S.field (moveTime (levelTime (S.level z))) t
  set k := levelSpeed (S.level z)
  set g := deriv (height S.base S.slope S.raise) (levelTime (S.level z))
  have hg : 0 < g := deriv_height_pos S.slope_pos S.raise_nonneg
  have hv0 : dv 0 = -(dz * (S.scale * k)) := by
    have : (dz * (S.scale * k) + dv 0) * g = 0 := by linear_combination h2
    linarith [(mul_eq_zero.1 this).resolve_right hg.ne']
  have hcr : cross X W ≠ 0 := by
    show cross (fderiv ℝ S.sheet (S.level z - S.shift, _, t) _) _ ≠ 0
    rw [fderiv_sheet_angle]
    exact S.cross_ne _ t _ ha
  have hlin : (dz * S.scale * (1 + k ^ 2)) • W + dt • X +
      (dv 1 * (S.scale * ρ)) • cross X W = 0 := by
    rw [hv0] at h1
    rw [← h1]
    module
  have hcx : ⟪cross X W, X⟫_ℝ = 0 := inner_cross_left X W
  have hcw : ⟪cross X W, W⟫_ℝ = 0 := inner_cross_right X W
  have e1 : dv 1 * (S.scale * ρ) = 0 := by
    have := congrArg (fun y => ⟪cross X W, y⟫_ℝ) hlin
    simp only [inner_add_right, real_inner_smul_right, hcx, hcw, mul_zero, zero_add,
      inner_zero_right] at this
    exact (mul_eq_zero.1 this).resolve_right (inner_self_ne_zero.2 hcr)
  rw [e1, zero_smul, add_zero] at hlin
  have e2 : dt = 0 := by
    have := congrArg (fun y => cross y W) hlin
    simp only [cross_add_left, cross_smul_one, cross_self, smul_zero, zero_add] at this
    exact (smul_eq_zero.1 (this.trans (by ext i; fin_cases i <;> simp [cross]))).resolve_right hcr
  rw [e2, zero_smul, add_zero] at hlin
  have hW : W ≠ 0 := fun hW => hcr (by rw [hW]; ext i; fin_cases i <;> simp [cross])
  have e3 : dz = 0 := by
    have := (smul_eq_zero.1 hlin).resolve_right hW
    rcases mul_eq_zero.1 this with h' | h'
    · exact (mul_eq_zero.1 h').resolve_right S.scale_pos.ne'
    · nlinarith [sq_nonneg k]
  have e4 : dv 1 = 0 :=
    (mul_eq_zero.1 e1).resolve_right (mul_pos S.scale_pos hρ).ne'
  refine ⟨e2, e3, PiLp.ext fun i => ?_⟩
  fin_cases i
  · simpa [e3] using hv0
  · simpa using e4

end StripData

end Knot.AlexanderOne.Chain
