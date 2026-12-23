/-
The framed immersed sphere of a chain of movies.
-/
import Canon.Lemmas.Knot.AlexanderOne.Chain.Cap
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The sphere of a chain

The strips and the caps of a chain of movies fit to a smooth map of `S² × ℝ²` into `ℝ³ × ℝ`,
whose differential at the points of `S² × 0` is bijective.

## Main definitions

* `Knot.AlexanderOne.Chain.MovieChain`, its `stripAt`, `cap` and `point`.

## Main results

* `Knot.AlexanderOne.Chain.MovieChain.point_eventuallyEq`
* `Knot.AlexanderOne.Chain.MovieChain.contMDiff_point`
* `Knot.AlexanderOne.Chain.MovieChain.bijective_mfderiv_point`
-/

open scoped Manifold ContDiff InnerProductSpace Topology
open Set Real Function Filter Metric Module

noncomputable section

namespace Knot.AlexanderOne.Chain

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- A chain of movies: finitely many thick movies that end at circles stacked on one axis, with a
raise of the height for each. -/
structure MovieChain where
  /-- The number of movies. -/
  pieces : ℕ
  /-- There is one. -/
  pieces_pos : 0 < pieces
  /-- The foot of the axis. -/
  axis : EuclideanSpace ℝ (Fin 3)
  /-- The height at time zero. -/
  base : ℝ
  /-- The slope of the height. -/
  slope : ℝ
  /-- The slope is positive. -/
  slope_pos : 0 < slope
  /-- The curves. -/
  curve : Fin pieces → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)
  /-- The fields. -/
  field : Fin pieces → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)
  /-- The perturbations. -/
  perturb : Fin pieces → Fin 3 → EuclideanSpace ℝ (Fin 3)
  /-- The raises. -/
  raise : Fin pieces → ℝ
  /-- They are not negative. -/
  raise_nonneg : ∀ p, 0 ≤ raise p
  /-- The families are thick. -/
  thick : ∀ p, IsThickFamily (curve p) (field p)
  /-- So are the perturbed families. -/
  cross_ne : ∀ p, ∀ c t a : ℝ, |a| ≤ 1 →
    cross (deriv (branch (curve p) (field p) (perturb p) a c) t) (field p (moveTime c) t) ≠ 0
  /-- The families end at circles on the axis. -/
  curve_one : ∀ p, curve p 1 = axisCircle (axis + (2 * (p : ℝ)) • vert)
  /-- with the vertical field. -/
  field_one : ∀ p, field p 1 = fun _ => vert

namespace MovieChain

variable (Q : MovieChain)

/-- The strip of one movie. -/
def stripAt (p : Fin Q.pieces) : StripData where
  curve := Q.curve p
  field := Q.field p
  perturb := Q.perturb p
  base := Q.base
  slope := Q.slope
  raise := Q.raise p
  shift := 2 * p
  scale := Q.pieces + 1 / 4
  middle := Q.pieces - 1
  thick := Q.thick p
  cross_ne := Q.cross_ne p
  slope_pos := Q.slope_pos
  raise_nonneg := Q.raise_nonneg p
  scale_pos := by positivity

/-- The tube and caps. -/
def cap : CapData where
  axis := Q.axis
  base := Q.base
  slope := Q.slope
  scale := Q.pieces + 1 / 4
  middle := Q.pieces - 1
  reach := (Q.pieces + 1 / 10) / (Q.pieces + 1 / 4)
  turn := (Q.pieces + 1 / 5) / (Q.pieces + 1 / 4)
  slope_pos := Q.slope_pos
  scale_pos := by positivity
  reach_nonneg := by positivity
  reach_lt_turn := by gcongr; norm_num
  turn_lt_one := by rw [div_lt_one (by positivity)]; linarith

/-- The level of a third coordinate. -/
def level (z : ℝ) : ℝ := (Q.pieces + 1 / 4) * z + (Q.pieces - 1)

/-- The strip of the movie `p` in the coordinates of the sphere. -/
def stripMap (p : Fin Q.pieces) (x : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) × ℝ :=
  polarMap (Q.stripAt p).map (planePart x.1, x.1 2, x.2)

open scoped Classical in
/-- **The sphere of the chain**, with its two fibre coordinates. -/
def point (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) × ℝ :=
  if h : ∃ p : Fin Q.pieces, |Q.level ((x.1 : EuclideanSpace ℝ (Fin 3)) 2) - 2 * (p : ℝ)| < 1 then
    Q.stripMap h.choose ((x.1 : EuclideanSpace ℝ (Fin 3)), x.2)
  else Q.cap.map ((x.1 : EuclideanSpace ℝ (Fin 3)), x.2)

/-- A level is near only one movie. -/
theorem eq_of_near {h : ℝ} {p p' : Fin Q.pieces} (hp : |h - 2 * (p : ℝ)| < 1)
    (hp' : |h - 2 * (p' : ℝ)| < 1) : p = p' := by
  have h1 := abs_lt.1 hp
  have h2 := abs_lt.1 hp'
  have : (p : ℕ) < p' + 1 ∧ (p' : ℕ) < p + 1 := by
    constructor <;> (rify; linarith [h1.1, h1.2, h2.1, h2.2])
  exact Fin.ext (by omega)

/-- The third coordinate of a point of the unit sphere is at most one in absolute value. -/
theorem abs_coord_le (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    |(u : EuclideanSpace ℝ (Fin 3)) 2| ≤ 1 := by
  simpa [Real.norm_eq_abs] using
    (PiLp.norm_apply_le (u : EuclideanSpace ℝ (Fin 3)) 2).trans (norm_eq_of_mem_sphere u).le

/-- Near a movie the third coordinate is inside the reach of the tube. -/
theorem abs_lt_reach {z : ℝ} {p : Fin Q.pieces} (hp : |Q.level z - 2 * (p : ℝ)| < 1) :
    |z| < Q.cap.reach := by
  have hn : (p : ℝ) + 1 ≤ Q.pieces := by exact_mod_cast p.2
  have hp0 : (0 : ℝ) ≤ p := by positivity
  obtain ⟨h1, h2⟩ := abs_lt.1 hp
  simp only [level] at h1 h2
  show |z| < (Q.pieces + 1 / 10) / (Q.pieces + 1 / 4)
  rw [lt_div_iff₀ (by positivity)]
  rcases abs_cases z with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> nlinarith

/-- Away from all movies and at the ends time is before `-3/8`. -/
theorem exists_near {z : ℝ} (hz : |z| ≤ 1) (hc : -3 / 8 ≤ levelTime (Q.level z)) :
    ∃ p : Fin Q.pieces, |Q.level z - 2 * (p : ℝ)| < 1 := by
  obtain ⟨z1, z2⟩ := abs_le.1 hz
  set h := Q.level z with hh
  have hlo : -5 / 4 ≤ h := by simp only [hh, level]; nlinarith
  have hhi : h ≤ 2 * Q.pieces - 3 / 4 := by simp only [hh, level]; nlinarith
  set k := ⌊(h + 1) / 2⌋ with hk
  have hk1 := Int.floor_le ((h + 1) / 2)
  have hk2 := Int.lt_floor_add_one ((h + 1) / 2)
  rw [← hk] at hk1 hk2
  have hval : cos (π * (h - 2 * k)) = cos (π * h) := by
    rw [show π * (h - 2 * (k : ℝ)) = π * h - k * (2 * π) by ring, cos_sub_int_mul_two_pi]
  have hbad : ∀ a : ℝ, 3 / 4 ≤ |a| → |a| ≤ 1 → cos (π * a) < -3 / 8 := fun a ha ha' => by
    rw [← cos_abs, abs_mul, abs_of_pos pi_pos]
    have := cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ 3 * π / 4 by positivity)
      (show π * |a| ≤ π by nlinarith [pi_pos]) (show 3 * π / 4 ≤ π * |a| by nlinarith [pi_pos])
    have e : cos (3 * π / 4) = -(√2 / 2) := by
      rw [show 3 * π / 4 = π - π / 4 by ring, cos_pi_sub, cos_pi_div_four]
    have hs : 1 < √2 := by rw [lt_sqrt]; norm_num; norm_num
    linarith
  have hgood : |h - 2 * k| < 3 / 4 := by
    by_contra hb
    push Not at hb
    have := hbad (h - 2 * k) hb (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [hval] at this
    exact absurd hc (not_le.2 this)
  obtain ⟨g1, g2⟩ := abs_lt.1 hgood
  have hk0 : 0 ≤ k := by
    have : (-1 : ℝ) < k := by linarith
    exact_mod_cast this
  have hkn : k < Q.pieces := by
    have : (k : ℝ) < Q.pieces := by linarith
    exact_mod_cast this
  refine ⟨⟨k.toNat, by omega⟩, ?_⟩
  have e : ((k.toNat : ℕ) : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg hk0
  simp only [e]
  linarith

/-- Before time `-3/8` a strip is the tube. -/
theorem stripMap_eq_cap {p : Fin Q.pieces} {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1)
    (hp : |Q.level (u 2) - 2 * (p : ℝ)| < 1) (hc : levelTime (Q.level (u 2)) < -3 / 8)
    (v : EuclideanSpace ℝ (Fin 2)) : Q.stripMap p (u, v) = Q.cap.map (u, v) :=
  (Q.stripAt p).map_eq_capMap Q.cap rfl rfl rfl rfl (Q.curve_one p) (Q.field_one p) hu
    (Q.abs_lt_reach hp) hc v

/-- The sphere on a strip. -/
theorem point_eq_stripMap {p : Fin Q.pieces}
    {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)}
    (hp : |Q.level ((x.1 : EuclideanSpace ℝ (Fin 3)) 2) - 2 * (p : ℝ)| < 1) :
    Q.point x = Q.stripMap p ((x.1 : EuclideanSpace ℝ (Fin 3)), x.2) := by
  have h : ∃ q : Fin Q.pieces, |Q.level ((x.1 : EuclideanSpace ℝ (Fin 3)) 2) - 2 * (q : ℝ)| < 1 :=
    ⟨p, hp⟩
  rw [point, dif_pos h, Q.eq_of_near h.choose_spec hp]

/-- The sphere before time `-3/8`. -/
theorem point_eq_cap {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)}
    (hc : levelTime (Q.level ((x.1 : EuclideanSpace ℝ (Fin 3)) 2)) < -3 / 8) :
    Q.point x = Q.cap.map ((x.1 : EuclideanSpace ℝ (Fin 3)), x.2) := by
  by_cases h : ∃ p : Fin Q.pieces,
      |Q.level ((x.1 : EuclideanSpace ℝ (Fin 3)) 2) - 2 * (p : ℝ)| < 1
  · obtain ⟨p, hp⟩ := h
    rw [Q.point_eq_stripMap hp, Q.stripMap_eq_cap (norm_eq_of_mem_sphere x.1) hp hc]
  · rw [point, dif_neg h]

/-- The third coordinate is continuous. -/
theorem continuous_level :
    Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) =>
      Q.level ((x.1 : EuclideanSpace ℝ (Fin 3)) 2) :=
  (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
    (continuous_subtype_val.comp continuous_fst))).add continuous_const

/-- Near every point the sphere is the tube or one strip. -/
theorem point_eventuallyEq
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) :
    (Q.point =ᶠ[𝓝 x] fun y => Q.cap.map ((y.1 : EuclideanSpace ℝ (Fin 3)), y.2)) ∨
      ∃ p : Fin Q.pieces, |Q.level ((x.1 : EuclideanSpace ℝ (Fin 3)) 2) - 2 * (p : ℝ)| < 1 ∧
        Q.point =ᶠ[𝓝 x] fun y => Q.stripMap p ((y.1 : EuclideanSpace ℝ (Fin 3)), y.2) := by
  by_cases hc : levelTime (Q.level ((x.1 : EuclideanSpace ℝ (Fin 3)) 2)) < -3 / 8
  · refine .inl ?_
    filter_upwards [(contDiff_levelTime.continuous.comp Q.continuous_level).continuousAt
      |>.eventually_lt continuousAt_const hc] with y hy using Q.point_eq_cap hy
  · obtain ⟨p, hp⟩ := Q.exists_near (abs_coord_le x.1) (not_lt.1 hc)
    refine .inr ⟨p, hp, ?_⟩
    filter_upwards [((Q.continuous_level.sub continuous_const).abs).continuousAt.eventually_lt
      continuousAt_const hp] with y hy using Q.point_eq_stripMap hy

/-- Off the axis a strip is smooth. -/
theorem contDiffAt_stripMap (p : Fin Q.pieces) {u : EuclideanSpace ℝ (Fin 3)}
    (hu : planePart u ≠ 0) (v : EuclideanSpace ℝ (Fin 2)) :
    ContDiffAt ℝ ∞ (Q.stripMap p) (u, v) := by
  refine (contDiffAt_polarMap (Q.stripAt p).contDiff_map (Q.stripAt p).periodic_map
    (q := (planePart u, u 2, v)) hu).comp (u, v) ?_
  exact ((planePart.contDiff.comp contDiff_fst).prodMk
    (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_fst).prodMk
      contDiff_snd)).contDiffAt

/-- Near a movie the point is off the axis. -/
theorem planePart_ne_zero {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) {p : Fin Q.pieces}
    (hp : |Q.level (u 2) - 2 * (p : ℝ)| < 1) : planePart u ≠ 0 := fun h => by
  have hz := Q.abs_lt_reach hp
  have h1 := Q.cap.reach_lt_turn.trans Q.cap.turn_lt_one
  have e := norm_planePart hu
  rw [h, norm_zero] at e
  have := sqrt_eq_zero'.1 e.symm
  nlinarith [sq_abs (u 2), abs_nonneg (u 2)]

/-- **The sphere is smooth.** -/
theorem contMDiff_point :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) ∞
      Q.point := fun x => by
  have hι : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2)) ∞
      (fun y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) =>
        ((y.1 : EuclideanSpace ℝ (Fin 3)), y.2)) x :=
    (contMDiff_coe_sphere.comp contMDiff_fst).contMDiffAt.prodMk_space contMDiff_snd.contMDiffAt
  rcases Q.point_eventuallyEq x with h | ⟨p, hp, h⟩
  · exact (Q.cap.contDiff_map.contDiffAt.contMDiffAt.comp x hι).congr_of_eventuallyEq h
  · exact (ContMDiffAt.comp (g := Q.stripMap p) x (Q.contDiffAt_stripMap p
      (Q.planePart_ne_zero (norm_eq_of_mem_sphere x.1) hp) x.2).contMDiffAt
        hι).congr_of_eventuallyEq h

/-- On the sphere a strip has injective differential along the sphere and the fibre. -/
theorem eq_zero_of_fderiv_stripMap_eq_zero {p : Fin Q.pieces} {u ξ : EuclideanSpace ℝ (Fin 3)}
    (hu : ‖u‖ = 1) (hp : |Q.level (u 2) - 2 * (p : ℝ)| < 1) (hξ : ⟪u, ξ⟫_ℝ = 0)
    {w : EuclideanSpace ℝ (Fin 2)} (h : fderiv ℝ (Q.stripMap p) (u, 0) (ξ, w) = 0) :
    ξ = 0 ∧ w = 0 := by
  set ρ := ‖planePart u‖
  set t := (toComplex (planePart u)).arg
  have hne := Q.planePart_ne_zero hu hp
  have hρ : 0 < ρ := norm_pos_iff.2 hne
  have hpol : polarPoint ρ t = planePart u := exists_polarPoint_eq hne
  have hu0 : ρ * cos t = u 0 ∧ ρ * sin t = u 1 := by
    constructor
    · simpa [polarPoint, planePart_apply] using
        congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) hpol
    · simpa [polarPoint, planePart_apply] using
        congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) hpol
  set dρ := ξ 0 * cos t + ξ 1 * sin t
  set dt := (-(ξ 0 * sin t) + ξ 1 * cos t) / ρ
  -- a curve through the point with velocity `(ξ, w)`, read in polar coordinates
  have hF := ((Q.stripAt p).contDiff_map.differentiable (by simp)
    (ρ, t, u 2, 0)).hasFDerivAt.comp_hasDerivAt_of_eq
    (f := fun s : ℝ => (ρ + s * dρ, t + s * dt, u 2 + s * ξ 2, s • w)) (0 : ℝ)
    ((((hasDerivAt_id (0 : ℝ)).mul_const dρ).const_add ρ).prodMk
      ((((hasDerivAt_id (0 : ℝ)).mul_const dt).const_add t).prodMk
        ((((hasDerivAt_id (0 : ℝ)).mul_const (ξ 2)).const_add (u 2)).prodMk
          ((hasDerivAt_id (0 : ℝ)).smul_const w)))) (by simp)
  have hP : HasDerivAt (fun s : ℝ => polarPoint (ρ + s * dρ) (t + s * dt)) (planePart ξ) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => ρ + s * dρ) dρ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const dρ).const_add ρ
    have h2 : HasDerivAt (fun s : ℝ => t + s * dt) dt 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const dt).const_add t
    have hv : ∀ f g : ℝ → ℝ, ∀ f' g', HasDerivAt f f' 0 → HasDerivAt g g' 0 →
        HasDerivAt (fun s => (!₂[f s, g s] : EuclideanSpace ℝ (Fin 2))) !₂[f', g'] 0 := by
      intro f g f' g' hf hg
      have : HasDerivAt (fun s => ![f s, g s]) ![f', g'] 0 :=
        hasDerivAt_pi.2 fun i => by fin_cases i <;> simpa
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt
        0 this
    refine (hv _ _ _ _ (h1.mul h2.cos) (h1.mul h2.sin)).congr_deriv ?_
    rw [planePart_apply]
    simp only [zero_mul, add_zero]
    have hρdt : ρ * dt = -(ξ 0 * sin t) + ξ 1 * cos t := by
      simp only [dt]; field_simp
    have hs := sin_sq_add_cos_sq t
    ext i
    fin_cases i <;> simp [dρ]
    · linear_combination -sin t * hρdt + ξ 0 * hs
    · linear_combination cos t * hρdt + ξ 1 * hs
  have hS := ((Q.contDiffAt_stripMap p hne 0).differentiableAt (by simp)).hasFDerivAt
  have hpolar : HasDerivAt (fun s : ℝ => (Q.stripAt p).map (ρ + s * dρ, t + s * dt,
      u 2 + s * ξ 2, s • w)) (fderiv ℝ (Q.stripMap p) (u, 0) (ξ, w)) 0 := by
    have hd := ((contDiffAt_polarMap (Q.stripAt p).contDiff_map (Q.stripAt p).periodic_map
      (q := (planePart u, u 2, (0 : EuclideanSpace ℝ (Fin 2)))) hne).differentiableAt
        (by simp)).hasFDerivAt
    have hchain := hd.comp (f := fun y : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2) =>
      (planePart y.1, y.1 2, y.2)) (u, 0) ((planePart.hasFDerivAt.comp (u, (0 : EuclideanSpace ℝ
        (Fin 2))) hasFDerivAt_fst).prodMk (((EuclideanSpace.proj (𝕜 := ℝ)
          (2 : Fin 3)).hasFDerivAt.comp (u, (0 : EuclideanSpace ℝ (Fin 2)))
            hasFDerivAt_fst).prodMk hasFDerivAt_snd))
    rw [show Q.stripMap p = _ ∘ _ from rfl]
    erw [hchain.fderiv]
    have hcomp := hd.comp_hasDerivAt_of_eq
      (f := fun s : ℝ => (polarPoint (ρ + s * dρ) (t + s * dt), u 2 + s * ξ 2, s • w)) (0 : ℝ)
      (hP.prodMk ((((hasDerivAt_id (0 : ℝ)).mul_const (ξ 2)).const_add (u 2)).prodMk
        ((hasDerivAt_id (0 : ℝ)).smul_const w))) (by simp [hpol])
    simp only [one_mul, one_smul] at hcomp
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_const.add (continuous_id.mul continuous_const)).continuousAt
      |>.eventually_mem (Ioi_mem_nhds (show (0 : ℝ) < ρ + 0 * dρ by simpa using hρ))] with s hs
    exact (polarMap_polarPoint (Q.stripAt p).periodic_map hs _ _).symm
  have he : fderiv ℝ (Q.stripAt p).map (ρ, t, u 2, 0) (dρ, dt, ξ 2, w) = 0 := by
    simp only [one_mul, one_smul] at hF
    rw [← h]
    exact hF.unique hpolar
  obtain ⟨hdt, hz, hw⟩ := (Q.stripAt p).eq_zero_of_fderiv_map_eq_zero hρ hp.le he
  refine ⟨?_, hw⟩
  have hin : ρ * dρ + u 2 * ξ 2 = 0 := by
    rw [inner_eq_three] at hξ
    simp only [dρ]
    rw [← hξ, ← hu0.1, ← hu0.2]
    ring
  rw [hz, mul_zero, add_zero] at hin
  have hdρ : dρ = 0 := (mul_eq_zero.1 hin).resolve_left hρ.ne'
  have hdt' : -(ξ 0 * sin t) + ξ 1 * cos t = 0 := by
    simpa [dt, hρ.ne'] using hdt
  have hs := sin_sq_add_cos_sq t
  have e0 : ξ 0 = 0 := by linear_combination cos t * hdρ - sin t * hdt' - ξ 0 * hs
  have e1 : ξ 1 = 0 := by linear_combination sin t * hdρ + cos t * hdt' - ξ 1 * hs
  exact PiLp.ext fun i => by fin_cases i <;> simp [e0, e1, hz]

/-- The differential of the inclusion of `S² × ℝ²`. -/
theorem hasMFDerivAt_coe_prod (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
    EuclideanSpace ℝ (Fin 2)) :
    HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2))
      (fun y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) =>
        ((y.1 : EuclideanSpace ℝ (Fin 3)), y.2)) x
      (((show EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) from
          mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) x.1).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))).prod
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))) := by
  have h1 := ((contMDiff_coe_sphere (n := 2) (E := EuclideanSpace ℝ (Fin 3)) (m := ∞)
    x.1).mdifferentiableAt (by simp)).hasMFDerivAt.comp x
      (hasMFDerivAt_fst (I := 𝓡 2) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) x)
  rw [← modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact h1.prodMk (hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) x)

/-- **The differential of the sphere at the core is bijective.** -/
theorem bijective_mfderiv_point (u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) Q.point (u, 0)) := by
  set C := mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) u
  have hinj : Injective (mfderiv ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) Q.point (u, 0)) := by
    refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    have horth : ⟪(u : EuclideanSpace ℝ (Fin 3)), C y.1⟫_ℝ = 0 := by
      have hmem : C y.1 ∈ (ℝ ∙ (u : EuclideanSpace ℝ (Fin 3)))ᗮ := by
        have hr := range_mvfderiv_subtypeVal (E := EuclideanSpace ℝ (Fin 3)) (n := 2) u
        rw [← hr]
        exact ⟨y.1, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 hmem
    suffices hs : C y.1 = 0 ∧ y.2 = 0 by
      exact Prod.ext ((injective_iff_map_eq_zero _).1
        (injective_mvfderiv_subtypeVal_sphere (n := 2) u) _ hs.1) hs.2
    rcases Q.point_eventuallyEq (u, 0) with h | ⟨p, hp, h⟩
    · rw [h.mfderiv_eq] at hy
      have hd := (Q.cap.contDiff_map.differentiable (by simp)
        ((u : EuclideanSpace ℝ (Fin 3)), (0 : EuclideanSpace ℝ (Fin 2)))).hasFDerivAt.hasMFDerivAt
      erw [(hd.comp (u, 0) (hasMFDerivAt_coe_prod (u, 0))).mfderiv] at hy
      exact Q.cap.eq_zero_of_fderiv_map_eq_zero (norm_eq_of_mem_sphere u) horth hy
    · rw [h.mfderiv_eq] at hy
      have hd := ((Q.contDiffAt_stripMap p (Q.planePart_ne_zero (norm_eq_of_mem_sphere u) hp)
        0).differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
      erw [(hd.comp (u, 0) (hasMFDerivAt_coe_prod (u, 0))).mfderiv] at hy
      exact Q.eq_zero_of_fderiv_stripMap_eq_zero (norm_eq_of_mem_sphere u) hp horth hy
  refine ⟨hinj, ?_⟩
  set L : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) × ℝ := mfderiv ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) Q.point (u, 0)
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (L : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 3) × ℝ)) (by simp)).1 hinj

end MovieChain

end Knot.AlexanderOne.Chain
