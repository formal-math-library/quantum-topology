/-
Two plumbed bands on a torus as an oriented spanning surface of genus one.
-/
import Canon.Knot.SeifertMatrix
import Canon.Lemmas.Knot.CassonGordon.TwistSurface
import Canon.Lemmas.Knot.SeifertLevelSet
import Canon.Lemmas.Knot.SeifertMatrixAnnulus
import Canon.Lemmas.Knot.SpanTypeLink
import Canon.Lemmas.FundamentalGroup.HoledTorus
import Canon.Lemmas.Knot.SeifertMatrixIsotopy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The two plumbed bands as a Seifert surface

The edge of the bands `Knot.TwistModel.surface` is the closed curve with, for `C = cos t`,
`S = sin t` and `w = √(1 + 100 C²)`, the polar coordinates

`ρ = 2 - 20 S w / 101`, `(cos θ, sin θ) = ((100 C² - 1) / w², -20 C / w²)`

and the height `z = (200 C² - 99) / 101`.

## Main results

* `Knot.TwistModel.isOrientedSurface`: the bands are an oriented surface of this curve, with the
  normal field pointing into the solid torus.
* `Knot.TwistModel.exists_basis_surface`: the two core circles give a basis of its first homology.
-/

open scoped Manifold ContDiff Topology
open Real Set Filter

noncomputable section

namespace Knot.TwistModel

/-- The function `w` of the edge. -/
def width (t : ℝ) : ℝ := √(1 + 100 * cos t ^ 2)

theorem width_pos (t : ℝ) : 0 < width t := sqrt_pos.2 (by positivity)

theorem sq_width (t : ℝ) : width t ^ 2 = 1 + 100 * cos t ^ 2 := sq_sqrt (by positivity)

/-- The distance of the edge to the axis. -/
def edgeRadius (t : ℝ) : ℝ := 2 - 20 * sin t * width t / 101

/-- The cosine of the longitude of the edge. -/
def edgeCos (t : ℝ) : ℝ := (100 * cos t ^ 2 - 1) / width t ^ 2

/-- The sine of the longitude of the edge. -/
def edgeSin (t : ℝ) : ℝ := -20 * cos t / width t ^ 2

/-- The edge of the bands. -/
def edgeCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[edgeRadius t * edgeCos t, edgeRadius t * edgeSin t, (200 * cos t ^ 2 - 99) / 101]

theorem edgeCos_sq_add_edgeSin_sq (t : ℝ) : edgeCos t ^ 2 + edgeSin t ^ 2 = 1 := by
  have := (width_pos t).ne'
  rw [edgeCos, edgeSin]
  field_simp
  rw [show width t ^ 4 = (width t ^ 2) ^ 2 by ring, sq_width]
  ring

theorem levelEquation_edge (t : ℝ) :
    (edgeRadius t - 2) ^ 2 + ((200 * cos t ^ 2 - 99) / 101) ^ 2 = 1 := by
  rw [edgeRadius]
  linear_combination (400 * sin t ^ 2 / 10201) * sq_width t +
    400 * (1 + 100 * cos t ^ 2) / 10201 * sin_sq_add_cos_sq t

theorem one_le_edgeRadius (t : ℝ) : 1 ≤ edgeRadius t := by
  nlinarith [levelEquation_edge t, sq_nonneg ((200 * cos t ^ 2 - 99) / 101)]

theorem radius_edgeCurve (t : ℝ) : radius (edgeCurve t) = edgeRadius t := by
  have h1 := one_le_edgeRadius t
  have hs : edgeCurve t 0 ^ 2 + edgeCurve t 1 ^ 2 = edgeRadius t ^ 2 := by
    simp only [edgeCurve, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination edgeRadius t ^ 2 * edgeCos_sq_add_edgeSin_sq t
  have h2 := sq_radius (p := edgeCurve t) (by rw [hs]; nlinarith)
  rw [hs] at h2
  exact (sq_eq_sq₀ (radius_pos _).le (by linarith)).1 h2

theorem levelFun_edgeCurve (t : ℝ) : levelFun (edgeCurve t) = 0 := by
  rw [levelFun, radius_edgeCurve]
  simp only [edgeCurve, PiLp.toLp_apply, Matrix.cons_val]
  linarith [levelEquation_edge t]

theorem edgeRadius_sub (t : ℝ) :
    edgeRadius t - edgeRadius t * edgeCos t = 2 * edgeRadius t / width t ^ 2 := by
  have := (width_pos t).ne'
  rw [edgeCos]
  linear_combination (norm := (field_simp; ring)) (edgeRadius t / width t ^ 2) * sq_width t

theorem holeFun_edgeCurve (t : ℝ) : holeFun (edgeCurve t) = 0 := by
  rw [holeFun, radius_edgeCurve]
  simp only [edgeCurve, PiLp.toLp_apply, Matrix.cons_val, Matrix.cons_val_zero]
  rw [edgeRadius_sub, show 1 + (200 * cos t ^ 2 - 99) / 101 = 2 * width t ^ 2 / 101 by
    rw [sq_width]; ring]
  have := (width_pos t).ne'
  field_simp
  ring

theorem edgeCurve_mem (t : ℝ) : edgeCurve t ∈ surface :=
  ⟨levelFun_edgeCurve t, (holeFun_edgeCurve t).ge⟩

theorem exists_cos_sin {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) : ∃ t, cos t = c ∧ sin t = s := by
  have hn : ‖(⟨c, s⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, h, sqrt_one]
  have h0 : (⟨c, s⟩ : ℂ) ≠ 0 := fun h' => by simp [h'] at hn
  refine ⟨Complex.arg ⟨c, s⟩, ?_, ?_⟩
  · rw [Complex.cos_arg h0, hn, div_one]
  · rw [Complex.sin_arg, hn, div_one]

theorem sub_pos_of_holeFun_eq_zero {p : EuclideanSpace ℝ (Fin 3)} (hp : levelFun p = 0)
    (hh : holeFun p = 0) : 0 < radius p - p 0 ∧ 0 < 1 + p 2 := by
  obtain ⟨h1, -, hz, -, h2⟩ := torus_bounds hp
  simp only [holeFun] at hh
  have hx : p 0 ≤ radius p := by nlinarith [sq_nonneg (p 1)]
  have hz' : 0 ≤ 1 + p 2 := by linarith
  constructor
  · rcases hx.eq_or_lt with h | h
    · rw [h, sub_self, zero_mul] at hh
      linarith
    · linarith
  · rcases hz'.eq_or_lt with h | h
    · rw [← h, mul_zero] at hh
      linarith
    · exact h

/-- The cosine and the sine of the parameter are functions of the point of the edge. -/
theorem cos_sin_edgeCurve (t : ℝ) :
    cos t = -edgeCurve t 1 / (10 * (radius (edgeCurve t) - edgeCurve t 0)) ∧
      sin t = -(radius (edgeCurve t) - 2) * 101 / (20 * width t) := by
  rw [radius_edgeCurve]
  simp only [edgeCurve, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hw := (width_pos t).ne'
  have h1 := one_le_edgeRadius t
  have hd := edgeRadius_sub t
  refine ⟨?_, ?_⟩
  · rw [hd, edgeSin]
    field_simp
    ring
  · rw [edgeRadius]
    field_simp
    ring

/-- Every point of the edge of the bands is on the curve. -/
theorem exists_edgeCurve_eq {p : EuclideanSpace ℝ (Fin 3)} (hp : levelFun p = 0)
    (hh : holeFun p = 0) : ∃ t, edgeCurve t = p := by
  obtain ⟨hA, hB⟩ := sub_pos_of_holeFun_eq_zero hp hh
  obtain ⟨h1, -, -, -, h2⟩ := torus_bounds hp
  have hr := radius_pos p
  simp only [levelFun] at hp
  simp only [holeFun] at hh
  set r := radius p
  set C := -p 1 / (10 * (r - p 0)) with hC
  have hw2 : 1 + 100 * C ^ 2 = 2 * r / (r - p 0) := by
    rw [hC]
    field_simp
    linear_combination (-100 : ℝ) * h2
  set w := √(1 + 100 * C ^ 2) with hw
  have hwpos : 0 < w := sqrt_pos.2 (by positivity)
  have hws : w ^ 2 = 1 + 100 * C ^ 2 := sq_sqrt (by positivity)
  have hzB : 1 + p 2 = 2 * (1 + 100 * C ^ 2) / 101 := by
    rw [hw2]
    field_simp
    linear_combination (-101 : ℝ) * hh
  set S := -(r - 2) * 101 / (20 * w) with hS
  have hCS : C ^ 2 + S ^ 2 = 1 := by
    rw [hS]
    field_simp
    rw [hws]
    linear_combination (10201 : ℝ) * hp - (10201 * (p 2 + (200 * C ^ 2 - 99) / 101)) * hzB
  obtain ⟨t, htc, hts⟩ := exists_cos_sin hCS
  refine ⟨t, ?_⟩
  have hwt : width t = w := by rw [width, htc]
  have hrt : edgeRadius t = r := by
    rw [edgeRadius, hts, hwt, hS]
    field_simp
    ring
  have h0 : edgeCos t = p 0 / r := by
    rw [edgeCos, htc, hwt, hws]
    rw [show 100 * C ^ 2 - 1 = 2 * r / (r - p 0) - 2 by linarith, hw2]
    field_simp
    ring
  have h1' : edgeSin t = p 1 / r := by
    rw [edgeSin, htc, hwt, hws, hw2, hC]
    field_simp
    ring
  ext i
  fin_cases i
  · simp [edgeCurve, hrt, h0]
    field_simp
  · simp [edgeCurve, hrt, h1']
    field_simp
  · simp [edgeCurve, htc]
    linarith

theorem edgeCurve_injective {s t : ℝ} (h : edgeCurve s = edgeCurve t) :
    ∃ k : ℤ, s - t = k * (2 * π) := by
  obtain ⟨hcs, hss⟩ := cos_sin_edgeCurve s
  obtain ⟨hct, hst⟩ := cos_sin_edgeCurve t
  rw [h, ← hct] at hcs
  have hw : width s = width t := by rw [width, width, hcs]
  rw [h, hw, ← hst] at hss
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hcs hss)
  exact ⟨k, by linarith⟩

theorem periodic_edgeCurve : Function.Periodic edgeCurve (2 * π) := fun t => by
  simp [edgeCurve, edgeRadius, edgeCos, edgeSin, width]

theorem contDiff_width : ContDiff ℝ ∞ width :=
  (contDiff_const.add (contDiff_const.mul (contDiff_cos.pow 2))).sqrt fun t => by positivity

theorem contDiff_edgeRadius : ContDiff ℝ ∞ edgeRadius :=
  contDiff_const.sub (((contDiff_const.mul contDiff_sin).mul contDiff_width).div_const _)

theorem contDiff_edgeCos : ContDiff ℝ ∞ edgeCos :=
  ((contDiff_const.mul (contDiff_cos.pow 2)).sub contDiff_const).div (contDiff_width.pow 2)
    fun t => (pow_pos (width_pos t) 2).ne'

theorem contDiff_edgeSin : ContDiff ℝ ∞ edgeSin :=
  (contDiff_const.mul contDiff_cos).div (contDiff_width.pow 2)
    fun t => (pow_pos (width_pos t) 2).ne'

theorem contDiff_edgeCurve : ContDiff ℝ ∞ edgeCurve := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_edgeRadius.mul contDiff_edgeCos
  · exact contDiff_edgeRadius.mul contDiff_edgeSin
  · exact ((contDiff_const.mul (contDiff_cos.pow 2)).sub contDiff_const).div_const _

theorem hasDerivAt_width (t : ℝ) :
    HasDerivAt width (-100 * cos t * sin t / width t) t := by
  have h := (((hasDerivAt_cos t).pow 2).const_mul 100).const_add 1
  refine (h.sqrt (by simp only [Pi.pow_apply]; positivity)).congr_deriv ?_
  rw [show width t = √(1 + 100 * cos t ^ 2) from rfl]
  simp only [Pi.pow_apply]
  field_simp
  ring

/-- The derivative of the distance of the edge to the axis. -/
def edgeRadiusDeriv (t : ℝ) : ℝ :=
  -20 / 101 * (cos t * width t - 100 * cos t * sin t ^ 2 / width t)

theorem hasDerivAt_edgeRadius (t : ℝ) : HasDerivAt edgeRadius (edgeRadiusDeriv t) t := by
  refine (((((hasDerivAt_sin t).const_mul 20).mul (hasDerivAt_width t)).div_const 101).const_sub
    2).congr_deriv ?_
  rw [edgeRadiusDeriv]
  field_simp
  ring

theorem hasDerivAt_edgeCos (t : ℝ) :
    HasDerivAt edgeCos (-400 * cos t * sin t / width t ^ 4) t := by
  refine (((((hasDerivAt_cos t).pow 2).const_mul 100).sub_const 1).div ((hasDerivAt_width t).pow 2)
    (pow_pos (width_pos t) 2).ne').congr_deriv ?_
  have := (width_pos t).ne'
  simp only [Pi.pow_apply]
  field_simp
  linear_combination (-200 * sin t * cos t * width t) * sq_width t

theorem hasDerivAt_edgeSin (t : ℝ) :
    HasDerivAt edgeSin (20 * sin t * (1 - 100 * cos t ^ 2) / width t ^ 4) t := by
  refine (((hasDerivAt_cos t).const_mul (-20)).div ((hasDerivAt_width t).pow 2)
    (pow_pos (width_pos t) 2).ne').congr_deriv ?_
  have := (width_pos t).ne'
  simp only [Pi.pow_apply]
  field_simp
  linear_combination (sin t * width t) * sq_width t

/-- The velocity of the edge. -/
def edgeVelocity (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[edgeRadiusDeriv t * edgeCos t + edgeRadius t * (-400 * cos t * sin t / width t ^ 4),
    edgeRadiusDeriv t * edgeSin t + edgeRadius t * (20 * sin t * (1 - 100 * cos t ^ 2) / width t ^ 4),
    -400 * cos t * sin t / 101]

theorem hasDerivAt_edgeCurve (t : ℝ) : HasDerivAt edgeCurve (edgeVelocity t) t := by
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.2 fun i => ?_ : HasDerivAt (fun s => (edgeCurve s).ofLp) _ t)
  fin_cases i
  · exact (hasDerivAt_edgeRadius t).mul (hasDerivAt_edgeCos t)
  · exact (hasDerivAt_edgeRadius t).mul (hasDerivAt_edgeSin t)
  · refine ((((hasDerivAt_cos t).pow 2).const_mul 200).sub_const 99).div_const 101 |>.congr_deriv ?_
    show _ = -400 * cos t * sin t / 101
    push_cast
    ring

theorem edgeVelocity_ne_zero (t : ℝ) : edgeVelocity t ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp [edgeVelocity] at h0 h1 h2
  have hw := width_pos t
  have hr := one_le_edgeRadius t
  rcases h2 with hc | hs
  · have hs1 : sin t ^ 2 = 1 := by nlinarith [sin_sq_add_cos_sq t]
    simp [hc, edgeRadiusDeriv, edgeSin, hw.ne'] at h1
    rcases h1 with h | h
    · linarith
    · nlinarith
  · have hc1 : cos t ^ 2 = 1 := by nlinarith [sin_sq_add_cos_sq t]
    have hc0 : cos t ≠ 0 := fun h => by rw [h] at hc1; norm_num at hc1
    have hE : edgeCos t = 99 / 101 := by
      rw [edgeCos, sq_width, hc1]
      norm_num
    simp [hs, edgeRadiusDeriv, hE, hw.ne', hc0] at h0

/-- The knot that is the edge of the bands. -/
def edgeKnot : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ => edgeCurve) (fun _ => contDiff_edgeCurve) (fun _ => periodic_edgeCurve)
    (fun _ t => by rw [(hasDerivAt_edgeCurve t).deriv]; exact edgeVelocity_ne_zero t)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, edgeCurve_injective h⟩)

theorem carrier_edgeKnot :
    edgeKnot.carrier = {p | levelFun p = 0 ∧ holeFun p = 0} := by
  ext p
  simp only [Link.mem_carrier, edgeKnot, Link.ofContDiff_apply, mem_ofPred_eq]
  refine ⟨?_, fun h => ⟨0, exists_edgeCurve_eq h.1 h.2⟩⟩
  rintro ⟨-, t, rfl⟩
  exact ⟨levelFun_edgeCurve t, holeFun_edgeCurve t⟩

theorem isSurfaceAt_surface {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ surface \ edgeKnot.carrier) :
    IsSurfaceAt surface p := by
  rw [carrier_edgeKnot] at hp
  obtain ⟨⟨hl, hh⟩, hne⟩ := hp
  refine isSurfaceAt_of_levelSet (U := {q | 0 < holeFun q})
    (isOpen_lt continuous_const contDiff_holeFun.continuous)
    (hh.lt_of_ne fun h => hne ⟨hl, h.symm⟩) contDiff_levelFun.contMDiff.contMDiffOn ?_ ?_
  · rw [mfderiv_eq_fderiv]
    intro h
    have h' : fderiv ℝ levelFun p = 0 := h
    have h1 := fderiv_levelFun hl (normal p)
    rw [h', real_inner_self_eq_norm_sq, norm_normal hl] at h1
    simp at h1
  · ext q
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1.1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2.le⟩, h2⟩⟩

theorem isSurfaceWithEdgeAt_surface {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ edgeKnot.carrier) :
    IsSurfaceWithEdgeAt surface edgeKnot.carrier p := by
  rw [carrier_edgeKnot] at hp
  obtain ⟨hl, hh⟩ := hp
  obtain ⟨u, hu0, hu1⟩ := exists_tangent hl hh
  refine isSurfaceWithEdgeAt_of_levelSet (U := univ) isOpen_univ (mem_univ p)
    contDiff_levelFun.contMDiff.contMDiffOn contDiff_holeFun.contMDiff.contMDiffOn
    (v := normal p) (w := u) ?_ ?_ ?_ rfl (by rw [carrier_edgeKnot])
  · rw [mfderiv_eq_fderiv]
    show fderiv ℝ levelFun p (normal p) ≠ 0
    rw [fderiv_levelFun hl, real_inner_self_eq_norm_sq, norm_normal hl]
    norm_num
  · rw [mfderiv_eq_fderiv]
    show fderiv ℝ levelFun p u = 0
    rw [fderiv_levelFun hl, hu0, mul_zero]
  · rw [mfderiv_eq_fderiv]
    show fderiv ℝ holeFun p u ≠ 0
    rw [fderiv_holeFun hl]
    exact hu1.ne'

/-! ### Orientation -/

/-- The product of the two determinants with the same last two rows `ν`, `T`, when `ν` is a unit
vector orthogonal to `T` and the first row of the second is orthogonal to `T`. -/
theorem det_mul_det (a b ν T : EuclideanSpace ℝ (Fin 3)) (hν : inner ℝ ν ν = (1 : ℝ))
    (hνT : inner ℝ ν T = (0 : ℝ)) (hbT : inner ℝ b T = (0 : ℝ)) :
    (Matrix.of ![a.ofLp, ν.ofLp, T.ofLp]).det * (Matrix.of ![b.ofLp, ν.ofLp, T.ofLp]).det =
      inner ℝ T T * (inner ℝ a b - inner ℝ a ν * inner ℝ ν b) := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at *
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Matrix.empty_val', Matrix.cons_val_fin_one]
  linear_combination
    ((T 0 * T 0 + T 1 * T 1 + T 2 * T 2) * (b 0 * a 0 + b 1 * a 1 + b 2 * a 2) -
      (a 0 * T 0 + a 1 * T 1 + a 2 * T 2) * (b 0 * T 0 + b 1 * T 1 + b 2 * T 2)) * hν +
    (-(a 0 * b 0 + a 1 * b 1 + a 2 * b 2) * (T 0 * ν 0 + T 1 * ν 1 + T 2 * ν 2) +
      (a 0 * ν 0 + a 1 * ν 1 + a 2 * ν 2) * (b 0 * T 0 + b 1 * T 1 + b 2 * T 2) +
      (a 0 * T 0 + a 1 * T 1 + a 2 * T 2) * (b 0 * ν 0 + b 1 * ν 1 + b 2 * ν 2)) * hνT -
    (a 0 * T 0 + a 1 * T 1 + a 2 * T 2) * hbT

theorem eq_zero_of_surface_curve {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {w : EuclideanSpace ℝ (Fin 3)} (hγ : ∀ s, 0 ≤ s → γ s ∈ surface)
    (hw : HasDerivWithinAt γ w (Ici 0) 0) : inner ℝ (normal (γ 0)) w = (0 : ℝ) := by
  have hl : levelFun (γ 0) = 0 := (hγ 0 le_rfl).1
  have h1 : HasDerivWithinAt (fun s => levelFun (γ s)) (fderiv ℝ levelFun (γ 0) w) (Ici 0) 0 :=
    (contDiff_levelFun.differentiable (by simp) _).hasFDerivAt.comp_hasDerivWithinAt 0 hw
  have h2 : HasDerivWithinAt (fun s => levelFun (γ s)) 0 (Ici 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Ici (0 : ℝ)) (0 : ℝ)).congr (fun s hs => (hγ s hs).1) hl
  have h3 := (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ h1 h2
  rw [fderiv_levelFun hl] at h3
  linarith

theorem inner_normal_edgeVelocity (t : ℝ) :
    inner ℝ (normal (edgeCurve t)) (edgeVelocity t) = (0 : ℝ) := by
  have h : HasDerivWithinAt (fun s => edgeCurve (t + s)) (edgeVelocity t) (Ici 0) 0 := by
    have h3 : HasDerivAt edgeCurve (edgeVelocity t) (t + 0) := by
      rw [add_zero]; exact hasDerivAt_edgeCurve t
    exact (HasDerivAt.comp_const_add t 0 h3).hasDerivWithinAt
  simpa using eq_zero_of_surface_curve (fun s _ => edgeCurve_mem (t + s)) h

theorem inner_holeGrad_edgeVelocity (t : ℝ) :
    inner ℝ (holeGrad (edgeCurve t)) (edgeVelocity t) = (0 : ℝ) := by
  rw [← fderiv_holeFun (levelFun_edgeCurve t)]
  have h := (contDiff_holeFun.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_edgeCurve t)
  exact h.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun s => holeFun_edgeCurve s))

/-- The orientation determinant of the edge. -/
def edgeDet (t : ℝ) : ℝ :=
  (Matrix.of ![(holeGrad (edgeCurve t)).ofLp, (normal (edgeCurve t)).ofLp,
    (edgeVelocity t).ofLp]).det

theorem edgeDet_ne_zero (t : ℝ) : edgeDet t ≠ 0 := by
  have hl := levelFun_edgeCurve t
  have hν : inner ℝ (normal (edgeCurve t)) (normal (edgeCurve t)) = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, norm_normal hl, one_pow]
  intro h
  have key := det_mul_det (holeGrad (edgeCurve t)) _ _ _ hν (inner_normal_edgeVelocity t)
    (inner_holeGrad_edgeVelocity t)
  rw [show (Matrix.of ![(holeGrad (edgeCurve t)).ofLp, (normal (edgeCurve t)).ofLp,
    (edgeVelocity t).ofLp]).det = 0 from h, mul_zero] at key
  obtain ⟨u, hu0, hu1⟩ := exists_tangent hl (holeFun_edgeCurve t)
  set g := holeGrad (edgeCurve t)
  set ν := normal (edgeCurve t)
  rcases mul_eq_zero.1 key.symm with h' | h'
  · exact edgeVelocity_ne_zero t (inner_self_eq_zero.1 h')
  · have : g - inner ℝ g ν • ν = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℝ)]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial]
      rw [real_inner_comm g ν] at h' ⊢
      rw [hν]
      linarith
    rw [sub_eq_zero] at this
    rw [this, inner_smul_left, hu0, mul_zero] at hu1
    exact lt_irrefl _ hu1

theorem continuous_edgeVelocity : Continuous edgeVelocity := by
  have h := contDiff_edgeCurve.continuous_deriv (by simp)
  rwa [show deriv edgeCurve = edgeVelocity from funext fun t => (hasDerivAt_edgeCurve t).deriv] at h

theorem continuous_holeGrad : Continuous holeGrad := by
  have hr := contDiff_radius.continuous
  have hne : ∀ p, radius p ≠ 0 := fun p => (radius_pos p).ne'
  unfold holeGrad
  fun_prop (disch := exact hne _)

theorem edgeDet_pos (t : ℝ) : 0 < edgeDet t := by
  have h0 : 0 < edgeDet (π / 2) := by
    simp only [edgeDet, Matrix.det_fin_three]
    simp [holeGrad, normal, radius_edgeCurve, edgeVelocity]
    simp [edgeCurve, edgeRadiusDeriv, edgeRadius, edgeCos, edgeSin, width]
    norm_num
  have hcont : Continuous edgeDet := by
    have h1 := continuous_holeGrad.comp contDiff_edgeCurve.continuous
    have h2 := contDiff_normal.continuous.comp contDiff_edgeCurve.continuous
    have h3 := continuous_edgeVelocity
    rw [show edgeDet = fun t => (Matrix.of ![(holeGrad (edgeCurve t)).ofLp,
      (normal (edgeCurve t)).ofLp, (edgeVelocity t).ofLp]).det from rfl]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    simp only [Function.comp_def] at h1 h2
    have hc := fun (i : Fin 3) => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
    exact (((((((hc 0).comp h1).mul ((hc 1).comp h2)).mul ((hc 2).comp h3)).sub
      ((((hc 0).comp h1).mul ((hc 2).comp h2)).mul ((hc 1).comp h3))).sub
      ((((hc 1).comp h1).mul ((hc 0).comp h2)).mul ((hc 2).comp h3))).add
      ((((hc 1).comp h1).mul ((hc 2).comp h2)).mul ((hc 0).comp h3))).add
      ((((hc 2).comp h1).mul ((hc 0).comp h2)).mul ((hc 1).comp h3)) |>.sub
      ((((hc 2).comp h1).mul ((hc 1).comp h2)).mul ((hc 0).comp h3))
  by_contra hle
  rw [not_lt] at hle
  obtain ⟨s, hs⟩ := isPreconnected_univ.intermediate_value (mem_univ t) (mem_univ (π / 2))
    hcont.continuousOn (show (0 : ℝ) ∈ Icc _ _ from ⟨hle, h0.le⟩)
  exact edgeDet_ne_zero s hs.2

/-- Along the edge the vector `normal × edgeVelocity` points into the bands. -/
theorem det_nonneg {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {w : EuclideanSpace ℝ (Fin 3)} (hγ : ∀ s, 0 ≤ s → γ s ∈ surface)
    (hw : HasDerivWithinAt γ w (Ici 0) 0) {t : ℝ} (h0 : γ 0 = edgeCurve t) :
    0 ≤ (Matrix.of ![w.ofLp, (normal (γ 0)).ofLp, (edgeVelocity t).ofLp]).det := by
  have hn := eq_zero_of_surface_curve hγ hw
  have hl : levelFun (edgeCurve t) = 0 := levelFun_edgeCurve t
  have hg : 0 ≤ inner ℝ (holeGrad (edgeCurve t)) w := by
    rw [← fderiv_holeFun hl, ← h0]
    have h1 : HasDerivWithinAt (fun s => -holeFun (γ s)) (-fderiv ℝ holeFun (γ 0) w) (Ici 0) 0 :=
      ((contDiff_holeFun.differentiable (by simp) _).hasFDerivAt.comp_hasDerivWithinAt 0 hw).neg
    have := nonpos_of_hasDerivWithinAt_Ici h1 fun s hs => by
      have h2 : holeFun (γ 0) = 0 := by rw [h0]; exact holeFun_edgeCurve t
      simpa [h2] using (hγ s hs).2
    linarith
  rw [h0] at hn ⊢
  have hν : inner ℝ (normal (edgeCurve t)) (normal (edgeCurve t)) = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, norm_normal hl, one_pow]
  have key := det_mul_det w _ _ _ hν (inner_normal_edgeVelocity t) (inner_holeGrad_edgeVelocity t)
  rw [real_inner_comm (normal (edgeCurve t)) w, hn, zero_mul, sub_zero,
    real_inner_comm (holeGrad (edgeCurve t)) w] at key
  exact nonneg_of_mul_nonneg_left (key ▸ mul_nonneg real_inner_self_nonneg hg) (edgeDet_pos t)

/-! ### The angle coordinates -/

/-- The angle coordinates of the bands. -/
def angleSet : Set (Circle × Circle) :=
  {p | (1 + (p.1 : ℂ).re) * (1 + (p.2 : ℂ).re) ≤ 4 / 101}

/-- The point of the torus with given angle coordinates. -/
def anglePoint (p : Circle × Circle) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-(2 - (p.2 : ℂ).im) * (p.1 : ℂ).re, -(2 - (p.2 : ℂ).im) * (p.1 : ℂ).im, (p.2 : ℂ).re]

theorem re_mem (a : Circle) : -1 ≤ (a : ℂ).re ∧ (a : ℂ).re ≤ 1 ∧ -1 ≤ (a : ℂ).im ∧
    (a : ℂ).im ≤ 1 ∧ (a : ℂ).re ^ 2 + (a : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe a
  rw [Complex.normSq_apply] at h
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by linarith⟩

theorem radius_anglePoint (p : Circle × Circle) :
    radius (anglePoint p) = 2 - (p.2 : ℂ).im := by
  obtain ⟨-, -, -, h4, -⟩ := re_mem p.2
  obtain ⟨-, -, -, -, ha⟩ := re_mem p.1
  have hs : anglePoint p 0 ^ 2 + anglePoint p 1 ^ 2 = (2 - (p.2 : ℂ).im) ^ 2 := by
    simp only [anglePoint, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (2 - (p.2 : ℂ).im) ^ 2 * ha
  have h2 := sq_radius (p := anglePoint p) (by rw [hs]; nlinarith)
  rw [hs] at h2
  exact (sq_eq_sq₀ (radius_pos _).le (by linarith)).1 h2

theorem levelFun_anglePoint (p : Circle × Circle) : levelFun (anglePoint p) = 0 := by
  obtain ⟨-, -, -, -, hb⟩ := re_mem p.2
  rw [levelFun, radius_anglePoint]
  simp only [anglePoint, PiLp.toLp_apply, Matrix.cons_val]
  linear_combination hb

theorem holeFun_anglePoint (p : Circle × Circle) : holeFun (anglePoint p) =
    (2 - (p.2 : ℂ).im) * (4 / 101 - (1 + (p.1 : ℂ).re) * (1 + (p.2 : ℂ).re)) := by
  rw [holeFun, radius_anglePoint]
  simp only [anglePoint, PiLp.toLp_apply, Matrix.cons_val, Matrix.cons_val_zero]
  ring

theorem anglePoint_mem_surface_iff (p : Circle × Circle) :
    anglePoint p ∈ surface ↔ p ∈ angleSet := by
  obtain ⟨-, -, -, h4, -⟩ := re_mem p.2
  simp only [surface, angleSet, mem_ofPred_eq, levelFun_anglePoint, holeFun_anglePoint, true_and]
  constructor <;> intro h <;> nlinarith

theorem isCompact_angleSet : IsCompact angleSet :=
  (isClosed_le (by fun_prop) continuous_const).isCompact

theorem continuous_anglePoint : Continuous anglePoint := by
  unfold anglePoint
  fun_prop

theorem anglePoint_injective : Function.Injective anglePoint := by
  intro p q h
  have hr := congrArg radius h
  rw [radius_anglePoint, radius_anglePoint] at hr
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp only [anglePoint, PiLp.toLp_apply, Matrix.cons_val, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h0 h1 h2
  obtain ⟨-, -, -, h4, -⟩ := re_mem p.2
  rw [← hr] at h0 h1
  have hne : -(2 - (p.2 : ℂ).im) ≠ 0 := by linarith
  exact Prod.ext (Circle.ext (Complex.ext (mul_left_cancel₀ hne h0) (mul_left_cancel₀ hne h1)))
    (Circle.ext (Complex.ext h2 (by linarith)))

theorem exists_circle {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    ∃ a : Circle, (a : ℂ).re = c ∧ (a : ℂ).im = s := by
  obtain ⟨t, hc, hs⟩ := exists_cos_sin h
  exact ⟨Circle.exp t, by rw [Circle.re_exp, hc], by rw [Circle.im_exp, hs]⟩

theorem image_anglePoint : anglePoint '' angleSet = surface := by
  ext p
  refine ⟨?_, fun hp => ?_⟩
  · rintro ⟨q, hq, rfl⟩
    exact (anglePoint_mem_surface_iff q).2 hq
  · have hl := hp.1
    obtain ⟨h1, -, -, -, h2⟩ := torus_bounds hl
    simp only [levelFun] at hl
    obtain ⟨b, hb1, hb2⟩ := exists_circle (c := p 2) (s := -(radius p - 2)) (by linarith)
    obtain ⟨a, ha1, ha2⟩ := exists_circle (c := -(p 0 / radius p)) (s := -(p 1 / radius p))
      (by field_simp; linarith)
    have he : anglePoint (a, b) = p := by
      ext i
      fin_cases i <;> simp [anglePoint, ha1, ha2, hb1, hb2] <;> field_simp
    exact ⟨(a, b), (anglePoint_mem_surface_iff _).1 (he ▸ hp), he⟩

theorem isCompact_surface : IsCompact surface :=
  image_anglePoint ▸ isCompact_angleSet.image continuous_anglePoint

theorem angleSet_lower (p q : Circle × Circle) (hp : p ∈ angleSet)
    (h1 : (q.1 : ℂ).re ≤ (p.1 : ℂ).re) (h2 : (q.2 : ℂ).re ≤ (p.2 : ℂ).re) : q ∈ angleSet :=
  le_trans (show (1 + (q.1 : ℂ).re) * (1 + (q.2 : ℂ).re) ≤
      (1 + (p.1 : ℂ).re) * (1 + (p.2 : ℂ).re) from
    mul_le_mul (by linarith) (by linarith) (by linarith [(re_mem q.2).1])
      (by linarith [(re_mem p.1).1])) hp

theorem mem_angleSet_fst (a : Circle) : (a, Circle.exp π * 1) ∈ angleSet := by
  simp only [angleSet, mem_ofPred_eq, mul_one, Circle.re_exp, cos_pi]
  norm_num

theorem mem_angleSet_snd (b : Circle) : (Circle.exp π * 1, b) ∈ angleSet := by
  simp only [angleSet, mem_ofPred_eq, mul_one, Circle.re_exp, cos_pi]
  norm_num

theorem one_one_notMem_angleSet : ((1 : Circle), (1 : Circle)) ∉ angleSet := by
  simp [angleSet]
  norm_num

theorem isConnected_surface : IsConnected surface := by
  rw [← image_anglePoint]
  refine IsPathConnected.isConnected (IsPathConnected.image ?_ continuous_anglePoint)
  refine ⟨(Circle.exp π * 1, Circle.exp π * 1), mem_angleSet_fst _, fun {q} hq => ?_⟩
  refine ⟨⟨⟨fun t => (Circle.straighten (t : ℝ) q.1, Circle.straighten (t : ℝ) q.2),
    ((Circle.continuous_straighten_left _).comp continuous_subtype_val).prodMk
      ((Circle.continuous_straighten_left _).comp continuous_subtype_val)⟩, ?_, ?_⟩, fun t => ?_⟩
  · simp [Circle.straighten_zero]
  · simp [Circle.straighten_one]
  · exact angleSet_lower _ _ hq (Circle.re_straighten_le t.2.1 t.2.2 _)
      (Circle.re_straighten_le t.2.1 t.2.2 _)

theorem isOrientedSpan : IsOrientedSpan edgeKnot surface normal where
  isCompact := isCompact_surface
  isConnected := isConnected_surface
  isSurfaceAt _ hp := isSurfaceAt_surface hp
  isSurfaceWithEdgeAt _ hp := isSurfaceWithEdgeAt_surface hp
  continuousOn := contDiff_normal.continuous.continuousOn
  norm_eq_one _ hp := norm_normal hp.1
  inner_eq_zero _ _ hγ hw := eq_zero_of_surface_curve hγ hw

/-- **The bands are an oriented surface of their edge.** -/
theorem isOrientedSurface : IsSeifertMatrix.IsOrientedSurface edgeKnot surface normal :=
  ⟨isOrientedSpan.exists_isOfType_link, fun _ hp => isSurfaceAt_surface hp,
    fun _ hp => isSurfaceWithEdgeAt_surface hp, contDiff_normal, fun _ hp => norm_normal hp.1,
    fun γ w hγ hw => ⟨eq_zero_of_surface_curve hγ hw, fun i t h => by
      rw [show (edgeKnot i : ℝ → EuclideanSpace ℝ (Fin 3)) = edgeCurve from rfl,
        (hasDerivAt_edgeCurve t).deriv]
      exact det_nonneg hγ hw h⟩⟩

/-! ### The basis -/

/-- The angle coordinates as a homeomorphism. -/
def angleHomeomorph : angleSet ≃ₜ surface :=
  haveI := isCompact_iff_compactSpace.1 isCompact_angleSet
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective
      (fun p : angleSet => (⟨anglePoint p, (anglePoint_mem_surface_iff p).2 p.2⟩ : surface))
      ⟨fun _ _ h => Subtype.ext (anglePoint_injective (congrArg Subtype.val h)), fun q => by
        have hq : (q : EuclideanSpace ℝ (Fin 3)) ∈ anglePoint '' angleSet := by
          rw [image_anglePoint]; exact q.2
        obtain ⟨p, hp, hpq⟩ := hq
        exact ⟨⟨p, hp⟩, Subtype.ext hpq⟩⟩)
    ((continuous_anglePoint.comp continuous_subtype_val).subtype_mk _)

/-- The core circle through the bottom of the torus. -/
def bottomCircle (t : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[2 * cos t, 2 * sin t, -1]

/-- The core circle about `(2, 0, 0)`. -/
def sideCircle (t : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[2 + sin t, 0, -cos t]

/-- **The two core circles give a basis** of the first homology of the bands. -/
theorem exists_basis_surface :
    ∃ (x₀ : surface) (a : Fin 2 → C(Circle, surface))
      (b : Module.Basis (Fin 2) ℤ (Additive (Abelianization (FundamentalGroup surface x₀)))),
      (∀ t, (a 0 (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) = sideCircle t) ∧
      (∀ t, (a 1 (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) = bottomCircle t) ∧
      ∀ i, ∃ g : FundamentalGroup surface x₀, FundamentalGroup.RepresentsLoop g (a i) ∧
        b i = Additive.ofMul (Abelianization.of g) := by
  obtain ⟨b, hb0, hb1⟩ := FundamentalGroup.exists_basis_holedTorus angleSet_lower
    one_one_notMem_angleSet mem_angleSet_fst mem_angleSet_snd
  let a : Fin 2 → C(Circle, angleSet) :=
    ![FundamentalGroup.holedTorusLoopSnd mem_angleSet_snd,
      FundamentalGroup.holedTorusLoopFst mem_angleSet_fst]
  obtain ⟨b', hb'⟩ := FundamentalGroup.exists_basis_of_homeomorph angleHomeomorph
    (b.reindex (Equiv.swap 0 1)) a fun i => by
      fin_cases i
      · exact ⟨_, FundamentalGroup.representsLoop_holedTorusClassSnd _ _, by simpa [a] using hb1⟩
      · exact ⟨_, FundamentalGroup.representsLoop_circleClass _, by simpa [a] using hb0⟩
  refine ⟨_, fun i => (angleHomeomorph : C(angleSet, surface)).comp (a i), b',
    fun t => ?_, fun t => ?_, hb'⟩
  · show anglePoint _ = _
    ext i
    fin_cases i <;>
      simp [a, FundamentalGroup.holedTorusLoopSnd, anglePoint, sideCircle,
        ← Circle.exp_add, Complex.exp_re, Complex.exp_im, cos_add, sin_add]
  · show anglePoint _ = _
    ext i
    fin_cases i <;>
      simp [a, FundamentalGroup.holedTorusLoopFst, anglePoint, bottomCircle,
        ← Circle.exp_add, Complex.exp_re, Complex.exp_im, cos_add, sin_add]

end Knot.TwistModel
