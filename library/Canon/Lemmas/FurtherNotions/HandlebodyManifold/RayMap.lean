/-
Polar coordinates round a half-sphere in the half-space of dimension four.
-/
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.Dumbbell
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.OpenHandle

/-!
# Polar coordinates round a half-sphere

In the half-space `ℝ⁴₊` with an axis in its boundary there is the half-sphere of radius `c` beside
the middle of the axis.  Off it the half-space is a part of the product of the circle and `ℝ³₊`, and
off the axis it is a 2-handle `ℂ × D²` with this half-sphere as cocore.  Both follow from a
retraction of `ℂ × ℝ³₊`, which is constant on rays, onto the half-space.

## Main definitions

* `FurtherNotions.RelativeHandlebody.aside`: the coordinates beside the axis.
* `FurtherNotions.RelativeHandlebody.coil c`: the direction and the distance from the half-sphere.
* `FurtherNotions.RelativeHandlebody.ray c`: the retraction.
* `FurtherNotions.RelativeHandlebody.rayHandle c`: the 2-handle.

## Main results

* `FurtherNotions.RelativeHandlebody.ray_coil`: it is a retraction.
* `FurtherNotions.RelativeHandlebody.isLocalDiffeomorphAt_ray`: the half-space off the half-sphere.
* `FurtherNotions.RelativeHandlebody.isLocalDiffeomorph_rayHandle`: the half-space off the axis.
-/

open Set Function Filter Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The coordinates beside the axis. -/
def aside (z : EuclideanHalfSpace 4) : EuclideanHalfSpace 3 :=
  ⟨!₂[z.1 0, z.1 2, z.1 3], z.2⟩

/-- A point of the half-space is given by its coordinate on the axis and those beside it. -/
theorem beside_aside (z : EuclideanHalfSpace 4) : beside (z.1 1) (aside z) = z :=
  Subtype.ext (by ext i; fin_cases i <;> rfl)

/-- The coordinates beside the axis of the point given by `t` and `y` are `y`. -/
theorem aside_beside (t : ℝ) (y : EuclideanHalfSpace 3) : aside (beside t y) = y :=
  Subtype.ext (by ext i; fin_cases i <;> rfl)

/-- The square of the norm in terms of the coordinate on the axis and those beside it. -/
theorem norm_sq_beside (t : ℝ) (y : EuclideanHalfSpace 3) :
    ‖(beside t y).1‖ ^ 2 = t ^ 2 + ‖y.1‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_three]
  simp [beside]
  ring

/-- The denominator in the definition of `ray`. -/
def rayDen (c : ℝ) (a : ℂ) (b : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  √(‖a‖ ^ 2 + (2 * c * ‖b‖) ^ 2) - a.re

/-- The first summand of the denominator is at least the absolute value of `a`. -/
theorem norm_le_sqrt (c : ℝ) (a : ℂ) (b : EuclideanSpace ℝ (Fin 3)) :
    ‖a‖ ≤ √(‖a‖ ^ 2 + (2 * c * ‖b‖) ^ 2) :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

/-- The denominator is not negative. -/
theorem rayDen_nonneg (c : ℝ) (a : ℂ) (b : EuclideanSpace ℝ (Fin 3)) : 0 ≤ rayDen c a b :=
  sub_nonneg.2 ((Complex.re_le_norm a).trans (norm_le_sqrt c a b))

/-- The point of the half-space given by the ray through `(a, b)`, whose direction round the
half-sphere of radius `c` beside the axis is that of `a`. -/
def ray (c : ℝ) (a : ℂ) (b : EuclideanHalfSpace 3) : EuclideanHalfSpace 4 :=
  beside (c * a.im / rayDen c a b.1) ⟨(2 * c ^ 2 / rayDen c a b.1) • b.1,
    mul_nonneg (div_nonneg (by positivity) (rayDen_nonneg c a b.1)) b.2⟩

/-- The complex number whose argument is the direction round the half-sphere of radius `c` beside
the axis, and which vanishes on the half-sphere. -/
def coil (c : ℝ) (z : EuclideanHalfSpace 4) : ℂ :=
  ⟨‖z.1‖ ^ 2 - c ^ 2, 2 * c * z.1 1⟩

variable {c : ℝ}

/-- The denominator at the direction and the coordinates of a point of the half-space. -/
theorem rayDen_coil (z : EuclideanHalfSpace 4) :
    rayDen c (coil c z) (aside z).1 = 2 * c ^ 2 := by
  have h1 : ‖z.1‖ ^ 2 = z.1 1 ^ 2 + ‖(aside z).1‖ ^ 2 := by
    conv_lhs => rw [← beside_aside z]
    exact norm_sq_beside _ _
  have h2 : ‖coil c z‖ ^ 2 + (2 * c * ‖(aside z).1‖) ^ 2 = (‖z.1‖ ^ 2 + c ^ 2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [coil]
    rw [h1]
    ring
  rw [rayDen, h2, Real.sqrt_sq (by positivity)]
  simp only [coil]
  ring

/-- The map `ray` is a retraction. -/
theorem ray_coil (hc : 0 < c) (z : EuclideanHalfSpace 4) : ray c (coil c z) (aside z) = z := by
  have h : 2 * c ^ 2 ≠ 0 := by positivity
  conv_rhs => rw [← beside_aside z]
  refine congrArg₂ beside ?_ (Subtype.ext ?_)
  · rw [rayDen_coil]
    simp only [coil]
    field_simp
  · simp [rayDen_coil, div_self h]

/-- The denominator is homogeneous of degree one. -/
theorem rayDen_smul {r : ℝ} (hr : 0 ≤ r) (a : ℂ) (b : EuclideanSpace ℝ (Fin 3)) :
    rayDen c (r * a) (r • b) = r * rayDen c a b := by
  rw [rayDen, rayDen, norm_mul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr,
    show (r * ‖a‖) ^ 2 + (2 * c * (r * ‖b‖)) ^ 2 = r ^ 2 * (‖a‖ ^ 2 + (2 * c * ‖b‖) ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr, Complex.re_ofReal_mul]
  ring

/-- The map `ray` is constant on rays. -/
theorem ray_eq_of_smul {r : ℝ} (hr : 0 < r) {a : ℂ} {b b' : EuclideanHalfSpace 3}
    (h : b'.1 = r • b.1) : ray c (r * a) b' = ray c a b := by
  refine congrArg₂ beside ?_ (Subtype.ext ?_)
  · rw [h, rayDen_smul hr.le, Complex.im_ofReal_mul, mul_left_comm, mul_div_mul_left _ _ hr.ne']
  · show (2 * c ^ 2 / rayDen c (r * a) b'.1) • b'.1 = (2 * c ^ 2 / rayDen c a b.1) • b.1
    rw [h, rayDen_smul hr.le, smul_smul, div_mul_eq_mul_div, mul_comm r,
      mul_div_mul_right _ _ hr.ne']

/-- The coordinates beside the axis of the point given by a ray. -/
theorem aside_ray (a : ℂ) (b : EuclideanHalfSpace 3) :
    (aside (ray c a b)).1 = (2 * c ^ 2 / rayDen c a b.1) • b.1 := by
  rw [ray, aside_beside]

/-- The direction round the half-sphere of the point given by a ray. -/
theorem coil_ray {a : ℂ} {b : EuclideanHalfSpace 3} (h : rayDen c a b.1 ≠ 0) :
    coil c (ray c a b) = ((2 * c ^ 2 / rayDen c a b.1 : ℝ) : ℂ) * a := by
  have h1 : (rayDen c a b.1 + a.re) ^ 2 = ‖a‖ ^ 2 + (2 * c * ‖b.1‖) ^ 2 := by
    rw [rayDen, sub_add_cancel, Real.sq_sqrt (by positivity)]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h1
  refine Complex.ext ?_ ?_
  · rw [Complex.re_ofReal_mul]
    show ‖(ray c a b).1‖ ^ 2 - c ^ 2 = _
    rw [ray, norm_sq_beside, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp
    linear_combination (-c ^ 2) * h1
  · rw [Complex.im_ofReal_mul]
    show 2 * c * (c * a.im / rayDen c a b.1) = _
    ring

/-- The denominator is positive unless `b` vanishes and `a` is a real number that is not
negative. -/
theorem rayDen_pos (hc : 0 < c) {a : ℂ} {b : EuclideanSpace ℝ (Fin 3)} (h : b = 0 → a.re < ‖a‖) :
    0 < rayDen c a b := by
  refine sub_pos.2 ?_
  rcases eq_or_ne b 0 with hb | hb
  · exact (h hb).trans_le (norm_le_sqrt c a b)
  · refine (Complex.re_le_norm a).trans_lt (Real.lt_sqrt_of_sq_lt ?_)
    have := norm_pos_iff.2 hb
    exact lt_add_of_pos_right _ (by positivity)

section Smooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]

/-- The point given by a ray depends smoothly on the ray. -/
theorem contMDiffAt_ray {α : M → ℂ} {β : M → EuclideanHalfSpace 3} {m : M}
    (hα : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ α m) (hβ : ContMDiffAt I (𝓡∂ 3) ∞ β m)
    (h : rayDen c (α m) (β m).1 ≠ 0) : ContMDiffAt I (𝓡∂ 4) ∞ (fun m => ray c (α m) (β m)) m := by
  let D : ℂ × EuclideanSpace ℝ (Fin 3) → ℝ := fun q => rayDen c q.1 q.2
  let G : ℂ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4) := fun q =>
    !₂[2 * c ^ 2 / D q * q.2 0, c * q.1.im / D q, 2 * c ^ 2 / D q * q.2 1, 2 * c ^ 2 / D q * q.2 2]
  have h0 : ‖α m‖ ^ 2 + (2 * c * ‖(β m).1‖) ^ 2 ≠ 0 := fun h0 => by
    have h1 : ‖α m‖ = 0 := by nlinarith [norm_nonneg (α m), sq_nonneg (2 * c * ‖(β m).1‖)]
    rw [rayDen, h0, Real.sqrt_zero, norm_eq_zero.1 h1] at h
    simp at h
  have hD : ContDiffAt ℝ ∞ D (α m, (β m).1) := by
    refine ContDiffAt.sub (ContDiffAt.sqrt ?_ h0)
      (Complex.reCLM.contDiff.contDiffAt.comp _ contDiffAt_fst)
    have h2 : ContDiffAt ℝ ∞ (fun q : ℂ × EuclideanSpace ℝ (Fin 3) => ‖q.2‖ ^ 2) (α m, (β m).1) :=
      contDiffAt_snd.norm_sq ℝ
    refine (contDiffAt_fst.norm_sq ℝ).add ?_
    simp_rw [mul_pow]
    exact contDiffAt_const.mul h2
  have hb : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun q : ℂ × EuclideanSpace ℝ (Fin 3) => q.2 i)
      (α m, (β m).1) := fun i => (contDiff_piLp_apply 2).contDiffAt.comp _ contDiffAt_snd
  have hG : ContDiffAt ℝ ∞ G (α m, (β m).1) := by
    rw [contDiffAt_euclidean]
    intro i
    fin_cases i
    · exact (contDiffAt_const.div hD h).mul (hb 0)
    · exact (contDiffAt_const.mul
        (Complex.imCLM.contDiff.contDiffAt.comp _ contDiffAt_fst)).div hD h
    · exact (contDiffAt_const.div hD h).mul (hb 1)
    · exact (contDiffAt_const.div hD h).mul (hb 2)
  exact isSmoothDomain_halfSpace.lift _ _ _ (ContMDiffAt.comp (g := G)
    (f := fun m => (α m, (β m).1)) m hG.contMDiffAt (hα.prodMk_space
      ((contMDiff_val_halfSpace _).comp m hβ)))

/-- The coordinates beside the axis are smooth. -/
theorem contMDiff_aside : ContMDiff (𝓡∂ 4) (𝓡∂ 3) ∞ aside := by
  have h : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 4) => !₂[y 0, y 2, y 3] := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    exacts [contDiff_piLp_apply 2, contDiff_piLp_apply 2, contDiff_piLp_apply 2]
  exact fun z => isSmoothDomain_halfSpace.lift _ _ _
    ((h.contMDiff.comp contMDiff_val_halfSpace) z)

/-- The direction and the distance from the half-sphere are a smooth function. -/
theorem contMDiff_coil : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℂ) ∞ (coil c) := by
  have h : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 4) =>
      Complex.equivRealProdCLM.symm (‖y‖ ^ 2 - c ^ 2, 2 * c * y 1) :=
    Complex.equivRealProdCLM.symm.contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).prodMk
      (contDiff_const.mul (contDiff_piLp_apply 2)))
  exact h.contMDiff.comp contMDiff_val_halfSpace

end Smooth

/-- The point of the product of the circle and the half-space of dimension three that is given by a
point of the half-space off the half-sphere. -/
def circleCoord (c : ℝ) (z : EuclideanHalfSpace 4) : Circle × EuclideanHalfSpace 3 :=
  (Complex.circleArg (coil c z), ⟨‖coil c z‖⁻¹ • (aside z).1,
    mul_nonneg (by positivity) (aside z).2⟩)

/-- The factor in the definition of the point given by a ray is positive where the denominator
is. -/
theorem two_mul_sq_div_rayDen_pos (hc : 0 < c) {a : ℂ} {b : EuclideanSpace ℝ (Fin 3)}
    (h : 0 < rayDen c a b) : 0 < 2 * c ^ 2 / rayDen c a b := by
  positivity

/-- The coordinates of the point given by the ray through `(u, b)` are `(u, b)`. -/
theorem circleCoord_ray (hc : 0 < c) {u : Circle} {b : EuclideanHalfSpace 3}
    (h : 0 < rayDen c u b.1) : circleCoord c (ray c u b) = (u, b) := by
  have h1 := two_mul_sq_div_rayDen_pos hc h
  refine Prod.ext ?_ (Subtype.ext ?_)
  · show Complex.circleArg (coil c (ray c u b)) = u
    rw [coil_ray h.ne', Complex.circleArg_ofReal_mul_coe h1]
  · show ‖coil c (ray c u b)‖⁻¹ • (aside (ray c u b)).1 = b.1
    rw [coil_ray h.ne', aside_ray, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg h1.le, inv_smul_smul₀ h1.ne']

/-- The point given by a ray with a positive denominator does not lie on the half-sphere. -/
theorem coil_ray_ne_zero (hc : 0 < c) {u : Circle} {b : EuclideanHalfSpace 3}
    (h : 0 < rayDen c u b.1) : coil c (ray c u b) ≠ 0 := by
  rw [coil_ray h.ne']
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 (two_mul_sq_div_rayDen_pos hc h).ne') u.coe_ne_zero

/-- The denominator is positive at the coordinates of a point off the half-sphere. -/
theorem rayDen_circleCoord_pos (hc : 0 < c) {z : EuclideanHalfSpace 4} (hz : coil c z ≠ 0) :
    0 < rayDen c (circleCoord c z).1 (circleCoord c z).2.1 := by
  have h : ((circleCoord c z).1 : ℂ) = (‖coil c z‖⁻¹ : ℝ) * coil c z := by
    rw [circleCoord, Complex.coe_circleArg hz, Complex.ofReal_inv, div_eq_inv_mul]
  rw [h]
  show 0 < rayDen c _ (‖coil c z‖⁻¹ • (aside z).1)
  rw [rayDen_smul (by positivity), rayDen_coil]
  have := norm_pos_iff.2 hz
  positivity

/-- A point off the half-sphere is given by the ray through its coordinates. -/
theorem ray_circleCoord (hc : 0 < c) {z : EuclideanHalfSpace 4} (hz : coil c z ≠ 0) :
    ray c (circleCoord c z).1 (circleCoord c z).2 = z := by
  have h := norm_pos_iff.2 hz
  refine (ray_eq_of_smul h (b' := aside z) (smul_inv_smul₀ h.ne' _).symm).symm.trans ?_
  rw [circleCoord, Complex.norm_mul_circleArg, ray_coil hc]

/-- The half-space off the half-sphere is a part of the product of the circle and the half-space of
dimension three. -/
theorem isLocalDiffeomorphAt_ray (hc : 0 < c) {q : Circle × EuclideanHalfSpace 3}
    (hq : 0 < rayDen c q.1 q.2.1) : IsLocalDiffeomorphAt ((𝓡 1).prod (𝓡∂ 3)) (𝓡∂ 4) ∞
      (fun q : Circle × EuclideanHalfSpace 3 => ray c q.1 q.2) q := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  refine ⟨{
      toFun := fun q => ray c q.1 q.2
      invFun := circleCoord c
      source := {q | 0 < rayDen c q.1 q.2.1}
      target := {z | coil c z ≠ 0}
      map_source' := fun q hq => coil_ray_ne_zero hc hq
      map_target' := fun z hz => rayDen_circleCoord_pos hc hz
      left_inv' := fun q hq => circleCoord_ray hc hq
      right_inv' := fun z hz => ray_circleCoord hc hz
      open_source := ?_
      open_target := isOpen_ne_fun contMDiff_coil.continuous continuous_const
      contMDiffOn_toFun := fun q hq => ContMDiffAt.contMDiffWithinAt ?_
      contMDiffOn_invFun := fun z hz => ContMDiffAt.contMDiffWithinAt
        (((Complex.contMDiffAt_circleArg hz).comp z (contMDiff_coil z)).prodMk
          (isSmoothDomain_halfSpace.lift _ _ _ ?_)) }, hq, fun _ _ => rfl⟩
  · refine isOpen_lt continuous_const ?_
    unfold rayDen
    fun_prop
  · exact contMDiffAt_ray ((contMDiff_coe_sphere (E := ℂ)).contMDiffAt.comp q contMDiffAt_fst)
      contMDiffAt_snd (ne_of_gt hq)
  · exact (((contDiffAt_norm ℝ hz).contMDiffAt.comp z (contMDiff_coil z)).inv₀
      (norm_ne_zero_iff.2 hz)).smul ((contMDiff_val_halfSpace _).comp z (contMDiff_aside z))

/-- The half-sphere of radius `r` is the unit half-sphere scaled by `r`. -/
theorem bowl_eq_smul {r : ℝ} (hr : 0 ≤ r) (v : EuclideanSpace ℝ (Fin 2)) :
    (bowl r v).1 = r • (bowl 1 v).1 := by
  ext i
  fin_cases i
  · show |r * (1 - ‖v‖ ^ 2) / (1 + ‖v‖ ^ 2)| = r * |1 * (1 - ‖v‖ ^ 2) / (1 + ‖v‖ ^ 2)|
    rw [one_mul, mul_div_assoc, abs_mul, abs_of_nonneg hr]
  · show 2 * r * v 0 / (1 + ‖v‖ ^ 2) = r * (2 * 1 * v 0 / (1 + ‖v‖ ^ 2))
    ring
  · show 2 * r * v 1 / (1 + ‖v‖ ^ 2) = r * (2 * 1 * v 1 / (1 + ‖v‖ ^ 2))
    ring

/-- The 2-handle whose cocore is the half-sphere of radius `c` beside the axis. -/
def rayHandle (c : ℝ) (p : ℂ × Kirby.UnknotZeroTrace.Disc) : EuclideanHalfSpace 4 :=
  ray c (-p.1) (bowl 1 p.2.val)

/-- The denominator is positive on the 2-handle. -/
theorem rayDen_handle_pos (hc : 0 < c) (p : ℂ × Kirby.UnknotZeroTrace.Disc) :
    0 < rayDen c (-p.1) (bowl 1 p.2.val).1 :=
  rayDen_pos hc fun h => absurd h (bowl_ne_zero one_ne_zero _)

/-- The point of the 2-handle that is given by a point of the half-space off the axis. -/
def handleCoord (c : ℝ) (z : EuclideanHalfSpace 4) : ℂ × Kirby.UnknotZeroTrace.Disc :=
  (-(‖(aside z).1‖⁻¹ • coil c z), (handleDiffeomorph.symm (ofTube (1, aside z))).2)

/-- The coordinates beside the axis of a point of the 2-handle. -/
theorem aside_rayHandle (hc : 0 < c) (p : ℂ × Kirby.UnknotZeroTrace.Disc) :
    aside (rayHandle c p) = bowl (2 * c ^ 2 / rayDen c (-p.1) (bowl 1 p.2.val).1) p.2.val :=
  Subtype.ext ((aside_ray _ _).trans
    (bowl_eq_smul (two_mul_sq_div_rayDen_pos hc (rayDen_handle_pos hc p)).le _).symm)

/-- The coordinates in the 2-handle of one of its points are the point itself. -/
theorem handleCoord_rayHandle (hc : 0 < c) (p : ℂ × Kirby.UnknotZeroTrace.Disc) :
    handleCoord c (rayHandle c p) = p := by
  have h1 := two_mul_sq_div_rayDen_pos hc (rayDen_handle_pos hc p)
  refine Prod.ext ?_ ?_
  · show -(‖(aside (rayHandle c p)).1‖⁻¹ • coil c (ray c (-p.1) (bowl 1 p.2.val))) = p.1
    rw [aside_rayHandle hc, norm_bowl, abs_of_pos h1, coil_ray (rayDen_handle_pos hc p).ne',
      ← Complex.real_smul, inv_smul_smul₀ h1.ne', neg_neg]
  · show Kirby.UnknotZeroTrace.toDisc (discPoint (aside (rayHandle c p))) = p.2
    rw [aside_rayHandle hc, discPoint_bowl h1 p.2.norm_val_le]
    exact Kirby.UnknotZeroTrace.Disc.ext (Kirby.UnknotZeroTrace.val_toDisc p.2.norm_val_le)

/-- A point of the half-space off the axis is the point of the 2-handle with its coordinates. -/
theorem rayHandle_handleCoord (hc : 0 < c) {z : EuclideanHalfSpace 4} (hz : (aside z).1 ≠ 0) :
    rayHandle c (handleCoord c z) = z := by
  have h := norm_pos_iff.2 hz
  show ray c (- -(‖(aside z).1‖⁻¹ • coil c z))
    (bowl 1 (Kirby.UnknotZeroTrace.toDisc (discPoint (aside z))).val) = z
  rw [neg_neg, Kirby.UnknotZeroTrace.val_toDisc (norm_discPoint_le _)]
  refine (ray_eq_of_smul h (b' := aside z) ?_).symm.trans ?_
  · rw [← bowl_eq_smul h.le, bowl_discPoint hz]
  · rw [← Complex.real_smul, smul_inv_smul₀ h.ne', ray_coil hc]

/-- The half-space off the axis is the 2-handle. -/
theorem isLocalDiffeomorph_rayHandle (hc : 0 < c) :
    IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡∂ 2)) (𝓡∂ 4) ∞ (rayHandle c) := by
  intro p
  refine ⟨{
      toFun := rayHandle c
      invFun := handleCoord c
      source := univ
      target := {z | (aside z).1 ≠ 0}
      map_source' := fun p _ => ?_
      map_target' := fun z hz => mem_univ _
      left_inv' := fun p _ => handleCoord_rayHandle hc p
      right_inv' := fun z hz => rayHandle_handleCoord hc hz
      open_source := isOpen_univ
      open_target := isOpen_ne_fun (continuous_subtype_val.comp contMDiff_aside.continuous)
        continuous_const
      contMDiffOn_toFun := fun p _ => ContMDiffAt.contMDiffWithinAt
        (contMDiffAt_ray contMDiffAt_fst.neg ?_ (rayDen_handle_pos hc p).ne')
      contMDiffOn_invFun := fun z hz => ContMDiffAt.contMDiffWithinAt (ContMDiffAt.prodMk ?_ ?_) },
    mem_univ p, fun _ _ => rfl⟩
  · show (aside (rayHandle c p)).1 ≠ 0
    rw [aside_rayHandle hc]
    exact bowl_ne_zero (two_mul_sq_div_rayDen_pos hc (rayDen_handle_pos hc p)).ne' _
  · have h : ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓡∂ 2)) (𝓡∂ 3) ∞
        (fun q : ℂ × Kirby.UnknotZeroTrace.Disc => bowl ‖(1 : ℂ)‖ q.2.val) p :=
      contMDiffAt_snd.comp p ((contMDiffAt_toTube (p := handleDiffeomorph (1, p.2))
        one_ne_zero).comp p ((handleDiffeomorph.contMDiff _).comp p
          (contMDiffAt_const.prodMk contMDiffAt_snd)))
    rwa [norm_one] at h
  · exact ((((contDiffAt_norm ℝ hz).contMDiffAt.comp z ((contMDiff_val_halfSpace _).comp z
      (contMDiff_aside z))).inv₀ (norm_ne_zero_iff.2 hz)).smul (contMDiff_coil z)).neg
  · exact contMDiffAt_snd.comp z ((handleDiffeomorph.symm.contMDiff _).comp z
      ((contMDiffAt_ofTube (q := (1, aside z)) hz).comp z
        (contMDiffAt_const.prodMk (contMDiff_aside z))))

/-- The half-sphere is the cocore of the 2-handle. -/
theorem coil_eq_zero_iff (hc : 0 < c) {z : EuclideanHalfSpace 4} :
    coil c z = 0 ↔ ∃ v, rayHandle c (0, v) = z := by
  constructor
  · intro h
    have h1 : (aside z).1 ≠ 0 := fun h1 => by
      have h2 := rayDen_coil (c := c) z
      rw [h, h1] at h2
      simp [rayDen, hc.ne'] at h2
    refine ⟨(handleCoord c z).2, ?_⟩
    convert rayHandle_handleCoord hc h1 using 2
    refine Prod.ext ?_ rfl
    simp [handleCoord, h]
  · rintro ⟨v, rfl⟩
    rw [rayHandle, coil_ray (rayDen_handle_pos hc (0, v)).ne']
    simp

end FurtherNotions.RelativeHandlebody

end
