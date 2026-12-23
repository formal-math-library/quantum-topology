/-
The band round a hole of the standard surface of genus two and its angle.
-/
import Canon.Lemmas.GaugeAnalysis.PreferredClosure.GenusTwo.Cut
import Canon.Lemmas.GaugeAnalysis.SeifertMap.Collapse
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Surface.TypeNonseparatingCurve
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Manifold.Period

/-!
# The band round a hole

The band round the hole about `1/2` is the product of a width and an angle, smoothly, and the angle
collapsed to `-1` off the direction of the other hole is a smooth circle-valued function on the
whole surface.  Its fibre over `1` is the section by `y = 0` between the two holes, a regular
fibre, which meets the outside of the band in an arc between the two edges.

## Main definitions and results

* `GaugeAnalysis.GenusTwoModel.bandPoint`, `GaugeAnalysis.GenusTwoModel.bandCoord`: the band.
* `GaugeAnalysis.GenusTwoModel.bandDual`: the collapsed angle, with
  `GaugeAnalysis.GenusTwoModel.bandDual_eq_one_iff` and
  `GaugeAnalysis.GenusTwoModel.angularForm_bandDual_ne_zero`.
* `GaugeAnalysis.GenusTwoModel.bandArc`: the arc outside the band.
* `GaugeAnalysis.GenusTwoModel.otherHole`: a circle outside the band that does not separate.
-/

open Set Filter Topology Metric
open Surface (standard point₃)
open scoped Manifold ContDiff

noncomputable section

namespace GaugeAnalysis.GenusTwoModel

attribute [local instance] finrank_real_complex_fact' Manifold.fact_finrank_euclideanSpace_succ

/-- The signed root of the factor of the hole at a width. -/
def bandHeight (X : ℝ) : ℝ := X / (8 * √(1 + X ^ 2))

/-- The distance from the centre of the hole at a width. -/
def bandDist (X : ℝ) : ℝ := √(1 / 36 + bandHeight X ^ 2)

/-- The point of the plane at a width and an angle. -/
def bandBase (p : ℝ × ℂ) : ℂ := ⟨1 / 2 - bandDist p.1 * p.2.re, bandDist p.1 * p.2.im⟩

/-- The part of the equation of genus two without the factor of the hole. -/
def outerForm (w : ℂ) : ℝ := (1 - ‖w‖ ^ 2) * (‖w + 1 / 2‖ ^ 2 - 1 / 36)

/-- The point of space at a width and an angle. -/
def bandVec (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  point₃ (bandBase p).re (bandBase p).im (bandHeight p.1 * √(outerForm (bandBase p)))

/-- The forms differ by the factor of the hole. -/
theorem formTwo_eq (w : ℂ) : formTwo w = outerForm w * holeForm w := by
  unfold formTwo outerForm
  ring

/-- The square of the height is below `1/64`. -/
theorem sq_bandHeight (X : ℝ) :
    bandHeight X ^ 2 = X ^ 2 / (64 * (1 + X ^ 2)) ∧ bandHeight X ^ 2 < 1 / 64 := by
  have h : bandHeight X ^ 2 = X ^ 2 / (64 * (1 + X ^ 2)) := by
    rw [bandHeight, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    norm_num
  refine ⟨h, ?_⟩
  rw [h, div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- The width against one compares with the height against `1/128`. -/
theorem bandHeight_sq_le_iff (X : ℝ) :
    (bandHeight X ^ 2 ≤ 1 / 128 ↔ X ^ 2 ≤ 1) ∧ (bandHeight X ^ 2 = 1 / 128 ↔ X ^ 2 = 1) ∧
      (1 / 128 ≤ bandHeight X ^ 2 ↔ 1 ≤ X ^ 2) := by
  rw [(sq_bandHeight X).1]
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    constructor <;> intro h <;> linarith
  · rw [div_eq_div_iff (by positivity) (by norm_num)]
    constructor <;> intro h <;> linarith
  · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    constructor <;> intro h <;> linarith

/-- The distance is positive and below `1/4`. -/
theorem bandDist_bounds (X : ℝ) : 0 < bandDist X ∧ bandDist X < 1 / 4 := by
  refine ⟨Real.sqrt_pos.2 (by positivity), ?_⟩
  rw [bandDist, Real.sqrt_lt' (by norm_num)]
  linarith [(sq_bandHeight X).2]

/-- The point of the plane stays at its distance and off the other hole and the rim. -/
theorem bandBase_spec (X : ℝ) {c : ℂ} (hc : ‖c‖ = 1) :
    ‖bandBase (X, c) - 1 / 2‖ = bandDist X ∧ holeForm (bandBase (X, c)) = bandHeight X ^ 2 ∧
      0 < outerForm (bandBase (X, c)) ∧ 1 / 4 < (bandBase (X, c)).re := by
  obtain ⟨h0, h1⟩ := bandDist_bounds X
  have hn : ‖bandBase (X, c) - 1 / 2‖ = bandDist X := by
    have he : bandBase (X, c) - 1 / 2 = -(bandDist X : ℂ) * (starRingEnd ℂ) c := by
      refine Complex.ext ?_ ?_ <;> simp [bandBase]
    rw [he, norm_mul, norm_neg, Complex.norm_real, Complex.norm_conj, hc, mul_one,
      Real.norm_eq_abs, abs_of_pos h0]
  have hr : 1 / 4 < (bandBase (X, c)).re := by
    have := abs_le.1 (Complex.abs_re_le_norm c)
    rw [hc] at this
    show 1 / 4 < 1 / 2 - bandDist X * c.re
    nlinarith
  refine ⟨hn, ?_, ?_, hr⟩
  · rw [holeForm, hn, bandDist, Real.sq_sqrt (by positivity)]
    ring
  · have hw : ‖bandBase (X, c)‖ < 3 / 4 := by
      have := norm_add_le (bandBase (X, c) - 1 / 2) (1 / 2)
      rw [sub_add_cancel, hn] at this
      norm_num at this ⊢
      linarith
    have hv : 1 / 2 < ‖bandBase (X, c) + 1 / 2‖ := by
      refine lt_of_lt_of_le ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm _))
      simp
      linarith
    have := norm_nonneg (bandBase (X, c))
    exact mul_pos (by nlinarith) (by nlinarith)

/-- The point at a width and an angle lies on the surface. -/
theorem bandVec_mem (X : ℝ) {c : ℂ} (hc : ‖c‖ = 1) : bandVec (X, c) ∈ standard 2 := by
  obtain ⟨-, hh, hQ, -⟩ := bandBase_spec X hc
  rw [mem_standard_two, bandVec, Surface.point₃_two, base_point, formTwo_eq, hh, mul_pow,
    Real.sq_sqrt hQ.le]
  ring

/-- A point of the band. -/
def bandPoint (p : ℝ × Circle) : standard 2 := ⟨bandVec (p.1, p.2), bandVec_mem p.1 p.2.norm_coe⟩

/-- The projection of a point of the band. -/
theorem base_bandPoint (p : ℝ × Circle) : base (bandPoint p) = bandBase (p.1, p.2) :=
  base_point _ _

/-- The factor of the hole at a point of the band. -/
theorem holeForm_bandPoint (p : ℝ × Circle) :
    holeForm (base (bandPoint p)) = bandHeight p.1 ^ 2 := by
  rw [base_bandPoint]
  exact (bandBase_spec p.1 p.2.norm_coe).2.1

/-- The edges of the band lie outside. -/
theorem bandPoint_mem_outside {X : ℝ} (hX : X ^ 2 = 1) (c : Circle) :
    1 / 128 ≤ holeForm (base (bandPoint (X, c))) := by
  rw [holeForm_bandPoint]
  exact (bandHeight_sq_le_iff X).2.2.2 hX.ge

/-- The direction from the centre of the hole, measured from the other hole. -/
def holeDir (q : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ‖base q - 1 / 2‖⁻¹ • (starRingEnd ℂ) (1 / 2 - base q)

/-- Over the surface the direction is defined. -/
theorem norm_holeDir (q : standard 2) : base q - 1 / 2 ≠ 0 ∧ ‖holeDir q‖ = 1 := by
  obtain ⟨-, -, hh⟩ := base_mem_two q
  have hne : base q - 1 / 2 ≠ 0 := fun h0 => by
    unfold holeForm at hh
    rw [h0, norm_zero] at hh
    norm_num at hh
  refine ⟨hne, ?_⟩
  rw [holeDir, norm_smul, Complex.norm_conj, norm_sub_rev (1 / 2 : ℂ), norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]

/-- The direction is smooth at the surface. -/
theorem contDiffAt_holeDir (q : standard 2) : ContDiffAt ℝ ∞ holeDir q := by
  have hb : ContDiff ℝ ∞ base :=
    Complex.equivRealProdCLM.symm.contDiff.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.prodMk
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff)
  exact (((hb.contDiffAt.sub contDiffAt_const).norm ℝ (norm_holeDir q).1).inv
    (norm_ne_zero_iff.2 (norm_holeDir q).1)).smul
    (Complex.conjCLE.contDiff.contDiffAt.comp _ (contDiffAt_const.sub hb.contDiffAt))

/-- The width and the angle of a point of space. -/
def bandCoord (q : EuclideanSpace ℝ (Fin 3)) : ℝ × ℂ :=
  (8 * (q 2 / √(outerForm (base q))) / √(1 - 64 * (q 2 / √(outerForm (base q))) ^ 2),
    holeDir q)

/-- The coordinates of a point of the band. -/
theorem bandCoord_bandVec (X : ℝ) {c : ℂ} (hc : ‖c‖ = 1) : bandCoord (bandVec (X, c)) = (X, c) := by
  obtain ⟨hn, -, hQ, -⟩ := bandBase_spec X hc
  have hu : bandHeight X * √(outerForm (bandBase (X, c))) / √(outerForm (bandBase (X, c))) =
      bandHeight X := mul_div_cancel_right₀ _ (Real.sqrt_pos.2 hQ).ne'
  have hs : √(1 - 64 * bandHeight X ^ 2) = (√(1 + X ^ 2))⁻¹ := by
    rw [← Real.sqrt_inv, (sq_bandHeight X).1]
    congr 1
    field_simp
    ring
  rw [bandCoord, holeDir, bandVec, base_point, Surface.point₃_two, hu, hn, hs]
  refine Prod.ext ?_ ?_
  · show 8 * bandHeight X / _ = X
    rw [bandHeight, div_inv_eq_mul]
    field_simp
  · have h0 := (bandDist_bounds X).1.ne'
    refine Complex.ext ?_ ?_ <;> simp [bandBase, h0]

/-- Different widths or angles give different points. -/
theorem bandPoint_injective : Function.Injective bandPoint := by
  rintro ⟨X, c⟩ ⟨X', c'⟩ h
  have e : bandCoord (bandVec (X, c)) = bandCoord (bandVec (X', c')) :=
    congrArg (fun q : standard 2 => bandCoord q.1) h
  rw [bandCoord_bandVec X c.norm_coe, bandCoord_bandVec X' c'.norm_coe, Prod.ext_iff] at e
  exact Prod.ext e.1 (Circle.ext e.2)

/-- A point over the band is a point of the band. -/
theorem exists_bandPoint {q : standard 2} (h : holeForm (base q) ≤ 1 / 128) :
    ∃ X c, X ^ 2 ≤ 1 ∧ bandPoint (X, c) = q := by
  obtain ⟨hw, hd, hh⟩ := base_mem_two q
  set u := signedRoot ((q : EuclideanSpace ℝ (Fin 3)) 2) (holeForm (base q))
  have hu : u ^ 2 = holeForm (base q) := sq_signedRoot _ hh
  have hne := (norm_holeDir q).1
  have hnorm : ‖base q - 1 / 2‖ = √(1 / 36 + u ^ 2) := by
    rw [hu, holeForm, add_sub_cancel, Real.sqrt_sq (norm_nonneg _)]
  let c : Circle := ⟨holeDir q, mem_sphere_zero_iff_norm.2 (norm_holeDir q).2⟩
  have hs : 0 < 1 - 64 * u ^ 2 := by linarith
  set X := 8 * u / √(1 - 64 * u ^ 2)
  have hX : 1 + X ^ 2 = (1 - 64 * u ^ 2)⁻¹ := by
    have e : X ^ 2 = 64 * u ^ 2 / (1 - 64 * u ^ 2) := by
      simp only [X, div_pow, mul_pow, Real.sq_sqrt hs.le]
      norm_num
    rw [e, one_add_div hs.ne', inv_eq_one_div]
    congr 1
    ring
  have hbh : bandHeight X = u := by
    rw [bandHeight, hX, Real.sqrt_inv]
    have := (Real.sqrt_pos.2 hs).ne'
    show 8 * u / √(1 - 64 * u ^ 2) / (8 * (√(1 - 64 * u ^ 2))⁻¹) = u
    rw [div_div, mul_comm 8 (√(1 - 64 * u ^ 2))⁻¹, ← mul_assoc, mul_inv_cancel₀ this, one_mul,
      mul_div_cancel_left₀ u (by norm_num)]
  have hb : bandBase (X, c) = base q := by
    have hne' : ‖base q - 1 / 2‖ ≠ 0 := norm_ne_zero_iff.2 hne
    rw [bandBase, bandDist, hbh, ← hnorm]
    have hre : ‖base q - 1 / 2‖ * (c : ℂ).re = 1 / 2 - (base q).re := by
      show _ * (_ • _ : ℂ).re = _
      rw [Complex.smul_re, smul_eq_mul, mul_inv_cancel_left₀ hne']
      simp
    have him : ‖base q - 1 / 2‖ * (c : ℂ).im = (base q).im := by
      show _ * (_ • _ : ℂ).im = _
      rw [Complex.smul_im, smul_eq_mul, mul_inv_cancel_left₀ hne']
      simp
    exact Complex.ext (show 1 / 2 - ‖base q - 1 / 2‖ * (c : ℂ).re = _ by rw [hre]; ring) him
  refine ⟨X, c, (bandHeight_sq_le_iff X).1.1 (by rw [hbh]; linarith), Subtype.ext ?_⟩
  show bandVec (X, (c : ℂ)) = _
  rw [bandVec, hb, hbh]
  have hQ : 0 < outerForm (base q) := by
    have := (bandBase_spec X c.norm_coe).2.2.1
    rwa [hb] at this
  have hz : u * √(outerForm (base q)) = (q : EuclideanSpace ℝ (Fin 3)) 2 := by
    have e := (mem_standard_two.1 q.2).trans (formTwo_eq _)
    have hsq := sq_eq_sq_iff_eq_or_eq_neg.1 (show ((q : EuclideanSpace ℝ (Fin 3)) 2) ^ 2 =
      (u * √(outerForm (base q))) ^ 2 by rw [mul_pow, hu, Real.sq_sqrt hQ.le, e]; ring)
    rcases hsq with h' | h'
    · exact h'.symm
    · have hsg : 0 ≤ (q : EuclideanSpace ℝ (Fin 3)) 2 * u := by
        show 0 ≤ _ * signedRoot _ _
        unfold signedRoot
        split_ifs with hz0
        · exact mul_nonneg hz0 (Real.sqrt_nonneg _)
        · exact mul_nonneg_of_nonpos_of_nonpos (not_le.1 hz0).le
            (neg_nonpos.2 (Real.sqrt_nonneg _))
      have hprod : u ^ 2 * √(outerForm (base q)) ≤ 0 := by rw [h'] at hsg; linarith
      have : u = 0 := by
        have := nonpos_of_mul_nonpos_left hprod (Real.sqrt_pos.2 hQ)
        exact sq_eq_zero_iff.1 (le_antisymm this (sq_nonneg u))
      rw [h', this]
      ring
  rw [hz]
  exact Surface.point₃_eta _

/-- The map of the band is smooth near the circle. -/
theorem contDiffAt_bandVec (X : ℝ) {c : ℂ} (hc : ‖c‖ = 1) : ContDiffAt ℝ ∞ bandVec (X, c) := by
  have hu : ContDiff ℝ ∞ fun p : ℝ × ℂ => bandHeight p.1 :=
    contDiff_fst.div (contDiff_const.mul ((contDiff_const.add (contDiff_fst.pow 2)).sqrt
      fun p => ne_of_gt (by positivity))) fun p => ne_of_gt (by positivity)
  have hρ : ContDiff ℝ ∞ fun p : ℝ × ℂ => bandDist p.1 :=
    (contDiff_const.add (hu.pow 2)).sqrt fun p => ne_of_gt (by positivity)
  have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  have hw : ContDiff ℝ ∞ bandBase :=
    Complex.equivRealProdCLM.symm.contDiff.comp
      ((contDiff_const.sub (hρ.mul hre)).prodMk (hρ.mul him))
  have hQ : ContDiff ℝ ∞ fun p => outerForm (bandBase p) :=
    (contDiff_const.sub (hw.norm_sq ℝ)).mul (((hw.add contDiff_const).norm_sq ℝ).sub contDiff_const)
  have hz : ContDiffAt ℝ ∞ (fun p => bandHeight p.1 * √(outerForm (bandBase p))) (X, c) :=
    hu.contDiffAt.mul (hQ.contDiffAt.sqrt (bandBase_spec X hc).2.2.1.ne')
  refine (contDiffAt_piLp 2).2 (fun k => ?_)
  fin_cases k
  · exact (Complex.reCLM.contDiff.comp hw).contDiffAt
  · exact (Complex.imCLM.contDiff.comp hw).contDiffAt
  · exact hz

/-- The map of the band is smooth. -/
theorem contMDiff_bandPoint : ContMDiff (𝓘(ℝ).prod (𝓡 1)) (𝓡 2) ∞ bandPoint :=
  Surface.contMDiff_standard_of_comp_val 2 (f := bandPoint) fun p =>
    (contDiffAt_bandVec p.1 p.2.norm_coe).contMDiffAt.comp (g := bandVec)
      (f := fun p : ℝ × Circle => (p.1, (p.2 : ℂ))) p
      (contMDiff_fst.prodMk_space (contMDiff_coe_sphere.comp contMDiff_snd) p)

/-- The coordinates are smooth at the band. -/
theorem contDiffAt_bandCoord (X : ℝ) {c : ℂ} (hc : ‖c‖ = 1) :
    ContDiffAt ℝ ∞ bandCoord (bandVec (X, c)) := by
  obtain ⟨hn, -, hQ, -⟩ := bandBase_spec X hc
  have hb : ContDiff ℝ ∞ base :=
    Complex.equivRealProdCLM.symm.contDiff.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.prodMk
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff)
  have h2 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 2 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  have hQf : ContDiff ℝ ∞ fun q => outerForm (base q) :=
    (contDiff_const.sub (hb.norm_sq ℝ)).mul (((hb.add contDiff_const).norm_sq ℝ).sub contDiff_const)
  have hQp : 0 < outerForm (base (bandVec (X, c))) := by rw [bandVec, base_point]; exact hQ
  have hu : ContDiffAt ℝ ∞ (fun q => q 2 / √(outerForm (base q))) (bandVec (X, c)) :=
    h2.contDiffAt.div (hQf.contDiffAt.sqrt hQp.ne') (Real.sqrt_pos.2 hQp).ne'
  have hval : bandVec (X, c) 2 / √(outerForm (base (bandVec (X, c)))) = bandHeight X := by
    rw [bandVec, Surface.point₃_two, base_point,
      mul_div_cancel_right₀ _ (Real.sqrt_pos.2 hQ).ne']
  have hs : 0 < 1 - 64 * (bandVec (X, c) 2 / √(outerForm (base (bandVec (X, c))))) ^ 2 := by
    rw [hval]
    linarith [(sq_bandHeight X).2]
  exact ((contDiffAt_const.mul hu).div
    ((contDiffAt_const.sub (contDiffAt_const.mul (hu.pow 2))).sqrt hs.ne')
      (Real.sqrt_pos.2 hs).ne').prodMk
    (contDiffAt_holeDir ⟨_, bandVec_mem X hc⟩)

/-! ### The collapsed angle -/

/-- The collapsed angle. -/
def bandDual (q : standard 2) : ℂ :=
  if (base q).re < -(1 / 2) then -1 else collapse (1 / 200) (holeDir q)

/-- Left of `-2/5` the angle is collapsed to `-1`. -/
theorem bandDual_of_lt {q : standard 2} (h : (base q).re < -(2 / 5)) : bandDual q = -1 := by
  rw [bandDual]
  split_ifs with hx
  · rfl
  obtain ⟨-, hd, -⟩ := base_mem_two q
  obtain ⟨hne, -⟩ := norm_holeDir q
  refine collapse_of_re_le (δ := 1 / 200) (by norm_num) ?_
  have hpos := norm_pos_iff.2 hne
  have hd' : 1 / 36 ≤ ‖base q + 1 / 2‖ ^ 2 := by nlinarith [norm_nonneg (base q + 1 / 2)]
  rw [Complex.sq_norm, Complex.normSq_apply] at hd'
  simp only [Complex.add_re, Complex.add_im] at hd'
  norm_num at hd'
  rw [holeDir, Complex.smul_re, smul_eq_mul, inv_mul_le_iff₀ hpos]
  have hn : ‖base q - 1 / 2‖ ^ 2 =
      ((base q).re - 1 / 2) ^ 2 + (base q).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [sq]
  have hre : ((starRingEnd ℂ) (1 / 2 - base q)).re = 1 / 2 - (base q).re := by simp
  rw [hre]
  nlinarith [not_lt.1 hx, hn, hpos]

/-- Right of `-1/2` the angle is the collapse of the direction. -/
theorem bandDual_of_gt {q : standard 2} (h : -(1 / 2) ≤ (base q).re) :
    bandDual q = collapse (1 / 200) (holeDir q) :=
  if_neg (not_lt.2 h)

/-- The collapsed angle has values in the circle. -/
theorem norm_bandDual (q : standard 2) : ‖bandDual q‖ = 1 := by
  rw [bandDual]
  split_ifs
  · simp
  · exact norm_collapse (by norm_num) (by norm_num) (norm_holeDir q).2

/-- The collapsed angle is smooth. -/
theorem contMDiff_bandDual : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ bandDual := fun q => by
  have hre : Continuous fun p : standard 2 => (base p).re :=
    Complex.continuous_re.comp (continuous_base.comp continuous_subtype_val)
  rcases lt_or_ge (base q).re (-(9 / 20)) with h | h
  · refine contMDiffAt_const.congr_of_eventuallyEq (f := fun _ => (-1 : ℂ)) ?_
    filter_upwards [hre.continuousAt.eventually_lt continuousAt_const
      (show (base q).re < -(2 / 5) by linarith)] with p hp
    exact bandDual_of_lt hp
  · refine ((((contDiffAt_collapse (δ := 1 / 200) (by norm_num) (by norm_num)
      (norm_holeDir q).2).comp _ (contDiffAt_holeDir q)).contMDiffAt).comp q
        (Surface.contMDiff_standard_val 2 q)).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_const.eventually_lt hre.continuousAt
      (show -(1 / 2) < (base q).re by linarith)] with p hp
    exact bandDual_of_gt hp.le

/-- In the band the collapsed angle is the collapse of the angle. -/
theorem bandDual_bandPoint (p : ℝ × Circle) : bandDual (bandPoint p) = collapse (1 / 200) p.2 := by
  rw [bandDual_of_gt (by
    rw [base_bandPoint]
    linarith [(bandBase_spec p.1 p.2.norm_coe).2.2.2])]
  exact congrArg _ (congrArg Prod.snd (bandCoord_bandVec p.1 p.2.norm_coe))

/-- The fibre over one is the section between the holes. -/
theorem bandDual_eq_one_iff (q : standard 2) :
    bandDual q = 1 ↔ (base q).im = 0 ∧ -(1 / 3) ≤ (base q).re ∧ (base q).re ≤ 1 / 3 := by
  obtain ⟨hw, hd, hh⟩ := base_mem_two q
  obtain ⟨hne, hn⟩ := norm_holeDir q
  have hpos := norm_pos_iff.2 hne
  unfold holeForm at hh
  have hd2 : 1 / 36 ≤ ‖base q + 1 / 2‖ ^ 2 := by nlinarith
  rw [Complex.sq_norm, Complex.normSq_apply] at hh hd2
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im] at hh hd2
  norm_num at hh hd2
  have key : holeDir q = 1 ↔ (base q).im = 0 ∧ (base q).re ≤ 1 / 2 := by
    constructor
    · intro h
      have hi := congrArg Complex.im h
      have hr := congrArg Complex.re h
      rw [holeDir, Complex.smul_im, smul_eq_mul, Complex.one_im, mul_eq_zero,
        or_iff_right (inv_ne_zero hpos.ne')] at hi
      rw [holeDir, Complex.smul_re, smul_eq_mul, Complex.one_re, inv_mul_eq_one₀ hpos.ne'] at hr
      simp at hi
      have hr' : ((starRingEnd ℂ) (1 / 2 - base q)).re = 1 / 2 - (base q).re := by simp
      exact ⟨hi, by linarith⟩
    · rintro ⟨hi, hr⟩
      have e : base q - 1 / 2 = ((base q).re - 1 / 2 : ℝ) := by
        refine Complex.ext ?_ ?_ <;> simp [hi]
      have hr' : (base q).re - 1 / 2 ≠ 0 := fun h0 => hne (by rw [e, h0]; simp)
      have hn' : ‖base q - 1 / 2‖ = 1 / 2 - (base q).re := by
        rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
        ring
      refine Complex.ext ?_ ?_
      · rw [holeDir, Complex.smul_re, smul_eq_mul, hn', Complex.one_re,
          show ((starRingEnd ℂ) (1 / 2 - base q)).re = 1 / 2 - (base q).re by simp]
        exact inv_mul_cancel₀ fun h0 => hr' (by linarith)
      · simp [holeDir, hi]
  rw [bandDual]
  split_ifs with hx
  · refine iff_of_false (by norm_num) fun h => by linarith [h.2.1]
  rw [collapse_eq_one_iff (by norm_num) (by norm_num) hn, key]
  have hx' := not_lt.1 hx
  constructor
  · rintro ⟨hi, hr⟩
    rw [hi] at hh hd2
    exact ⟨hi, by nlinarith, by nlinarith⟩
  · rintro ⟨hi, -, hr⟩
    exact ⟨hi, by linarith⟩

/-- The fibre over one is regular. -/
theorem angularForm_bandDual_ne_zero {q : standard 2} (h : bandDual q = 1) :
    Manifold.angularForm (𝓡 2) bandDual q ≠ 0 := by
  obtain ⟨hi, hl, hr⟩ := (bandDual_eq_one_iff q).1 h
  let A := mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (Subtype.val : standard 2 → EuclideanSpace ℝ (Fin 3)) q
  let D := fderiv ℝ (Surface.StandardModel.defect 2) q
  let ey : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  have hD : D ey = 0 := by
    have hl' : HasDerivAt (fun s : ℝ => (q : EuclideanSpace ℝ (Fin 3)) + s • ey) ey 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ey).const_add
        (q : EuclideanSpace ℝ (Fin 3))
    have hf : DifferentiableAt ℝ (Surface.StandardModel.defect 2) q :=
      ((Surface.contDiff_defect 2).differentiable (by simp)).differentiableAt
    have h1 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hf.hasFDerivAt hl' (by simp)
    have heven : (fun s : ℝ => Surface.StandardModel.defect 2 (q + (-s) • ey)) =
        fun s => Surface.StandardModel.defect 2 (q + s • ey) := funext fun s => by
      have h1' : (q : EuclideanSpace ℝ (Fin 3)) 1 = 0 := hi
      simp [Surface.StandardModel.defect, Surface.StandardModel.profile, ey, h1']
    have h2 := h1.comp_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).neg) (by simp)
    have h3 : HasDerivAt (fun s : ℝ => Surface.StandardModel.defect 2 (q + s • ey)) (-(D ey))
        0 := by
      rw [← heven]
      simpa [Function.comp_def, D] using h2
    have h4 := h1.unique h3
    linarith
  obtain ⟨v, hv⟩ : ∃ v, A v = ey := by
    have hne : (D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) ≠ 0 := fun e =>
      Surface.StandardModel.fderiv_defect_ne_zero q.2 (ContinuousLinearMap.coe_injective e)
    let A' : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := A.toLinearMap
    have hle : LinearMap.range A' ≤ LinearMap.ker (D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) := by
      rintro _ ⟨v, rfl⟩
      exact Surface.fderiv_defect_mfderiv_standard_val 2 q v
    have hA : Function.Injective A' := Surface.injective_mfderiv_standard_val 2 q
    have h1 : Module.finrank ℝ (LinearMap.range A') = 2 :=
      (LinearMap.finrank_range_of_inj hA).trans finrank_euclideanSpace_fin
    have h2 := LinearMap.finrank_range_add_finrank_ker
      (D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)
    rw [finrank_euclideanSpace_fin] at h2
    have h3 : 0 < Module.finrank ℝ (LinearMap.range (D : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)) :=
      Module.finrank_pos_iff.2 (Submodule.nontrivial_iff_ne_bot.2
        (mt LinearMap.range_eq_bot.1 hne))
    have := Submodule.eq_of_le_of_finrank_le hle (by omega)
    have hm : ey ∈ LinearMap.range A' := this ▸ hD
    exact hm
  intro h0
  have hφ : HasFDerivAt (fun p => (collapse (1 / 200) (holeDir p)).im)
      (Complex.imCLM.comp (fderiv ℝ holeDir q)) q := by
    have hone : holeDir q = 1 := by
      have := h
      rw [bandDual_of_gt (by linarith)] at this
      exact (collapse_eq_one_iff (by norm_num) (by norm_num) (norm_holeDir q).2).1 this
    have h1 : HasFDerivAt (fun z => (collapse (1 / 200) z).im) Complex.imCLM (holeDir q) := by
      rw [hone]
      exact hasFDerivAt_im_collapse (by norm_num)
    exact h1.comp _ ((contDiffAt_holeDir q).differentiableAt (by simp)).hasFDerivAt
  have hn : ‖base (q : EuclideanSpace ℝ (Fin 3)) - 1 / 2‖ ≠ 0 :=
    norm_ne_zero_iff.2 (norm_holeDir q).1
  have hey : (fderiv ℝ holeDir q ey).im = ‖base (q : EuclideanSpace ℝ (Fin 3)) - 1 / 2‖⁻¹ := by
    have hl' : HasDerivAt (fun s : ℝ => (q : EuclideanSpace ℝ (Fin 3)) + s • ey) ey 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ey).const_add
        (q : EuclideanSpace ℝ (Fin 3))
    have h1 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      ((contDiffAt_holeDir q).differentiableAt (by simp)).hasFDerivAt hl' (by simp)
    have h2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    have hN : DifferentiableAt ℝ
        (fun s : ℝ => ‖base ((q : EuclideanSpace ℝ (Fin 3)) + s • ey) - 1 / 2‖⁻¹) 0 := by
      have hb : Differentiable ℝ base :=
        (Complex.equivRealProdCLM.symm.differentiable.comp
          (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).differentiable).prodMk
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).differentiable))
      refine DifferentiableAt.inv ?_ (by simpa using hn)
      exact DifferentiableAt.norm ℝ (((hb.differentiableAt.comp (0 : ℝ)
        hl'.differentiableAt)).sub (differentiableAt_const _))
        (by simpa using norm_ne_zero_iff.1 hn)
    have h3 : HasDerivAt
        (fun s : ℝ => ‖base ((q : EuclideanSpace ℝ (Fin 3)) + s • ey) - 1 / 2‖⁻¹ * s)
        ‖base (q : EuclideanSpace ℝ (Fin 3)) - 1 / 2‖⁻¹ 0 := by
      simpa using hN.hasDerivAt.fun_mul (hasDerivAt_id (0 : ℝ))
    have he : (Complex.imCLM ∘ holeDir ∘ fun s : ℝ => (q : EuclideanSpace ℝ (Fin 3)) + s • ey) =
        fun s => ‖base ((q : EuclideanSpace ℝ (Fin 3)) + s • ey) - 1 / 2‖⁻¹ * s :=
      funext fun s => by
      have h1' : (q : EuclideanSpace ℝ (Fin 3)) 1 = 0 := hi
      simp [holeDir, base, ey, h1']
    rw [he] at h2
    exact h2.unique h3
  have hev : (fun p : standard 2 => (bandDual p).im) =ᶠ[𝓝 q]
      (fun p => (collapse (1 / 200) (holeDir p)).im) ∘ Subtype.val := by
    filter_upwards [continuousAt_const.eventually_lt
      (Complex.continuous_re.comp (continuous_base.comp continuous_subtype_val)).continuousAt
      (show -(1 / 2) < (base q).re by linarith)] with p hp
    exact congrArg Complex.im (bandDual_of_gt (le_of_lt hp))
  have hd := hasMFDerivAt_unique (Complex.imCLM.hasMFDerivAt.comp q
    ((contMDiff_bandDual q).mdifferentiableAt (by simp)).hasMFDerivAt)
      ((hφ.hasMFDerivAt.comp q
        ((Surface.contMDiff_standard_val 2 q).mdifferentiableAt (by simp)).hasMFDerivAt
          ).congr_of_eventuallyEq hev)
  have him := DFunLike.congr_fun hd v
  have hform := DFunLike.congr_fun h0 fun _ => v
  have hz : (mvfderiv (𝓡 2) bandDual q v).im = 0 := by
    change (2 * Real.pi)⁻¹ * ((starRingEnd ℂ (bandDual q)) *
      mvfderiv (𝓡 2) bandDual q v).im = 0 at hform
    simpa [h, Real.pi_ne_zero] using hform
  have hval : (fderiv ℝ holeDir q (A v)).im = 0 := him.symm.trans hz
  rw [hv, hey, inv_eq_zero] at hval
  exact hn hval

/-! ### The arc and the circle round the other hole -/

/-- The first coordinate along the arc: from the edge to the other hole and back. -/
def arcPos (τ : ℝ) : ℝ := -(1 / 3) + (1 / 2 - bandRadius + 1 / 3) * |τ|

/-- The form along the arc is non-negative and vanishes only in the middle. -/
theorem formTwo_arcPos {τ : ℝ} (hτ : |τ| ≤ 1) :
    0 ≤ formTwo (arcPos τ) ∧ (formTwo (arcPos τ) = 0 ↔ τ = 0) ∧
      1 / 128 ≤ holeForm (arcPos τ) ∧ (holeForm (arcPos τ) = 1 / 128 ↔ |τ| = 1) := by
  obtain ⟨hb0, hb1⟩ := bandRadius_bounds
  have hb : bandRadius ^ 2 = 1 / 128 + 1 / 36 := by rw [bandRadius, Real.sq_sqrt (by norm_num)]
  have ha := abs_nonneg τ
  have h1 : -(1 / 3) ≤ arcPos τ := by unfold arcPos; nlinarith
  have h2 : arcPos τ ≤ 1 / 2 - bandRadius := by unfold arcPos; nlinarith
  have hh : holeForm (arcPos τ) = (1 / 2 - arcPos τ) ^ 2 - 1 / 36 := by
    have e : (arcPos τ : ℂ) - 1 / 2 = ((arcPos τ - 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [holeForm, e, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  have hh' : 1 / 128 ≤ holeForm (arcPos τ) := by rw [hh]; nlinarith
  have e : (arcPos τ : ℂ) + 1 / 2 = ((arcPos τ + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
  have hd : 1 / 6 ≤ ‖(arcPos τ : ℂ) + 1 / 2‖ := by
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have hw : ‖(arcPos τ : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  obtain ⟨hn, hz⟩ := formTwo_spec hd hw hh'
  refine ⟨hn, ?_, hh', ?_⟩
  · rw [hz, e, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (show 0 < arcPos τ + 1 / 2 by linarith)]
    constructor
    · rintro (h | h)
      · rcases abs_choice (arcPos τ) with h' | h' <;> linarith
      · rw [arcPos] at h
        have : (1 / 2 - bandRadius + 1 / 3) * |τ| = 0 := by linarith
        rcases mul_eq_zero.1 this with h' | h'
        · linarith
        · exact abs_eq_zero.1 h'
    · rintro rfl
      right
      norm_num [arcPos]
  · rw [hh]
    constructor
    · intro h
      have : (1 / 2 - arcPos τ - bandRadius) * (1 / 2 - arcPos τ + bandRadius) = 0 := by
        nlinarith
      rcases mul_eq_zero.1 this with h' | h'
      · have : (1 / 2 - bandRadius + 1 / 3) * (|τ| - 1) = 0 := by rw [arcPos] at h'; linarith
        rcases mul_eq_zero.1 this with h'' | h'' <;> linarith
      · linarith
    · intro h
      rw [arcPos, h]
      nlinarith

/-- The height along the arc. -/
def arcHeight (τ : ℝ) : ℝ := signedRoot τ (formTwo (arcPos τ))

/-- The point of the arc at a parameter. -/
def arcVec (τ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  point₃ ((arcPos τ : ℂ)).re ((arcPos τ : ℂ)).im (arcHeight τ)

/-- The arc lies on the surface outside the band. -/
theorem arcVec_spec {τ : ℝ} (hτ : |τ| ≤ 1) :
    arcVec τ ∈ standard 2 ∧ 1 / 128 ≤ holeForm (base (arcVec τ)) := by
  obtain ⟨h0, -, hh, -⟩ := formTwo_arcPos hτ
  refine ⟨?_, by rwa [arcVec, base_point]⟩
  rw [mem_standard_two, arcVec, Surface.point₃_two, base_point, arcHeight, sq_signedRoot _ h0]

/-- The parameter of the arc. -/
theorem abs_arcParam (s : unitInterval) : |1 - 2 * (s : ℝ)| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [s.2.1, s.2.2]

/-- The arc outside the band, from one edge to the other. -/
def bandArc : C(unitInterval, Outside) where
  toFun s := ⟨⟨arcVec (1 - 2 * s), (arcVec_spec (abs_arcParam s)).1⟩,
    (arcVec_spec (abs_arcParam s)).2⟩
  continuous_toFun := by
    have hp : Continuous fun s : unitInterval => ((arcPos (1 - 2 * (s : ℝ)) : ℝ) : ℂ) := by
      unfold arcPos
      fun_prop
    exact ((continuous_point hp (continuous_signedRoot (by fun_prop) (continuous_forms.1.comp hp)
      fun s h => (formTwo_arcPos (abs_arcParam s)).2.1.2 h)).subtype_mk _).subtype_mk _

/-- The arc is embedded. -/
theorem isEmbedding_bandArc : IsEmbedding bandArc := by
  refine (bandArc.continuous.isClosedEmbedding fun s s' h => ?_).isEmbedding
  have e : arcVec (1 - 2 * (s : ℝ)) = arcVec (1 - 2 * (s' : ℝ)) :=
    congrArg (fun x : Outside => (x.1 : EuclideanSpace ℝ (Fin 3))) h
  have e0 : arcPos (1 - 2 * (s : ℝ)) = arcPos (1 - 2 * (s' : ℝ)) := by
    simpa [arcVec, base] using congrArg (fun q => (base q).re) e
  have e2 : arcHeight (1 - 2 * (s : ℝ)) = arcHeight (1 - 2 * (s' : ℝ)) := by
    simpa [arcVec] using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) e
  have hb := bandRadius_bounds.2
  have ha : |1 - 2 * (s : ℝ)| = |1 - 2 * (s' : ℝ)| := by
    unfold arcPos at e0
    exact mul_left_cancel₀ (show (1 / 2 - bandRadius + 1 / 3) ≠ 0 by linarith) (by linarith)
  refine Subtype.ext ?_
  rcases abs_eq_abs.1 ha with h' | h'
  · linarith
  · obtain ⟨h0, hz, -, -⟩ := formTwo_arcPos (abs_arcParam s')
    rcases eq_or_ne (1 - 2 * (s' : ℝ)) 0 with h'' | h''
    · linarith
    exfalso
    have hp := Real.sqrt_pos.2 (h0.lt_of_ne' fun hf => h'' (hz.1 hf))
    rw [arcHeight, arcHeight, h', show arcPos (-(1 - 2 * (s' : ℝ))) = arcPos (1 - 2 * (s' : ℝ)) by
      simp only [arcPos, abs_neg]] at e2
    unfold signedRoot at e2
    rcases lt_or_gt_of_ne h'' with hs | hs
    · rw [if_pos (by linarith), if_neg (by linarith)] at e2
      linarith
    · rw [if_neg (by linarith), if_pos hs.le] at e2
      linarith

/-- The arc meets the boundary only at its ends. -/
theorem bandArc_mem_boundary_iff (s : unitInterval) :
    bandArc s ∈ TopManifold.boundary 2 Outside ↔ s = 0 ∨ s = 1 := by
  rw [mem_boundary_outside_iff]
  show holeForm (base (arcVec (1 - 2 * (s : ℝ)))) = _ ↔ _
  rw [arcVec, base_point, (formTwo_arcPos (abs_arcParam s)).2.2.2]
  constructor
  · intro h
    rcases (abs_eq zero_le_one).1 h with h' | h'
    · exact Or.inl (Subtype.ext (show (s : ℝ) = 0 by linarith))
    · exact Or.inr (Subtype.ext (show (s : ℝ) = 1 by linarith))
  · rintro (rfl | rfl) <;> norm_num

/-- The ends of the arc are the two edges at the angle zero. -/
theorem bandArc_ends {s : unitInterval} {σ : ℝ} (hσ : σ ^ 2 = 1) (hs : 1 - 2 * (s : ℝ) = σ) :
    (bandArc s).1 = bandPoint (σ, 1) := by
  obtain ⟨hb0, hb1⟩ := bandRadius_bounds
  refine Subtype.ext ?_
  show arcVec (1 - 2 * (s : ℝ)) = bandVec (σ, ((1 : Circle) : ℂ))
  rw [hs, Circle.coe_one]
  have ha : |σ| = 1 := by
    rcases sq_eq_one_iff.1 hσ with rfl | rfl <;> simp
  have hd : bandDist σ = bandRadius := by
    rw [bandDist, (bandHeight_sq_le_iff σ).2.1.2 hσ, bandRadius, add_comm]
  have hw : bandBase (σ, 1) = (arcPos σ : ℂ) := by
    refine Complex.ext ?_ ?_ <;> simp [bandBase, hd, arcPos, ha]
  obtain ⟨-, hh, hQ, -⟩ := bandBase_spec σ (c := 1) norm_one
  rw [arcVec, bandVec, hw]
  congr 1
  rw [hw] at hh hQ
  rw [arcHeight, formTwo_eq, hh]
  rcases sq_eq_one_iff.1 hσ with rfl | rfl
  · have hp : 0 ≤ bandHeight 1 := by unfold bandHeight; positivity
    rw [signedRoot, if_pos zero_le_one, Real.sqrt_mul hQ.le, Real.sqrt_sq hp, mul_comm]
  · have hp : bandHeight (-1) ≤ 0 := by
      unfold bandHeight
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
    rw [signedRoot, if_neg (by norm_num), Real.sqrt_mul hQ.le, Real.sqrt_sq_eq_abs,
      abs_of_nonpos hp]
    ring

/-- A point outside the band in the fibre over one lies on the arc. -/
theorem exists_bandArc_of_bandDual {x : Outside} (h : bandDual x.1 = 1) : x ∈ range bandArc := by
  obtain ⟨hi, hl, hr⟩ := (bandDual_eq_one_iff x.1).1 h
  obtain ⟨hb0, hb1⟩ := bandRadius_bounds
  have hb : bandRadius ^ 2 = 1 / 128 + 1 / 36 := by rw [bandRadius, Real.sq_sqrt (by norm_num)]
  set x₀ := (base (x.1 : EuclideanSpace ℝ (Fin 3))).re
  have he : base (x.1 : EuclideanSpace ℝ (Fin 3)) = (x₀ : ℂ) :=
    Complex.ext (by simp [x₀]) (by simpa)
  have hx : x₀ ≤ 1 / 2 - bandRadius := by
    have := x.2
    rw [mem_ofPred_eq, he, holeForm, show (x₀ : ℂ) - 1 / 2 = ((x₀ - 1 / 2 : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_real, Real.norm_eq_abs, sq_abs] at this
    nlinarith
  have hden : 0 < 1 / 2 - bandRadius + 1 / 3 := by linarith
  set t := (x₀ + 1 / 3) / (1 / 2 - bandRadius + 1 / 3)
  have ht : 0 ≤ t ∧ t ≤ 1 := ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).2 (by linarith)⟩
  set τ := if 0 ≤ (x.1 : EuclideanSpace ℝ (Fin 3)) 2 then t else -t
  have hτ : |τ| = t := by
    simp only [τ]
    split_ifs <;> simp [abs_of_nonneg ht.1]
  have hτ' := abs_le.1 (hτ.le.trans ht.2)
  refine ⟨⟨(1 - τ) / 2, by linarith, by linarith⟩, Subtype.ext (Subtype.ext ?_)⟩
  show arcVec (1 - 2 * ((1 - τ) / 2)) = _
  rw [show 1 - 2 * ((1 - τ) / 2) = τ by ring]
  have hp : arcPos τ = x₀ := by
    rw [arcPos, hτ, mul_div_cancel₀ _ hden.ne']
    ring
  have hz : arcHeight τ = (x.1 : EuclideanSpace ℝ (Fin 3)) 2 := by
    rw [arcHeight, hp, ← he, ← mem_standard_two.1 x.1.2, signedRoot, Real.sqrt_sq_eq_abs]
    by_cases hc : 0 ≤ (x.1 : EuclideanSpace ℝ (Fin 3)) 2
    · simp only [τ, if_pos hc, if_pos ht.1, abs_of_nonneg hc]
    · rcases ht.1.eq_or_lt with h0 | h0
      · exfalso
        have : formTwo (arcPos τ) = 0 :=
          (formTwo_arcPos (hτ.le.trans ht.2)).2.1.2 (abs_eq_zero.1 (by linarith))
        rw [hp, ← he, ← mem_standard_two.1 x.1.2, sq_eq_zero_iff] at this
        exact hc this.ge
      · simp only [τ, if_neg hc, if_neg (show ¬ 0 ≤ -t by linarith), abs_of_neg (not_le.1 hc),
          neg_neg]
  rw [arcVec, hp, hz, ← he]
  exact Surface.point₃_eta _

/-- On the arc the collapsed angle is one. -/
theorem bandDual_bandArc (s : unitInterval) : bandDual (bandArc s).1 = 1 := by
  obtain ⟨hb0, hb1⟩ := bandRadius_bounds
  have hs := abs_arcParam s
  have := abs_nonneg (1 - 2 * (s : ℝ))
  refine (bandDual_eq_one_iff _).2 ?_
  show (base (arcVec _)).im = 0 ∧ -(1 / 3) ≤ (base (arcVec _)).re ∧ (base (arcVec _)).re ≤ 1 / 3
  rw [arcVec, base_point, Complex.ofReal_im, Complex.ofReal_re, arcPos]
  have hb : (1 : ℝ) / 6 ≤ bandRadius := Real.le_sqrt_of_sq_le (by norm_num)
  refine ⟨rfl, ?_, ?_⟩ <;> nlinarith

/-- The circle round the other hole is outside the band, off its edge. -/
theorem lt_holeForm_holeLoop (z : Circle) :
    1 / 128 < holeForm (base (Surface.holeLoop 2 0 z : EuclideanSpace ℝ (Fin 3))) := by
  have hb : base (Surface.holeLoop 2 0 z : EuclideanSpace ℝ (Fin 3)) =
      -(1 / 2) + (1 / 6 : ℝ) * (z : ℂ) := by
    refine Complex.ext ?_ ?_ <;>
      simp [base, Surface.holeLoop, Surface.holeParam, Surface.holeCentre,
        Surface.holeRadius] <;> norm_num
  rw [hb, holeForm]
  have h1 := norm_sub_norm_le (-(1 : ℂ)) (-((1 / 6 : ℝ) * (z : ℂ)))
  rw [norm_neg, norm_one, norm_neg, norm_mul, z.norm_coe, mul_one, Complex.norm_real] at h1
  rw [show -(1 : ℂ) - -((1 / 6 : ℝ) * (z : ℂ)) =
    -(1 / 2) + (1 / 6 : ℝ) * (z : ℂ) - 1 / 2 by ring] at h1
  norm_num at h1 ⊢
  nlinarith

/-- The circle round the other hole, outside the band. -/
def otherHole : C(Circle, Outside) :=
  ⟨fun z => ⟨Surface.holeLoop 2 0 z, (lt_holeForm_holeLoop z).le⟩,
    (Surface.holeLoop 2 0).continuous.subtype_mk _⟩

/-- It is embedded. -/
theorem isEmbedding_otherHole : IsEmbedding otherHole :=
  (otherHole.continuous.isClosedEmbedding fun _ _ h =>
    Surface.holeLoop_injective 2 0 (congrArg (fun x : Outside => x.1) h)).isEmbedding

/-- It is off the edge. -/
theorem disjoint_otherHole : Disjoint (range otherHole) (TopManifold.boundary 2 Outside) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, rfl⟩ h
  rw [mem_boundary_outside_iff] at h
  exact (lt_holeForm_holeLoop z).ne' h

end GaugeAnalysis.GenusTwoModel

end
