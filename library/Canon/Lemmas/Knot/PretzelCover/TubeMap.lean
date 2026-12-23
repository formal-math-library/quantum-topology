/-
The covering map on a refilled solid torus.
-/
import Canon.Lemmas.Knot.PretzelCover.Body
import Canon.Lemmas.Knot.PretzelCover.Outer
import Canon.Lemmas.Knot.PretzelCover.Strand

/-!
# The covering map on a solid torus

A band, the image of a half disc times the circle, is the pillow body.  The map of a solid torus
onto it exchanges the coordinates of the body, moves the two chords to the radii of the strands and
twists them; on the boundary torus it is the covering map of the outer piece at the glued point,
and it takes the two fixed arcs to the two strands.

## Main results

* `Knot.PretzelCover.tubeMap_eq_iff`: its fibres are the orbits of the flip.
* `Knot.PretzelCover.tubeMap_boundary`: its values on the boundary torus.
* `Knot.PretzelCover.exists_tubeMap_eq`: it is onto the band.
* `Knot.PretzelCover.tubeMap_fixed`: the fixed arcs go to the strands.
-/

open Real Metric Set
open Knot.TwoBridgeCover (kappaSq kappaSq_pos semiAxis semiAxis_sq bodyMap bodyMap_boundary
  boundary pillowVec vec vec_eq_iff vec_apply_zero vec_apply_one vec_apply_two circlePoint
  circle_re_sq_add_im_sq)
open scoped ComplexConjugate

noncomputable section

namespace Knot.PretzelCover

variable {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1)

/-! ### The band as a copy of the body -/

/-- The point of the sphere with twice a given disc coordinate. -/
def halfDisc (i : Fin 3) (z : closedBall (0 : ℂ) 1) : sphereTwo :=
  ⟨disc σ i ((z : ℂ) / 2), disc_mem_sphereTwo hσ hσ1 i (by
    have := mem_closedBall_zero_iff.1 z.2
    simp only [norm_div, RCLike.norm_ofNat]
    linarith)⟩

/-- The map of a band's solid torus to the 3-sphere. -/
def bandMap (i : Fin 3) (x : closedBall (0 : ℂ) 1 × Circle) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  outerMap (halfDisc hσ hσ1 i x.1, x.2)

include hσ hσ1

omit hσ hσ1 in
theorem norm_half_le {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : ‖z / 2‖ ≤ 1 / 2 := by
  have := mem_closedBall_zero_iff.1 hz
  simp only [norm_div, RCLike.norm_ofNat]
  linarith

theorem bandMap_flip (i : Fin 3) (x : closedBall (0 : ℂ) 1 × Circle) :
    bandMap hσ hσ1 i (TwoBridgeCover.flip x) = bandMap hσ hσ1 i x := by
  rw [bandMap, bandMap, eq_comm, outerMap_eq_iff]
  refine Or.inr (Prod.ext (Subtype.ext ?_) rfl)
  show disc σ i (conj (x.1 : ℂ) / 2) = ((disc σ i ((x.1 : ℂ) / 2)).1, -(disc σ i ((x.1 : ℂ) / 2)).2)
  rw [← disc_conj, map_div₀, Complex.conj_ofNat]

theorem continuous_bandMap (i : Fin 3) : Continuous (bandMap hσ hσ1 i) := by
  refine continuous_outerMap.comp (Continuous.prodMk ?_ continuous_snd)
  refine Continuous.subtype_mk ?_ _
  unfold disc discLongitude
  fun_prop

/-- The band as the image of the body. -/
def toSphere (i : Fin 3) : body → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  descend (bandMap hσ hσ1 i)

theorem toSphere_bodyProj (i : Fin 3) (x : closedBall (0 : ℂ) 1 × Circle) :
    toSphere hσ hσ1 i (bodyProj x) = bandMap hσ hσ1 i x :=
  descend_bodyProj (bandMap_flip hσ hσ1 i) x

theorem injective_toSphere (i : Fin 3) : Function.Injective (toSphere hσ hσ1 i) := by
  intro a b h
  obtain ⟨x, rfl⟩ := surjective_bodyProj a
  obtain ⟨y, rfl⟩ := surjective_bodyProj b
  rw [toSphere_bodyProj, toSphere_bodyProj] at h
  have hle : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ) / 2‖ ≤ 1 := fun z =>
    (norm_half_le z.2).trans (by norm_num)
  rw [bodyProj_eq_iff]
  rcases (outerMap_eq_iff _ _).1 h with h' | h'
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
    refine Or.inl (Prod.ext (Subtype.ext ?_) h2)
    exact (div_left_inj' two_ne_zero).1
      (disc_injective hσ hσ1 i (hle _) (hle _) (congrArg Subtype.val h1))
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
    refine Or.inr (Prod.ext (Subtype.ext ?_) h2)
    have h3 : disc σ i ((y.1 : ℂ) / 2) =
        ((disc σ i ((x.1 : ℂ) / 2)).1, -(disc σ i ((x.1 : ℂ) / 2)).2) := congrArg Subtype.val h1
    rw [← disc_conj] at h3
    have h4 := disc_injective hσ hσ1 i (hle _) (by rw [RCLike.norm_conj]; exact hle _) h3
    rw [map_div₀, Complex.conj_ofNat] at h4
    exact (div_left_inj' two_ne_zero).1 h4

/-! ### The map of the solid torus -/

omit hσ hσ1 in
theorem isBreakCurve_sqrt_kappaSq : IsBreakCurve fun v => √(kappaSq v) where
  continuous := continuous_sqrt_kappaSq
  pos v := sqrt_pos.2 (kappaSq_pos v)
  le_one _ hv := sqrt_le_one.2 (kappaSq_le_one hv)
  eq_one_iff _ _ := sqrt_kappaSq_eq_one_iff

omit hσ hσ1 in
theorem isBreakCurve_strandBreak : IsBreakCurve strandBreak where
  continuous := continuous_strandBreak
  pos _ := lt_of_lt_of_le one_half_pos (half_le_strandRadius _)
  le_one _ _ := strandRadius_le_one _
  eq_one_iff _ hv := strandBreak_eq_one_iff hv

/-- The homeomorphism of the body that carries the chords to the strands. -/
def bandModel (n : ℤ) : body ≃ₜ body :=
  bodySwap.trans ((bodyRescale isBreakCurve_sqrt_kappaSq isBreakCurve_strandBreak).trans
    (bodyTwist continuous_twistLag twistLag_inv n))

/-- The covering map on the `i`-th solid torus, read on the unit disc. -/
def tubeMap (p : Fin 3 → ℤ) (i : Fin 3) (x : closedBall (0 : ℂ) 1 × Circle) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  toSphere hσ hσ1 i (bandModel (p i) (bodyProj x))

variable {p : Fin 3 → ℤ} {i : Fin 3}

theorem continuous_tubeMap : Continuous (tubeMap hσ hσ1 p i) :=
  (continuous_descend (bandMap_flip hσ hσ1 i) (continuous_bandMap hσ hσ1 i)).comp
    ((bandModel (p i)).continuous.comp continuous_bodyProj)

/-- The fibres are the orbits of the flip. -/
theorem tubeMap_eq_iff (x y : closedBall (0 : ℂ) 1 × Circle) :
    tubeMap hσ hσ1 p i x = tubeMap hσ hσ1 p i y ↔ y = x ∨ y = TwoBridgeCover.flip x := by
  rw [tubeMap, tubeMap, (injective_toSphere hσ hσ1 i).eq_iff,
    (bandModel (p i)).injective.eq_iff, bodyProj_eq_iff]

/-- The map is onto the band. -/
theorem exists_tubeMap_eq (z : closedBall (0 : ℂ) 1 × Circle) :
    ∃ x, tubeMap hσ hσ1 p i x = bandMap hσ hσ1 i z := by
  obtain ⟨x, hx⟩ := surjective_bodyProj ((bandModel (p i)).symm (bodyProj z))
  exact ⟨x, by rw [tubeMap, hx, Homeomorph.apply_symm_apply, toSphere_bodyProj]⟩

/-- Every value is a point of the band. -/
theorem exists_bandMap_eq (x : closedBall (0 : ℂ) 1 × Circle) :
    ∃ z, bandMap hσ hσ1 i z = tubeMap hσ hσ1 p i x := by
  obtain ⟨z, hz⟩ := surjective_bodyProj (bandModel (p i) (bodyProj x))
  exact ⟨z, by rw [tubeMap, ← hz, toSphere_bodyProj]⟩

/-- On the boundary torus the map is the outer covering map at the glued point. -/
theorem tubeMap_boundary (a b : Circle) :
    tubeMap hσ hσ1 p i (boundary a b) = bandMap hσ hσ1 i (boundary (b * a ^ p i) a) := by
  have hS : bodySwap (bodyProj (boundary a b)) = bodyProj (boundary b a) := by
    refine Subtype.ext ?_
    show vec (bodyMap (boundary a b) 1) (bodyMap (boundary a b) 0) (bodyMap (boundary a b) 2)
      = bodyMap (boundary b a)
    rw [bodyMap_boundary, bodyMap_boundary]
    simp [pillowVec, mul_comm]
  have hR : bodyRescale isBreakCurve_sqrt_kappaSq isBreakCurve_strandBreak
      (bodyProj (boundary b a)) = bodyProj (boundary b a) := by
    have hm : (bodyProj (boundary b a) : EuclideanSpace ℝ (Fin 3)) = pillowVec b a :=
      bodyMap_boundary b a
    refine Subtype.ext ?_
    rw [coe_bodyRescale, hm]
    have hA := circle_re_sq_add_im_sq a
    have hB := circle_re_sq_add_im_sq b
    have hv : (a : ℂ).re ^ 2 ≤ 1 := by nlinarith [sq_nonneg (a : ℂ).im]
    simp only [pillowVec, vec_apply_zero, vec_apply_one, vec_apply_two]
    refine vec_eq_iff.2 ⟨?_, rfl, rfl⟩
    have hpair := isBreakCurve_sqrt_kappaSq.pair isBreakCurve_strandBreak hv
    rcases hv.lt_or_eq with hlt | heq
    · refine rescale_self hpair ?_
      rw [width, mul_pow, show (a : ℂ).im ^ 2 = 1 - (a : ℂ).re ^ 2 by linarith,
        mul_div_cancel_right₀ _ (by linarith : (1 : ℝ) - (a : ℂ).re ^ 2 ≠ 0),
        show 1 - (b : ℂ).im ^ 2 = (b : ℂ).re ^ 2 by linarith, sqrt_sq_eq_abs]
    · rw [(isBreakCurve_sqrt_kappaSq.eq_one_iff _ hv).2 heq,
        (isBreakCurve_strandBreak.eq_one_iff _ hv).2 heq]
      have hw : |(b : ℂ).re| ≤ 1 * width (a : ℂ).re ((b : ℂ).im * (a : ℂ).im) := by
        rw [one_mul, width, heq, sub_self, div_zero, sub_zero, sqrt_one]
        exact (sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg (b : ℂ).im])
      rw [rescale, clampAbs_of_abs_le hw]
      ring
  rw [tubeMap, bandModel, Homeomorph.trans_apply, Homeomorph.trans_apply, hS, hR,
    bodyTwist_bodyProj, toSphere_bodyProj]
  refine congrArg (bandMap hσ hσ1 i) (Prod.ext (Subtype.ext ?_) rfl)
  show (b : ℂ) * (turn twistLag (p i) (boundary b a) : ℂ) = ((b * a ^ p i : Circle) : ℂ)
  rw [turn_boundary, Circle.coe_mul]

/-- The fixed point at the height of a parameter goes to the strand at that parameter. -/
theorem tubeMap_fixed {ε a : ℝ} (hε : ε ^ 2 + 0 ^ 2 = 1) (ha : a ∈ Icc (-1 : ℝ) 1)
    {x : closedBall (0 : ℂ) 1 × Circle} (hx : (x.1 : ℂ) = (strandHeight a : ℂ))
    (hx2 : x.2 = circlePoint ε 0 hε) :
    (tubeMap hσ hσ1 p i x : EuclideanSpace ℝ (Fin 4)) = bandPoint σ p i ε a := by
  set t := strandHeight a with ht
  set r := strandRadius a with hr
  set c := √(1 - a ^ 2) with hcdef
  have ht1 : t ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (abs_le.2 (strandHeight_mem_Icc ha))
  have hab : a ^ 2 + c ^ 2 = 1 := by
    rw [hcdef, sq_sqrt (sub_nonneg.2 ((sq_le_one_iff_abs_le_one _).2 (abs_le.2 ha)))]
    ring
  have hr0 : 0 ≤ r := (half_le_strandRadius a).trans' (by norm_num)
  have hε1 : |ε| = 1 := by
    rcases sq_eq_one_iff.1 (show ε ^ 2 = 1 by linarith) with rfl | rfl <;> norm_num
  have hw : ((ε * r : ℝ) : ℂ) ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_mul, hε1, one_mul,
      abs_of_nonneg hr0]
    exact strandRadius_le_one a
  set y : closedBall (0 : ℂ) 1 × Circle := (⟨_, hw⟩, circlePoint a c hab) with hy
  have hax : ∀ u : ℝ, semiAxis u 0 = √(kappaSq u) := fun u => by simp [semiAxis]
  have hB : (bodyProj x : EuclideanSpace ℝ (Fin 3)) = vec t (√(kappaSq t) * ε) 0 := by
    simp [bodyProj, bodyMap, hx, hx2, hax]
  have hY : (bodyProj y : EuclideanSpace ℝ (Fin 3)) = vec (ε * r) t 0 := by
    have : √(kappaSq (ε * r)) = √(kappaSq r) := by
      rw [kappaSq, kappaSq, mul_pow, show ε ^ 2 = 1 by linarith, one_mul]
    simp [bodyProj, bodyMap, y, hax, this, ht, strandHeight, ← hr]
  have hW : width t 0 = 1 := by simp [width]
  have hR : bodyRescale isBreakCurve_sqrt_kappaSq isBreakCurve_strandBreak
      (bodySwap (bodyProj x)) = bodyProj y := by
    refine Subtype.ext ?_
    rw [coe_bodyRescale, coe_bodySwap, hB, hY]
    simp only [vec_apply_zero, vec_apply_one, vec_apply_two, hW]
    refine vec_eq_iff.2 ⟨?_, rfl, rfl⟩
    have hk := sqrt_pos.2 (kappaSq_pos t)
    have hbr := rescale_break (k := √(kappaSq t)) (l := strandBreak t) hk (zero_le_one (α := ℝ))
    rw [mul_one, mul_one] at hbr
    rw [ht, strandBreak_strandHeight ha, ← ht, ← hr] at hbr ⊢
    rcases sq_eq_one_iff.1 (show ε ^ 2 = 1 by linarith) with rfl | rfl
    · rw [mul_one, one_mul, hbr]
    · rw [mul_neg_one, neg_one_mul, rescale_neg (by positivity), hbr]
  rw [tubeMap, bandModel, Homeomorph.trans_apply, Homeomorph.trans_apply, hR, bodyTwist_bodyProj,
    toSphere_bodyProj]
  have hlag : twistLag (circlePoint a c hab) = π * twistShare a - arccos a :=
    if_pos (sqrt_nonneg _)
  have hturn : turn twistLag (p i) y = Circle.exp (p i * π * twistShare a) := by
    have hn : ‖(y.1 : ℂ)‖ = r := by
      show ‖((ε * r : ℝ) : ℂ)‖ = r
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, hε1, one_mul, abs_of_nonneg hr0]
    rw [turn_of_abs_le _ _ (by rw [hn]; exact abs_twistLag_le _)]
    have hu : circlePoint a c hab = Circle.exp (arccos a) := by
      refine Circle.ext (Complex.ext ?_ ?_)
      · simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, cos_arccos ha.1 ha.2]
      · simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, sin_arccos, ← hcdef]
    show circlePoint a c hab ^ p i * Circle.exp (p i * twistLag (circlePoint a c hab)) = _
    rw [hlag, hu, ← Circle.exp_zsmul, ← Circle.exp_add, zsmul_eq_mul]
    congr 1
    ring
  have hz : ((twist twistLag (p i) y).1 : ℂ) / 2 = strandCoord (p i) ε a := by
    show ((ε * r : ℝ) : ℂ) * (turn twistLag (p i) y : ℂ) / 2 = _
    rw [hturn, strandCoord, ← hr]
    push_cast
    ring
  show outerPoint (disc σ i (((twist twistLag (p i) y).1 : ℂ) / 2)).1
    (disc σ i (((twist twistLag (p i) y).1 : ℂ) / 2)).2 a c = _
  rw [hz]
  rfl

end Knot.PretzelCover
