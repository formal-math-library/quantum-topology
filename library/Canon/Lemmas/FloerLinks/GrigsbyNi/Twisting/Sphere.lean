/-
A twisted annular closure with the axis in the 3-sphere.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.AxisStrand.AxisJoin
import Canon.Lemmas.FloerLinks.GrigsbyNi.Pair.TwistedClosure
import Canon.Lemmas.FloerLinks.GrigsbyNi.Seam.UniformTwist
import Canon.Lemmas.FloerLinks.GrigsbyNi.Twisting.AnnularTwist
import Canon.Lemmas.Knot.Stereographic

/-!
# The solid torus of the annulus in the 3-sphere

Seen in the 3-sphere, the point `(z, t)` of the solid torus of the thickened annulus is the point
`(meridianPoint 1 z, 2πt)` of the untwisted tube of the great circle.  The map `meridianPoint κ`
is affine for `κ = 0` and injective for every `κ`, so a twisted closed strand family with the
axis is isotopic to a twisted closure.

## Main definitions

* `FloerLinks.GrigsbyNi.Twisting.meridianPoint`, `meridianInv`: the map and its inverse.

## Main results

* `FloerLinks.GrigsbyNi.Twisting.stereoInv_closureMap`: the comparison of the solid tori.
* `FloerLinks.GrigsbyNi.Twisting.exists_isTwistedClosure`: the isotopy.
-/

open Knot Set Metric Real Braid.ClosedBraid
open scoped ContDiff Manifold

noncomputable section

namespace FloerLinks.GrigsbyNi.Twisting

/-- The scaled radius in the family of planar maps. -/
def meridianRadius (κ : ℝ) (z : ℂ) : ℝ := 1 + κ * (1 + z.re) / 2

/-- The planar maps: affine for `κ = 0`, the solid torus of `A × I` in the sphere for `κ = 1`. -/
def meridianPoint (κ : ℝ) (z : ℂ) : ℂ :=
  ⟨(1 - z.im) / (2 * meridianRadius κ z),
    ((1 + z.re) + κ / 4 * ((1 + z.re) ^ 2 + (1 - z.im) ^ 2)) / (2 * meridianRadius κ z)⟩

/-- The radius of a point of the image. -/
def imageRadius (κ : ℝ) (w : ℂ) : ℝ :=
  (κ * w.im + √((κ * w.im) ^ 2 + 1 + (κ * w.re) ^ 2)) / (1 + (κ * w.re) ^ 2)

/-- The inverse of the planar maps. -/
def meridianInv (κ : ℝ) (w : ℂ) : ℂ :=
  ⟨2 * (2 * w.im * imageRadius κ w - κ * w.re ^ 2 * imageRadius κ w ^ 2) /
      (imageRadius κ w + 1) - 1, 1 - 2 * imageRadius κ w * w.re⟩

/-- The radius is the positive root. -/
theorem imageRadius_spec (κ : ℝ) (w : ℂ) : 0 < imageRadius κ w ∧
    (1 + (κ * w.re) ^ 2) * imageRadius κ w ^ 2 - 2 * (κ * w.im) * imageRadius κ w - 1 = 0 := by
  have hs : √((κ * w.im) ^ 2 + 1 + (κ * w.re) ^ 2) ^ 2 =
      (κ * w.im) ^ 2 + 1 + (κ * w.re) ^ 2 := sq_sqrt (by positivity)
  have hlt : |κ * w.im| < √((κ * w.im) ^ 2 + 1 + (κ * w.re) ^ 2) :=
    lt_sqrt_of_sq_lt (by rw [sq_abs]; nlinarith [sq_nonneg (κ * w.re)])
  have hpos : (0 : ℝ) < 1 + (κ * w.re) ^ 2 := by positivity
  refine ⟨div_pos (by linarith [neg_abs_le (κ * w.im)]) hpos, ?_⟩
  unfold imageRadius
  generalize √((κ * w.im) ^ 2 + 1 + (κ * w.re) ^ 2) = S at hs ⊢
  field_simp
  linear_combination hs

/-- The inverse is a right inverse and keeps the radius positive. -/
theorem meridianPoint_meridianInv (κ : ℝ) (w : ℂ) :
    meridianRadius κ (meridianInv κ w) = imageRadius κ w ∧
      meridianPoint κ (meridianInv κ w) = w := by
  obtain ⟨hR, hq⟩ := imageRadius_spec κ w
  have hR1 : imageRadius κ w + 1 ≠ 0 := by linarith
  have hrad : meridianRadius κ (meridianInv κ w) = imageRadius κ w := by
    simp only [meridianRadius, meridianInv]
    field_simp
    linear_combination (-2) * hq
  refine ⟨hrad, ?_⟩
  set R := imageRadius κ w with hRdef
  set a := 1 + (meridianInv κ w).re with ha
  have hb : 1 - (meridianInv κ w).im = 2 * R * w.re := by simp [meridianInv, hRdef]
  have hκa : κ * a = 2 * (R - 1) := by
    rw [← hrad, meridianRadius]
    ring
  have ha' : a * (R + 1) = 2 * (2 * w.im * R - κ * w.re ^ 2 * R ^ 2) := by
    simp only [ha, meridianInv, ← hRdef]
    field_simp
    ring
  rw [meridianPoint, hrad, hb, ← ha]
  apply Complex.ext <;> simp only
  · field_simp
  · rw [div_eq_iff (by positivity)]
    linear_combination (a / 4) * hκa + (1 / 2) * ha'

/-- The inverse is a left inverse where the radius is positive. -/
theorem meridianInv_meridianPoint {κ : ℝ} {z : ℂ} (hR : 0 < meridianRadius κ z) :
    meridianInv κ (meridianPoint κ z) = z := by
  set R := meridianRadius κ z with hRdef
  set w := meridianPoint κ z with hw
  have hx : 2 * R * w.re = 1 - z.im := by
    rw [hw, meridianPoint, ← hRdef]
    field_simp
  have hy : 2 * R * w.im = (1 + z.re) + κ / 4 * ((1 + z.re) ^ 2 + (1 - z.im) ^ 2) := by
    rw [hw, meridianPoint, ← hRdef]
    field_simp
  have hκ : κ * (1 + z.re) = 2 * (R - 1) := by
    rw [hRdef, meridianRadius]
    ring
  have hq : (1 + (κ * w.re) ^ 2) * R ^ 2 - 2 * (κ * w.im) * R - 1 = 0 := by
    have e1 : κ * (2 * R * w.im) = 2 * (R - 1) + (R - 1) ^ 2 + (κ * (R * w.re)) ^ 2 := by
      rw [hy, ← hx]
      linear_combination (1 + (κ * (1 + z.re) + 2 * (R - 1)) / 4) * hκ
    linear_combination -e1
  obtain ⟨hI, hI'⟩ := imageRadius_spec κ w
  have heq : imageRadius κ w = R := by
    have h : (imageRadius κ w - R) *
        ((1 + (κ * w.re) ^ 2) * (imageRadius κ w + R) - 2 * (κ * w.im)) = 0 := by
      linear_combination hI' - hq
    rcases mul_eq_zero.1 h with h | h
    · linarith
    · exfalso
      have h1 : (1 + (κ * w.re) ^ 2) * imageRadius κ w * R = -1 := by
        linear_combination R * h - hq
      nlinarith [mul_pos hI hR, sq_nonneg (κ * w.re)]
  rw [meridianInv, heq]
  apply Complex.ext <;> simp only
  · have h2 : 2 * R * w.im - κ * w.re ^ 2 * R ^ 2 = (1 + z.re) * (R + 1) / 2 := by
      linear_combination hy - κ * (2 * R * w.re + (1 - z.im)) / 4 * hx +
        (1 + z.re) / 4 * hκ
    rw [show 2 * w.im * R = 2 * R * w.im by ring, h2]
    field_simp
    ring
  · linarith

/-- The inverse is smooth. -/
theorem contDiff_meridianInv (κ : ℝ) : ContDiff ℝ ∞ (meridianInv κ) := by
  have hs : ContDiff ℝ ∞ (imageRadius κ) := by
    unfold imageRadius
    exact ((contDiff_const.mul Complex.imCLM.contDiff).add
      (((((contDiff_const.mul Complex.imCLM.contDiff).pow 2).add contDiff_const).add
        ((contDiff_const.mul Complex.reCLM.contDiff).pow 2)).sqrt
          fun w => by positivity)).div
      (contDiff_const.add ((contDiff_const.mul Complex.reCLM.contDiff).pow 2))
      fun w => by positivity
  have hre : ContDiff ℝ ∞ fun w : ℂ => 2 * (2 * w.im * imageRadius κ w -
      κ * w.re ^ 2 * imageRadius κ w ^ 2) / (imageRadius κ w + 1) - 1 :=
    ((contDiff_const.mul (((contDiff_const.mul Complex.imCLM.contDiff).mul hs).sub
      ((contDiff_const.mul (Complex.reCLM.contDiff.pow 2)).mul (hs.pow 2)))).div
        (hs.add contDiff_const) fun w => by
          linarith [(imageRadius_spec κ w).1]).sub contDiff_const
  exact Complex.equivRealProdCLM.symm.contDiff.comp (hre.prodMk (contDiff_const.sub
    ((contDiff_const.mul hs).mul Complex.reCLM.contDiff)))

/-- The planar maps are smooth where the radius is not zero. -/
theorem contDiffAt_meridianPoint {x : ℝ × ℂ} (hx : meridianRadius x.1 x.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : ℝ × ℂ => meridianPoint y.1 y.2) x := by
  have hre : ContDiff ℝ ∞ fun y : ℝ × ℂ => y.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun y : ℝ × ℂ => y.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  have hR : ContDiff ℝ ∞ fun y : ℝ × ℂ => 2 * meridianRadius y.1 y.2 :=
    contDiff_const.mul (contDiff_const.add
      ((contDiff_fst.mul (contDiff_const.add hre)).div_const 2))
  have hR0 : 2 * meridianRadius x.1 x.2 ≠ 0 := mul_ne_zero two_ne_zero hx
  exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp x
    (((contDiff_const.sub him).contDiffAt.div hR.contDiffAt hR0).prodMk
      ((((contDiff_const.add hre).add ((contDiff_fst.div_const 4).mul
        (((contDiff_const.add hre).pow 2).add ((contDiff_const.sub him).pow 2))))).contDiffAt.div
          hR.contDiffAt hR0))

/-- The radius of `A × I` is the radius of the last planar map. -/
theorem meridianRadius_one (z : ℂ) : meridianRadius 1 z = 3 / 2 + z.re / 2 := by
  rw [meridianRadius]; ring

/-- **The solid torus of `A × I` in the sphere.** -/
theorem stereoInv_closureMap {p : ℂ × ℝ} (hp : -3 < p.1.re) :
    stereoInv (closureMap p) = SphereTube.tubeMap 0 (2 * π * p.2, meridianPoint 1 p.1) := by
  refine Subtype.ext ?_
  rw [stereoInv_apply]
  show _ = SphereTube.tubeFun 0 (2 * π * p.2, meridianPoint 1 p.1)
  set w := meridianPoint 1 p.1 with hw
  set R := 3 / 2 + p.1.re / 2 with hRdef
  have hR : 0 < R := by rw [hRdef]; linarith
  set Z := 1 / 2 - p.1.im / 2 with hZ
  have hwre : w.re = Z / R := by
    rw [hw, meridianPoint, meridianRadius_one, ← hRdef, hZ]
    field_simp
  have hwim : w.im = (R ^ 2 + Z ^ 2 - 1) / (2 * R) := by
    rw [hw, meridianPoint, meridianRadius_one, ← hRdef, hZ, hRdef]
    field_simp
    ring
  have hnorm : ‖closureMap p‖ ^ 2 = R ^ 2 + Z ^ 2 := by
    rw [norm_sq_eq_sum_three]
    simp only [closureMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one, hRdef, hZ]
  have hρ : SphereTube.rho (2 * π * p.2, w) = (R ^ 2 + Z ^ 2 + 1) / (2 * R) := by
    rw [SphereTube.rho, sqrt_eq_iff_eq_sq (by positivity) (by positivity), Complex.sq_norm,
      Complex.normSq_apply, hwre, hwim]
    field_simp
    ring
  ext i
  simp only [SphereTube.tubeFun, SphereTube.twist, hρ, hnorm]
  fin_cases i <;> simp [closureMap, ← hRdef, hwre, hwim] <;> field_simp
  linarith

/-- The affine end of the planar maps mixed with the identity. -/
def affineMix (μ : ℝ) : ℂ × ℂ :=
  ((1 - μ : ℝ) * (Complex.I / 2) + (μ : ℂ), (1 - μ : ℝ) * ((1 + Complex.I) / 2))

/-- The mixed slope is not zero. -/
theorem affineMix_ne_zero (μ : ℝ) : (affineMix μ).1 ≠ 0 := by
  intro h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [affineMix] at h1 h2
  linarith

/-- The stages of the deformation: first `κ` runs from one to zero, then the affine map to the
identity. -/
def stageMap (u : ℝ) (z : ℂ) : ℂ :=
  (1 - smoothTransition (3 * u - 2) : ℝ) * meridianPoint (1 - smoothTransition (3 * u)) z +
    (smoothTransition (3 * u - 2) : ℂ) * z

/-- At the first stage the map is the one of `A × I`. -/
theorem stageMap_zero (z : ℂ) : stageMap 0 z = meridianPoint 1 z := by
  simp [stageMap, smoothTransition.zero_of_nonpos]

/-- At the last stage the map is the identity. -/
theorem stageMap_one (z : ℂ) : stageMap 1 z = z := by
  rw [stageMap, smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 3 * 1 - 2)]
  simp

/-- Every stage is a planar map with a smooth inverse on the disc. -/
theorem exists_stageInv (u : ℝ) : ∃ Ψ : ℂ → ℂ, ContDiff ℝ ∞ Ψ ∧
    ∀ z : ℂ, ‖z‖ < 1 → Ψ (stageMap u z) = z := by
  rcases (smoothTransition.nonneg (3 * u - 2)).eq_or_lt with h0 | h0
  · set κ := 1 - smoothTransition (3 * u) with hκ
    have hκ0 : 0 ≤ κ := sub_nonneg.2 (smoothTransition.le_one _)
    refine ⟨meridianInv κ, contDiff_meridianInv κ, fun z hz => ?_⟩
    · have h1 : stageMap u z = meridianPoint κ z := by simp [stageMap, ← h0, hκ]
      rw [h1, meridianInv_meridianPoint]
      have := (abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt hz)).1
      rw [meridianRadius]
      nlinarith
  · have hbig : 1 ≤ 3 * u := by
      by_contra h
      rw [smoothTransition.zero_of_nonpos (by linarith)] at h0
      exact lt_irrefl _ h0
    set μ := smoothTransition (3 * u - 2) with hμ
    refine ⟨fun w => (w - (affineMix μ).2) / (affineMix μ).1,
      (contDiff_id.sub contDiff_const).div_const _, fun z _ => ?_⟩
    have h1 : stageMap u z = (affineMix μ).1 * z + (affineMix μ).2 := by
      rw [stageMap, smoothTransition.one_of_one_le hbig, ← hμ, sub_self]
      apply Complex.ext <;> simp [meridianPoint, meridianRadius, affineMix] <;> ring
    simp only [h1, add_sub_cancel_right, mul_div_cancel_left₀ _ (affineMix_ne_zero μ)]

/-- The stages are smooth on the disc. -/
theorem contDiffAt_stageMap {x : ℝ × ℂ} (hx : ‖x.2‖ < 1) :
    ContDiffAt ℝ ∞ (fun y : ℝ × ℂ => stageMap y.1 y.2) x := by
  have hμ : ContDiff ℝ ∞ fun y : ℝ × ℂ => smoothTransition (3 * y.1 - 2) :=
    smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)
  have hR0 : meridianRadius (1 - smoothTransition (3 * x.1)) x.2 ≠ 0 := by
    have h1 := (abs_lt.1 ((Complex.abs_re_le_norm x.2).trans_lt hx)).1
    have h2 : 0 ≤ 1 - smoothTransition (3 * x.1) := sub_nonneg.2 (smoothTransition.le_one _)
    rw [meridianRadius]
    nlinarith
  have hP := ContDiffAt.comp (g := fun y : ℝ × ℂ => meridianPoint y.1 y.2)
    (f := fun y : ℝ × ℂ => (1 - smoothTransition (3 * y.1), y.2)) x
    (contDiffAt_meridianPoint hR0) ((contDiff_const.sub (smoothTransition.contDiff.comp
      (contDiff_const.mul contDiff_fst))).prodMk contDiff_snd).contDiffAt
  exact (((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub hμ)).contDiffAt.mul hP)).add
    ((Complex.ofRealCLM.contDiff.comp hμ).contDiffAt.mul contDiffAt_snd)

/-- A point above the image of a stage. -/
def stageLift (u : ℝ) (q : ℂ × ℝ) : ℂ × ℝ := (meridianInv 1 (stageMap u q.1), q.2)

/-- The lifted stages have positive radius. -/
theorem stageLift_re (u : ℝ) (q : ℂ × ℝ) : -3 < (stageLift u q).1.re := by
  have h := (meridianPoint_meridianInv 1 (stageMap u q.1)).1
  rw [meridianRadius_one] at h
  have := (imageRadius_spec 1 (stageMap u q.1)).1
  simp only [stageLift]
  linarith

/-- The axis, run backwards if `rev`. -/
def revAxis (rev : Bool) (θ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  axisCurve (bif rev then -θ else θ)

/-- The axis is an axis in both directions. -/
theorem isAxis_revAxis (rev : Bool) : IsAxis (revAxis rev) := by
  set s : ℝ := bif rev then -1 else 1 with hs
  have hs2 : s * s = 1 := by cases rev <;> simp [hs]
  have hA : revAxis rev = fun θ => axisCurve (s * θ) := by
    funext θ
    cases rev <;> simp [revAxis, hs]
  have hax : ContDiff ℝ ∞ axisCurve := by
    unfold axisCurve
    rw [contDiff_euclidean]
    intro i
    fin_cases i <;> simp <;> fun_prop
  rw [hA]
  refine ⟨hax.comp (contDiff_const.mul contDiff_id), fun t => ?_, fun t => ?_, fun t h => ?_,
    fun a b h => ?_⟩
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]
    simp [axisCurve, cos_sq_add_sin_sq]
  · cases rev <;> simp [axisCurve, hs, mul_add, ← sub_eq_add_neg]
  · have hb : ∀ i, HasDerivAt (fun x : ℝ => axisCurve (s * x) i) (0 : ℝ) t := fun i => by
      have hc : ContDiff ℝ ∞ fun x : ℝ => axisCurve (s * x) :=
        hax.comp (contDiff_const.mul contDiff_id)
      have hd := (hc.differentiable (by simp) t).hasDerivAt
      rw [h] at hd
      simpa [Function.comp_def] using
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hd
    have hlin : HasDerivAt (fun x : ℝ => s * x) s t := by
      simpa using (hasDerivAt_id t).const_mul s
    have h2 := (hb 2).unique (show HasDerivAt (fun x : ℝ => axisCurve (s * x) 2) _ t from by
      simpa [axisCurve] using hlin.cos)
    have h3 := (hb 3).unique (show HasDerivAt (fun x : ℝ => axisCurve (s * x) 3) _ t from by
      simpa [axisCurve] using hlin.sin)
    have := sin_sq_add_cos_sq (s * t)
    nlinarith
  · have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) h
    have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h
    simp [axisCurve] at h2 h3
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj h2 h3)
    cases rev
    · exact ⟨k, by simp only [hs, cond_false] at hk; linarith⟩
    · exact ⟨-k, by simp only [hs, cond_true] at hk; push_cast; linarith⟩

/-- Points over the circle are off the axis of the sphere. -/
theorem stereoInv_closureMap_ne_revAxis (rev : Bool) {p : ℂ × ℝ} (hp : -3 < p.1.re) (t : ℝ) :
    (stereoInv (closureMap p) : EuclideanSpace ℝ (Fin 4)) ≠ revAxis rev t := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h
  simp [stereoInv_apply, revAxis, axisCurve] at h0 h1
  have hd : (0 : ℝ) < ‖closureMap p‖ ^ 2 + 1 := by positivity
  have := off_axis_closureMap hp
  rw [h0.resolve_right hd.ne', h1.resolve_right hd.ne'] at this
  simp at this

/-- Turning by the height composes the untwisted tube to the twisted one. -/
theorem tubeMap_turn (N : ℤ) (q : ℂ × ℝ) :
    SphereTube.tubeMap N (2 * π * q.2, q.1) =
      SphereTube.tubeMap 0 (2 * π * (Seam.turn N q).2, (Seam.turn N q).1) := by
  refine Subtype.ext ?_
  show SphereTube.tubeFun N _ = SphereTube.tubeFun 0 _
  have hρ : SphereTube.rho (2 * π * (Seam.turn N q).2, (Seam.turn N q).1) =
      SphereTube.rho (2 * π * q.2, q.1) := by
    simp only [SphereTube.rho, Seam.turn, Seam.norm_rotate]
  have hw : SphereTube.twist 0 (2 * π * (Seam.turn N q).2, (Seam.turn N q).1) =
      SphereTube.twist N (2 * π * q.2, q.1) := by
    simp only [SphereTube.twist, Seam.turn, Seam.rotate, Int.cast_zero, zero_mul, Complex.exp_zero,
      one_mul]
    congr 2
    push_cast
    ring
  unfold SphereTube.tubeFun
  rw [hρ, hw]
  rfl

variable {n : ℕ}

/-- **A lifted link with the axis, moved into the untwisted tube of the great circle.** -/
theorem exists_tubeJoin {m : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {e : Fin m → ℝ → ℂ × ℝ} (hL : Seam.IsTubeLift L e) (rev : Bool)
    {J : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}
    (hJ : IsJoin (revAxis rev) L J) :
    ∃ J₁ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1),
      (∀ θ, (J₁ 0 θ : EuclideanSpace ℝ (Fin 4)) = revAxis rev θ) ∧
      (∀ j θ, J₁ j.succ θ = SphereTube.tubeMap 0 (2 * π * (e j θ).2, (e j θ).1)) ∧
      J.IsotopicB J₁ := by
  set P : ℝ → Fin m → ℝ → EuclideanSpace ℝ (Fin 3) := fun u j t =>
    closureMap (stageLift u (e j t)) with hP
  have hlift : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => stageLift p.1 (e j p.2) := fun j =>
    ((contDiff_meridianInv 1).comp (contDiff_iff_contDiffAt.2 fun p =>
      ContDiffAt.comp (g := fun y : ℝ × ℂ => stageMap y.1 y.2)
        (f := fun p : ℝ × ℝ => (p.1, (e j p.2).1)) p (contDiffAt_stageMap (hL.norm_lt j p.2))
        (contDiff_fst.prodMk ((hL.contDiff j).fst.comp contDiff_snd)).contDiffAt)).prodMk
      ((hL.contDiff j).snd.comp contDiff_snd)
  have hQ : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => P p.1 j p.2 := fun j =>
    contDiff_closureMap.comp (hlift j)
  have hper : ∀ u j, Function.Periodic (P u j) (2 * π) := fun u j t => by
    obtain ⟨h1, k, hk⟩ := hL.exists_add_period j t
    change closureMap (meridianInv 1 (stageMap u (e j (t + 2 * π)).1), (e j (t + 2 * π)).2) =
      closureMap (meridianInv 1 (stageMap u (e j t).1), (e j t).2)
    rw [h1, hk]
    exact closureMap_add_int (meridianInv 1 (stageMap u (e j t).1), (e j t).2) k
  have hd : ∀ u j t, deriv (P u j) t ≠ 0 := fun u j t => by
    obtain ⟨Ψ, hΨ, hΨ'⟩ := exists_stageInv u
    have hc : DifferentiableAt ℝ (fun x => stageLift u (e j x)) t :=
      (ContDiff.comp (g := fun p : ℝ × ℝ => stageLift p.1 (e j p.2)) (f := fun x : ℝ => (u, x))
        (hlift j) (contDiff_const.prodMk contDiff_id)).differentiable (by simp) t
    show deriv (fun x => closureMap (stageLift u (e j x))) t ≠ 0
    refine deriv_closureMap_comp_ne_zero_of_re (e := fun x => stageLift u (e j x)) hc
      (stageLift_re _ _) fun h0 => hL.deriv_ne_zero j t ?_
    have hne : meridianRadius 1 (stageLift u (e j t)).1 ≠ 0 := by
      rw [meridianRadius_one]
      linarith [stageLift_re u (e j t)]
    have hG : DifferentiableAt ℝ (fun q : ℂ × ℝ => (Ψ (meridianPoint 1 q.1), q.2))
        (stageLift u (e j t)) :=
      (((hΨ.contDiffAt.comp _ (ContDiffAt.comp (g := fun y : ℝ × ℂ => meridianPoint y.1 y.2)
        (f := fun q : ℂ × ℝ => ((1 : ℝ), q.1)) _ (contDiffAt_meridianPoint hne)
        (contDiffAt_const.prodMk contDiffAt_fst))).prodMk contDiffAt_snd)).differentiableAt
          (by simp)
    have hd := hc.hasDerivAt
    rw [h0] at hd
    have hb := hG.hasFDerivAt.comp_hasDerivAt t hd
    rw [map_zero, show (fun q : ℂ × ℝ => (Ψ (meridianPoint 1 q.1), q.2)) ∘
      (fun x => stageLift u (e j x)) = e j from funext fun x => Prod.ext (by
        simp only [Function.comp, stageLift, (meridianPoint_meridianInv 1 _).2,
          hΨ' _ (hL.norm_lt j x)]) rfl] at hb
    exact hb.deriv
  have hinj : ∀ u i j s t, P u i s = P u j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
    intro u i j s t h
    obtain ⟨Ψ, -, hΨ'⟩ := exists_stageInv u
    obtain ⟨h1, k, hk⟩ := (closureMap_eq_iff_of_re (stageLift_re _ _) (stageLift_re _ _)).1 h
    have h2 := congrArg (fun z => Ψ (meridianPoint 1 z)) h1
    simp only [stageLift, (meridianPoint_meridianInv 1 _).2, hΨ' _ (hL.norm_lt _ _)] at h2
    refine L.injective ?_
    rw [hL.apply_eq, hL.apply_eq]
    exact (closureMap_eq_iff (hL.norm_lt _ _) (hL.norm_lt _ _)).2 ⟨h2, k, hk⟩
  have hP1 : ∀ u j, ContDiff ℝ ∞ (P u j) := fun u j => by
    have h := ContDiff.comp (g := fun p : ℝ × ℝ => P p.1 j p.2) (f := fun t : ℝ => (u, t)) (hQ j)
      (contDiff_const.prodMk contDiff_id)
    exact h
  obtain ⟨L₁, hL₁⟩ : ∃ L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m,
      ∀ j t, L₁ j t = P 1 j t :=
    ⟨Link.ofContDiff (P 1) (hP1 1) (hper 1)
      (hd 1) (hinj 1), fun j t => Link.ofContDiff_apply _ _ _ _ _ j t⟩
  have hsep : ∀ u j s t, (stereoInv (P u j s) : EuclideanSpace ℝ (Fin 4)) ≠ revAxis rev t :=
    fun u j s t => stereoInv_closureMap_ne_revAxis rev (stageLift_re _ _) t
  obtain ⟨J₁, hJ₁⟩ := exists_isJoin (isAxis_revAxis rev) L₁ fun j s t => by
    rw [hL₁]; exact hsep 1 j s t
  refine ⟨J₁, hJ₁.1, fun j θ => ?_,
    isotopicB_of_joinFamily (fun _ => revAxis rev) P
      ((isAxis_revAxis rev).smooth.comp contDiff_snd) hQ (fun _ _ => isAxis_revAxis rev)
      (fun u _ => hper u) (fun u _ => hd u) (fun u _ => hinj u) (fun u _ => hsep u) hJ hJ₁
      (fun _ => rfl) (fun _ => rfl) (fun j t => ?_) fun j t => (hL₁ j t).symm⟩
  · rw [hJ₁.2, hL₁, hP]
    simp only
    rw [stereoInv_closureMap (stageLift_re _ _)]
    simp only [stageLift, (meridianPoint_meridianInv 1 _).2, stageMap_one]
  · rw [hL.apply_eq, hP]
    simp only [stageLift, stageMap_zero]
    rw [meridianInv_meridianPoint]
    rw [meridianRadius_one]
    linarith [(abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt (hL.norm_lt j t))).1]

/-- **The twisted closed strands with the axis form a twisted closure up to isotopy.**  Any link
of the sphere made of the axis and of the stereographic image of a link lifted by the uniformly
twisted closed strands is isotopic to a twisted closure. -/
theorem exists_isTwistedClosure (E : StrandFamily n) (N : ℤ) (rev : Bool)
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (numCycles E.next)}
    (hL : Seam.IsTubeLift L fun j t => Seam.turn N (E.curve 0 (cycleMin E.next j)
      ((Function.minimalPeriod E.next (cycleMin E.next j) : ℝ) / (2 * π) * t)))
    {J : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (numCycles E.next + 1)}
    (hJ : IsJoin (revAxis rev) L J) :
    ∃ L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (numCycles E.next + 1),
      IsTwistedClosure E N rev L' ∧ J.IsotopicB L' := by
  obtain ⟨J₁, h0, hs, hiso⟩ := exists_tubeJoin hL rev hJ
  exact ⟨J₁, ⟨fun θ => (h0 θ).trans rfl, fun j θ => (hs j θ).trans (tubeMap_turn N _).symm⟩, hiso⟩

end FloerLinks.GrigsbyNi.Twisting
