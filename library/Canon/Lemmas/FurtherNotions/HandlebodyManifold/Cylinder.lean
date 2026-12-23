/-
The 4-manifold of a relative 2-handlebody without handles of its own.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.BodyFace
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.FibreSqueeze
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Composition
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The product of `M_{s,t}` and an interval

The front face of a relative 2-handlebody built on `M_{s,t}` is a slab with the feet of `s` handles
on its floor and of `t` handles on its ceiling.  The 3-manifold of the slab with these handles is
the interior of `M_{s,t}`, and the 4-manifold behind the slab with these handles is its product with
the half-line.  So the handles of a relative 2-handlebody are attached to `M_{s,t} × [0, 1)`.

The product structure is that of the half-space behind the slab, with the lines tilted: near the
floor and near the ceiling they become arcs of circles round the floor and the ceiling, which the
gluing of the feet respects.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.exists_diffeomorph_halfLine_prod`: the product.
-/

open Set Function Metric Topology Manifold Filter
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- A smooth step from `0` near the floor of the slab of height `h` to `1` near its ceiling. -/
def faceStep (h z : ℝ) : ℝ :=
  Real.smoothTransition ((z - 1 / 4) / (h - 1 / 2))

variable {h z d : ℝ}

/-- The step is `0` near the floor. -/
theorem faceStep_of_le (hh : 1 ≤ h) (hz : z ≤ 1 / 4) : faceStep h z = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- The step is `1` near the ceiling. -/
theorem faceStep_of_ge (hh : 1 ≤ h) (hz : h - 1 / 4 ≤ z) : faceStep h z = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

/-- The step is smooth. -/
theorem contDiff_faceStep : ContDiff ℝ ∞ (faceStep h) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

/-- The step is monotone. -/
theorem monotone_faceStep (hh : 1 ≤ h) : Monotone (faceStep h) := fun _ _ hxy =>
  Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) (by linarith))

/-- The cosine of the angle with the tangent `d`. -/
def angleCos (d : ℝ) : ℝ :=
  (√(1 + d ^ 2))⁻¹

/-- The cosine is positive. -/
theorem angleCos_pos (d : ℝ) : 0 < angleCos d := by
  unfold angleCos
  positivity

/-- The square of the cosine. -/
theorem angleCos_sq (d : ℝ) : angleCos d ^ 2 * (1 + d ^ 2) = 1 := by
  rw [angleCos, inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]

/-- The cosine is at most `1`. -/
theorem angleCos_le_one (d : ℝ) : angleCos d ≤ 1 :=
  inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by nlinarith [sq_nonneg d]))

/-- The cosine is smooth in the tangent. -/
theorem contDiff_angleCos : ContDiff ℝ ∞ angleCos :=
  ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun d => by positivity).inv fun d => by positivity

/-- Heights, pushed towards the floor and the ceiling by the factor `angleCos d` near them. -/
def tiltedHeight (h d z : ℝ) : ℝ :=
  angleCos d * z + (1 - angleCos d) * (h * faceStep h z)

/-- The pushed heights are smooth. -/
theorem contDiff_tiltedHeight : ContDiff ℝ ∞ fun q : ℝ × ℝ => tiltedHeight h q.1 q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => angleCos q.1 := contDiff_angleCos.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => faceStep h q.2 := contDiff_faceStep.comp contDiff_snd
  exact (h1.mul contDiff_snd).add ((contDiff_const.sub h1).mul (contDiff_const.mul h2))

/-- The push is increasing. -/
theorem strictMono_tiltedHeight (hh : 1 ≤ h) (d : ℝ) : StrictMono (tiltedHeight h d) := by
  intro x y hxy
  have h1 := mul_lt_mul_of_pos_left hxy (angleCos_pos d)
  have h2 := mul_le_mul_of_nonneg_left (monotone_faceStep hh hxy.le) (by linarith : 0 ≤ h)
  have h3 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 (angleCos_le_one d))
  exact add_lt_add_of_lt_of_le h1 h3

/-- The push has a positive derivative. -/
theorem exists_hasDerivAt_tiltedHeight (hh : 1 ≤ h) (d z : ℝ) :
    ∃ m > 0, HasDerivAt (tiltedHeight h d) m z := by
  have h1 : HasDerivAt (faceStep h) (deriv (faceStep h) z) z :=
    ((contDiff_faceStep (h := h)).differentiable (by simp) z).hasDerivAt
  refine ⟨_, ?_, ((hasDerivAt_id z).const_mul (angleCos d)).add
    ((h1.const_mul h).const_mul (1 - angleCos d))⟩
  have h2 := (monotone_faceStep hh).deriv_nonneg (x := z)
  have h3 := angleCos_pos d
  have h4 := angleCos_le_one d
  have h5 : 0 ≤ (1 - angleCos d) * (h * deriv (faceStep h) z) :=
    mul_nonneg (by linarith) (mul_nonneg (by linarith) h2)
  linarith

/-- The pushes have inverses, which are a smooth family too. -/
theorem exists_untilt (hh : 1 ≤ h) : ∃ W : ℝ × ℝ → ℝ, ContDiff ℝ ∞ W ∧
    ∀ d z, tiltedHeight h d (W (d, z)) = z := by
  let A : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, tiltedHeight h q.1 q.2)
  have hA : ContDiff ℝ ∞ A := contDiff_fst.prodMk contDiff_tiltedHeight
  have hl : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ A := by
    intro q
    refine isLocalDiffeomorphAt_of_hasFDerivAt_bijective (.of_forall fun _ => hA.contDiffAt)
      (hA.differentiable (by simp) q).hasFDerivAt ?_
    have hi : Injective (fderiv ℝ A q) := by
      refine injective_fderiv_prodMk_fst
        ((contDiff_tiltedHeight (h := h)).differentiable (by simp) q) ?_
      obtain ⟨m, hm, h1⟩ := exists_hasDerivAt_tiltedHeight hh q.1 q.2
      rw [show fderiv ℝ (fun b => tiltedHeight h q.1 b) q.2 = _ from h1.hasFDerivAt.fderiv]
      intro v w hvw
      exact mul_right_cancel₀ hm.ne' (by simpa using hvw)
    exact ⟨hi, (LinearMap.injective_iff_surjective (f := (fderiv ℝ A q).toLinearMap)).1 hi⟩
  have hb : Bijective A := by
    refine ⟨fun p q e => ?_, fun q => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 e
      replace h1 : p.1 = q.1 := h1
      replace h2 : tiltedHeight h p.1 p.2 = tiltedHeight h q.1 q.2 := h2
      exact Prod.ext h1 ((strictMono_tiltedHeight hh p.1).injective (h2.trans (by rw [h1])))
    · have h1 := angleCos_le_one q.1
      have h2 := fun z => Real.smoothTransition.nonneg ((z - 1 / 4) / (h - 1 / 2))
      have h3 := fun z => Real.smoothTransition.le_one ((z - 1 / 4) / (h - 1 / 2))
      have hs : Surjective (tiltedHeight h q.1) := by
        refine Continuous.surjective ((contDiff_tiltedHeight (h := h)).continuous.comp
          (Continuous.prodMk_right q.1)) ?_ ?_
        · exact tendsto_atTop_mono (fun z => le_add_of_nonneg_right (mul_nonneg (by linarith)
            (mul_nonneg (by linarith) (h2 z)))) (tendsto_id.const_mul_atTop (angleCos_pos q.1))
        · exact tendsto_atBot_mono (fun z => add_le_add_right (mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right (by linarith) (h3 z)) (by linarith)) _)
            (tendsto_atBot_add_const_right _ ((1 - angleCos q.1) * h)
              (tendsto_id.const_mul_atBot (angleCos_pos q.1)))
      obtain ⟨z, hz⟩ := hs q.2
      exact ⟨(q.1, z), Prod.ext rfl hz⟩
  let D := hl.diffeomorphOfBijective hb
  have hD : ∀ q, A (D.symm q) = q := D.apply_symm_apply
  have hD1 : ∀ q, (D.symm q).1 = q.1 := fun q => (Prod.ext_iff.1 (hD q)).1
  refine ⟨fun q => (D.symm q).2, contDiff_snd.comp D.symm.contMDiff.contDiff, fun d z => ?_⟩
  have h1 : tiltedHeight h (D.symm (d, z)).1 (D.symm (d, z)).2 = z := (Prod.ext_iff.1 (hD _)).2
  rwa [hD1] at h1

/-- The push near the floor. -/
theorem tiltedHeight_of_le (hh : 1 ≤ h) (hz : z ≤ 1 / 4) :
    tiltedHeight h d z = angleCos d * z := by
  rw [tiltedHeight, faceStep_of_le hh hz]
  ring

/-- The push near the ceiling. -/
theorem tiltedHeight_of_ge (hh : 1 ≤ h) (hz : h - 1 / 4 ≤ z) :
    tiltedHeight h d z = h + angleCos d * (z - h) := by
  rw [tiltedHeight, faceStep_of_ge hh hz]
  ring

/-- The push carries the slab to itself. -/
theorem tiltedHeight_mem_iff (hh : 1 ≤ h) : tiltedHeight h d z ∈ Ioo 0 h ↔ z ∈ Ioo 0 h := by
  have h0 : tiltedHeight h d 0 = 0 := by rw [tiltedHeight_of_le hh (by norm_num), mul_zero]
  have h1 : tiltedHeight h d h = h := by
    rw [tiltedHeight_of_ge hh (by linarith), sub_self, mul_zero, add_zero]
  have hm := strictMono_tiltedHeight hh d
  constructor
  · rintro ⟨h2, h3⟩
    exact ⟨hm.lt_iff_lt.1 (h0.trans_lt h2), hm.lt_iff_lt.1 (h3.trans_eq h1.symm)⟩
  · rintro ⟨h2, h3⟩
    exact ⟨h0.symm.trans_lt (hm h2), (hm h3).trans_eq h1⟩

/-- The distance from the floor near the floor, and from the ceiling near the ceiling. -/
def faceDistance (h z : ℝ) : ℝ :=
  (1 - faceStep h z) * z + faceStep h z * (h - z)

/-- The distance is positive in the slab. -/
theorem faceDistance_pos (hz : z ∈ Ioo 0 h) : 0 < faceDistance h z := by
  have h1 := Real.smoothTransition.nonneg ((z - 1 / 4) / (h - 1 / 2))
  have h2 := Real.smoothTransition.le_one ((z - 1 / 4) / (h - 1 / 2))
  have h3 : 0 < h - z := sub_pos.2 hz.2
  rcases h2.lt_or_eq with h4 | h4
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h4) hz.1) (mul_nonneg h1 h3.le)
  · rw [faceDistance, faceStep, h4]
    linarith

/-- The distance is smooth. -/
theorem contDiff_faceDistance : ContDiff ℝ ∞ (faceDistance h) :=
  ((contDiff_const.sub contDiff_faceStep).mul contDiff_id).add
    (contDiff_faceStep.mul (contDiff_const.sub contDiff_id))

/-- The point of the half-space behind the slab that belongs to the point `p` of the slab and the
number `d ≥ 0`.  Near the floor and the ceiling `8 * d` is the tangent of the angle with the slab
(`tilt_apply_zero`).  The tangent is `d` in the coordinates of a standard foot, which are `8` times
those of the slab and have the same depth (`tilt_standardFoot`). -/
def tilt (h d : ℝ) (p : Space) : EuclideanHalfSpace 4 :=
  behind !₂[p 0, p 1, tiltedHeight h d (p 2)] (8 * d * faceDistance h (tiltedHeight h d (p 2)))

/-- The depth of a tilted point is `8 * d` times its distance from the floor or the ceiling. -/
theorem tilt_apply_zero (hh : 1 ≤ h) (hd : 0 ≤ d) {p : Space} (hp : p ∈ slab h) :
    (tilt h d p).1 0 = 8 * d * faceDistance h (face (tilt h d p) 2) := by
  rw [tilt, face_behind, behind_apply_zero]
  exact abs_of_nonneg (mul_nonneg (by positivity)
    (faceDistance_pos ((tiltedHeight_mem_iff hh).2 hp)).le)

/-- The tilt in the coordinates of a foot, where `d` is the tangent of the angle. -/
def footTilt (d : ℝ) (u : Space) : EuclideanHalfSpace 4 :=
  behind !₂[u 0, u 1, angleCos d * u 2] (d * (angleCos d * u 2))

/-- The tilt in a foot keeps the distance from the centre. -/
theorem norm_footTilt (d : ℝ) (u : Space) : ‖(footTilt d u).1‖ = ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), footTilt, norm_behind_sq]
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (u 2) ^ 2 * angleCos_sq d

/-- The tilt in a foot respects the inversion. -/
theorem halfInvert_footTilt (d : ℝ) (u : Space) :
    halfInvert (footTilt d u) = footTilt d (invert u) := by
  refine ext_face ?_ ?_
  · rw [face_halfInvert, norm_footTilt, footTilt, face_behind, footTilt, face_behind]
    ext i
    fin_cases i
    · exact (invert_apply u 0).symm
    · exact (invert_apply u 1).symm
    · exact (mul_left_comm _ _ _).trans (congrArg _ (invert_apply u 2).symm)
  · have h1 : d * (angleCos d * invert u 2) = (‖u‖ ^ 2)⁻¹ * (d * (angleCos d * u 2)) := by
      rw [invert_apply]
      ring
    rw [val_halfInvert, norm_footTilt]
    refine Eq.trans ?_ ((congrArg abs h1).trans ((abs_mul _ _).trans
      (congrArg (· * _) (abs_of_nonneg (by positivity))))).symm
    rfl

/-- The points of a foot on the floor or the ceiling that lie in the slab. -/
theorem standardFoot_mem_slab_iff (hh : 1 ≤ h) {i : ℕ} {z₀ : ℝ} (hz : z₀ = 0 ∨ z₀ = h) {b : Bool}
    {u : Space} (hu : ‖u‖ ≤ 2) :
    standardFoot i z₀ b u ∈ slab h ↔ 0 < (h - 2 * z₀) * u 2 := by
  have h2 := abs_le.1 (abs_apply_two_le (mem_closedBall_zero_iff.2 hu))
  show 0 < standardFoot i z₀ b u 2 ∧ standardFoot i z₀ b u 2 < h ↔ _
  rw [standardFoot_apply_two]
  obtain rfl | rfl := hz
  · rw [mul_zero, sub_zero, mul_pos_iff_of_pos_left (by linarith)]
    exact ⟨fun h => by linarith [h.1], fun h => ⟨by linarith, by linarith⟩⟩
  · rw [show (z₀ - 2 * z₀) * u 2 = z₀ * -u 2 by ring, mul_pos_iff_of_pos_left (by linarith)]
    exact ⟨fun h => by linarith [h.2], fun h => ⟨by linarith, by linarith⟩⟩

/-- Near the feet of the handles on the floor and the ceiling the tilt is that of the feet. -/
theorem tilt_standardFoot (hh : 1 ≤ h) {i : ℕ} {z₀ : ℝ} (hz : z₀ = 0 ∨ z₀ = h) {b : Bool}
    {u : Space} (hu : ‖u‖ ≤ 2) (hs : 0 < (h - 2 * z₀) * u 2) :
    tilt h d (standardFoot i z₀ b u) = thicken (standardFoot i z₀ b) (footTilt d u) := by
  have h2 := abs_le.1 (abs_apply_two_le (mem_closedBall_zero_iff.2 hu))
  have h3 := angleCos_pos d
  have h4 := angleCos_le_one d
  have key : tiltedHeight h d (z₀ + u 2 / 8) = z₀ + angleCos d * u 2 / 8 ∧
      |8 * d * faceDistance h (z₀ + angleCos d * u 2 / 8)| = |d * (angleCos d * u 2)| := by
    obtain rfl | rfl := hz
    · have h5 : 0 < u 2 := (mul_pos_iff_of_pos_left (by linarith : (0 : ℝ) < h)).1
        (by simpa using hs)
      rw [tiltedHeight_of_le hh (by linarith), faceDistance, faceStep_of_le hh (by nlinarith)]
      exact ⟨by ring, congrArg _ (by ring)⟩
    · have h5 : u 2 < 0 := by nlinarith
      rw [tiltedHeight_of_ge hh (by linarith), faceDistance, faceStep_of_ge hh (by nlinarith)]
      refine ⟨by ring, ?_⟩
      rw [← abs_neg]
      exact congrArg _ (by ring)
  refine ext_face ?_ ?_
  · rw [tilt, face_behind, standardFoot_apply_two, key.1, face_thicken, footTilt, face_behind]
    ext j
    cases b <;> fin_cases j <;> simp [standardFoot]
  · rw [tilt, behind_apply_zero, standardFoot_apply_two, key.1, key.2, thicken_apply_zero, footTilt,
      behind_apply_zero]

/-- All points of the half-space near the feet are of this form. -/
theorem exists_footTilt_eq {v : EuclideanHalfSpace 4} (h0 : face v 2 ≠ 0) :
    ∃ d u, 0 ≤ d ∧ footTilt d u = v ∧ ∃ c > 0, u 2 = c * face v 2 := by
  let d : ℝ := v.1 0 / |face v 2|
  have hd : 0 ≤ d := div_nonneg v.2 (abs_nonneg _)
  refine ⟨d, !₂[face v 0, face v 1, (angleCos d)⁻¹ * face v 2], hd, ?_, _,
    inv_pos.2 (angleCos_pos d), rfl⟩
  have h2 : angleCos d * ((angleCos d)⁻¹ * face v 2) = face v 2 :=
    mul_inv_cancel_left₀ (angleCos_pos d).ne' _
  refine ext_face ?_ ?_
  · rw [footTilt, face_behind]
    ext j
    fin_cases j
    · rfl
    · rfl
    · exact h2
  · refine (behind_apply_zero _ _).trans ((congrArg (fun x => |d * x|) h2).trans ?_)
    rw [abs_mul, abs_of_nonneg hd, div_mul_cancel₀ _ (abs_ne_zero.2 h0)]

/-- The tilt is injective. -/
theorem tilt_injective (hh : 1 ≤ h) {d d' : ℝ} (hd : 0 ≤ d) (hd' : 0 ≤ d') {p p' : Space}
    (hp : p ∈ slab h) (e : tilt h d p = tilt h d' p') : d = d' ∧ p = p' := by
  have h1 : !₂[p 0, p 1, tiltedHeight h d (p 2)] = !₂[p' 0, p' 1, tiltedHeight h d' (p' 2)] := by
    simpa [tilt] using congrArg face e
  have h2 : tiltedHeight h d (p 2) = tiltedHeight h d' (p' 2) := congrArg (fun x => x 2) h1
  have h3 := congrArg (fun x => x.1 0) e
  have h4 : 0 < faceDistance h (tiltedHeight h d (p 2)) :=
    faceDistance_pos ((tiltedHeight_mem_iff hh).2 hp)
  simp only [tilt, behind_apply_zero, ← h2, abs_mul, abs_of_nonneg hd, abs_of_nonneg hd'] at h3
  have h5 : d = d' := by
    have h6 := mul_right_cancel₀ (abs_ne_zero.2 h4.ne') h3
    exact mul_left_cancel₀ (by norm_num) h6
  subst h5
  refine ⟨rfl, ?_⟩
  ext j
  fin_cases j
  · exact congrArg (fun x => x 0) h1
  · exact congrArg (fun x => x 1) h1
  · exact (strictMono_tiltedHeight hh d).injective h2

/-- The tilt stays behind the slab. -/
theorem face_tilt_mem (hh : 1 ≤ h) {p : Space} : face (tilt h d p) ∈ slab h ↔ p ∈ slab h := by
  rw [tilt, face_behind]
  exact tiltedHeight_mem_iff hh

/-- Every point of the half-space near a foot on the floor or the ceiling is the tilt of a point of
the foot. -/
theorem exists_tilt_eq_thicken (hh : 1 ≤ h) {i : ℕ} {z₀ : ℝ} (hz : z₀ = 0 ∨ z₀ = h) {b : Bool}
    {v : EuclideanHalfSpace 4} (hv : ‖v.1‖ ≤ 2) (hs : standardFoot i z₀ b (face v) ∈ slab h) :
    ∃ d u, 0 ≤ d ∧ footTilt d u = v ∧ 0 < (h - 2 * z₀) * u 2 := by
  rw [standardFoot_mem_slab_iff hh hz ((norm_face_le v).trans hv)] at hs
  have h0 : face v 2 ≠ 0 := fun e => by simp [e] at hs
  obtain ⟨d, u, hd, rfl, c, hc, hu⟩ := exists_footTilt_eq h0
  refine ⟨d, u, hd, rfl, ?_⟩
  rw [hu, mul_left_comm]
  exact mul_pos hc hs

namespace Region

variable {R : Region} (hh : 1 ≤ h) (hc : R.carrier = slab h)
  (hF : ∀ φ ∈ R.feet, ∃ i z₀, (z₀ = 0 ∨ z₀ = h) ∧ φ = standardFoot i z₀)

include hh hc hF

/-- The tilt carries the half-balls to the balls. -/
theorem tilt_mem_back_iff (hd : 0 ≤ d) {p : Space} (hp : p ∈ slab h) :
    tilt h d p ∈ R.back ↔ p ∈ R.outside := by
  have h1 : face (tilt h d p) ∈ slab h := (face_tilt_mem hh).2 hp
  show (face _ ∈ R.carrier ∧ _ ∉ _) ↔ (p ∈ R.carrier ∧ p ∉ _)
  rw [hc, and_iff_right h1, and_iff_right hp, not_iff_not]
  simp only [mem_iUnion]
  refine exists_congr fun φ => exists_congr fun hφ => exists_congr fun b => ?_
  obtain ⟨i, z₀, hz, rfl⟩ := hF φ hφ
  constructor
  · rintro ⟨v, hv, e⟩
    have hv : ‖v.1‖ ≤ 1 / 2 := hv
    have hv2 : ‖v.1‖ ≤ 2 := hv.trans (by norm_num)
    obtain ⟨d', u, hd', rfl, hu⟩ := exists_tilt_eq_thicken hh hz hv2
      (by rwa [← e, face_thicken] at h1)
    rw [norm_footTilt] at hv hv2
    rw [← tilt_standardFoot hh hz hv2 hu] at e
    exact ⟨u, mem_closedBall_zero_iff.2 hv, (tilt_injective hh hd' hd
      ((standardFoot_mem_slab_iff hh hz hv2).2 hu) e).2⟩
  · rintro ⟨u, hu, rfl⟩
    have hu := mem_closedBall_zero_iff.1 hu
    have hu2 : ‖u‖ ≤ 2 := hu.trans (by norm_num)
    exact ⟨footTilt d u, (norm_footTilt d u).trans_le hu,
      (tilt_standardFoot hh hz hu2 ((standardFoot_mem_slab_iff hh hz hu2).1 hp)).symm⟩

omit hc in
/-- The tilt respects the gluing of the feet. -/
theorem backRel_tilt_iff {d d' : ℝ} (hd : 0 ≤ d) (hd' : 0 ≤ d') {p p' : Space} (hp : p ∈ slab h)
    (hp' : p' ∈ slab h) : R.BackRel (tilt h d p) (tilt h d' p') ↔ d = d' ∧ R.Rel p p' := by
  constructor
  · rintro (e | ⟨φ, hφ, b, v, hv, e, e'⟩)
    · obtain ⟨rfl, rfl⟩ := tilt_injective hh hd hd' hp e
      exact ⟨rfl, Or.inl rfl⟩
    · obtain ⟨i, z₀, hz, rfl⟩ := hF φ hφ
      obtain ⟨d₀, u, hd₀, rfl, hu⟩ := exists_tilt_eq_thicken hh hz (b := b) hv.2.le
        (by have h1 := (face_tilt_mem hh (d := d)).2 hp; rwa [e, face_thicken] at h1)
      have hs : u ∈ shell := by rwa [halfShell, mem_ofPred_eq, norm_footTilt] at hv
      have hs' := invert_mem_shell hs
      have hu' : 0 < (h - 2 * z₀) * invert u 2 := by
        rw [invert_apply, mul_left_comm]
        have := norm_pos_iff.2 (ne_zero_of_mem_shell hs)
        exact mul_pos (by positivity) hu
      rw [← tilt_standardFoot hh hz hs.2.le hu] at e
      rw [halfInvert_footTilt, ← tilt_standardFoot hh hz hs'.2.le hu'] at e'
      obtain ⟨rfl, rfl⟩ := tilt_injective hh hd hd₀ hp e
      obtain ⟨rfl, rfl⟩ := tilt_injective hh hd' hd hp' e'
      exact ⟨rfl, Or.inr ⟨_, hφ, b, u, hs, rfl, rfl⟩⟩
  · rintro ⟨rfl, rfl | ⟨φ, hφ, b, u, hu, rfl, rfl⟩⟩
    · exact Or.inl rfl
    · obtain ⟨i, z₀, hz, rfl⟩ := hF φ hφ
      have hu' := invert_mem_shell hu
      refine Or.inr ⟨_, hφ, b, footTilt d u, ?_, ?_, ?_⟩
      · rwa [halfShell, mem_ofPred_eq, norm_footTilt]
      · exact tilt_standardFoot hh hz hu.2.le ((standardFoot_mem_slab_iff hh hz hu.2.le).1 hp)
      · rw [halfInvert_footTilt]
        exact tilt_standardFoot hh hz hu'.2.le ((standardFoot_mem_slab_iff hh hz hu'.2.le).1 hp')

/-- The 4-manifold of a slab with standard handles on its floor and its ceiling is a product. -/
theorem exists_diffeomorph_halfLine_prod :
    ∃ Φ : (EuclideanHalfSpace 1 × R.Front) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 3), 𝓡∂ 4⟯ R.Body,
      ∀ x, Φ (halfLineMk 0, x) = R.frontFace x := by
  have hslab : ∀ p : R.outside, (p : Space) ∈ slab h := fun p => hc ▸ p.2.1
  have hslab' : ∀ x : R.back, face (x : EuclideanHalfSpace 4) ∈ slab h := fun x => hc ▸ x.2.1
  obtain ⟨W, hW, htW⟩ := exists_untilt hh
  let G : ℝ × Space → EuclideanSpace ℝ (Fin 4) := fun q =>
    split.symm (8 * q.1 * faceDistance h (tiltedHeight h q.1 (q.2 2)),
      !₂[q.2 0, q.2 1, tiltedHeight h q.1 (q.2 2)])
  have hG : ContDiff ℝ ∞ G := by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × Space => tiltedHeight h q.1 (q.2 2) :=
      contDiff_tiltedHeight.comp (contDiff_fst.prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_snd))
    refine split.symm.contDiff.comp (((contDiff_const.mul contDiff_fst).mul
      (contDiff_faceDistance.comp h1)).prodMk (contDiff_euclidean.2 fun j => ?_))
    fin_cases j
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp contDiff_snd
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp contDiff_snd
    · exact h1
  let f : EuclideanHalfSpace 1 × R.outside → R.back := fun q =>
    ⟨tilt h (halfLineCoord q.1) q.2, (tilt_mem_back_iff hh hc hF (halfLineCoord_nonneg q.1)
      (hslab q.2)).2 q.2.2⟩
  have hf : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ f := by
    have h1 : ContMDiff ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞
        fun q : EuclideanHalfSpace 1 × R.outside => tilt h (halfLineCoord q.1) q.2 := by
      refine isSmoothDomain_halfSpace.contMDiff_of_comp ((hG.contMDiff.comp
        ((contMDiff_halfLineCoord.comp contMDiff_fst).prodMk_space
          (contMDiff_subtype_val.comp contMDiff_snd))).congr fun q => ?_)
      refine congrArg (fun w => split.symm (w, _)) (abs_of_nonneg (mul_nonneg
        (mul_nonneg (by norm_num) (halfLineCoord_nonneg q.1)) (faceDistance_pos ?_).le))
      exact (tiltedHeight_mem_iff hh).2 (hslab q.2)
    exact fun q => Manifold.contMDiffWithinAt_opens_iff.2 (h1 q)
  -- the inverse
  let δ : R.back → ℝ := fun x => (x : EuclideanHalfSpace 4).1 0 / (8 * faceDistance h (face x.1 2))
  let ρ : R.back → Space := fun x => !₂[face x.1 0, face x.1 1, W (δ x, face x.1 2)]
  have hε : ∀ x : R.back, 0 < 8 * faceDistance h (face x.1 2) := fun x =>
    mul_pos (by norm_num) (faceDistance_pos (hslab' x))
  have hδ0 : ∀ x, 0 ≤ δ x := fun x => div_nonneg x.1.2 (hε x).le
  have hρ : ∀ x, tilt h (δ x) (ρ x) = x := fun x => by
    have h1 : tiltedHeight h (δ x) (ρ x 2) = face x.1 2 := htW _ _
    rw [tilt, h1]
    refine ext_face ?_ ?_
    · rw [face_behind]
      ext j
      fin_cases j <;> rfl
    · rw [behind_apply_zero, mul_right_comm, mul_comm, div_mul_cancel₀ _ (hε x).ne']
      exact abs_of_nonneg x.1.2
  have hρs : ∀ x, ρ x ∈ slab h := fun x => by
    rw [← face_tilt_mem hh (d := δ x), hρ]
    exact hslab' x
  let g : R.back → EuclideanHalfSpace 1 × R.outside := fun x =>
    (halfLineMk (δ x), ⟨ρ x, (tilt_mem_back_iff hh hc hF (hδ0 x) (hρs x)).1 ((hρ x).symm ▸ x.2)⟩)
  have hg : ContMDiff (𝓡∂ 4) ((𝓡∂ 1).prod (𝓡 3)) ∞ g := by
    have hv : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ fun x : R.back => x.1.1 :=
      contMDiff_val_halfSpace.comp contMDiff_subtype_val
    have hface : ∀ j, ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 4) => (split y).2 j := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (contDiff_snd.comp split.contDiff)
    have h1 : ContMDiff (𝓡∂ 4) 𝓘(ℝ) ∞ δ := fun x => ContMDiffAt.comp x
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffAt.div (contDiff_const.mul
        (contDiff_faceDistance.comp (hface 2))).contDiffAt (hε x).ne').contMDiffAt) (hv x)
    have h2 : ContMDiff (𝓡∂ 4) (𝓡 3) ∞ ρ := by
      have h3 : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 4) =>
          !₂[(split q.2).2 0, (split q.2).2 1, W (q.1, (split q.2).2 2)] := by
        refine contDiff_euclidean.2 fun j => ?_
        fin_cases j
        · exact (hface 0).comp contDiff_snd
        · exact (hface 1).comp contDiff_snd
        · exact hW.comp (contDiff_fst.prodMk ((hface 2).comp contDiff_snd))
      exact h3.contMDiff.comp (h1.prodMk_space hv)
    exact (contMDiff_halfLineMk_comp h1 hδ0).prodMk
      fun x => Manifold.contMDiffWithinAt_opens_iff.2 (h2 x)
  have hfg : ∀ x, f (g x) = x := fun x => Subtype.ext (by
    show tilt h (halfLineCoord (halfLineMk (δ x))) (ρ x) = x
    rw [halfLineCoord_mk_of_nonneg (hδ0 x), hρ])
  have hfi : Injective f := fun q q' e => by
    obtain ⟨h1, h2⟩ := tilt_injective hh (halfLineCoord_nonneg q.1) (halfLineCoord_nonneg q'.1)
      (hslab q.2) (congrArg Subtype.val e)
    exact Prod.ext (halfLine_ext h1) (Subtype.ext h2)
  let D : (EuclideanHalfSpace 1 × R.outside) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 3), 𝓡∂ 4⟯ R.back :=
    { toFun := f
      invFun := g
      left_inv := fun q => hfi (hfg (f q))
      right_inv := hfg
      contMDiff_toFun := hf
      contMDiff_invFun := hg }
  -- the quotient
  let Φ : EuclideanHalfSpace 1 × R.Front → R.Body := fun q =>
    R.toBody (f (q.1, surjInv R.surjective_toFront q.2))
  have hrel : ∀ q q', R.toBody (f q) = R.toBody (f q') ↔
      q.1 = q'.1 ∧ R.toFront q.2 = R.toFront q'.2 := by
    intro q q'
    rw [toBody_eq_toBody_iff, toFront_eq_toFront_iff, backRel_tilt_iff hh hF
      (halfLineCoord_nonneg q.1) (halfLineCoord_nonneg q'.1) (hslab q.2) (hslab q'.2)]
    exact and_congr_left' ⟨halfLine_ext, congrArg _⟩
  have hΦ : ∀ q : EuclideanHalfSpace 1 × R.outside, Φ (q.1, R.toFront q.2) = R.toBody (f q) :=
    fun q => (hrel _ _).2 ⟨rfl, surjInv_eq _ _⟩
  have hsurj : ∀ q : EuclideanHalfSpace 1 × R.Front, ∃ q' : EuclideanHalfSpace 1 × R.outside,
      Prod.map id R.toFront q' = q := fun q => by
    obtain ⟨p, hp⟩ := R.surjective_toFront q.2
    exact ⟨(q.1, p), Prod.ext rfl hp⟩
  have hl : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ Φ := by
    intro q
    obtain ⟨q, rfl⟩ := hsurj q
    refine isLocalDiffeomorphAt_of_comp_right (j := Prod.map id R.toFront)
      (((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph.prodMap
        R.isLocalDiffeomorph_toFront) q) ?_
    rw [show Φ ∘ Prod.map id R.toFront = R.toBody ∘ f from funext hΦ]
    exact (D.isLocalDiffeomorph q).comp _ _ (isLocalDiffeomorph_toBody _)
  have hb : Bijective Φ := by
    refine ⟨fun q q' e => ?_, fun y => ?_⟩
    · obtain ⟨q, rfl⟩ := hsurj q
      obtain ⟨q', rfl⟩ := hsurj q'
      obtain ⟨h1, h2⟩ := (hrel q q').1 ((hΦ q).symm.trans (e.trans (hΦ q')))
      exact Prod.ext h1 h2
    · obtain ⟨x, rfl⟩ := R.surjective_toBody y
      exact ⟨_, (hΦ (g x)).trans (congrArg _ (hfg x))⟩
  refine ⟨hl.diffeomorphOfBijective hb, fun x => ?_⟩
  obtain ⟨p, rfl⟩ := R.surjective_toFront x
  refine (hΦ (halfLineMk 0, p)).trans (congrArg R.toBody (Subtype.ext ?_))
  show tilt h (halfLineCoord (halfLineMk 0)) p = behind p 0
  rw [halfLineCoord_mk_of_nonneg le_rfl, tilt]
  refine ext_face ?_ (by simp)
  rw [face_behind, face_behind]
  ext j
  fin_cases j
  · rfl
  · rfl
  · simp [tiltedHeight, angleCos]

end Region

/-- **The product.**  Without handles of its own, the 4-manifold of a relative 2-handlebody built on
`M_{s,t}` is the product of the half-line and the interior of `M_{s,t}`, its front boundary. -/
theorem OneHandlebody.exists_diffeomorph_halfLine_prod {s t : ℕ} (V : OneHandlebody s t)
    (hV : V.handles = ∅) :
    ∃ Φ : (EuclideanHalfSpace 1 × V.region.Front) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 3), 𝓡∂ 4⟯ V.region.Body,
      ∀ x, Φ (halfLineMk 0, x) = V.region.frontFace x := by
  refine Region.exists_diffeomorph_halfLine_prod V.one_le_height rfl fun φ hφ => ?_
  obtain (⟨i, -, rfl⟩ | hφ) | ⟨i, -, rfl⟩ := hφ
  · exact ⟨i, 0, Or.inl rfl, rfl⟩
  · exact absurd (hV ▸ hφ) (notMem_empty φ)
  · exact ⟨i, _, Or.inr rfl, rfl⟩

end FurtherNotions.RelativeHandlebody

end
