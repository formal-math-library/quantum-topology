/-
The cores of the doubles of two parallel strands: an unlink, and with a full twist a Hopf link.
-/
import Canon.Lemmas.Knot.SphereCurveFamily
import Canon.Lemmas.Knot.CoaxialCircles
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.UnitUnlink
import Canon.Lemmas.Kirby.HopfSlide
import Canon.Lemmas.FurtherTheory.PointStateSpace.Profiles
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Two loops around the second pair of coordinates

Two loops of the 3-sphere whose last two coordinates are, up to a positive factor,
`(a cos t, sin t)`, and whose first two are a complex number of constant sign turning `n` times,
are isotopic to the same loops with `a = 1`, a constant radius and uniform turning.  With no
turning they are two split circles, and turning once they are a positive Hopf link.

## Main results

* `FurtherTheory.isotopic_unlink`: with no turning they are the trivial link of two circles.
* `FurtherTheory.isotopic_complexHopf`: turning once they are the complex Hopf link.
-/

open scoped Manifold ContDiff
open Metric Real

noncomputable section

namespace FurtherTheory

/-- The vector of a loop: radius `r t`, turned back by `ϑ t`, and the planar circle of width
`a`. -/
def loopVec (r ϑ : ℝ → ℝ) (a t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[cos (ϑ t) * r t, -(sin (ϑ t) * r t), a * cos t, sin t]

/-- The loop on the sphere. -/
def loopPoint (r ϑ : ℝ → ℝ) (a t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  ‖loopVec r ϑ a t‖⁻¹ • loopVec r ϑ a t

/-- The vector of a loop never vanishes. -/
theorem loopVec_ne_zero {r ϑ : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (t : ℝ) : loopVec r ϑ a t ≠ 0 := by
  intro h
  have h2 : a * cos t = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) h
  have h3 : sin t = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h
  have := Real.sin_sq_add_cos_sq t
  rw [h3, (mul_eq_zero.1 h2).resolve_left ha.ne'] at this
  norm_num at this

/-- The loops lie on the sphere. -/
theorem loopPoint_mem {r ϑ : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (t : ℝ) :
    loopPoint r ϑ a t ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_zero_iff_norm, loopPoint, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 (loopVec_ne_zero ha t))]

/-- The vector of a loop depends smoothly on its data. -/
theorem contDiff_loopVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r ϑ a t : E → ℝ}
    (hr : ContDiff ℝ ∞ r) (hϑ : ContDiff ℝ ∞ ϑ) (ha : ContDiff ℝ ∞ a) (ht : ContDiff ℝ ∞ t) :
    ContDiff ℝ ∞ fun x => (!₂[cos (ϑ x) * r x, -(sin (ϑ x) * r x), a x * cos (t x), sin (t x)] :
      EuclideanSpace ℝ (Fin 4)) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (Real.contDiff_cos.comp hϑ).mul hr
  · exact ((Real.contDiff_sin.comp hϑ).mul hr).neg
  · exact ha.mul (Real.contDiff_cos.comp ht)
  · exact Real.contDiff_sin.comp ht

/-- A loop with periodic radius and a whole number of turns is periodic. -/
theorem periodic_loopPoint {r ϑ : ℝ → ℝ} {a : ℝ} {n : ℤ}
    (hr : Function.Periodic r (2 * π)) (hϑ : ∀ t, ϑ (t + 2 * π) = ϑ t + n * (2 * π)) :
    Function.Periodic (loopPoint r ϑ a) (2 * π) := fun t => by
  simp [loopPoint, loopVec, hr t, hϑ t, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- A loop has non-zero velocity. -/
theorem deriv_loopPoint_ne_zero {r ϑ : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hr : ContDiff ℝ ∞ r)
    (hϑ : ContDiff ℝ ∞ ϑ) (t : ℝ) : deriv (loopPoint r ϑ a) t ≠ 0 := by
  have hV : ContDiff ℝ ∞ (loopVec r ϑ a) := contDiff_loopVec hr hϑ contDiff_const contDiff_id
  have hN : DifferentiableAt ℝ (fun s => ‖loopVec r ϑ a s‖) t :=
    ((hV.differentiable (by simp)) t).norm ℝ (loopVec_ne_zero ha t)
  have hP : DifferentiableAt ℝ (loopPoint r ϑ a) t :=
    (hN.inv (norm_ne_zero_iff.2 (loopVec_ne_zero ha t))).smul ((hV.differentiable (by simp)) t)
  intro h0
  obtain ⟨c, hc⟩ : ∃ c : ℝ, HasDerivAt (loopVec r ϑ a) (c • loopVec r ϑ a t) t := by
    refine ⟨deriv (fun s => ‖loopVec r ϑ a s‖) t * ‖loopVec r ϑ a t‖⁻¹,
      ((hN.hasDerivAt.smul (hP.hasDerivAt.congr_deriv h0)).congr_deriv ?_).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => ?_)⟩
    · rw [smul_zero, zero_add, loopPoint, smul_smul]
    · show _ = ‖loopVec r ϑ a s‖ • loopPoint r ϑ a s
      rw [loopPoint, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.2 (loopVec_ne_zero ha s)), one_smul]
  have e2 : HasDerivAt (fun s => a * cos s) (c * (a * cos t)) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt.comp_hasDerivAt t hc
  have e3 : HasDerivAt (fun s => sin s) (c * sin t) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt.comp_hasDerivAt t hc
  have k2 := e2.unique ((Real.hasDerivAt_cos t).const_mul a)
  have k3 := e3.unique (Real.hasDerivAt_sin t)
  have k2' : c * cos t = -sin t := mul_left_cancel₀ ha.ne' (by linear_combination k2)
  have : (1 : ℝ) = 0 := by
    linear_combination sin t * k2' - cos t * k3 - Real.sin_sq_add_cos_sq t
  exact one_ne_zero this

/-- Two loops of different radii of constant sign meet only at congruent parameters of one. -/
theorem eq_of_loopPoint_eq {r r' ϑ : ℝ → ℝ} {a : ℝ} (ha : 0 < a) {n : ℤ}
    (hϑ : ∀ t, ϑ (t + 2 * π) = ϑ t + n * (2 * π)) (hr' : Function.Periodic r' (2 * π)) {s t : ℝ}
    (h : loopPoint r ϑ a s = loopPoint r' ϑ a t) :
    r s = r' s ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
  have hN := norm_pos_iff.2 (loopVec_ne_zero (r := r) (ϑ := ϑ) ha s)
  have hN' := norm_pos_iff.2 (loopVec_ne_zero (r := r') (ϑ := ϑ) ha t)
  set l := ‖loopVec r ϑ a s‖ / ‖loopVec r' ϑ a t‖ with hl
  have e : ∀ i : Fin 4, loopVec r ϑ a s i = l * loopVec r' ϑ a t i := fun i => by
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v i) h
    simp only [loopPoint, PiLp.smul_apply, smul_eq_mul] at hi
    rw [hl]
    field_simp at hi ⊢
    linarith
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  simp only [loopVec, Matrix.cons_val] at e0 e1 e2 e3
  have e2' : cos s = l * cos t := mul_left_cancel₀ ha.ne' (by linear_combination e2)
  have hl1 : l = 1 := by
    have h2 : l ^ 2 = 1 := by
      linear_combination (-(sin s + l * sin t)) * e3 - (cos s + l * cos t) * e2' +
        Real.sin_sq_add_cos_sq s - l ^ 2 * Real.sin_sq_add_cos_sq t
    exact (sq_eq_one_iff.1 h2).resolve_right (by linarith [div_pos hN hN'])
  rw [hl1, one_mul] at e0 e1 e3 e2'
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj e2' e3)
  have hk' : s - t = k * (2 * π) := by rw [hk]; ring
  refine ⟨?_, k, hk'⟩
  have hs : t = s + (-k : ℤ) * (2 * π) := by push_cast; linarith
  have hcs : cos (ϑ t) = cos (ϑ s) := by
    rw [hs]
    exact (fun x => (show Function.Periodic (fun u => cos (ϑ u)) (2 * π) from fun u => by
      simp [hϑ u, Real.cos_add_int_mul_two_pi]).int_mul (-k) x) s
  have hsn : sin (ϑ t) = sin (ϑ s) := by
    rw [hs]
    exact (fun x => (show Function.Periodic (fun u => sin (ϑ u)) (2 * π) from fun u => by
      simp [hϑ u, Real.sin_add_int_mul_two_pi]).int_mul (-k) x) s
  have hr : r' t = r' s := by rw [hs]; exact hr'.int_mul (-k) s
  rw [hcs, hr] at e0
  rw [hsn, hr] at e1
  linear_combination cos (ϑ s) * e0 - sin (ϑ s) * e1 -
    (r s - r' s) * Real.cos_sq_add_sin_sq (ϑ s)

/-- The signed radii of the two loops. -/
def sign (i : Fin 2) : ℝ := if i = 0 then 1 else -1

/-- The signed radii tell the loops apart. -/
theorem sign_mul_injective {x : ℝ} (hx : 0 < x) {i j : Fin 2} (h : sign i * x = sign j * x) :
    i = j := by
  have := mul_right_cancel₀ hx.ne' h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [sign] at this

/-- The two loops of radius `R`, width `a` and turning `ϑ`, as a link. -/
def loops (R ϑ : ℝ → ℝ) (a : ℝ) (n : ℤ) (hR : ContDiff ℝ ∞ R) (hϑ : ContDiff ℝ ∞ ϑ)
    (hRp : ∀ t, 0 < R t) (hRper : Function.Periodic R (2 * π))
    (hn : ∀ t, ϑ (t + 2 * π) = ϑ t + n * (2 * π)) (ha : 0 < a) :
    Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 :=
  Knot.Link.ofSphereCurve (fun i => loopPoint (fun t => sign i * R t) ϑ a)
    (fun i => by
      have hV : ContDiff ℝ ∞ (loopVec (fun t => sign i * R t) ϑ a) :=
        contDiff_loopVec (contDiff_const.mul hR) hϑ contDiff_const contDiff_id
      exact ((hV.norm ℝ fun t => loopVec_ne_zero ha t).inv
        fun t => norm_ne_zero_iff.2 (loopVec_ne_zero ha t)).smul hV)
    (fun i t => loopPoint_mem ha t)
    (fun i => periodic_loopPoint (fun t => by simp [hRper t]) hn)
    (fun i t => deriv_loopPoint_ne_zero ha (contDiff_const.mul hR) hϑ t)
    fun i j s t h => by
      obtain ⟨h1, h2⟩ := eq_of_loopPoint_eq (r' := fun t => sign j * R t) ha hn
        (fun t => by simp [hRper t]) h
      exact ⟨sign_mul_injective (hRp s) h1, h2⟩

/-- The loops may be made round and their turning uniform. -/
theorem isotopic_round {R ϑ ϑ₁ : ℝ → ℝ} {a : ℝ} {n : ℤ} (hR : ContDiff ℝ ∞ R)
    (hϑ : ContDiff ℝ ∞ ϑ) (hϑ₁ : ContDiff ℝ ∞ ϑ₁) (hRp : ∀ t, 0 < R t)
    (hRper : Function.Periodic R (2 * π)) (hn : ∀ t, ϑ (t + 2 * π) = ϑ t + n * (2 * π))
    (hn₁ : ∀ t, ϑ₁ (t + 2 * π) = ϑ₁ t + n * (2 * π)) (ha : 0 < a) {ρ : ℝ} (hρ : 0 < ρ) :
    (loops R ϑ a n hR hϑ hRp hRper hn ha).IsotopicB
      (loops (fun _ => ρ) ϑ₁ 1 n contDiff_const hϑ₁ (fun _ => hρ) (fun _ => rfl) hn₁
        one_pos) := by
  let Rf : ℝ → ℝ → ℝ := fun u t => (1 - u) * R t + u * ρ
  let ϑf : ℝ → ℝ → ℝ := fun u t => (1 - u) * ϑ t + u * ϑ₁ t
  let af : ℝ → ℝ := fun u => a + (1 - a) * Real.smoothTransition u
  have haf : ∀ u, 0 < af u := fun u => by
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    show 0 < a + (1 - a) * _
    nlinarith [mul_nonneg (sub_nonneg.2 h1) ha.le, mul_nonneg h0 ha.le]
  have hRf : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t, 0 < Rf u t := fun u hu t => by
    rcases eq_or_lt_of_le hu.2 with rfl | h1
    · simp [Rf, hρ]
    · have := mul_pos (sub_pos.2 h1) (hRp t)
      have := mul_nonneg hu.1 hρ.le
      show 0 < (1 - u) * R t + u * ρ
      linarith
  have hnf : ∀ u t, ϑf u (t + 2 * π) = ϑf u t + n * (2 * π) := fun u t => by
    simp only [ϑf, hn t, hn₁ t]
    ring
  refine Knot.Link.isotopic_of_sphereCurveFamily _ _
    (fun u i => loopPoint (fun t => sign i * Rf u t) (ϑf u) (af u)) (fun i => ?_)
    (fun u _ i t => loopPoint_mem (haf u) t) (fun u _ i => periodic_loopPoint
      (fun t => by simp [Rf, hRper t]) (hnf u))
    (fun u _ i t => deriv_loopPoint_ne_zero (haf u)
      (contDiff_const.mul ((contDiff_const.mul hR).add contDiff_const))
      ((contDiff_const.mul hϑ).add (contDiff_const.mul hϑ₁)) t)
    (fun u hu i j s t h => ?_) (fun i t => ?_) (fun i t => ?_)
  · have hfst : ContDiff ℝ ∞ (Prod.fst : ℝ × ℝ → ℝ) := contDiff_fst
    have hV : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        loopVec (fun t => sign i * Rf p.1 t) (ϑf p.1) (af p.1) p.2 :=
      contDiff_loopVec (contDiff_const.mul (((contDiff_const.sub hfst).mul
          (hR.comp contDiff_snd)).add (hfst.mul contDiff_const)))
        (((contDiff_const.sub hfst).mul (hϑ.comp contDiff_snd)).add
          (hfst.mul (hϑ₁.comp contDiff_snd)))
        (contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp hfst)))
        contDiff_snd
    exact ((hV.norm ℝ fun p => loopVec_ne_zero (haf p.1) p.2).inv
      fun p => norm_ne_zero_iff.2 (loopVec_ne_zero (haf p.1) p.2)).smul hV
  · obtain ⟨h1, h2⟩ := eq_of_loopPoint_eq (r' := fun t => sign j * Rf u t) (haf u) (hnf u)
      (fun t => by simp [Rf, hRper t]) h
    exact ⟨sign_mul_injective (hRf u hu s) h1, h2⟩
  · show _ = loopPoint (fun t => sign i * R t) ϑ a t
    simp [Rf, ϑf, af, Real.smoothTransition.zero]
  · show _ = loopPoint (fun t => sign i * ρ) ϑ₁ 1 t
    simp [Rf, ϑf, af, Real.smoothTransition.one]

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ in
/-- **Loops which do not turn are split circles.** -/
theorem isotopic_unlink {R : ℝ → ℝ} {a : ℝ} (hR : ContDiff ℝ ∞ R) (hRp : ∀ t, 0 < R t)
    (hRper : Function.Periodic R (2 * π)) (ha : 0 < a) :
    (loops R (fun _ => 0) a 0 hR contDiff_const hRp hRper (by simp) ha).IsotopicB
      (Knot.unlink 2).toSphere := by
  refine (isotopic_round hR contDiff_const (ϑ₁ := fun _ => 0) contDiff_const hRp hRper
    (by simp) (by simp) ha one_pos).trans ?_
  refine (Kirby.isotopic_rotate_swapPairs _).trans ?_
  let w : ℝ := (√2)⁻¹
  have hw : 0 < w := by positivity
  have hw2 : w ^ 2 = 1 / 2 := by
    rw [show w = (√2)⁻¹ from rfl, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  let γ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3) := fun i t => !₂[w * cos t, w * sin t, sign i * w]
  have hγ : ∀ i, ContDiff ℝ ∞ (γ i) := fun i => by
    rw [contDiff_euclidean]
    intro k
    fin_cases k
    · exact contDiff_const.mul Real.contDiff_cos
    · exact contDiff_const.mul Real.contDiff_sin
    · exact contDiff_const
  have hγd : ∀ i t, deriv (γ i) t ≠ 0 := fun i t h0 => by
    have h := ((hγ i).differentiable (by simp) t).hasDerivAt
    rw [h0] at h
    have e0 : HasDerivAt (fun s => w * cos s) 0 t :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t h
    have e1 : HasDerivAt (fun s => w * sin s) 0 t :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t h
    have k0 := e0.unique ((Real.hasDerivAt_cos t).const_mul w)
    have k1 := e1.unique ((Real.hasDerivAt_sin t).const_mul w)
    have : w = 0 := by linear_combination sin t * k0 - cos t * k1 - w * Real.sin_sq_add_cos_sq t
    exact hw.ne' this
  have hγi : ∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) := fun i j s t h => by
    have h0 : w * cos s = w * cos t := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    have h1 : w * sin s = w * sin t := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    have h2 : sign i * w = sign j * w := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj (mul_left_cancel₀ hw.ne' h0) (mul_left_cancel₀ hw.ne' h1))
    exact ⟨sign_mul_injective hw h2, k, by rw [hk]; ring⟩
  let M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2 :=
    Knot.Link.ofContDiff γ hγ (fun i t => by simp [γ]) hγd hγi
  have hM : M.IsotopicB (Knot.unlink 2) :=
    Knot.Link.isotopicB_xyCircle_of_coaxial (fun _ => w) (fun i => sign i * w) (fun _ => hw)
      (fun i t => rfl) fun i t => rfl
  suffices e : M.toSphere = (loops (fun _ => 1) (fun _ => 0) 1 0 contDiff_const contDiff_const
      (fun _ => one_pos) (fun _ => rfl) (by simp) one_pos).rotate Manifold.swapPairs from
    e ▸ hM.toSphere
  refine Knot.Link.ext fun i t => Subtype.ext ?_
  rw [Knot.Link.coe_rotate_apply, Manifold.swapPairs_apply]
  show (Knot.stereoInv (γ i t) : EuclideanSpace ℝ (Fin 4)) = _
  have hn : ‖γ i t‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    have hs : sign i ^ 2 = 1 := by fin_cases i <;> simp [sign]
    simp only [γ, Real.norm_eq_abs, sq_abs, Matrix.cons_val]
    linear_combination w ^ 2 * Real.cos_sq_add_sin_sq t + w ^ 2 * hs + 2 * hw2
  have hv : ‖loopVec (fun _ => sign i * 1) (fun _ => 0) 1 t‖ = √2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]
    congr 1
    have hs : sign i ^ 2 = 1 := by fin_cases i <;> simp [sign]
    simp only [loopVec, Real.norm_eq_abs, sq_abs, Matrix.cons_val, Real.cos_zero, Real.sin_zero]
    linear_combination Real.cos_sq_add_sin_sq t + hs
  rw [show ((loops (fun _ => 1) (fun _ => 0) 1 0 contDiff_const contDiff_const (fun _ => one_pos)
      (fun _ => rfl) (by simp) one_pos i t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = loopPoint (fun _ => sign i * 1) (fun _ => 0) 1 t from rfl,
    loopPoint, hv, Knot.stereoInv_apply, hn]
  ext k
  fin_cases k <;> simp [loopVec, γ, w] <;> ring

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ in
/-- **Loops which turn once against the parameter are a Hopf link.** -/
theorem isotopic_complexHopf {R ϑ : ℝ → ℝ} {a : ℝ} (hR : ContDiff ℝ ∞ R) (hϑ : ContDiff ℝ ∞ ϑ)
    (hRp : ∀ t, 0 < R t) (hRper : Function.Periodic R (2 * π))
    (hn : ∀ t, ϑ (t + 2 * π) = ϑ t + (-1 : ℤ) * (2 * π)) (ha : 0 < a) :
    (loops R ϑ a (-1) hR hϑ hRp hRper hn ha).IsotopicB Kirby.complexHopf := by
  refine (isotopic_round hR hϑ (ϑ₁ := fun t => -t) contDiff_neg hRp hRper hn
    (fun t => by push_cast; ring) ha one_pos).trans ?_
  let α : ℝ → Fin 2 → ℝ := fun u i =>
    if i = 0 then (1 - u) * (π / 4) else (1 - u) * (3 * π / 4) + u * (π / 2)
  refine Knot.Link.isotopic_of_sphereCurveFamily _ _
    (fun u i t => !₂[cos (α u i) * cos t, cos (α u i) * sin t, sin (α u i) * cos t,
      sin (α u i) * sin t]) (fun i => ?_) (fun u _ i t => ?_) (fun u _ i t => by simp)
    (fun u _ i t => ?_) (fun u hu i j s t h => ?_) (fun i t => ?_) (fun i t => ?_)
  · have hα : ContDiff ℝ ∞ fun p : ℝ × ℝ => α p.1 i := by
      by_cases hi : i = 0
      · simp only [α, if_pos hi]; fun_prop
      · simp only [α, if_neg hi]; fun_prop
    rw [contDiff_euclidean]
    intro k
    fin_cases k
    · exact (Real.contDiff_cos.comp hα).mul (Real.contDiff_cos.comp contDiff_snd)
    · exact (Real.contDiff_cos.comp hα).mul (Real.contDiff_sin.comp contDiff_snd)
    · exact (Real.contDiff_sin.comp hα).mul (Real.contDiff_cos.comp contDiff_snd)
    · exact (Real.contDiff_sin.comp hα).mul (Real.contDiff_sin.comp contDiff_snd)
  · rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val]
    linear_combination (cos (α u i) ^ 2 + sin (α u i) ^ 2) * Real.cos_sq_add_sin_sq t +
      Real.cos_sq_add_sin_sq (α u i)
  · intro h0
    set γ : ℝ → EuclideanSpace ℝ (Fin 4) := fun t => !₂[cos (α u i) * cos t,
      cos (α u i) * sin t, sin (α u i) * cos t, sin (α u i) * sin t]
    have hγ : ContDiff ℝ ∞ γ := by
      rw [contDiff_euclidean]
      intro k
      fin_cases k
      · exact contDiff_const.mul Real.contDiff_cos
      · exact contDiff_const.mul Real.contDiff_sin
      · exact contDiff_const.mul Real.contDiff_cos
      · exact contDiff_const.mul Real.contDiff_sin
    have h := (hγ.differentiable (by simp) t).hasDerivAt
    rw [h0] at h
    have e : ∀ k : Fin 4, HasDerivAt (fun s => γ s k) 0 t := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t h
    have k0 := (show HasDerivAt (fun s => cos (α u i) * cos s) 0 t from e 0).unique
      ((Real.hasDerivAt_cos t).const_mul _)
    have k1 := (show HasDerivAt (fun s => cos (α u i) * sin s) 0 t from e 1).unique
      ((Real.hasDerivAt_sin t).const_mul _)
    have k2 := (show HasDerivAt (fun s => sin (α u i) * cos s) 0 t from e 2).unique
      ((Real.hasDerivAt_cos t).const_mul _)
    have k3 := (show HasDerivAt (fun s => sin (α u i) * sin s) 0 t from e 3).unique
      ((Real.hasDerivAt_sin t).const_mul _)
    have : (1 : ℝ) = 0 := by
      linear_combination cos (α u i) * sin t * k0 - cos (α u i) * cos t * k1 +
        sin (α u i) * sin t * k2 - sin (α u i) * cos t * k3 -
        (cos (α u i) ^ 2 + sin (α u i) ^ 2) * Real.sin_sq_add_cos_sq t -
        Real.cos_sq_add_sin_sq (α u i)
    exact one_ne_zero this
  · have h0 : cos (α u i) * cos s = cos (α u j) * cos t :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
    have h1 : cos (α u i) * sin s = cos (α u j) * sin t :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 1) h
    have h2 : sin (α u i) * cos s = sin (α u j) * cos t :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) h
    have h3 : sin (α u i) * sin s = sin (α u j) * sin t :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h
    have hdet : sin (α u i - α u j) = 0 := by
      rw [Real.sin_sub]
      linear_combination cos s * (cos (α u j) * h2 - sin (α u j) * h0) +
        sin s * (cos (α u j) * h3 - sin (α u j) * h1) -
        (sin (α u i) * cos (α u j) - cos (α u i) * sin (α u j)) * Real.sin_sq_add_cos_sq s
    have hbound : ∀ k : Fin 2, 0 ≤ α u k ∧ α u k ≤ 3 * π / 4 := fun k => by
      have := Real.pi_pos
      fin_cases k <;> simp only [α, Fin.zero_eta, Fin.mk_one, if_true, one_ne_zero, if_false] <;>
        constructor <;> nlinarith [hu.1, hu.2]
    have heq : α u i = α u j := by
      have := Real.pi_pos
      have h' := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [(hbound i).1, (hbound j).2])
        (by linarith [(hbound i).2, (hbound j).1])).1 hdet
      linarith
    have hij : i = j := by
      have := Real.pi_pos
      fin_cases i <;> fin_cases j <;> first | rfl | (simp [α] at heq; nlinarith [hu.1, hu.2])
    subst hij
    have hc : cos s = cos t := by
      linear_combination cos (α u i) * h0 + sin (α u i) * h2 -
        (cos s - cos t) * Real.cos_sq_add_sin_sq (α u i)
    have hs : sin s = sin t := by
      linear_combination cos (α u i) * h1 + sin (α u i) * h3 -
        (sin s - sin t) * Real.cos_sq_add_sin_sq (α u i)
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
    exact ⟨rfl, k, by rw [hk]; ring⟩
  · have hv : ‖loopVec (fun _ => sign i * 1) (fun t => -t) 1 t‖ = √2 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]
      congr 1
      have hs : sign i ^ 2 = 1 := by fin_cases i <;> simp [sign]
      simp only [loopVec, Real.norm_eq_abs, sq_abs, Matrix.cons_val, Real.cos_neg, Real.sin_neg]
      linear_combination (sign i ^ 2 + 1) * Real.cos_sq_add_sin_sq t + hs
    show _ = ‖loopVec (fun _ => sign i * 1) (fun t => -t) 1 t‖⁻¹ •
      loopVec (fun _ => sign i * 1) (fun t => -t) 1 t
    rw [hv]
    have h34 : 3 * π / 4 = π - π / 4 := by ring
    have hw : (√2)⁻¹ = √2 / 2 := by
      field_simp
      rw [Real.sq_sqrt (by norm_num)]
    ext k
    fin_cases i <;> fin_cases k <;>
      simp [loopVec, α, sign, h34, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four,
        Real.sin_pi_div_four, hw]
  · fin_cases i
    · show _ = ((Kirby.complexHopf 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4))
      rw [Kirby.coe_complexHopf_zero]
      simp [α]
    · show _ = ((Kirby.complexHopf 1 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4))
      rw [Kirby.coe_complexHopf_one]
      simp [α]

end FurtherTheory
