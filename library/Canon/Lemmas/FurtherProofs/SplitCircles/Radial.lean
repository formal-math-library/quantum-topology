/-
The radial gauge of a quaternion-valued connection on a square.
-/
import Canon.Lemmas.Gauge.RadialGauge.Conjugation
import Canon.Lemmas.Gauge.RadialGauge.Transport
import Canon.Lemmas.FurtherProofs.SplitCircles.Basic
import Mathlib.Analysis.Normed.Algebra.QuaternionExponential

/-!
# The radial gauge on a square

A connection with imaginary values on a square has a gauge in which it is the radial integral of its
curvature.  In this gauge, maps between connections are conjugates; the lemmas on quaternions
compare such conjugates.

## Main results

* `FurtherProofs.SplitCircles.exists_radial`: the radial gauge.
* `FurtherProofs.SplitCircles.hasDerivAt_conj`: maps between connections along a path, in a gauge.
* `FurtherProofs.SplitCircles.commute_exp`: a closed path on which the connection has values on a
  line.
-/

open scoped ContDiff Quaternion
open Metric Gauge.RadialGauge

namespace FurtherProofs.SplitCircles

section Quaternion

theorem norm_im_le (q : ℍ[ℝ]) : ‖q.im‖ ≤ ‖q‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  simp only [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', Quaternion.re_im,
    Quaternion.imI_im, Quaternion.imJ_im, Quaternion.imK_im]
  nlinarith

/-- If an imaginary unit commutes with a rotation, it is a multiple of its axis. -/
theorem abs_re_mul_star {q g : ℍ[ℝ]} (hq : ‖q‖ = 1) (hg : ‖g‖ = 1) (hg0 : g.re = 0) {s : ℝ}
    (hs : s ≠ 0) (hs' : |s| < Real.pi) (h : Commute (NormedSpace.exp (s • q.im)) g) :
    |(g * star q).re| = ‖q.im‖ := by
  have h1 : (g * star q).re = -(g * q.im).re := by
    rw [← q.sub_re_self, mul_sub, Quaternion.mul_coe_eq_smul]
    simp [hg0]
    ring
  rcases eq_or_ne q.im 0 with h0 | h0
  · simp [h1, h0]
  have hc : Commute q.im g := by
    have hn : ‖s • q.im‖ < Real.pi := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hq ▸ norm_im_le q)).trans_lt hs'
    have hp : 0 < ‖s • q.im‖ := norm_pos_iff.2 (smul_ne_zero hs h0)
    rw [Quaternion.exp_of_re_eq_zero _ (by simp)] at h
    have h2 := h.sub_left (Quaternion.coe_commute (Real.cos ‖s • q.im‖) g)
    rwa [add_sub_cancel_left,
      Commute.smul_left_iff₀ (div_pos (Real.sin_pos_of_pos_of_lt_pi hp hn) hp).ne',
      Commute.smul_left_iff₀ hs] at h2
  have h2 : star (g * q.im) = g * q.im := by
    rw [star_mul, Quaternion.star_eq_neg.2 hg0, Quaternion.star_im, neg_mul_neg, hc.eq]
  have h3 := congrArg norm (Quaternion.star_eq_self.1 h2)
  rw [norm_mul, hg, one_mul, Quaternion.norm_coe] at h3
  rw [h1, abs_neg, h3, Real.norm_eq_abs]

variable {u v : ℍ[ℝ]}

/-- The parts of a conjugate. -/
theorem star_mul_mul_parts (hu : u ∈ unitary ℍ[ℝ]) (q : ℍ[ℝ]) :
    (star u * q * u).re = q.re ∧ (star u * q * u).im = star u * q.im * u := by
  have h0 : (star u * q.im * u).re = 0 := Quaternion.star_eq_neg.1 (by simp [mul_assoc])
  have h1 : star u * q * u = q.re + star u * q.im * u := by
    conv_lhs => rw [← q.re_add_im]
    rw [mul_add, add_mul, ← Quaternion.coe_commutes, mul_assoc, (Unitary.mem_iff.1 hu).1, mul_one]
  have h2 := (star u * q.im * u).re_add_im
  rw [h0, Quaternion.coe_zero, zero_add] at h2
  rw [h1]
  simp [h0, h2]

theorem norm_star_mul_mul (hu : u ∈ unitary ℍ[ℝ]) (q : ℍ[ℝ]) : ‖star u * q * u‖ = ‖q‖ := by
  simp [CStarRing.norm_of_mem_unitary hu]

/-- The real part of a product of two conjugates. -/
theorem abs_re_le (hu : u ∈ unitary ℍ[ℝ]) (hv : v ∈ unitary ℍ[ℝ]) {b h : ℍ[ℝ]} (hb : ‖b‖ = 1)
    (hh : ‖h‖ = 1) :
    |(star u * b * u * star (star v * h * v)).re| ≤ |(b * star h).re| + 2 * ‖u - v‖ := by
  set d := star (u - v) * h * u + star v * h * (u - v)
  have h1 : star u * b * u * star (star v * h * v) =
      star u * (b * star h) * u - star u * b * u * star d := by
    rw [show star v * h * v = star u * h * u - d by simp only [d, star_sub]; noncomm_ring, star_sub,
      mul_sub]
    simp only [star_mul, star_star, mul_assoc]
    rw [← mul_assoc u, (Unitary.mem_iff.1 hu).2, one_mul]
  have h2 : ‖d‖ ≤ 2 * ‖u - v‖ := by
    refine (norm_add_le _ _).trans_eq ?_
    simp [CStarRing.norm_of_mem_unitary hu, CStarRing.norm_of_mem_unitary hv, hh, two_mul,
      -star_sub]
  have h3 := abs_real_inner_le_norm (star u * b * u) d
  rw [Quaternion.inner_def, norm_star_mul_mul hu, hb, one_mul] at h3
  rw [h1, Quaternion.re_sub, (star_mul_mul_parts hu _).1]
  exact (abs_sub _ _).trans (add_le_add_right (h3.trans h2) _)

/-- A closed path on which the connection has values on the line through `ξ`. -/
theorem commute_exp {a b : ℝ} {l : ℝ → ℝ} (hl : Continuous l) {ξ : ℍ[ℝ]} {B : ℝ → ℍ[ℝ]}
    (hB : ∀ t, HasDerivAt B (l t • (B t * ξ - ξ * B t)) t) (hab : B a = B b) :
    Commute (NormedSpace.exp ((∫ t in a..b, l t) • ξ)) (B b) := by
  have hΛ (t : ℝ) := (hl.integral_hasStrictDerivAt a t).hasDerivAt
  have h (t : ℝ) := (((hasDerivAt_exp_smul_const ξ _).scomp t (hΛ t)).mul (hB t)).mul
    ((hasDerivAt_exp_smul_const' ξ _).scomp t (hΛ t).neg)
  have h' := is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => ?_) b a
  · let := NormedAlgebra.restrictScalars ℚ ℝ ℍ[ℝ]
    simp only [Pi.mul_apply, Function.comp_apply, Pi.neg_apply, neg_smul, NormedSpace.exp_neg,
      intervalIntegral.integral_same, zero_smul, NormedSpace.exp_zero, inv_one, one_mul,
      mul_one, hab] at h'
    exact (mul_inv_eq_iff_eq_mul₀ (NormedSpace.isUnit_exp _).ne_zero).1 h'
  · rw [(h t).deriv]
    simp only [Function.comp_apply, Pi.mul_apply, Pi.neg_apply, smul_mul_assoc, mul_smul_comm,
      neg_smul, ← smul_add, ← smul_neg]
    rw [smul_eq_zero_of_right]
    noncomm_ring

end Quaternion

theorem starModule_quaternion : StarModule ℝ ℍ[ℝ] :=
  ⟨fun c q => by rw [Quaternion.star_smul, star_trivial c]⟩

attribute [local instance] starModule_quaternion

variable {α : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℍ[ℝ]}

/-- **The radial gauge** on a square about the origin. -/
theorem exists_radial_zero {R : ℝ} (hα : ContDiffOn ℝ ∞ α (ball 0 R))
    (hre : ∀ x ∈ ball 0 R, ∀ v, (α x v).re = 0) :
    ∃ u : ℝ × ℝ → ℍ[ℝ], ContDiffOn ℝ ∞ u (ball 0 R) ∧ (∀ x ∈ ball 0 R, u x ∈ unitary ℍ[ℝ]) ∧
      ∀ x ∈ ball 0 R, ∀ v, transformed u (fun y => α y v) v x = (x.1 * v.2 - x.2 * v.1) •
        ∫ t in (0 : ℝ)..1, t • conj u (fun y => curvature α y (1, 0) (0, 1)) (t • x) := by
  obtain ⟨u, hu, hu1, hr⟩ := exists_unitary_radial hα fun x hx v =>
    Quaternion.star_eq_neg.2 (hre x hx v)
  refine ⟨u, hu, hu1, ?_⟩
  let b := Module.Basis.finTwoProd ℝ
  have hs : ContDiffOn ℝ ∞ (fun y => star (u y)) (ball 0 R) :=
    (starL' ℝ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]).contDiff.comp_contDiffOn hu
  have hα' : ContinuousOn (fderiv ℝ α) (ball 0 R) :=
    hα.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)
  have hl : ∀ x ∈ ball (0 : ℝ × ℝ) R, ∀ v, transformed u (fun y => α y v) v x =
      v.1 • transformed u (fun y => α y (1, 0)) (1, 0) x +
        v.2 • transformed u (fun y => α y (0, 1)) (0, 1) x := fun x _ v => by
    have h (L : ℝ × ℝ →L[ℝ] ℍ[ℝ]) : L v = v.1 • L (1, 0) + v.2 • L (0, 1) := by
      rw [← map_smul, ← map_smul, ← map_add]
      simp
    simp only [transformed]
    rw [h (α x), h (fderiv ℝ u x)]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add]
    abel
  have key := eq_radialIntegral_of_radial b (R := R)
    (ContinuousLinearMap.mul ℝ ℍ[ℝ] - (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip)
    (a := fun e => transformed u (fun y => α y (b e)) (b e))
    (F := fun p e => conj u fun y => curvature α y (b p) (b e))
    (fun e => ?_) (fun x hx => ?_) (fun p e => ?_) fun p e x hx => ?_
  · intro x hx v
    have hK (t : ℝ) : conj u (fun y => curvature α y (0, 1) (1, 0)) (t • x) =
        -conj u (fun y => curvature α y (1, 0) (0, 1)) (t • x) := by
      simp only [conj, curvature]
      noncomm_ring
    have hv (t : ℝ) (v : ℝ × ℝ) : conj u (fun y => curvature α y v v) (t • x) = 0 := by
      simp [conj, curvature]
    have h0 := (key 0 hx).trans <| intervalIntegral.integral_congr (g := fun t => -x.2 • t •
      conj u (fun y => curvature α y (1, 0) (0, 1)) (t • x)) fun t _ => by
        simp [b, coordL, hK, hv, smul_comm t]
    have h1 := (key 1 hx).trans <| intervalIntegral.integral_congr (g := fun t => x.1 • t •
      conj u (fun y => curvature α y (1, 0) (0, 1)) (t • x)) fun t _ => by
        simp [b, coordL, hv, smul_comm t]
    rw [intervalIntegral.integral_smul] at h0 h1
    simp only [b, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one] at h0 h1
    rw [hl x hx v, h0, h1, smul_smul, smul_smul, ← add_smul]
    ring_nf
  · exact ((hs.mul (hα.clm_apply contDiffOn_const)).mul hu).add (hs.mul
      ((hu.fderiv_of_isOpen isOpen_ball (by simp)).clm_apply contDiffOn_const))
  · have h := (hr x hx).2
    rw [show star (u x) * α x x * u x + star (u x) * fderiv ℝ u x x = _ from hl x hx x] at h
    simpa [b, coordL] using h
  · have h : ContinuousOn (fun y => curvature α y (b p) (b e)) (ball 0 R) := by
      have h1 (v : ℝ × ℝ) : ContinuousOn (fun y => α y v) (ball 0 R) :=
        hα.continuousOn.clm_apply continuousOn_const
      have h2 (v w : ℝ × ℝ) : ContinuousOn (fun y => fderiv ℝ α y v w) (ball 0 R) :=
        (hα'.clm_apply continuousOn_const).clm_apply continuousOn_const
      exact ((h2 _ _).sub (h2 _ _)).add (((h1 _).mul (h1 _)).sub ((h1 _).mul (h1 _)))
    exact (hs.continuousOn.mul h).mul hu.continuousOn
  · have hd : ∀ y ∈ ball (0 : ℝ × ℝ) R, DifferentiableAt ℝ α y := fun y hy =>
      (hα.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
    have h := curvature_transformed isOpen_ball (contDiffOn_infty.1 hu 2)
      ((hd x hx).clm_apply (differentiableAt_const (b p)))
      ((hd x hx).clm_apply (differentiableAt_const (b e))) hu1 hx (b p) (b e)
    have h' (v w : ℝ × ℝ) : fderiv ℝ (fun y => α y v) x w = fderiv ℝ α x w v := by
      rw [fderiv_clm_apply (hd x hx) (differentiableAt_const _)]
      simp
    refine Eq.trans ?_ h.symm
    simp only [conj, curvature, h']

/-- **The radial gauge.**  The connection is the radial integral of its curvature. -/
theorem exists_radial {c R : ℝ} (hα : ContDiffOn ℝ ∞ α (square c R))
    (hre : ∀ x ∈ square c R, ∀ v, (α x v).re = 0) :
    ∃ u : ℝ × ℝ → ℍ[ℝ], ContDiffOn ℝ ∞ u (square c R) ∧ (∀ x ∈ square c R, u x ∈ unitary ℍ[ℝ]) ∧
      ∀ x, (c, 0) + x ∈ square c R → ∀ v, transformed u (fun y => α y v) v ((c, 0) + x) =
        (x.1 * v.2 - x.2 * v.1) • ∫ t in (0 : ℝ)..1,
          t • conj u (fun y => curvature α y (1, 0) (0, 1)) ((c, 0) + t • x) := by
  have hs (x : ℝ × ℝ) : (c, 0) + x ∈ square c R ↔ x ∈ ball (0 : ℝ × ℝ) R := by
    rw [← Prod.mk_zero_zero, ← ball_prod_same, Real.ball_eq_Ioo]
    simp [square, sub_eq_add_neg]
  generalize ((c, 0) : ℝ × ℝ) = p at hs ⊢
  have hs' {x : ℝ × ℝ} (hx : x ∈ square c R) : -p + x ∈ ball (0 : ℝ × ℝ) R := by
    rwa [← hs, add_neg_cancel_left]
  obtain ⟨u, hu, hu1, h⟩ := exists_radial_zero (R := R) (α := fun y => α (p + y))
    (hα.comp (by fun_prop) fun x hx => (hs x).2 hx) fun x hx v => hre _ ((hs x).2 hx) v
  refine ⟨fun x => u (-p + x), hu.comp (by fun_prop) fun x hx => hs' hx,
    fun x hx => hu1 _ (hs' hx), fun x hx v => ?_⟩
  have h0 (x : ℝ × ℝ) : fderiv ℝ (fun y => α (p + y)) x = fderiv ℝ α (p + x) :=
    fderiv_comp_add_left (𝕜 := ℝ) (f := α) (x := x) p
  simpa [transformed, conj, curvature, fderiv_comp_add_left, h0] using h x ((hs x).1 hx) v

/-- A map between connections along a path, in a gauge. -/
theorem hasDerivAt_conj {U : Set (ℝ × ℝ)} (hU : IsOpen U) {u h : ℝ × ℝ → ℍ[ℝ]}
    (hu : DifferentiableOn ℝ u U) (huU : ∀ x ∈ U, u x ∈ unitary ℍ[ℝ]) (hh : Intertwines U α α h)
    {x : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ} (hx : HasDerivAt x v t) (ht : x t ∈ U) :
    HasDerivAt (fun t => conj u h (x t)) (conj u h (x t) * transformed u (fun y => α y v) v (x t) -
      transformed u (fun y => α y v) v (x t) * conj u h (x t)) t := by
  have hu' := hu.differentiableAt (hU.mem_nhds ht)
  have h0 := fderiv_conj_add_bracket (A := fun y => α y v) hU hu' (hh _ ht).1 huU ht v
  have hd : DifferentiableAt ℝ (conj u h) (x t) := (hu'.star.mul (hh _ ht).1).mul hu'
  refine (hd.hasFDerivAt.comp_hasDerivAt t hx).congr_deriv ?_
  rw [← add_sub_cancel_right (fderiv ℝ _ _ _), h0]
  simp [conj, (hh _ ht).2 v]

end FurtherProofs.SplitCircles
