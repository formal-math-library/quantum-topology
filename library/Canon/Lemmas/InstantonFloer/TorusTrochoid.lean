/-
Closed curves of the flat three-torus with a cusp or a crossing.
-/
import Canon.Lemmas.InstantonFloer.TorusPhase
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Trochoids in the flat three-torus

A point at the distance `b` from the centre of a rolling wheel of radius one describes a trochoid.
It closes up in the torus.  For `b = 1` it has a cusp, so it is an embedded circle that is no smooth
curve; for `b = π / 2` it has a loop, so it is an immersed circle that meets itself.

## Main definition

* `InstantonFloer.TorusAxis.trochoid`: the trochoid, as a closed curve.

## Main results

* `InstantonFloer.TorusAxis.isEmbedding_trochoid_one`: the trochoid with a cusp is embedded.
* `InstantonFloer.TorusAxis.eq_zero_of_cusp`: a smooth curve in it rests at the cusp.
* `InstantonFloer.TorusAxis.mfderiv_trochoid_ne_zero`: the trochoid with a loop is immersed.
* `InstantonFloer.TorusAxis.eq_zero_of_arc_eq`: two arcs of it cross in one point.
-/

open scoped Manifold ContDiff
open Set Topology Real
open Manifold (FlatTorus)
open Manifold.FlatTorus

noncomputable section

namespace InstantonFloer.TorusAxis

/-- The trochoid in `ℝ³`, with the period of the torus. -/
def trochoidPath (b t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(t + b * sin t) / (2 * π), (1 + b * cos t) / (4 * π), 0]

theorem contDiff_trochoidPath (b : ℝ) : ContDiff ℝ ∞ (trochoidPath b) := by
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp only [trochoidPath] <;> dsimp <;> fun_prop

theorem periodic_trochoidPath (b : ℝ) :
    Function.Periodic (fun t => (proj (trochoidPath b t) : FlatTorus 3)) (2 * π) := fun t => by
  refine proj_eq_proj_iff.2 fun j => ?_
  have := pi_ne_zero
  fin_cases j
  · refine ⟨-1, ?_⟩
    simp [trochoidPath]
    field_simp
    ring
  · exact ⟨0, by simp [trochoidPath]⟩
  · exact ⟨0, by simp [trochoidPath]⟩

/-- The trochoid of the number `b`, as a closed curve of the torus. -/
def trochoid (b : ℝ) : C^∞⟮𝓡 1, Circle; 𝓡 3, FlatTorus 3⟯ :=
  ⟨Manifold.circleDescent fun t => proj (trochoidPath b t),
    Manifold.contMDiff_circleDescent ((contMDiff_proj ∞).comp (contDiff_trochoidPath b).contMDiff)
      (periodic_trochoidPath b)⟩

theorem trochoid_exp (b t : ℝ) : trochoid b (Circle.exp t) = proj (trochoidPath b t) :=
  Manifold.circleDescent_exp (periodic_trochoidPath b) t

/-- The coordinates of a point of the torus. -/
theorem phase_proj (j : Fin 3) (a : EuclideanSpace ℝ (Fin 3)) :
    phase j (proj a) = Circle.exp (2 * π * a j) := by
  have h := phase_curve j a 0
  rwa [curve_zero, Circle.exp_zero, mul_one] at h

theorem phase_zero_trochoid (b t : ℝ) :
    phase 0 (trochoid b (Circle.exp t)) = Circle.exp (t + b * sin t) := by
  rw [trochoid_exp, phase_proj]
  congr 1
  exact mul_div_cancel₀ _ (by positivity)

theorem phase_one_trochoid (b t : ℝ) :
    phase 1 (trochoid b (Circle.exp t)) = Circle.exp ((1 + b * cos t) / 2) := by
  rw [trochoid_exp, phase_proj]
  congr 1
  have := pi_ne_zero
  simp [trochoidPath]
  field_simp
  ring

theorem phase_two_trochoid (b : ℝ) (z : Circle) : phase 2 (trochoid b z) = 1 := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  rw [trochoid_exp, phase_proj]
  simp [trochoidPath]

/-- A map of the circle to itself is not constant to first order where its angle moves. -/
theorem mfderiv_ne_zero_of_angle {e : Circle → Circle} {u : ℝ → ℝ} {u' t : ℝ}
    (he : MDifferentiableAt (𝓡 1) (𝓡 1) e (Circle.exp t))
    (h : ∀ s, e (Circle.exp s) = Circle.exp (u s)) (hu : HasDerivAt u u' t) (h0 : u' ≠ 0) :
    mfderiv (𝓡 1) (𝓡 1) e (Circle.exp t) ≠ 0 := fun hz => by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have hexp : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t :=
    (contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero
  refine Manifold.mfderiv_sphere_ne_zero_of_deriv_ne_zero (m := 1) (f := e ∘ Circle.exp) (t := t)
    (he.comp t hexp) ?_ ?_
  · have h1 : HasDerivAt (fun s => ((e ∘ Circle.exp) s : ℂ))
        (Complex.exp (u t * Complex.I) * (u' * Complex.I)) t :=
      (hu.ofReal_comp.mul_const Complex.I).cexp.congr_of_eventuallyEq <| .of_forall fun s =>
        (congrArg (fun z : Circle => (z : ℂ)) (h s)).trans (Circle.coe_exp _)
    exact ne_of_eq_of_ne h1.deriv (by simp [h0])
  · refine (mfderiv_comp t he hexp).trans ?_
    rw [hz]
    exact ContinuousLinearMap.zero_comp _

theorem hasDerivAt_angle (b t : ℝ) : HasDerivAt (fun s => s + b * sin s) (1 + b * cos t) t :=
  (hasDerivAt_id t).add ((hasDerivAt_sin t).const_mul b)

theorem mdifferentiableAt_phase_trochoid (j : Fin 3) (b : ℝ) (z : Circle) :
    MDifferentiableAt (𝓡 1) (𝓡 1) (phase j ∘ trochoid b) z :=
  ((phase j).contMDiff.comp (trochoid b).contMDiff).mdifferentiableAt (by simp)

/-- The trochoid with a loop is immersed. -/
theorem mfderiv_trochoid_ne_zero (z : Circle) :
    mfderiv (𝓡 1) (𝓡 3) (trochoid (π / 2)) z ≠ 0 := fun hz => by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  have h (j : Fin 3) : mfderiv (𝓡 1) (𝓡 1) (phase j ∘ trochoid (π / 2)) (Circle.exp t) = 0 := by
    rw [mfderiv_comp _ ((phase j).contMDiff.mdifferentiableAt (by simp))
      ((trochoid _).contMDiff.mdifferentiableAt (by simp)), hz]
    exact ContinuousLinearMap.comp_zero _
  by_cases hs : sin t = 0
  · refine mfderiv_ne_zero_of_angle (mdifferentiableAt_phase_trochoid 0 _ _)
      (phase_zero_trochoid (π / 2)) (hasDerivAt_angle _ t) ?_ (h 0)
    have h1 := sin_sq_add_cos_sq t
    have h2 := pi_gt_three
    rw [hs] at h1
    rcases mul_self_eq_one_iff.1 (by linarith : cos t * cos t = 1) with h3 | h3 <;> rw [h3] <;>
      intro h4 <;> linarith
  · refine mfderiv_ne_zero_of_angle (mdifferentiableAt_phase_trochoid 1 _ _)
      (phase_one_trochoid (π / 2))
      ((((hasDerivAt_cos t).const_mul (π / 2)).const_add 1).div_const 2) ?_ (h 1)
    simpa [pi_ne_zero] using hs

/-- The angle of the trochoid with a cusp grows. -/
theorem strictMono_angle : StrictMono fun t => t + 1 * sin t := fun s t h => by
  have h1 := abs_sin_lt_abs (x := (t - s) / 2) (by linarith)
  have h2 : sin t - sin s = 2 * sin ((t - s) / 2) * cos ((t + s) / 2) := sin_sub_sin t s
  have h3 := abs_cos_le_one ((t + s) / 2)
  have h4 : |sin t - sin s| < t - s := by
    rw [h2, abs_mul, abs_mul, abs_two]
    rw [abs_of_pos (by linarith : 0 < (t - s) / 2)] at h1
    nlinarith [abs_nonneg (sin ((t - s) / 2)), abs_nonneg (cos ((t + s) / 2))]
  dsimp only
  linarith [neg_abs_le (sin t - sin s)]

/-- The trochoid with a cusp is an embedded circle. -/
theorem isEmbedding_trochoid_one : IsEmbedding (trochoid 1) := by
  refine ((trochoid 1).contMDiff.continuous.isClosedEmbedding fun z w h => ?_).isEmbedding
  obtain ⟨s, rfl⟩ := Circle.exp_surjective z
  obtain ⟨t, rfl⟩ := Circle.exp_surjective w
  have h1 := congrArg (phase 0) h
  rw [phase_zero_trochoid, phase_zero_trochoid] at h1
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
  refine Circle.exp_eq_exp.2 ⟨m, strictMono_angle.injective ?_⟩
  rw [hm, sin_add_int_mul_two_pi]
  ring

/-- The trochoid crosses the surface where the first coordinate is zero in one point. -/
theorem phase_zero_trochoid_eq_one_iff {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ π / 2) {z : Circle} :
    phase 0 (trochoid b z) = 1 ↔ z = 1 := by
  constructor
  · intro h
    rw [← Circle.exp_arg z, phase_zero_trochoid] at h
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h
    have h1 := abs_le.1 (abs_sin_le_one (Complex.arg z))
    have h2 := Complex.neg_pi_lt_arg (z : ℂ)
    have h3 := Complex.arg_le_pi (z : ℂ)
    have h4 : |(m : ℝ)| < 1 := by
      by_contra! h4
      have h5 : |Complex.arg z + b * sin (Complex.arg z)| < 2 * π := by
        rw [abs_lt]
        constructor <;> nlinarith
      rw [hm, abs_mul, abs_of_pos two_pi_pos] at h5
      nlinarith [two_pi_pos]
    obtain rfl : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h4)
    rw [Int.cast_zero, zero_mul] at hm
    suffices h5 : Complex.arg (z : ℂ) = 0 by rw [← Circle.exp_arg z, h5, Circle.exp_zero]
    rcases lt_trichotomy (Complex.arg (z : ℂ)) 0 with h5 | h5 | h5
    · nlinarith [sin_neg_of_neg_of_neg_pi_lt h5 h2]
    · exact h5
    · nlinarith [sin_nonneg_of_nonneg_of_le_pi h5.le h3]
  · rintro rfl
    rw [← Circle.exp_zero, phase_zero_trochoid]
    simp

/-- So the trochoid and the surface have one point in common. -/
theorem setOf_phase_zero_eq_one {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ π / 2) (y : FlatTorus 3) :
    {x ∈ range (trochoid b) | phase 0 x = 1 ∧ x ∈ connectedComponent y} = {trochoid b 1} := by
  have := connectedSpace
  ext x
  rw [PreconnectedSpace.connectedComponent_eq_univ]
  constructor
  · rintro ⟨⟨z, rfl⟩, hz, -⟩
    exact congrArg _ ((phase_zero_trochoid_eq_one_iff hb hb').1 hz)
  · rintro rfl
    exact ⟨⟨1, rfl⟩, (phase_zero_trochoid_eq_one_iff hb hb').2 rfl, mem_univ _⟩

/-- There it crosses the surface at an angle. -/
theorem mfderiv_phase_zero_trochoid_ne_zero {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ π / 2) {z : Circle}
    (hz : phase 0 (trochoid b z) = 1) :
    mfderiv (𝓡 1) (𝓡 1) (phase 0 ∘ trochoid b) z ≠ 0 := by
  obtain rfl := (phase_zero_trochoid_eq_one_iff hb hb').1 hz
  rw [← Circle.exp_zero]
  refine mfderiv_ne_zero_of_angle (mdifferentiableAt_phase_trochoid 0 _ _) (phase_zero_trochoid b)
    (hasDerivAt_angle _ 0) ?_
  rw [cos_zero]
  linarith

/-- On the trochoid with a cusp the first coordinate is small where the second is. -/
theorem abs_im_phase_zero_le {x : FlatTorus 3} (hx : x ∈ range (trochoid 1)) :
    |(phase 0 x : ℂ).im| ≤ 10 * (phase 1 x : ℂ).im := by
  obtain ⟨z, rfl⟩ := hx
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  rw [phase_zero_trochoid, phase_one_trochoid, Circle.coe_exp, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, one_mul, one_mul, sin_add]
  have h1 := sin_sq_add_cos_sq t
  have h2 := abs_le.1 (abs_cos_le_one t)
  have h3 := abs_sin_le_one t
  generalize sin t = s at *
  generalize cos t = c at *
  have h4 : |s - sin s| ≤ |s| ^ 3 / 6 := by
    rcases lt_trichotomy s 0 with h | rfl | h
    · have := sin_gt_sub_cube (neg_pos.2 h)
      rw [sin_neg] at this
      rw [abs_of_neg h, abs_of_nonpos (by linarith [lt_sin h])]
      linarith
    · simp
    · rw [abs_of_pos h, abs_of_nonneg (by linarith [sin_lt h])]
      linarith [sin_gt_sub_cube h]
  have h5 : |cos s - 1| ≤ s ^ 2 / 2 := by
    rw [abs_of_nonpos (by linarith [cos_le_one s])]
    linarith [one_sub_sq_div_two_le_cos (x := s)]
  have h6 := mul_le_sin (x := (1 + c) / 2) (by linarith) (by linarith [pi_gt_three])
  have h7 : 3 * (1 + c) ≤ 10 * (2 / π * ((1 + c) / 2)) := by
    have := pi_lt_d2
    have := pi_pos
    rw [show 10 * (2 / π * ((1 + c) / 2)) = 10 * (1 + c) / π by ring, le_div_iff₀ pi_pos]
    nlinarith
  calc |s * cos s + c * sin s| = |s * (cos s - 1) + (s - sin s) + (1 + c) * sin s| := by ring_nf
    _ ≤ |s| * |cos s - 1| + |s - sin s| + (1 + c) * |sin s| := by
      refine (abs_add_three _ _ _).trans_eq ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 + c)]
    _ ≤ 3 * (1 + c) := by
      have h8 := abs_sin_le_one s
      have h9 := sq_abs s
      have := abs_nonneg s
      nlinarith [mul_le_mul h3 h5 (abs_nonneg _) zero_le_one, mul_nonneg this this]
    _ ≤ _ := by linarith

theorem cos_eq_of_trochoid_eq {s t : ℝ}
    (h : trochoid (π / 2) (Circle.exp s) = trochoid (π / 2) (Circle.exp t)) : cos s = cos t := by
  have h1 := congrArg (phase 1) h
  rw [phase_one_trochoid, phase_one_trochoid] at h1
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
  have h2 := abs_le.1 (abs_cos_le_one s)
  have h3 := abs_le.1 (abs_cos_le_one t)
  have h4 : cos s - cos t = 8 * m := mul_left_cancel₀ pi_ne_zero (by linarith)
  obtain rfl : m = 0 := Int.abs_lt_one_iff.1 (by
    have h5 : |(m : ℝ)| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    exact_mod_cast h5)
  rw [Int.cast_zero, mul_zero] at h4
  linarith

/-- The trochoid with a loop meets itself. -/
theorem trochoid_loop : trochoid (π / 2) (Circle.exp (π / 2)) =
    trochoid (π / 2) (Circle.exp (-(π / 2))) := by
  rw [trochoid_exp, trochoid_exp]
  refine proj_eq_proj_iff.2 fun j => ?_
  have := pi_ne_zero
  fin_cases j
  · refine ⟨-1, ?_⟩
    simp [trochoidPath]
    field_simp
    ring
  · exact ⟨0, by simp [trochoidPath]⟩
  · exact ⟨0, by simp [trochoidPath]⟩

/-- Each of the two arcs of the trochoid with a loop that meet has no double points. -/
theorem injOn_arc {a : ℝ} (ha : a = π / 2 ∨ a = -(π / 2)) :
    InjOn (fun t => trochoid (π / 2) (Circle.exp (a + t))) (Icc (-1) 1) := fun s hs t ht h => by
  have h1 := cos_eq_of_trochoid_eq h
  have h2 := pi_gt_three
  refine injOn_sin ⟨by linarith [hs.1], by linarith [hs.2]⟩
    ⟨by linarith [ht.1], by linarith [ht.2]⟩ ?_
  rcases ha with rfl | rfl <;> rw [cos_add, cos_add] at h1 <;> simpa using h1

/-- The two arcs of the trochoid with a loop meet in one point. -/
theorem eq_zero_of_arc_eq {s t : ℝ} (hs : s ∈ Icc (-1) 1) (ht : t ∈ Icc (-1) 1)
    (h : trochoid (π / 2) (Circle.exp (π / 2 + s)) =
      trochoid (π / 2) (Circle.exp (-(π / 2) + t))) : s = 0 := by
  have h1 := pi_gt_three
  have h2 := pi_lt_d2
  have h3 := cos_eq_of_trochoid_eq h
  rw [cos_add, cos_add] at h3
  obtain rfl : t = -s := injOn_sin ⟨by linarith [ht.1], by linarith [ht.2]⟩
    ⟨by linarith [hs.2], by linarith [hs.1]⟩ (by simpa [eq_comm] using h3)
  have h4 := congrArg (phase 0) h
  rw [phase_zero_trochoid, phase_zero_trochoid] at h4
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h4
  rw [← neg_add, sin_neg, sin_add] at hm
  simp only [sin_pi_div_two, cos_pi_div_two, one_mul, zero_mul, add_zero] at hm
  have h5 := one_sub_sq_div_two_le_cos (x := s)
  have h6 := cos_le_one s
  have h7 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
  obtain rfl : m = 1 := by
    have h8 : (0 : ℝ) < m := by
      by_contra! h8
      nlinarith [hs.1]
    have h9 : (m : ℝ) < 2 := by
      by_contra! h9
      nlinarith [hs.2]
    have h8' : 0 < m := by exact_mod_cast h8
    have h9' : m < 2 := by exact_mod_cast h9
    omega
  have h8 : s = π / 2 * (1 - cos s) := by
    push_cast at hm
    linarith
  nlinarith [hs.1, hs.2]

/-- The derivative of the coordinates along a curve. -/
theorem hasDerivAt_im_phase {γ : ℝ → FlatTorus 3} {t₀ : ℝ} {L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (h : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) γ t₀ L) (j : Fin 3) :
    HasDerivAt (fun t => (phase j (γ t) : ℂ).im) ((phase j (γ t₀) : ℂ).re * (2 * π * L 1 j))
      t₀ := by
  obtain ⟨hc, hf⟩ := h
  simp only [mfld_simps] at hf
  have hf' : HasFDerivAt (fun t => extChartAt (𝓡 3) (γ t₀) (γ t)) L t₀ :=
    hasFDerivWithinAt_univ.1 hf
  have hj : HasDerivAt (fun t => extChartAt (𝓡 3) (γ t₀) (γ t) j) (L 1 j) t₀ :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t₀
      hf'.hasDerivAt
  have he {t : ℝ} (ht : γ t ∈ (extChartAt (𝓡 3) (γ t₀)).source) :
      phase j (γ t) = Circle.exp (2 * π * extChartAt (𝓡 3) (γ t₀) (γ t) j) := by
    rw [← phase_proj, proj_extChartAt _ ht]
  have h1 := (hj.const_mul (2 * π)).sin
  rw [he (mem_extChartAt_source _), Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hc (extChartAt_source_mem_nhds (I := 𝓡 3) (γ t₀))] with t ht
  rw [he ht, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- A smooth curve in the trochoid with a cusp rests at the cusp. -/
theorem eq_zero_of_cusp {γ : ℝ → FlatTorus 3} {t₀ : ℝ} {L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (h : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) γ t₀ L) (hγ : ∀ t, γ t ∈ range (trochoid 1))
    (h0 : γ t₀ = trochoid 1 (Circle.exp π)) : L = 0 := by
  have hd := hasDerivAt_im_phase h
  have h1 : (phase 1 (γ t₀) : ℂ) = 1 := by
    rw [h0, phase_one_trochoid]
    simp
  have h2 : (phase 0 (γ t₀) : ℂ) = -1 := by
    rw [h0, phase_zero_trochoid]
    simp
  have h3 (t : ℝ) : phase 2 (γ t) = 1 := by
    obtain ⟨z, hz⟩ := hγ t
    rw [← hz, phase_two_trochoid]
  have key (ε : ℝ) (hε : |ε| = 1) : 10 * (2 * π * L 1 1) + ε * (-(2 * π * L 1 0)) = 0 := by
    have h4 := ((hd 1).const_mul 10).add ((hd 0).const_mul ε)
    rw [h1, h2] at h4
    have h5 : IsLocalMin
        (fun t => 10 * (phase 1 (γ t) : ℂ).im + ε * (phase 0 (γ t) : ℂ).im) t₀ := by
      refine .of_forall fun t => ?_
      dsimp only
      rw [h1, h2]
      have h6 := abs_im_phase_zero_le (hγ t)
      have h7 := neg_abs_le (ε * (phase 0 (γ t) : ℂ).im)
      rw [abs_mul, hε, one_mul] at h7
      simp
      linarith
    simpa using h5.hasDerivAt_eq_zero h4
  have h4 := key 1 abs_one
  have h5 := key (-1) (by simp)
  have h6 : (2 * π * L 1 2) = 0 := by
    have h7 := hd 2
    simp only [h3] at h7
    simpa using h7.unique (hasDerivAt_const t₀ _)
  have := two_pi_pos
  refine ContinuousLinearMap.ext_ring (PiLp.ext fun j => ?_)
  fin_cases j
  · exact (mul_eq_zero.1 (by linarith : 2 * π * L 1 0 = 0)).resolve_left this.ne'
  · exact (mul_eq_zero.1 (by linarith : 2 * π * L 1 1 = 0)).resolve_left this.ne'
  · exact (mul_eq_zero.1 h6).resolve_left this.ne'

end InstantonFloer.TorusAxis
