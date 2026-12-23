/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.AngleElement
import Canon.Lemmas.FurtherTheory.GraphHQFT.DrawnGraph
import Canon.Lemmas.FurtherTheory.GraphHQFT.RoundLoop

/-!
# A loop with a kink

The closure of one crossing on two strands is an unknot with a kink.  With one coupon on its first
strand it is a ribbon graph in the sphere.  The parallel copy of the loop winds around the loop
once, against or with its meridian, according to the sign of the crossing.

To map the complement of the graph, we write down a complex function on the sphere that vanishes on
the graph only: near the loop it is the product of the differences to its two strands in the plane
of a page, up to a factor without zeros.  Along a path beside a strand we follow its angle.

## Main definitions

* `FurtherTheory.GraphHQFT.kinkedLoop.graph`: the ribbon graph.
* `FurtherTheory.GraphHQFT.kinkedLoop.field`: the function on the sphere.
* `FurtherTheory.GraphHQFT.kinkedLoop.angle`: its angle on the complement of the graph.

## Main results

* `FurtherTheory.GraphHQFT.kinkedLoop.field_ne_zero`: the function vanishes only on the graph.
* `FurtherTheory.GraphHQFT.kinkedLoop.field_of_high`: its values high above the page.
* `FurtherTheory.GraphHQFT.kinkedLoop.rises_of_beside`: the angle along a path beside a strand.
-/

open Set Braid DefectTQFT FieldTheoryResults.SurgeryHQFT FieldTheoryResults.SurgeryHQFT.Exact
open scoped Manifold ContDiff unitInterval Real

noncomputable section

namespace FurtherTheory.GraphHQFT.kinkedLoop

/-- One crossing on two strands. -/
abbrev word (e : Bool) : List (Fin (2 - 1) × Bool) :=
  [(0, e)]

variable (e : Bool)

theorem strandPerm_word : strandPerm (word e) = Equiv.swap 0 1 := by
  rw [strandPerm_cons, strandPerm_nil, one_mul]
  exact (by decide : BraidGroup.adjSwap 2 0 = Equiv.swap 0 1)

/-- The direction from the first strand to the second at depth `t`. -/
theorem strand_word (k : Fin 2) (t : ℝ) : strand (word e) k t =
    1 / 2 - (-1) ^ (k : ℕ) / 2 * Complex.exp (turnAngle e t * Complex.I) := by
  have h : ∀ t, halfTurn ((0, e) : Fin (2 - 1) × Bool) k t =
      1 / 2 - (-1) ^ (k : ℕ) / 2 * Complex.exp (turnAngle e t * Complex.I) := fun t => by
    fin_cases k
    · rw [halfTurn_left _ rfl]
      simp
    · rw [halfTurn_right _ rfl]
      simp
      ring
  rcases le_total t 1 with ht | ht
  · rw [strand_cons_of_le _ _ _ ht, h]
  · rw [strand_of_length_le _ _ (by simpa using ht), ← strand_length, List.length_singleton,
      Nat.cast_one, strand_cons_of_le _ _ _ le_rfl, h, exp_turnAngle_of_one_le e le_rfl,
      exp_turnAngle_of_one_le e ht]

/-- The angle by which the strands have turned about their middle at the angle `θ` of the closed
braid, in the first turn to both sides. -/
def turn (θ : ℝ) : ℝ :=
  turnAngle e (θ / π - 1 / 2) + turnAngle e (θ / π + 3 / 2) - turnAngle e 1

theorem turnAngle_of_one_le {s : ℝ} (hs : 1 ≤ s) : turnAngle e s = turnAngle e 1 := by
  rw [turnAngle, turnAngle, Real.smoothTransition.one_of_one_le hs, Real.smoothTransition.one]

theorem drawnPoint_of_mem (k : Fin 2) {θ : ℝ} (hθ : θ ∈ Ico 0 (2 * π)) :
    drawnPoint (word e) k θ = strand (word e) k (θ / π - 1 / 2) := by
  have hpi := Real.two_pi_pos
  have hf : ⌊θ / (2 * π)⌋ = 0 :=
    Int.floor_eq_zero_iff.2 ⟨div_nonneg hθ.1 hpi.le, (div_lt_one hpi).2 hθ.2⟩
  rw [drawnPoint, Int.fract, hf, zpow_zero, Equiv.Perm.one_apply]
  congr 1
  field_simp
  simp

/-- **The strand from the first slot**, in the first turn to both sides. -/
theorem drawnPoint_eq {θ : ℝ} (hθ : θ ∈ Icc (-(2 * π)) (2 * π)) : drawnPoint (word e) 0 θ =
    1 / 2 - 1 / 2 * Complex.exp (turn e θ * Complex.I) := by
  have hpi := Real.pi_pos
  have h₁ := exp_turnAngle_of_one_le e le_rfl
  rcases lt_or_ge θ 0 with h | h
  · have e₁ : θ = θ + 2 * π + (-1 : ℤ) * (2 * π) := by
      push_cast
      ring
    have e₂ : (θ + 2 * π) / π - 1 / 2 = θ / π + 3 / 2 := by
      field_simp
      ring
    have e₃ : θ / π - 1 / 2 ≤ 0 := by
      have := div_neg_of_neg_of_pos h hpi
      linarith
    rw [e₁, drawnPoint_add_int_mul, ← e₁, strandPerm_word, zpow_neg_one, Equiv.swap_inv,
      Equiv.swap_apply_left, drawnPoint_of_mem e 1 ⟨by linarith [hθ.1], by linarith⟩, strand_word,
      e₂, turn, turnAngle_of_nonpos e e₃, zero_add, Complex.ofReal_sub, sub_mul, Complex.exp_sub,
      h₁]
    norm_num
    ring
  · have e₁ : 1 ≤ θ / π + 3 / 2 := by
      have := div_nonneg h hpi.le
      linarith
    rw [turn, turnAngle_of_one_le e e₁, add_sub_cancel_right]
    rcases hθ.2.lt_or_eq with h' | rfl
    · rw [drawnPoint_of_mem e 0 ⟨h, h'⟩, strand_word]
      simp
    · have e₂ : 2 * π = 0 + (1 : ℤ) * (2 * π) := by simp
      have e₃ : 1 ≤ 2 * π / π - 1 / 2 := by
        rw [mul_div_cancel_right₀ _ hpi.ne']
        norm_num
      rw [exp_turnAngle_of_one_le e e₃, e₂, drawnPoint_add_int_mul, strandPerm_word, zpow_one,
        Equiv.swap_apply_left, drawnPoint_of_abs_le _ _ (by simp; positivity)]
      norm_num

/-- The two strands are opposite to each other. -/
theorem drawnPoint_one (θ : ℝ) : drawnPoint (word e) 1 θ = 1 - drawnPoint (word e) 0 θ := by
  have h : ∀ k t, strand (word e) (Equiv.swap 0 1 k) t = 1 - strand (word e) k t := fun k t => by
    rw [strand_word, strand_word]
    fin_cases k <;> simp <;> ring
  rw [drawnPoint, drawnPoint, ← h, strandPerm_word]
  congr 1
  rw [← Equiv.Perm.mul_apply, ← zpow_one_add, add_comm, zpow_add_one, Equiv.Perm.mul_apply,
    Equiv.swap_apply_left]

/-- The direction from the second strand to the first. -/
def chord (θ : ℝ) : ℂ :=
  2 * drawnPoint (word e) 0 θ - 1

theorem continuous_chord : Continuous (chord e) := by
  have := (contDiff_drawnPoint (word e) 0).continuous
  unfold chord
  fun_prop

theorem norm_chord (θ : ℝ) : ‖chord e θ‖ = 1 := by
  rw [chord, drawnPoint, strand_word]
  generalize ((strandPerm (word e) ^ ⌊θ / (2 * π)⌋) 0 : Fin 2) = k
  rw [show ∀ a b : ℂ, 2 * (1 / 2 - a / 2 * b) - 1 = -(a * b) from fun a b => by ring, norm_neg,
    norm_mul, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem drawnPoint_add_two_pi (θ : ℝ) :
    drawnPoint (word e) 0 (θ + 2 * π) = drawnPoint (word e) 1 θ := by
  have h := drawnPoint_add_int_mul (word e) 0 θ 1
  rwa [Int.cast_one, one_mul, strandPerm_word, zpow_one, Equiv.swap_apply_left] at h

theorem chord_add_two_pi (θ : ℝ) : chord e (θ + 2 * π) = -chord e θ := by
  rw [chord, drawnPoint_add_two_pi, drawnPoint_one, chord]
  ring

/-- The square of the direction between the strands, mirrored, at an angle. -/
def bend : C(Real.Angle, ℂ) where
  toFun := Function.Periodic.lift (f := fun θ => (starRingEnd ℂ) (chord e θ) ^ 2) (c := 2 * π)
    fun θ => by simp [chord_add_two_pi]
  continuous_toFun :=
    (((Complex.continuous_conj.comp (continuous_chord e)).pow 2)).quotient_liftOn' _

theorem bend_coe (θ : ℝ) : bend e θ = (starRingEnd ℂ) (chord e θ) ^ 2 :=
  rfl

theorem norm_bend (θ : Real.Angle) : ‖bend e θ‖ = 1 := by
  induction θ using Real.Angle.induction_on with
  | _ θ => rw [bend_coe, norm_pow, Complex.norm_conj, norm_chord, one_pow]

/-- The square of the direction between the strands, as a function on the plane across the axis that
vanishes on the axis. -/
def bent : C(ℂ, ℂ) where
  toFun v := min 1 (3 / 2 * ‖v‖) * bend e v.arg
  continuous_toFun := continuous_iff_continuousAt.2 fun v => by
    rcases eq_or_ne v 0 with rfl | hv
    · rw [ContinuousAt, norm_zero, mul_zero, min_eq_right zero_le_one, Complex.ofReal_zero,
        zero_mul]
      refine squeeze_zero_norm (a := fun v => 3 / 2 * ‖v‖) (fun v => ?_) ?_
      · rw [norm_mul, norm_bend, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact min_le_right _ _
      · have : Continuous fun v : ℂ => 3 / 2 * ‖v‖ := by fun_prop
        simpa using this.tendsto 0
    · refine .mul (by fun_prop) ?_
      exact ContinuousAt.comp (f := fun v : ℂ => (v.arg : Real.Angle))
        (bend e).continuous.continuousAt (Complex.continuousAt_arg_coe_angle hv)

theorem bent_mul_exp {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : ℝ) :
    bent e (ρ * Complex.exp (θ * Complex.I)) = min 1 (3 / 2 * ρ) * bend e θ := by
  have hn : ‖(ρ * Complex.exp (θ * Complex.I) : ℂ)‖ = ρ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hρ]
  change _ * bend e _ = _
  rw [hn]
  rcases hρ.eq_or_lt with rfl | h
  · simp
  · rw [Complex.arg_real_mul _ h, ← Circle.coe_exp, ← Real.Angle.toCircle_coe,
      Real.Angle.arg_toCircle]

/-- The complex number `y₀ + i y₁` of a point `y` of the sphere. -/
def plane (q : SphereCobordism.Sphere) : ℂ :=
  ⟨((Manifold.OverHalfSpace.diffeomorph 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞).symm
      q : EuclideanSpace ℝ (Fin 4)) 0,
    ((Manifold.OverHalfSpace.diffeomorph 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞).symm
      q : EuclideanSpace ℝ (Fin 4)) 1⟩

theorem continuous_plane : Continuous plane := by
  have h := (Manifold.OverHalfSpace.diffeomorph 3
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞).symm.continuous
  have h' : ∀ i : Fin 4, Continuous fun q : SphereCobordism.Sphere =>
      ((Manifold.OverHalfSpace.diffeomorph 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        ∞).symm q : EuclideanSpace ℝ (Fin 4)) i := fun i => by fun_prop
  exact Complex.equivRealProdCLM.symm.continuous.comp ((h' 0).prodMk (h' 1))

theorem plane_spaceSphere (p : EuclideanSpace ℝ (Fin 3)) :
    plane (spaceSphere p) = ((‖p‖ ^ 2 + 1)⁻¹ : ℝ) * (⟨2 * p 0, 2 * p 1⟩ : ℂ) := by
  have h : (Manifold.OverHalfSpace.diffeomorph 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      ∞).symm (spaceSphere p) = Knot.stereoInv p := Diffeomorph.symm_apply_apply _ _
  rw [plane, h, Knot.stereoInv_apply]
  apply Complex.ext <;> simp [div_eq_inv_mul, -Complex.ofReal_inv, -Complex.ofReal_add]

/-- The function on the sphere that vanishes on the strands: in the plane of a page, where `ζ` is
the radius with the height as imaginary part, it is the product of the two differences to the
strands, mirrored, with a factor that has no zeros. -/
def field : C(SphereCobordism.Sphere, ℂ) where
  toFun q := (⟨(13 * (roundLoop.coord q).re - 5) / 4, 3 * (roundLoop.coord q).im⟩ : ℂ) ^ 2 -
    1 / 4 * bent e (plane q) *
      (⟨‖plane q‖ + 3 / 2 * (1 - (roundLoop.coord q).re), -(roundLoop.coord q).im⟩ : ℂ) ^ 2
  continuous_toFun := by
    have h₁ := roundLoop.continuous_coord
    have h₂ := continuous_plane
    have h : ∀ {f g : SphereCobordism.Sphere → ℝ}, Continuous f → Continuous g →
        Continuous fun q => (⟨f q, g q⟩ : ℂ) := fun hf hg =>
      Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)
    exact ((h (by fun_prop) (by fun_prop)).pow 2).sub
      ((continuous_const.mul ((bent e).continuous.comp h₂)).mul
        ((h (by fun_prop) (by fun_prop)).pow 2))

theorem factor_ne_zero {z : ℂ} (hz : z.re ≤ 2) {c : ℝ} (hc : 0 < c) :
    2 * (c⁻¹ : ℝ) * (7 / 2 - z) ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast (inv_pos.2 hc).ne')) fun h => ?_
  have := congrArg Complex.re h
  norm_num at this
  linarith

/-- The function over a point of a page. -/
theorem field_spacePoint {z : ℂ} (hz : z.re ≤ 2) (θ : ℝ) :
    field e (spaceSphere (spacePoint 2 z θ)) =
      (2 * (((2 - z.re) ^ 2 + z.im ^ 2 + 1)⁻¹ : ℝ) * (7 / 2 - z)) ^ 2 *
        ((starRingEnd ℂ) (z - 1 / 2) ^ 2 - 1 / 4 *
          (min 1 (3 * (2 - z.re) * ((2 - z.re) ^ 2 + z.im ^ 2 + 1)⁻¹) * bend e θ)) := by
  have hn : ‖spacePoint 2 z θ‖ ^ 2 = (2 - z.re) ^ 2 + z.im ^ 2 := norm_sq_spacePoint z θ
  have hN : (2 - z.re) ^ 2 + z.im ^ 2 + 1 ≠ 0 := by positivity
  set N := (2 - z.re) ^ 2 + z.im ^ 2 + 1 with hN'
  have hr : 0 ≤ 2 * (2 - z.re) * N⁻¹ := by
    have : 0 ≤ 2 - z.re := by linarith
    positivity
  have hv : plane (spaceSphere (spacePoint 2 z θ)) =
      (2 * (2 - z.re) * N⁻¹ : ℝ) * Complex.exp (θ * Complex.I) := by
    rw [plane_spaceSphere, hn, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext <;>
      simp [spacePoint, ClosedBraid.cyl, ClosedBraid.pagePos, -Complex.ofReal_cos,
        -Complex.ofReal_sin, -Complex.ofReal_inv, -Complex.ofReal_mul, -Complex.ofReal_add] <;> ring
  have hc : roundLoop.coord (spaceSphere (spacePoint 2 z θ)) =
      ⟨N⁻¹ * (N - 2), N⁻¹ * (2 * z.im)⟩ := by
    rw [roundLoop.coord_spaceSphere, hn, ← hN', show (2 - z.re) ^ 2 + z.im ^ 2 - 1 = N - 2 by ring]
    apply Complex.ext <;>
      simp [spacePoint_apply_two, -Complex.ofReal_inv, -Complex.ofReal_mul, -Complex.ofReal_add]
  have h₁ : (⟨(13 * (N⁻¹ * (N - 2)) - 5) / 4, 3 * (N⁻¹ * (2 * z.im))⟩ : ℂ) =
      2 * (N⁻¹ : ℝ) * (7 / 2 - z) * -(starRingEnd ℂ) (z - 1 / 2) := by
    apply Complex.ext
    · simp [-Complex.ofReal_inv]
      field_simp
      rw [hN']
      ring
    · simp [-Complex.ofReal_inv]
      ring
  have h₂ : (⟨‖plane (spaceSphere (spacePoint 2 z θ))‖ + 3 / 2 * (1 - N⁻¹ * (N - 2)),
      -(N⁻¹ * (2 * z.im))⟩ : ℂ) = 2 * (N⁻¹ : ℝ) * (7 / 2 - z) := by
    rw [hv, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr]
    apply Complex.ext
    · simp [-Complex.ofReal_inv]
      field_simp
      ring
    · simp [-Complex.ofReal_inv]
      ring
  change _ ^ 2 - 1 / 4 * bent e _ * _ ^ 2 = _
  rw [hc, h₁, h₂, hv, bent_mul_exp _ hr,
    show 3 / 2 * (2 * (2 - z.re) * N⁻¹) = 3 * (2 - z.re) * N⁻¹ by ring]
  ring

/-- **The function near the strands** is the product of the differences to the strands, mirrored,
with a factor that has no zeros. -/
theorem field_of_near {z : ℂ} (hz : ‖z - 1 / 2‖ ^ 2 ≤ 5 / 4) (θ : ℝ) :
    field e (spaceSphere (spacePoint 2 z θ)) =
      (2 * (((2 - z.re) ^ 2 + z.im ^ 2 + 1)⁻¹ : ℝ) * (7 / 2 - z)) ^ 2 * (starRingEnd ℂ)
        ((z - drawnPoint (word e) 0 θ) * (z - drawnPoint (word e) 1 θ)) := by
  rw [Complex.sq_norm, Complex.normSq_apply] at hz
  norm_num at hz
  have h₁ : min 1 (3 * (2 - z.re) * ((2 - z.re) ^ 2 + z.im ^ 2 + 1)⁻¹) = 1 := by
    rw [min_eq_left_iff, ← div_eq_mul_inv, one_le_div (by positivity)]
    nlinarith
  rw [field_spacePoint e (by nlinarith), h₁, bend_coe, drawnPoint_one, chord]
  simp only [map_sub, map_mul, map_one, map_ofNat, map_div₀, Complex.ofReal_one]
  ring

/-- Every point of space lies over a point of a page. -/
theorem exists_spacePoint (p : EuclideanSpace ℝ (Fin 3)) :
    ∃ (z : ℂ) (θ : ℝ), z.re ≤ 2 ∧ spacePoint 2 z θ = p := by
  set v : ℂ := ⟨p 0, p 1⟩
  refine ⟨⟨2 - ‖v‖, -p 2⟩, v.arg, by simp, ?_⟩
  have h₀ := Complex.norm_mul_cos_arg v
  have h₁ := Complex.norm_mul_sin_arg v
  ext i
  fin_cases i <;> simp [spacePoint, ClosedBraid.cyl, ClosedBraid.pagePos, h₀, h₁, v]

/-- High above the page the function avoids the open first quadrant. -/
theorem field_of_high {p : EuclideanSpace ℝ (Fin 3)} (hp : 1 ≤ p 2) :
    (field e (spaceSphere p)).re ≤ 0 ∨ (field e (spaceSphere p)).im ≤ 0 := by
  obtain ⟨z, θ, hz, rfl⟩ := exists_spacePoint p
  rw [spacePoint_apply_two] at hp
  rw [field_spacePoint e hz]
  set N := (2 - z.re) ^ 2 + z.im ^ 2 + 1
  have hN : 0 < N := by positivity
  have hχ₀ : 0 ≤ min 1 (3 * (2 - z.re) * N⁻¹) := by
    have : 0 ≤ 2 - z.re := by linarith
    positivity
  have hχ₁ := min_le_left 1 (3 * (2 - z.re) * N⁻¹)
  generalize min 1 (3 * (2 - z.re) * N⁻¹) = χ at hχ₀ hχ₁
  obtain ⟨r, hr⟩ : ∃ r, r = 2 - z.re := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = -z.im := ⟨_, rfl⟩
  set w : ℂ := 1 / 4 * (χ * bend e θ) * (7 / 2 - z) ^ 2 with hw
  have hw' : ‖w‖ ≤ 1 / 4 * ((r + 3 / 2) ^ 2 + h ^ 2) := by
    have h₁ : ‖7 / 2 - z‖ ^ 2 = (r + 3 / 2) ^ 2 + h ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hr, hh]
      simp
      ring
    rw [hw, norm_mul, norm_mul, norm_mul, norm_bend, norm_pow, h₁, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hχ₀]
    norm_num
    nlinarith [sq_nonneg (r + 3 / 2), sq_nonneg h]
  obtain ⟨m, hm⟩ : ∃ m, m = r ^ 2 + h ^ 2 - 9 / 4 := ⟨_, rfl⟩
  have hf : (2 * (N⁻¹ : ℝ) * (7 / 2 - z)) ^ 2 *
      ((starRingEnd ℂ) (z - 1 / 2) ^ 2 - 1 / 4 * (χ * bend e θ)) =
        ((2 * N⁻¹) ^ 2 : ℝ) * (⟨m ^ 2 - 9 * h ^ 2, -(6 * m * h)⟩ - w) := by
    have h₁ : (⟨m ^ 2 - 9 * h ^ 2, -(6 * m * h)⟩ : ℂ) =
        ((7 / 2 - z) * (starRingEnd ℂ) (z - 1 / 2)) ^ 2 := by
      have h₂ : (7 / 2 - z) * (starRingEnd ℂ) (z - 1 / 2) = ⟨-m, 3 * h⟩ := by
        apply Complex.ext <;> simp [hm, hr, hh] <;> ring
      rw [h₂, sq (⟨-m, 3 * h⟩ : ℂ)]
      apply Complex.ext <;> simp <;> ring
    rw [h₁, hw]
    push_cast
    ring
  have hre := (abs_le.1 (Complex.abs_re_le_norm w)).1
  have him := (abs_le.1 (Complex.abs_im_le_norm w)).1
  have hn : 0 ≤ (2 * N⁻¹) ^ 2 := by positivity
  rw [hf, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.sub_re, Complex.sub_im]
  rw [← hh] at hp
  rcases le_total m (1 / 2) with h' | h'
  · refine .inl (mul_nonpos_of_nonneg_of_nonpos hn ?_)
    change m ^ 2 - 9 * h ^ 2 - w.re ≤ 0
    have h₁ : 0 ≤ (m + 5 / 4) * (1 / 2 - m) :=
      mul_nonneg (by nlinarith) (by linarith)
    nlinarith [sq_nonneg (r - 1)]
  · refine .inr (mul_nonpos_of_nonneg_of_nonpos hn ?_)
    change -(6 * m * h) - w.im ≤ 0
    nlinarith [sq_nonneg (r - 1), mul_nonneg (by linarith : 0 ≤ m) (by linarith : 0 ≤ h - 1)]

/-- One coupon in the first slot, and an arc that returns to it after two turns. -/
theorem isLaidOut : IsLaidOut (word e) (fun (_ : Fin 1) top => [((0 : Fin 1), !top)]) (fun _ => 0)
    (fun _ => 0) fun _ => 2 where
  exists_mem a b := ⟨0, by simp [Subsingleton.elim a 0]⟩
  snd_eq _ _ _ ha := by rw [List.mem_singleton.1 ha]
  length_eq _ := rfl
  length_pos _ := one_pos
  first_add_le _ := one_le_two
  apart c c' h := absurd (Subsingleton.elim c c') h
  slot_eq _ i := by simp
  slot_end _ i := by
    rw [strandPerm_word, sq, Equiv.swap_mul_self]
    simp
  turns_pos _ := two_pos
  slot_ne _ i h₀ h₁ _ := by
    obtain rfl : i = 1 := by omega
    rw [strandPerm_word, pow_one, Equiv.swap_apply_left]
    exact one_ne_zero

/-- **The loop with a kink**: the closure of one crossing on two strands, with one coupon. -/
def graph : RibbonGraph sphereBare.toCobordism :=
  (isLaidOut e).graph (.refl _) (.refl _)

/-- The strand from the first slot belongs to the graph. -/
theorem strand_mem_support (θ : ℝ) :
    spaceSphere (spacePoint 2 (drawnPoint (word e) 0 θ) θ) ∈ (graph e).support := by
  have hpi := Real.pi_pos
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico (by positivity : 0 < 4 * π) θ (-(π / 4))
  have h := drawnPoint_add_int_mul (word e) 0 θ (2 * m)
  have h' := spacePoint_add_int_mul (n := 2) (drawnPoint (word e) 0 θ) θ (2 * m)
  rw [strandPerm_word, zpow_mul, zpow_two, Equiv.swap_mul_self, one_zpow, Equiv.Perm.one_apply] at h
  rw [← h', ← h]
  have hθ : θ + ((2 * m : ℤ) : ℝ) * (2 * π) = θ + m • (4 * π) := by
    rw [zsmul_eq_mul]
    push_cast
    ring
  rw [hθ]
  obtain ⟨q, hq, e'⟩ | ⟨c, -, q, hq, e'⟩ := (isLaidOut e).exists_drawn 0 hm.1
    (by have := hm.2; push_cast; linarith)
  · exact .inr (mem_iUnion.2 ⟨(0 : Fin 1), q, hq, congrArg spaceSphere e'⟩)
  · exact .inl (mem_iUnion.2 ⟨c, q, hq, congrArg spaceSphere e'⟩)

/-- The function vanishes only on the strands. -/
theorem field_ne_zero {q : SphereCobordism.Sphere} (hq : q ∉ (graph e).support) :
    field e q ≠ 0 := by
  set y := (Manifold.OverHalfSpace.diffeomorph 3
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞).symm q with hy
  by_cases h₃ : (y : EuclideanSpace ℝ (Fin 4)) 3 = 1
  · -- at infinity
    have hn := Knot.norm_sq_eq_sum_four (y : EuclideanSpace ℝ (Fin 4))
    rw [norm_eq_of_mem_sphere, h₃] at hn
    have h₀ : (y : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by nlinarith
    have h₁ : (y : EuclideanSpace ℝ (Fin 4)) 1 = 0 := by nlinarith
    have h₂ : (y : EuclideanSpace ℝ (Fin 4)) 2 = 0 := by nlinarith
    have hp : plane q = 0 := Complex.ext h₀ h₁
    have hb : bent e 0 = 0 := by simpa using bent_mul_exp e le_rfl 0
    change (⟨(13 * (y : EuclideanSpace ℝ (Fin 4)) 3 - 5) / 4,
      3 * -(y : EuclideanSpace ℝ (Fin 4)) 2⟩ : ℂ) ^ 2 - 1 / 4 * bent e (plane q) * _ ≠ 0
    rw [hp, hb, mul_zero, zero_mul, sub_zero, h₃]
    refine pow_ne_zero 2 fun h => ?_
    have := congrArg Complex.re h
    norm_num at this
  · obtain ⟨p, hp⟩ : y ∈ range Knot.stereoInv := Knot.range_stereoInv ▸ h₃
    obtain rfl : spaceSphere p = q := by
      rw [spaceSphere, hp, hy, Diffeomorph.apply_symm_apply]
    obtain ⟨z, θ, hz, rfl⟩ := exists_spacePoint p
    have hA := factor_ne_zero hz (c := (2 - z.re) ^ 2 + z.im ^ 2 + 1) (by positivity)
    intro h
    have hz' : ‖z - 1 / 2‖ ^ 2 ≤ 5 / 4 := by
      have h' := h
      rw [field_spacePoint e hz, mul_eq_zero, or_iff_right (pow_ne_zero 2 hA), sub_eq_zero] at h'
      have hn := congrArg norm h'
      have hχ : 0 ≤ min 1 (3 * (2 - z.re) * ((2 - z.re) ^ 2 + z.im ^ 2 + 1)⁻¹) := by
        have : 0 ≤ 2 - z.re := by linarith
        positivity
      rw [norm_pow, Complex.norm_conj, norm_mul, norm_mul, norm_bend, Complex.norm_real,
        Real.norm_of_nonneg hχ] at hn
      have := min_le_left 1 (3 * (2 - z.re) * ((2 - z.re) ^ 2 + z.im ^ 2 + 1)⁻¹)
      norm_num at hn
      linarith
    rw [field_of_near e hz', mul_eq_zero, or_iff_right (pow_ne_zero 2 hA), map_eq_zero, mul_eq_zero,
      sub_eq_zero, sub_eq_zero] at h
    rcases h with rfl | rfl
    · exact hq (strand_mem_support e θ)
    · have h' := spacePoint_add_int_mul (n := 2) (drawnPoint (word e) 1 θ) θ 1
      rw [Int.cast_one, one_mul] at h'
      rw [← h', ← drawnPoint_add_two_pi] at hq
      exact hq (strand_mem_support e _)

/-- The angle of the function on the complement of the graph. -/
def angle : C(↥(graph e).supportᶜ, Real.Angle) where
  toFun w := (field e w.1).arg
  continuous_toFun := continuous_iff_continuousAt.2 fun w =>
    ContinuousAt.comp (f := fun w : ↥(graph e).supportᶜ => field e w.1)
      (Complex.continuousAt_arg_coe_angle (field_ne_zero e w.2))
      ((field e).continuous.comp continuous_subtype_val).continuousAt

/-- The point beside the strand from the first slot at the angle `θ`, in the direction from the
viewer turned clockwise by `ψ`, and stretched and turned by `κ`. -/
def beside (θ ψ : ℝ) (κ : ℂ) : ℂ :=
  drawnPoint (word e) 0 θ - Complex.I * (starRingEnd ℂ) κ * Complex.exp (-(ψ * Complex.I))

/-- The direction from the other strand to this point, divided by that to this strand. -/
def across (θ ψ : ℝ) (κ : ℂ) : ℂ :=
  1 - Complex.I * κ * Complex.exp ((ψ + turn e θ) * Complex.I)

/-- The angle of the function at a point beside a strand, as a number. -/
def besideAngle (θ ψ : ℝ) (κ : ℂ) : ℝ :=
  2 * (7 / 2 - beside e θ ψ κ).arg + κ.arg + (across e θ ψ κ).arg + (ψ - turn e θ) + 3 * π / 2

theorem re_beside_le {θ ψ : ℝ} {κ : ℂ} (hz : ‖beside e θ ψ κ - 1 / 2‖ ^ 2 ≤ 5 / 4) :
    (beside e θ ψ κ).re ≤ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply] at hz
  norm_num at hz
  nlinarith [sq_nonneg ((beside e θ ψ κ).re - 2), sq_nonneg (beside e θ ψ κ).im]

theorem coe_besideAngle {θ ψ : ℝ} {κ : ℂ} (hθ : θ ∈ Icc (-(2 * π)) (2 * π)) (hκ : κ ≠ 0)
    (h : across e θ ψ κ ≠ 0) (hz : ‖beside e θ ψ κ - 1 / 2‖ ^ 2 ≤ 5 / 4) :
    (besideAngle e θ ψ κ : Real.Angle) =
      (field e (spaceSphere (spacePoint 2 (beside e θ ψ κ) θ))).arg := by
  set z := beside e θ ψ κ with hz'
  have hre : z.re ≤ 2 := re_beside_le e hz
  set c := (2 - z.re) ^ 2 + z.im ^ 2 + 1
  have hc : 0 < c := by positivity
  have hA := factor_ne_zero hre hc
  have hp : (starRingEnd ℂ) ((z - drawnPoint (word e) 0 θ) * (z - drawnPoint (word e) 1 θ)) =
      -Complex.I * (κ * (across e θ ψ κ * Complex.exp ((ψ - turn e θ : ℝ) * Complex.I))) := by
    rw [hz', beside, drawnPoint_one, drawnPoint_eq e hθ, across]
    simp only [map_sub, map_mul, map_one, map_ofNat, map_div₀, ← Complex.exp_conj, Complex.conj_I,
      Complex.conj_conj, Complex.conj_ofReal, map_neg]
    have h₁ : Complex.exp ((ψ - turn e θ : ℝ) * Complex.I) =
        Complex.exp (ψ * Complex.I) * Complex.exp (-(turn e θ * Complex.I)) := by
      rw [← Complex.exp_add]
      push_cast
      congr 1
      ring
    have h₂ : Complex.exp ((ψ + turn e θ) * Complex.I) * Complex.exp (-(turn e θ * Complex.I)) =
        Complex.exp (ψ * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [h₁]
    simp only [mul_neg, neg_neg]
    linear_combination -(Complex.I ^ 2 * κ ^ 2 * Complex.exp (ψ * Complex.I)) * h₂
  have hA' : ((2 * (c⁻¹ : ℝ) * (7 / 2 - z)).arg : Real.Angle) = (7 / 2 - z).arg := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.arg_real_mul _ (by positivity)]
  rw [field_of_near e hz, hp, Complex.arg_mul_coe_angle (pow_ne_zero 2 hA)
    (by simp [hκ, h]), sq, Complex.arg_mul_coe_angle hA hA, hA', Complex.arg_mul_coe_angle (by simp)
    (by simp [hκ, h]), Complex.arg_mul_coe_angle hκ (by simp [h]),
    Complex.arg_mul_coe_angle h (Complex.exp_ne_zero _), ← Circle.coe_exp,
    ← Real.Angle.toCircle_coe, Real.Angle.arg_toCircle, Complex.arg_neg_I]
  simp only [← Real.Angle.coe_add]
  refine Real.Angle.angle_eq_iff_two_pi_dvd_sub.2 ⟨1, ?_⟩
  rw [besideAngle, ← hz']
  push_cast
  ring

theorem continuous_turn : Continuous (turn e) := by
  have := (contDiff_turnAngle e).continuous
  unfold turn
  fun_prop

/-- **The angle along a path beside a strand.** -/
theorem rises_of_beside {θ ψ : I → ℝ} {κ : I → ℂ} (hθ : Continuous θ) (hψ : Continuous ψ)
    (hκ : Continuous κ) (hθ' : ∀ s, θ s ∈ Icc (-(2 * π)) (2 * π))
    (hκ' : ∀ s, κ s ∈ Complex.slitPlane)
    (h : ∀ s, across e (θ s) (ψ s) (κ s) ∈ Complex.slitPlane)
    (hz : ∀ s, ‖beside e (θ s) (ψ s) (κ s) - 1 / 2‖ ^ 2 ≤ 5 / 4)
    {v w : ↥(graph e).supportᶜ} {γ : Path v w} (hγ : ∀ s, (γ s).1 =
      spaceSphere (spacePoint 2 (beside e (θ s) (ψ s) (κ s)) (θ s))) :
    Rises (angle e) γ (besideAngle e (θ 0) (ψ 0) (κ 0)) (besideAngle e (θ 1) (ψ 1) (κ 1)) := by
  have h₀ : Continuous fun s => beside e (θ s) (ψ s) (κ s) := by
    have := (contDiff_drawnPoint (word e) 0).continuous
    have := Complex.continuous_conj
    unfold beside
    fun_prop
  have h₁ : Continuous fun s => across e (θ s) (ψ s) (κ s) := by
    have := continuous_turn e
    unfold across
    fun_prop
  have harg : ∀ {f : I → ℂ}, Continuous f → (∀ s, f s ∈ Complex.slitPlane) →
      Continuous fun s => (f s).arg := fun hf hs => continuous_iff_continuousAt.2 fun s =>
    ContinuousAt.comp (f := _) (Complex.continuousAt_arg (hs s)) hf.continuousAt
  have h₂ := harg (f := fun s => 7 / 2 - beside e (θ s) (ψ s) (κ s)) (by fun_prop) fun s => .inl (by
    have := re_beside_le e (hz s)
    norm_num
    linarith)
  have h₃ := harg hκ hκ'
  have h₄ := harg h₁ h
  have h₅ := continuous_turn e
  refine ⟨⟨⟨fun s => besideAngle e (θ s) (ψ s) (κ s), ?_⟩, rfl, rfl⟩, fun s => ?_⟩
  · unfold besideAngle
    fun_prop
  · refine (coe_besideAngle e (hθ' s) (Complex.slitPlane_ne_zero (hκ' s))
      (Complex.slitPlane_ne_zero (h s)) (hz s)).trans ?_
    rw [← hγ]
    rfl

end FurtherTheory.GraphHQFT.kinkedLoop
