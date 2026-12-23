/-
The two crossings of the lower circle and of the circle with the finger.
-/
import Canon.Lemmas.Analysis.SmoothTransitionConcave
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold3.FlatCrossing
import Canon.Lemmas.FurtherProofs.KuperbergExponent.Rotation

/-!
# The crossings of the circle with the finger

The circle with the finger crosses the lower circle at the two walls of the finger, upwards at one
wall and downwards at the other.

## Main results

* `FurtherProofs.KuperbergExponent.isHeegaardDiagram_finger`: the two circles form a Heegaard
  diagram.
* `FurtherProofs.KuperbergExponent.isHeegaardCrossing_finger`: the two crossings.
-/

open Set Filter Metric Module
open scoped Manifold ContDiff Topology Real
open Kuperberg Kuperberg.SphereCircle

noncomputable section

namespace FurtherProofs.KuperbergExponent

/-- The diffeomorphism carries the two handlebodies to themselves. -/
theorem fingerMap_image (P : ℝ → Prop) :
    fingerMap.toHomeomorph '' {p | P (height p)} = {p | P (height p)} := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    show P (height (fingerMap q))
    rwa [height_fingerMap]
  · intro hp
    refine ⟨fingerMap.symm p, ?_, fingerMap.apply_symm_apply p⟩
    show P (height (fingerMap.symm p))
    rwa [← height_fingerMap, fingerMap.apply_symm_apply]

/-- The lower circle and the circle with the finger form a Heegaard diagram. -/
theorem isHeegaardDiagram_finger :
    Manifold3.IsHeegaardDiagram 1 lowerBody upperBody lowerCircle fingerCircle := by
  obtain ⟨h1, h2, h3⟩ := Manifold3.isHeegaardDiagram_iff.1 isHeegaardDiagram
  refine Manifold3.isHeegaardDiagram_iff.2 ⟨h1, h2, ?_⟩
  have h := h3.image fingerMap.toHomeomorph
  rwa [show fingerMap.toHomeomorph '' lowerBody = lowerBody from fingerMap_image (· ≤ 0),
    show fingerMap.toHomeomorph '' upperBody = upperBody from fingerMap_image (0 ≤ ·)] at h

/-- The coordinate along the finger near the crossing of sign `ε`. -/
def wall (ε : ℤˣ) (t : ℝ) : ℝ := (ε : ℤ) * (Real.arctan t / 4 - 3 / 2)

/-- The coordinate along the finger stays near the wall. -/
theorem wall_facts (ε : ℤˣ) (t : ℝ) : wall ε t ∈ Ioo (-2 : ℝ) 2 ∧
    fingerY (wall ε t) = 1 - 2 * Real.smoothTransition (Real.arctan t / 4 + 1 / 2) := by
  have h1 := Real.neg_pi_div_two_lt_arctan t
  have h2 := Real.arctan_lt_pi_div_two t
  have hπ := Real.pi_lt_d2
  rcases Int.units_eq_one_or ε with rfl | rfl
  · have e : wall 1 t = Real.arctan t / 4 - 3 / 2 := by simp [wall]
    rw [e, fingerY, (dip_eq _).1 (by linarith)]
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    congr 3
    ring
  · have e : wall (-1) t = 3 / 2 - Real.arctan t / 4 := by simp [wall]
    rw [e, fingerY, (dip_eq _).2 (by linarith)]
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    congr 3
    ring

/-- The coordinates in the box of the chart at the crossing of sign `ε`. -/
def wallChart (ε : ℤˣ) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[fingerX (wall ε (v 1)) + Real.arctan (v 0) / 4, fingerY (wall ε (v 1)), Real.arctan (v 2) / 4]

/-- The chart stays in the box. -/
theorem wallChart_mem (ε : ℤˣ) (v : EuclideanSpace ℝ (Fin 3)) : wallChart ε v ∈ boxDomain := by
  have hπ := Real.pi_lt_d2
  obtain ⟨h1, -⟩ := wall_facts ε (v 1)
  obtain ⟨h2, h3⟩ := finger_mem (x := wall ε (v 1)) ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have a0 := Real.neg_pi_div_two_lt_arctan (v 0)
  have b0 := Real.arctan_lt_pi_div_two (v 0)
  have a2 := Real.neg_pi_div_two_lt_arctan (v 2)
  have b2 := Real.arctan_lt_pi_div_two (v 2)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [wallChart, PiLp.toLp_apply, Matrix.cons_val]
  · linarith [h2.1]
  · linarith [h2.2]
  · linarith [h3.1]
  · linarith [h3.2]
  · linarith
  · linarith

/-- The chart is injective. -/
theorem injective_wallChart (ε : ℤˣ) : Function.Injective (wallChart ε) := by
  intro v w h
  have hπ := Real.pi_lt_d2
  have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 0) h
  have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 1) h
  have h2 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 2) h
  simp only [wallChart, PiLp.toLp_apply, Matrix.cons_val] at h0 h1 h2
  rw [(wall_facts ε _).2, (wall_facts ε _).2] at h1
  have hlt : ∀ a b : ℝ, Real.arctan a < Real.arctan b →
      Real.smoothTransition (Real.arctan a / 4 + 1 / 2) <
        Real.smoothTransition (Real.arctan b / 4 + 1 / 2) := fun a b hab =>
    Real.smoothTransition_lt_of_lt (by linarith [Real.neg_pi_div_two_lt_arctan a])
      (by linarith [Real.arctan_lt_pi_div_two b]) (by linarith)
  have e1 : v 1 = w 1 := by
    refine Real.arctan_injective ?_
    rcases lt_trichotomy (Real.arctan (v 1)) (Real.arctan (w 1)) with hl | he | hl
    · linarith [hlt _ _ hl]
    · exact he
    · linarith [hlt _ _ hl]
  have e0 : v 0 = w 0 := Real.arctan_injective (by rw [e1] at h0; linarith)
  have e2 : v 2 = w 2 := Real.arctan_injective (by linarith)
  ext i
  fin_cases i
  exacts [e0, e1, e2]

/-- The chart is smooth. -/
theorem contDiff_wallChart (ε : ℤˣ) : ContDiff ℝ ∞ (wallChart ε) := by
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => v i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have ha : ContDiff ℝ ∞ fun t : ℝ => Real.arctan t / 4 := Real.contDiff_arctan.div_const 4
  have hw : ContDiff ℝ ∞ (wall ε) := contDiff_const.mul (ha.sub contDiff_const)
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact (contDiff_finger.1.comp (hw.comp (hp 1))).add (ha.comp (hp 0))
  · exact contDiff_finger.2.comp (hw.comp (hp 1))
  · exact ha.comp (hp 2)

/-- The chart reverses the orientation. -/
theorem det_fderiv_wallChart (ε : ℤˣ) (v : EuclideanSpace ℝ (Fin 3)) :
    (fderiv ℝ (wallChart ε) v).det < 0 := by
  have hπ := Real.pi_lt_d2
  have hq : ∀ i : Fin 3, HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => v i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) v := fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have ha : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.arctan t / 4) (1 / (1 + t ^ 2) / 4) t := fun t =>
    (Real.hasDerivAt_arctan t).div_const 4
  obtain ⟨b, hb⟩ : ∃ b, HasDerivAt (fun t => fingerX (wall ε t)) b (v 1) :=
    ⟨_, (contDiff_finger.1.differentiable (by simp) _).hasDerivAt.comp (v 1)
      (((ha (v 1)).sub_const (3 / 2)).const_mul ((ε : ℤ) : ℝ))⟩
  have hc : HasDerivAt (fun t => fingerY (wall ε t))
      (-(2 * (deriv Real.smoothTransition (Real.arctan (v 1) / 4 + 1 / 2) *
        (1 / (1 + v 1 ^ 2) / 4)))) (v 1) := by
    rw [show (fun t => fingerY (wall ε t)) = fun t => 1 - 2 *
      Real.smoothTransition (Real.arctan t / 4 + 1 / 2) from funext fun t => (wall_facts ε t).2]
    exact (((Real.hasDerivAt_smoothTransition _).comp (v 1)
      ((ha (v 1)).add_const (1 / 2))).const_mul 2).const_sub 1
  set c := -(2 * (deriv Real.smoothTransition (Real.arctan (v 1) / 4 + 1 / 2) *
        (1 / (1 + v 1 ^ 2) / 4))) with hcdef
  have hc0 : c < 0 := by
    have := Real.smoothTransition.deriv_pos_of_mem_Ioo (x := Real.arctan (v 1) / 4 + 1 / 2)
      (by linarith [Real.neg_pi_div_two_lt_arctan (v 1)])
      (by linarith [Real.arctan_lt_pi_div_two (v 1)])
    rw [hcdef, neg_lt_zero]
    positivity
  have h3 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => (![fingerX (wall ε (v 1)) +
      Real.arctan (v 0) / 4, fingerY (wall ε (v 1)), Real.arctan (v 2) / 4] : Fin 3 → ℝ))
      (ContinuousLinearMap.pi ![b • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) +
        (1 / (1 + v 0 ^ 2) / 4) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3),
        c • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3),
        (1 / (1 + v 2 ^ 2) / 4) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)]) v := by
    refine hasFDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact (hb.comp_hasFDerivAt v (hq 1)).add ((ha (v 0)).comp_hasFDerivAt v (hq 0))
    · exact HasDerivAt.comp_hasFDerivAt (h₂ := fun t => fingerY (wall ε t)) v hc (hq 1)
    · exact (ha (v 2)).comp_hasFDerivAt v (hq 2)
  have h4 : HasFDerivAt (wallChart ε) _ v := (PiLp.hasFDerivAt_toLp 2 _).comp v h3
  have e : (fderiv ℝ (wallChart ε) v : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      Matrix.toLpLin 2 2 !![1 / (1 + v 0 ^ 2) / 4, b, 0; 0, c, 0; 0, 0, 1 / (1 + v 2 ^ 2) / 4] := by
    refine LinearMap.ext fun w => ?_
    rw [h4.fderiv]
    ext i
    fin_cases i <;> simp [Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]
    ring
  rw [ContinuousLinearMap.det, e, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin,
    Matrix.det_fin_three]
  have h0 : 0 < 1 / (1 + v 0 ^ 2) / 4 := by positivity
  have h2 : 0 < 1 / (1 + v 2 ^ 2) / 4 := by positivity
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  nlinarith [mul_pos (mul_pos h0 h2) (neg_pos.2 hc0)]

/-- The coordinates of the crossings. -/
theorem wall_zero (ε : ℤˣ) : wall ε 0 = -((ε : ℤ) * (3 / 2)) ∧ fingerX (wall ε 0) = wall ε 0 ∧
    fingerY (wall ε 0) = 0 := by
  obtain ⟨h1, h2, -⟩ := finger_crossing
  have e : wall ε 0 = -((ε : ℤ) * (3 / 2)) := by
    rw [wall, Real.arctan_zero]
    ring
  refine ⟨e, ?_⟩
  rw [e, fingerY_eq_zero_iff]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simpa using h1
  · simpa using h2

/-- The two crossings of the lower circle and of the circle with the finger. -/
theorem isHeegaardCrossing_finger (ε : ℤˣ) : Manifold3.IsHeegaardCrossing orientation lowerBody
    upperBody (lowerCircle 0) (fingerCircle 0) (Circle.exp (π / 3 + boxUnit * wall ε 0))
    (Circle.exp (4 * π / 3 + boxUnit * wall ε 0)) ε := by
  have h := isHeegaardDiagram_finger
  obtain ⟨hu, hu', -⟩ := boxUnit_facts
  have hπ := Real.pi_gt_three
  have hπ' := Real.pi_lt_d2
  obtain ⟨-, hX, hY⟩ := wall_zero ε
  have harc : ∀ x, 0 ≤ x * Real.arctan x := by
    intro x
    rcases le_total 0 x with hx | hx
    · exact mul_nonneg hx (Real.arctan_nonneg.2 hx)
    · exact mul_nonneg_of_nonpos_of_nonpos hx (Real.arctan_le_zero.2 hx)
  have hθ : ∀ x, |boxUnit * (Real.arctan x / 4)| < π := by
    intro x
    have h1 := Real.neg_pi_div_two_lt_arctan x
    have h2 := Real.arctan_lt_pi_div_two x
    rw [abs_lt]
    constructor <;> nlinarith
  have hlow : ∀ x : ℝ, box (wallChart ε !₂[x, 0, 0]) =
      lowerCircle 0 (Circle.exp (π / 3 + boxUnit * wall ε 0) *
        Circle.exp (boxUnit * (Real.arctan x / 4))) := by
    intro x
    rw [← Circle.exp_add, add_assoc, ← mul_add, (circles_exp _).1]
    simp [wallChart, hX, hY]
  have hupp : ∀ y : ℝ, box (wallChart ε !₂[0, y, 0]) =
      fingerCircle 0 (Circle.exp (4 * π / 3 + boxUnit * wall ε 0) *
        Circle.exp ((ε : ℤ) * (boxUnit * (Real.arctan y / 4)))) := by
    intro y
    have e : 4 * π / 3 + boxUnit * wall ε 0 + (ε : ℤ) * (boxUnit * (Real.arctan y / 4)) =
        4 * π / 3 + boxUnit * wall ε y := by
      rw [wall, wall, Real.arctan_zero]
      ring
    have hw := (wall_facts ε y).1
    rw [← Circle.exp_add, e, fingerCircle_exp ⟨by linarith [hw.1], by linarith [hw.2]⟩]
    simp [wallChart]
  have hzero : (0 : EuclideanSpace ℝ (Fin 3)) = !₂[0, 0, 0] := by
    ext i
    fin_cases i <;> rfl
  refine ⟨⟨inferInstance, 1, h.isHeegaardSplitting⟩, h.lower_isEmbedding 0, h.upper_isEmbedding 0,
    h.lower_subset 0, h.upper_subset 0, box ∘ wallChart ε, fun v => ?_, ?_, fun v => ?_, ?_, ?_,
    fun v => ?_, fun v => ?_, fun x => ⟨boxUnit * (Real.arctan x / 4), hθ x, ?_, hlow x⟩,
    fun y => ⟨(ε : ℤ) * (boxUnit * (Real.arctan y / 4)), ?_, ?_, hupp y⟩⟩
  · exact ContMDiffAt.comp (g := proj) v (contMDiffAt_proj (boxLift_ne_zero _))
      (contDiff_boxLift.comp (contDiff_wallChart ε)).contMDiff.contMDiffAt
  · exact fun v w e => injective_wallChart ε (injOn_box (wallChart_mem ε v) (wallChart_mem ε w) e)
  · have hb := (hasFDerivAt_boxLift (wallChart ε v)).1
    have hw := (contDiff_wallChart ε).differentiable (by simp) v
    have hd : 0 < (fderiv ℝ (boxLift ∘ wallChart ε) v).det := by
      rw [fderiv_comp v hb hw]
      refine lt_of_lt_of_eq (mul_pos_of_neg_of_neg (det_fderiv_boxLift (wallChart ε v))
        (det_fderiv_wallChart ε v)) ?_
      exact (LinearMap.det_comp _ _).symm
    have hp : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
        (boxLift ∘ wallChart ε) v :=
      Manifold.Orientation.euclidean_preservesAt_iff_det_pos.2
        (lt_of_lt_of_eq hd (Manifold.Orientation.basisFun_det_apply_single
          (fderiv ℝ (boxLift ∘ wallChart ε) v).toLinearMap).symm)
    exact Manifold.Orientation.PreservesAt.comp (g := proj) (preservesAt_proj (boxLift_ne_zero _))
      hp (mdifferentiableAt_proj (boxLift_ne_zero _)) (hb.comp v hw).mdifferentiableAt
  · rw [hzero]
    simpa using hlow 0
  · rw [hzero]
    simpa using hupp 0
  · show height (box _) ≤ 0 ↔ _
    rw [height_box, ← not_lt, mul_pos_iff_of_pos_left (by positivity), not_lt]
    show Real.arctan (v 2) / 4 ≤ 0 ↔ _
    rw [← Real.arctan_le_zero (x := v 2)]
    constructor <;> intro h <;> linarith
  · show 0 ≤ height (box _) ↔ _
    rw [height_box, mul_nonneg_iff_of_pos_left (by positivity)]
    show 0 ≤ Real.arctan (v 2) / 4 ↔ _
    rw [← Real.arctan_nonneg (x := v 2)]
    constructor <;> intro h <;> linarith
  · nlinarith [harc x]
  · rw [abs_mul]
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simpa using hθ y
  · rcases Int.units_eq_one_or ε with rfl | rfl <;> simp <;> nlinarith [harc y]

/-- At the crossings the finger runs down or up. -/
theorem deriv_finger_wall (ε : ℤˣ) :
    deriv fingerX (wall ε 0) = 0 ∧ deriv fingerY (wall ε 0) = -(4 * (ε : ℤ)) := by
  obtain ⟨-, -, h1, h2, h3, h4⟩ := finger_crossing
  rw [(hasDerivAt_fingerX _).deriv, (wall_zero ε).1]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · have e : (-(((1 : ℤˣ) : ℤ) * (3 / 2)) : ℝ) = -(3 / 2) := by simp
    rw [e]
    exact ⟨h3, by rw [((hasDerivAt_fingerY _).1 (by norm_num)).deriv, h1]; simp⟩
  · have e : (-(((-1 : ℤˣ) : ℤ) * (3 / 2)) : ℝ) = 3 / 2 := by simp
    rw [e]
    exact ⟨h4, by rw [((hasDerivAt_fingerY _).2 (by norm_num)).deriv, h2]; simp⟩

/-- The places of the crossings on the two circles. -/
theorem wall_angle_mem (ε : ℤˣ) : π / 3 + boxUnit * wall ε 0 ∈ Ioo 0 (π / 2) ∧
    4 * π / 3 + boxUnit * wall ε 0 ∈ Icc (4 * π / 3 - 2 * boxUnit) (4 * π / 3 + 2 * boxUnit) := by
  obtain ⟨hu, hu', -⟩ := boxUnit_facts
  have hπ := Real.pi_gt_three
  obtain ⟨h1, h2⟩ := (wall_facts ε 0).1
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

/-- The common points of the two circles. -/
theorem fingerCircle_wall (ε : ℤˣ) : fingerCircle 0 (Circle.exp (4 * π / 3 + boxUnit * wall ε 0)) =
    lowerCircle 0 (Circle.exp (π / 3 + boxUnit * wall ε 0)) := by
  obtain ⟨-, eX, eY⟩ := wall_zero ε
  have hw := (wall_facts ε 0).1
  rw [fingerCircle_exp ⟨by linarith [hw.1], by linarith [hw.2]⟩, eX, eY, (circles_exp _).1]

/-- The velocity of the lower circle at a point of the box, in the frame. -/
theorem frameVelocity_lowerCircle (x : ℝ) :
    frameVelocity frame (lowerCircle 0) (π / 3 + boxUnit * x) =
      (turn (lowerCircle 0 (Circle.exp (π / 3 + boxUnit * x)))).symm
        (polar (π / 3 + boxUnit * x) 1 0) := by
  have hu := boxUnit_facts.1.ne'
  have hX : HasDerivAt (fun t => (t - π / 3) / boxUnit) (1 / boxUnit) (π / 3 + boxUnit * x) :=
    ((hasDerivAt_id _).sub_const (π / 3)).div_const boxUnit
  rw [frameVelocity_box hX (hasDerivAt_const _ (0 : ℝ))]
  · congr 2 <;> field_simp <;> ring
  · refine Eventually.of_forall fun t => ?_
    show lowerCircle 0 (Circle.exp t) = box !₂[(t - π / 3) / boxUnit, 0, 0]
    rw [← (circles_exp _).1, mul_div_cancel₀ _ hu, add_sub_cancel]

/-- The numbers of the two crossings: the circles are perpendicular there, and the exponent of the
antipode is `-3` at the first and `-2` at the second one. -/
theorem isCrossingCount_finger {ε : ℤˣ} {n : ℤ} (hn : 2 * n + ε + 5 = 0) :
    inner ℝ (frameVelocity frame (lowerCircle 0) (π / 3 + boxUnit * wall ε 0))
        (frameVelocity frame (fingerCircle 0) (4 * π / 3 + boxUnit * wall ε 0)) = 0 ∧
      IsCrossingCount (-rotAngle (π / 3 + boxUnit * wall ε 0))
        (fingerRotation (4 * π / 3 + boxUnit * wall ε 0)) (lowerTwist (π / 3 + boxUnit * wall ε 0))
        (3 / 4) (fingerTwisting (4 * π / 3 + boxUnit * wall ε 0)) (1 / 4) n 0 := by
  obtain ⟨hu, hu', -⟩ := boxUnit_facts
  have hπ := Real.pi_gt_three
  obtain ⟨-, eX, eY⟩ := wall_zero ε
  obtain ⟨dX, dY⟩ := deriv_finger_wall ε
  obtain ⟨hs, hI⟩ := wall_angle_mem ε
  have hw := (wall_facts ε 0).1
  set x := wall ε 0 with hx
  set s := π / 3 + boxUnit * x with hsdef
  set u := 4 * π / 3 + boxUnit * x with hudef
  have hpar : fingerParam u = x := by
    rw [fingerParam, hudef]
    field_simp
    ring
  have hu3 : u ∈ Ioo (4 * π / 3 - 3 * boxUnit) (4 * π / 3 + 3 * boxUnit) :=
    ⟨by linarith [hI.1], by linarith [hI.2]⟩
  have hp : fingerCircle 0 (Circle.exp u) = lowerCircle 0 (Circle.exp s) := fingerCircle_wall ε
  have v1 : frameVelocity frame (lowerCircle 0) s = _ := frameVelocity_lowerCircle x
  have v2 := frameVelocity_finger hu3
  rw [hpar, dX, dY, eX, hp] at v2
  have hz : height (lowerCircle 0 (Circle.exp s)) = 0 := hp ▸ height_fingerCircle _
  obtain ⟨p1, p2, -⟩ := pairs_surface hz (w := polar s 1 0) rfl
  obtain ⟨q1, q2, -⟩ := pairs_surface hz (w := polar s 0 (-(4 * (ε : ℤ)))) rfl
  have hl := (isCircleRotation_circles.1.2.2.2.1 s ⟨hs.1, by linarith [hs.2]⟩).1
  have hf := (isCircleRotation_finger.2.2.2.1 u ⟨by linarith [hI.1], by linarith [hI.2]⟩).1
  rw [v1, p1, p2] at hl
  rw [v2, hp, q1, q2] at hf
  have r1 := (arg_turns_range (rotPair (-1) s)).2.2.1 (mul_pos
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], hs.2⟩)
    (Real.sin_pos_of_pos_of_lt_pi hs.1 (by linarith [hs.2])))
  have r2 := abs_arg_turns_lt (fingerPairs_mem hu3).1
  have r3 := abs_arg_turns_lt (twistPair_lower.1 ⟨hs.1, hs.2.le⟩)
  have r4 := abs_arg_turns_lt (Or.inl (fingerPairs_mem hu3).2)
  have eϑ : fingerRotation u = 1 + (fingerRot u).arg / (2 * π) := if_pos hI
  have eψ : fingerTwisting u = 1 / 2 + (-fingerTwist u).arg / (2 * π) := if_pos hI
  have eρ : rotAngle s = (rotPair (-1) s).arg / (2 * π) := by
    rw [rotAngle, if_pos (by linarith [hs.2]), if_pos hs.2.le]
  have eL : lowerTwist s = 1 / 2 + (-twistPair 1 s).arg / (2 * π) := by
    rw [lowerTwist, if_pos (by linarith [hs.2]), if_pos hs.2.le]
  rw [← eρ] at r1
  rw [abs_lt] at r1 r2 r3 r4
  have hfloor : ∀ a : ℝ, 0 < a → a < 1 → ⌊-a⌋ = -1 := fun a h0 h1 => by
    rw [Int.floor_eq_iff]
    constructor <;> push_cast <;> linarith
  refine ⟨?_, ?_, fun z hz => ?_, ?_⟩
  · rw [v1, v2, ← inner_turn (lowerCircle 0 (Circle.exp s)), LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
    simp [polar, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  · generalize combing (lowerCircle 0 (Circle.exp s)) = m at hl hf
    rcases Int.units_eq_one_or ε with rfl | rfl
    · have h := (hl.quarter.smul (show (0 : ℝ) < 4 by norm_num)).add_one
      have e := hf.unique (b := 1 + (-rotAngle s + 1 / 4)) (by
        convert h using 1 <;> simp [polar] <;> ring) (by linarith [r2.2, r1.2])
        (by linarith [r2.1, r1.1])
      have hn' : (n : ℝ) = -3 := by exact_mod_cast show n = -3 by simp at hn; omega
      rw [e, hn']
      ring
    · have h := hl.quarter.quarter.quarter.smul (show (0 : ℝ) < 4 by norm_num)
      have e := hf.unique (b := -rotAngle s + 1 / 4 + 1 / 4 + 1 / 4) (by
        convert h using 1 <;> simp [polar] <;> ring) (by linarith [r2.2, r1.2])
        (by linarith [r2.1, r1.1])
      have hn' : (n : ℝ) = -2 := by exact_mod_cast show n = -2 by simp at hn; omega
      rw [e, hn']
      ring
  · have h0 : (0 : ℝ) < z := by rw [← hz]; linarith [r3.1]
    have h1 : (z : ℝ) < 1 := by rw [← hz]; linarith [r3.2]
    have h0' : 0 < z := by exact_mod_cast h0
    have h1' : z < 1 := by exact_mod_cast h1
    omega
  · rw [hfloor (lowerTwist s) (by linarith [r3.1]) (by linarith [r3.2]),
      hfloor (fingerTwisting u) (by linarith [r4.1]) (by linarith [r4.2]),
      hfloor (3 / 4) (by norm_num) (by norm_num), hfloor (1 / 4) (by norm_num) (by norm_num)]
    rfl

/-- The two circles meet at the two crossings only. -/
theorem exists_wall_of_eq {z w : Circle} (h : lowerCircle 0 z = fingerCircle 0 w) :
    ∃ ε : ℤˣ, lowerCircle 0 (Circle.exp (π / 3 + boxUnit * wall ε 0)) = lowerCircle 0 z := by
  obtain ⟨hu, hu', -⟩ := boxUnit_facts
  obtain ⟨τ, hτ, hw⟩ := Circle.periodic_exp.exists_mem_Ico₀ Real.two_pi_pos (w : ℂ).arg
  rw [Circle.exp_arg] at hw
  subst hw
  by_cases hI : τ ∈ Icc (4 * π / 3 - 2 * boxUnit) (4 * π / 3 + 2 * boxUnit)
  · obtain ⟨hx, e⟩ := fingerParam_spec (τ := τ) ⟨by linarith [hI.1], by linarith [hI.2]⟩
    obtain ⟨m1, m2⟩ := (finger_mem (Ioo_subset_Icc_self hx)).2
    set x := fingerParam τ
    have hn : ‖boxLift !₂[fingerX x, fingerY x, 0]‖ = 7 * Real.exp (boxUnit * fingerY x) := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), norm_boxLift_sq]
      simp
    have h7 : ‖(7 : ℝ) • equator 1 z‖ = 7 := by
      rw [norm_smul, norm_equator (by norm_num)]
      norm_num
    have r1 : Real.exp (-1) ≤ Real.exp (boxUnit * fingerY x) := Real.exp_le_exp.2 (by nlinarith)
    have r2 : Real.exp (boxUnit * fingerY x) ≤ Real.exp 1 := Real.exp_le_exp.2 (by nlinarith)
    have r3 := Real.exp_one_lt_d9
    have r4 : 1 / 3 < Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_strictAnti₀ (Real.exp_pos 1) (by linarith)
    have e7 := congrArg norm (eq_of_proj_eq (norm_pos_iff.1 (by rw [h7]; norm_num))
      (boxLift_ne_zero _) (h.trans e) (by rw [hn, h7]; linarith) (by rw [hn, h7]; linarith))
    rw [hn, h7] at e7
    have hY : fingerY x = 0 := by
      have : Real.exp (boxUnit * fingerY x) = 1 := by linarith
      rw [Real.exp_eq_one_iff] at this
      exact (mul_eq_zero.1 this).resolve_left hu.ne'
    obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, wall ε 0 = x := by
      rcases fingerY_eq_zero_iff.1 hY with hx' | hx'
      · exact ⟨1, by rw [(wall_zero 1).1, hx']; simp⟩
      · exact ⟨-1, by rw [(wall_zero (-1)).1, hx']; simp⟩
    obtain ⟨-, eX, eY⟩ := wall_zero ε
    refine ⟨ε, ?_⟩
    rw [h, e, ← hε, eX, eY, (circles_exp _).1]
  · rw [fingerCircle_eq (Ico_subset_Icc_self hτ) hI] at h
    exact absurd h (lowerCircle_ne_upperCircle 0 0 z _)

/-- On the surface the height is regular. -/
theorem exists_frameGradient_ne_zero {p : Space} (hp : height p = 0) :
    ∃ i, frameGradient frame height p i ≠ 0 := by
  by_contra hall
  simp only [not_exists, not_not] at hall
  have hl : lift p 2 = 0 := by
    show radius p * (p.1 : EuclideanSpace ℝ (Fin 3)) 2 = 0
    rw [show (p.1 : EuclideanSpace ℝ (Fin 3)) 2 = 0 from hp, mul_zero]
  have h := sum_frameGradient_sq (lift_ne_zero p) hl
  rw [proj_lift] at h
  simp [hall] at h

/-- **The numbers of the diagram with the finger.** -/
theorem isFramedHeegaardCode_finger :
    IsFramedHeegaardCode orientation frame lowerBody upperBody lowerCircle fingerCircle
      (fun _ => (-(1 / 2), [(0 : Fin 2), 1])) (fun _ => (1 / 2, [0, 1])) ![-3, -2] 0 := by
  have hπ := Real.pi_gt_three
  obtain ⟨hu, hu', -⟩ := boxUnit_facts
  obtain ⟨bl, bl0⟩ := isBaseChart_base (R := 7) (ρ := 1) (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨bu, bu0⟩ := isBaseChart_base (R := 8) (ρ := -1) (Or.inr ⟨rfl, rfl⟩)
  have e1 : fingerCircle 0 1 = upperCircle 0 1 := by
    have h := fingerCircle_eq (τ := 0) ⟨le_rfl, by positivity⟩ fun h => by linarith [h.1]
    rwa [Circle.exp_zero] at h
  set ε : Fin 2 → ℤˣ := ![1, -1] with hε
  have hw0 : wall (ε 0) 0 = -(3 / 2) := by simp [hε, (wall_zero 1).1]
  have hw1 : wall (ε 1) 0 = 3 / 2 := by simp [hε, (wall_zero (-1)).1]
  refine ⟨isFraming_frame, isHeegaardDiagram_finger, height, contMDiff_height, rfl, rfl,
    fun p hp => exists_frameGradient_ne_zero hp,
    fun _ τ => -rotAngle τ, fun _ => lowerTwist, fun _ => fingerRotation, fun _ => fingerTwisting,
    fun _ => 3 / 4, fun _ => 1 / 4, fun i => ?_, fun j => ?_,
    ⟨ε, 0, 0, fun x => π / 3 + boxUnit * wall (ε x) 0, fun x => 4 * π / 3 + boxUnit * wall (ε x) 0,
      fun x => ?_, fun x y h => ?_, fun i j z w h => ?_, fun i => ⟨?_, fun x => ?_⟩,
      fun j => ⟨?_, fun x => ?_⟩⟩,
    indexChart, isIndexTwoChart_indexChart, fun v hv i z => ⟨(indexChart_ne_circle hv.2 i z).1, ?_⟩,
    fun p hp hz => ?_⟩
  · rw [Subsingleton.elim i 0]
    exact ⟨isCircleRotation_circles.1, ⟨-1, by norm_num⟩, _, bl, bl0⟩
  · rw [Subsingleton.elim j 0]
    exact ⟨isCircleRotation_finger, ⟨0, by norm_num⟩, _, bu, bu0.trans e1.symm⟩
  · obtain ⟨hs, hI⟩ := wall_angle_mem (ε x)
    refine ⟨⟨_, ⟨⟨hs.1, by linarith [hs.2]⟩, rfl⟩, ⟨by linarith [hI.1], by linarith [hI.2]⟩,
      fingerCircle_wall _⟩, isHeegaardCrossing_finger _, isCrossingCount_finger ?_⟩
    fin_cases x <;> rfl
  · have hm : ∀ x, (!₂[wall (ε x) 0, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ boxDomain := fun x => by
      obtain ⟨w1, w2⟩ := (wall_facts (ε x) 0).1
      refine ⟨⟨?_, ?_⟩, ⟨by simp, by simp⟩, by simp, by simp⟩
      · show -4 < wall (ε x) 0
        linarith
      · show wall (ε x) 0 < 4
        linarith
    have h' : wall (ε x) 0 = wall (ε y) 0 := by
      have h0 : lowerCircle 0 (Circle.exp (π / 3 + boxUnit * wall (ε x) 0)) =
        lowerCircle 0 (Circle.exp (π / 3 + boxUnit * wall (ε y) 0)) := h
      rw [(circles_exp _).1, (circles_exp _).1] at h0
      exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) (injOn_box (hm x) (hm y) h0)
    fin_cases x <;> fin_cases y
    · rfl
    · have h' : wall (ε 0) 0 = wall (ε 1) 0 := h'
      rw [hw0, hw1] at h'
      norm_num at h'
    · have h' : wall (ε 1) 0 = wall (ε 0) 0 := h'
      rw [hw0, hw1] at h'
      norm_num at h'
    · rfl
  · rw [Subsingleton.elim i 0, Subsingleton.elim j 0] at h
    obtain ⟨σ, hσ⟩ := exists_wall_of_eq h
    rw [Subsingleton.elim i 0]
    rcases Int.units_eq_one_or σ with rfl | rfl
    · exact ⟨0, hσ⟩
    · exact ⟨1, hσ⟩
  · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, hw0, hw1]
    exact ⟨by linarith, by simp⟩
  · exact ⟨fun _ => Subsingleton.elim _ _, fun _ => by fin_cases x <;> simp⟩
  · simp only [List.pairwise_cons, List.mem_singleton, forall_eq, hw0, hw1]
    exact ⟨by linarith, by simp⟩
  · exact ⟨fun _ => Subsingleton.elim _ _, fun _ => by fin_cases x <;> simp⟩
  · intro h
    rw [← fingerMap_indexChart hv.2] at h
    exact (indexChart_ne_circle hv.2 i z).2 (fingerMap.injective h)
  · rcases eq_of_isCombingZero hp hz with e | e | ⟨σ, hσ, e⟩
    · exact Or.inl ⟨0, e⟩
    · exact Or.inr (Or.inl ⟨0, e.trans e1.symm⟩)
    · have hn : ‖(!₂[0, σ / 2, 0] : EuclideanSpace ℝ (Fin 3))‖ ≤ 1 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
        rcases hσ with rfl | rfl <;> simp <;> norm_num
      refine Or.inr (Or.inr ⟨!₂[0, σ / 2, 0], ⟨rfl, hn⟩, ?_⟩)
      rw [indexChart, boxChart_eq hn, e]
      congr 1
      ext i
      fin_cases i <;> simp [indexLin_apply, centre]
      all_goals ring

end FurtherProofs.KuperbergExponent
