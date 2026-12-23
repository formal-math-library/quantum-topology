/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.AngleLoop
import Canon.Lemmas.FurtherTheory.GraphHQFT.RoundLoop

/-!
# Two concentric loops in the sphere

The complement of two concentric loops through one coupon in the 3-sphere has an angle around each
of the two circles.

## Main definitions

* `FurtherTheory.GraphHQFT.concentricLoops`: the loops through one coupon.
* `FurtherTheory.GraphHQFT.concentricLoops.angle`: the angle around one of them.

## Main results

* `FurtherTheory.GraphHQFT.concentricLoops.rises_meridian`: it rises by a full turn along the
  meridian of this loop.
* `FurtherTheory.GraphHQFT.concentricLoops.rises_outer`: the angle around the inner loop returns
  along the meridian of the outer loop.
-/

open Set Complex FieldTheoryResults.SurgeryHQFT DefectTQFT
open RibbonGraphB (level)
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- The loops of radius `3 / 2` and `1` about the axis of space in the 3-sphere, through one
coupon.  To the right is inwards. -/
def concentricLoops : RibbonGraph sphereBare.toCobordism where
  arcs := 2
  coupons := 1
  legs _ top := [(0, !top), (1, !top)]
  arc r := turnBox (25 / 16 - (r : ℕ) / 2) (1 / 8) (7 * Real.pi / 4) (3 * Real.pi / 2)
  coupon _ := turnBox (27 / 16) (7 / 8) (Real.pi / 4) (Real.pi / 2)
  isThick_arc r := by
    rw [show {e | ∀ (c : Fin 1) (top : Bool), (r, e) ∉ [((0 : Fin 2), !top), (1, !top)]} = ∅ from
      eq_empty_of_forall_notMem fun e he => he 0 (!e) (by fin_cases r <;> simp)]
    exact .of_isBoxEmbedding <| isBoxEmbedding_turnBox (by norm_num)
      (by fin_cases r <;> norm_num) (by positivity) (by linarith [Real.pi_pos])
  isThick_coupon _ := .of_isBoxEmbedding <| isBoxEmbedding_turnBox (by norm_num) (by norm_num)
    (by positivity) (by linarith [Real.pi_pos])
  arc_eq_coupon c top i := by
    refine ⟨1, one_pos, fun s hs z _ t _ => (turnBox_eq_iff ?_ ?_).2
      ⟨?_, ?_, if top then 1 else 0, ?_⟩⟩ <;>
    · obtain ⟨hs₀, hs₁⟩ := hs
      cases top <;> fin_cases i <;> norm_num [joint, portPlace, level] <;> linarith
  coupon_disjoint c c' h := absurd (Subsingleton.elim c c') h
  arc_disjoint r r' h := by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, ⟨⟨hp, hp'⟩, -⟩, rfl⟩ ⟨q, ⟨⟨hq, hq'⟩, -⟩, e⟩
    fin_cases r <;> fin_cases r' <;> first
      | exact h rfl
      | have e := ((turnBox_eq_iff (by norm_num; linarith) (by norm_num; linarith)).1 e).1
        norm_num at e
        linarith
  arc_coupon r c p hp q hq h := by
    obtain ⟨⟨hp₁, hp₁'⟩, ⟨hp₂, hp₂'⟩, -⟩ := hp
    obtain ⟨⟨hq₁, hq₁'⟩, ⟨hq₂, hq₂'⟩, -⟩ := hq
    have hr : 0 < 25 / 16 - ((r : ℕ) : ℝ) / 2 - 1 / 8 * p.1 := by
      fin_cases r <;> norm_num <;> linarith
    obtain ⟨-, -, m, hm⟩ := (turnBox_eq_iff hr (by linarith)).1 h
    have hpi := Real.pi_pos
    have h₀ : (0 : ℝ) ≤ m := by nlinarith
    have h₁ : (m : ℝ) ≤ 1 := by nlinarith
    have h₀ : 0 ≤ m := by exact_mod_cast h₀
    have h₁ : m ≤ 1 := by exact_mod_cast h₁
    obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · refine ⟨true, false, by fin_cases r <;> simp, le_antisymm hp₂' ?_⟩
      push_cast at hm
      change 1 ≤ p.2.1
      nlinarith
    · refine ⟨false, true, by fin_cases r <;> simp, le_antisymm ?_ hp₂⟩
      push_cast at hm
      change p.2.1 ≤ 0
      nlinarith
  end_notMem r e h := (h (0 : Fin 1) (!e) (by fin_cases r <;> simp)).elim

namespace concentricLoops

/-- The radius of the loop of an arc. -/
def radius (r : Fin 2) : ℝ :=
  3 / 2 - (r : ℕ) / 2

theorem radius_pos (r : Fin 2) : 0 < radius r := by
  fin_cases r <;> norm_num [radius]

/-- A complex number at every point of the sphere that vanishes on the circle of radius `ρ`. -/
def coord (ρ : ℝ) (q : SphereCobordism.Sphere) : ℂ :=
  ⟨1 - ρ ^ 2 + (1 + ρ ^ 2) * (roundLoop.coord q).re, 2 * ρ * (roundLoop.coord q).im⟩

theorem continuous_coord (ρ : ℝ) : Continuous (coord ρ) := by
  have h := roundLoop.continuous_coord
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_const.add (continuous_const.mul (continuous_re.comp h))).prodMk
      (continuous_const.mul (continuous_im.comp h)))

theorem coord_spaceSphere (ρ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    coord ρ (spaceSphere p) =
      (2 / (‖p‖ ^ 2 + 1) : ℝ) * (⟨‖p‖ ^ 2 - ρ ^ 2, -(2 * ρ * p 2)⟩ : ℂ) := by
  have h : ‖p‖ ^ 2 + 1 ≠ 0 := by positivity
  rw [coord, roundLoop.coord_spaceSphere]
  apply Complex.ext
  · rw [re_ofReal_mul, re_ofReal_mul]
    field_simp
    ring
  · rw [im_ofReal_mul, im_ofReal_mul]
    field_simp

/-- The points of the two circles are on the loops. -/
theorem cyl_mem_support (r : Fin 2) (θ : ℝ) :
    spaceSphere (Braid.ClosedBraid.cyl (radius r, 0) θ) ∈ concentricLoops.support := by
  have hpi := Real.pi_pos
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos θ (-(Real.pi / 4))
  rw [zsmul_eq_mul, show -(Real.pi / 4) + 2 * Real.pi = 7 * Real.pi / 4 by ring] at hm
  rw [← Braid.ClosedBraid.cyl_add_int_mul_two_pi _ θ m]
  generalize θ + m * (2 * Real.pi) = θ at hm
  obtain h | h := le_total θ (Real.pi / 4)
  · refine .inl (mem_iUnion.2 ⟨(0 : Fin 1), ((27 / 16 - radius r) / (7 / 8),
      (Real.pi / 4 - θ) / (Real.pi / 2), 0), ⟨?_, ⟨by apply div_nonneg <;> linarith,
        (div_le_one (by linarith)).2 (by linarith [hm.1])⟩, rfl⟩, ?_⟩)
    · fin_cases r <;> norm_num [radius]
    · change turnBox _ _ _ _ _ = _
      rw [turnBox_eq]
      congr 2
      · norm_num
        ring
      · simp only
        field_simp
        ring
  · refine .inr (mem_iUnion.2 ⟨r, (1 / 2, (7 * Real.pi / 4 - θ) / (3 * Real.pi / 2), 0),
      ⟨rfl, ⟨by apply div_nonneg <;> linarith [hm.2],
        (div_le_one (by linarith)).2 (by linarith)⟩, rfl⟩, ?_⟩)
    change turnBox _ _ _ _ _ = _
    rw [turnBox_eq]
    congr 2
    · norm_num [radius]
      ring
    · simp only
      field_simp
      ring

theorem coord_ne_zero (r : Fin 2) {q : SphereCobordism.Sphere}
    (hq : q ∉ concentricLoops.support) : coord (radius r) q ≠ 0 := by
  have hρ := radius_pos r
  set y := (Manifold.OverHalfSpace.diffeomorph 3
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞).symm q with hy
  have hq' : q = Manifold.OverHalfSpace.diffeomorph 3
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞ y := (Diffeomorph.apply_symm_apply _ _).symm
  by_cases h₃ : (y : EuclideanSpace ℝ (Fin 4)) 3 = 1
  · intro h
    have h' : 1 - radius r ^ 2 + (1 + radius r ^ 2) * (y : EuclideanSpace ℝ (Fin 4)) 3 = 0 :=
      congrArg Complex.re h
    rw [h₃] at h'
    linarith
  obtain ⟨p, hp⟩ := (Knot.range_stereoInv.symm ▸ h₃ : y ∈ range Knot.stereoInv)
  obtain rfl : q = spaceSphere p := hq'.trans (congrArg _ hp.symm)
  rw [coord_spaceSphere]
  refine mul_ne_zero (ofReal_ne_zero.2 (by positivity)) fun h => hq ?_
  have h₀ : ‖p‖ ^ 2 - radius r ^ 2 = 0 := congrArg Complex.re h
  have h₂ : p 2 = 0 := by
    have h : -(2 * radius r * p 2) = 0 := congrArg Complex.im h
    simpa [hρ.ne'] using h
  have hz : ‖(⟨p 0, p 1⟩ : ℂ)‖ = radius r := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hρ.le, Complex.sq_norm, Complex.normSq_mk,
      ← sub_eq_zero.1 h₀, Knot.norm_sq_eq_sum_three, h₂]
    ring
  have hc : Braid.ClosedBraid.cyl (radius r, 0) (arg ⟨p 0, p 1⟩) = p := by
    ext i
    fin_cases i
    · exact hz ▸ norm_mul_cos_arg _
    · exact hz ▸ norm_mul_sin_arg _
    · exact h₂.symm
  exact hc ▸ cyl_mem_support r _

/-- The angle around the loop of an arc. -/
def angle (r : Fin 2) : C(↥concentricLoops.supportᶜ, Real.Angle) :=
  ⟨fun w => arg (coord (radius r) w.1), continuous_iff_continuousAt.2 fun w =>
    ContinuousAt.comp (f := fun w : ↥concentricLoops.supportᶜ => coord (radius r) w.1)
      (continuousAt_arg_coe_angle (coord_ne_zero r w.2))
      ((continuous_coord _).comp continuous_subtype_val).continuousAt⟩

/-- The coordinate for the circle of an arc along the meridian of an arc. -/
theorem coord_meridian (ρ : ℝ) (r : Fin 2) (s : I) : ∃ c : ℝ, 0 < c ∧
    coord ρ (concentricLoops.meridian r s).1 = c *
      ((⟨radius r + Real.sin (2 * Real.pi * s) / 16 - ρ, -(Real.cos (2 * Real.pi * s) / 8)⟩ : ℂ) *
        ⟨radius r + Real.sin (2 * Real.pi * s) / 16 + ρ, Real.cos (2 * Real.pi * s) / 8⟩) := by
  set θ : ℝ := 2 * Real.pi * s with hθ
  have h : (concentricLoops.meridian r s).1 = spaceSphere
      (Braid.ClosedBraid.cyl (radius r + Real.sin θ / 16, Real.cos θ / 8) Real.pi) := by
    change turnBox _ _ _ _ _ = _
    rw [turnBox_eq]
    congr 2
    · refine Prod.ext ?_ rfl
      simp only [← hθ, radius]
      ring
    · ring
  refine ⟨_, ?_, h ▸ (coord_spaceSphere ρ _).trans (congrArg _ ?_)⟩
  · positivity
  · rw [Knot.norm_sq_eq_sum_three]
    apply Complex.ext <;> simp [Braid.ClosedBraid.cyl] <;> ring

/-- The angle rises by `n` turns if the coordinate is a power of the unit complex numbers up to
factors with positive real part. -/
theorem rises_of_eq {r r' : Fin 2} (n : ℤ) {z : ℂ} (hz : z ≠ 0) {f g : ℝ → ℂ} (hf : Continuous f)
    (hg : Continuous g) (hf₀ : ∀ θ, 0 < (f θ).re) (hg₀ : ∀ θ, 0 < (g θ).re)
    (hp : f (2 * Real.pi) = f 0 ∧ g (2 * Real.pi) = g 0)
    (h : ∀ θ : ℝ, (⟨radius r + Real.sin θ / 16 - radius r', -(Real.cos θ / 8)⟩ : ℂ) *
      ⟨radius r + Real.sin θ / 16 + radius r', Real.cos θ / 8⟩ =
        z * (cexp ((n * θ : ℝ) * Complex.I) * (f θ * g θ))) :
    ∃ a, Rises (angle r') (concentricLoops.meridian r) a (a + n * (2 * Real.pi)) := by
  have h₀ : ∀ {w : ℂ}, 0 < w.re → w ≠ 0 := fun hw e => hw.ne' (congrArg Complex.re e)
  have hc : Continuous fun θ => arg (f θ) + arg (g θ) := continuous_iff_continuousAt.2 fun θ =>
    (ContinuousAt.comp (f := f) (continuousAt_arg (.inl (hf₀ θ))) hf.continuousAt).add
      (ContinuousAt.comp (f := g) (continuousAt_arg (.inl (hg₀ θ))) hg.continuousAt)
  refine ⟨arg z + (arg (f 0) + arg (g 0)), ⟨⟨fun s => arg z + n * (2 * Real.pi * s) +
    (arg (f (2 * Real.pi * s)) + arg (g (2 * Real.pi * s))), ?_⟩, ?_, ?_⟩, fun s => ?_⟩
  · exact .add (by fun_prop) (hc.comp (by fun_prop))
  · simp
  · simp only [Icc.coe_one, mul_one, hp]
    ring
  · obtain ⟨c, hc, e⟩ := coord_meridian (radius r') r s
    change _ = (arg (coord _ _) : Real.Angle)
    rw [e, arg_real_mul _ hc, h, arg_mul_coe_angle hz (mul_ne_zero (exp_ne_zero _)
      (mul_ne_zero (h₀ (hf₀ _)) (h₀ (hg₀ _)))), arg_mul_coe_angle (exp_ne_zero _)
        (mul_ne_zero (h₀ (hf₀ _)) (h₀ (hg₀ _))), arg_mul_coe_angle (h₀ (hf₀ _)) (h₀ (hg₀ _)),
      ← Circle.coe_exp, ← Real.Angle.toCircle_coe, Real.Angle.arg_toCircle]
    simp only [Path.coe_mk_mk, Real.Angle.coe_add]
    abel

theorem continuous_mk {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun θ => (⟨f θ, g θ⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)

/-- **The angle around a loop** rises by a full turn along its meridian. -/
theorem rises_meridian (r : Fin 2) :
    ∃ a, Rises (angle r) (concentricLoops.meridian r) a (a + 2 * Real.pi) := by
  have hρ := radius_pos r
  have h := rises_of_eq (r := r) (r' := r) 1 (neg_ne_zero.2 Complex.I_ne_zero)
    (f := fun θ => ⟨Real.cos θ ^ 2 / 8 + Real.sin θ ^ 2 / 16, -(Real.sin θ * Real.cos θ / 16)⟩)
    (g := fun θ => ⟨radius r + Real.sin θ / 16 + radius r, Real.cos θ / 8⟩)
    (continuous_mk (by fun_prop) (by fun_prop)) (continuous_mk (by fun_prop) (by fun_prop))
    (fun θ => ?_) (fun θ => ?_) (by simp) fun θ => ?_
  · simpa using h
  · have := Real.sin_sq_add_cos_sq θ
    have := sq_nonneg (Real.cos θ)
    change 0 < Real.cos θ ^ 2 / 8 + Real.sin θ ^ 2 / 16
    linarith
  · have := Real.neg_one_le_sin θ
    have : (1 : ℝ) ≤ radius r := by fin_cases r <;> norm_num [radius]
    change 0 < radius r + Real.sin θ / 16 + radius r
    linarith
  · have h₀ := Real.sin_sq_add_cos_sq θ
    rw [← mul_assoc, ← mul_assoc]
    congr 1
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin]
    apply Complex.ext <;> simp [-ofReal_cos, -ofReal_sin]
    · linear_combination -(Real.sin θ / 16) * h₀
    · linear_combination Real.cos θ / 8 * h₀

/-- The angle around the inner loop returns along the meridian of the outer loop. -/
theorem rises_outer : ∃ a, Rises (angle 1) (concentricLoops.meridian (0 : Fin 2)) a a := by
  have h := rises_of_eq (r := 0) (r' := 1) 0 one_ne_zero
    (f := fun θ => ⟨radius 0 + Real.sin θ / 16 - radius 1, -(Real.cos θ / 8)⟩)
    (g := fun θ => ⟨radius 0 + Real.sin θ / 16 + radius 1, Real.cos θ / 8⟩)
    (continuous_mk (by fun_prop) (by fun_prop)) (continuous_mk (by fun_prop) (by fun_prop))
    (fun θ => ?_) (fun θ => ?_) (by simp) fun θ => by simp
  · simpa using h
  · have := Real.neg_one_le_sin θ
    norm_num [radius]
    linarith
  · have := Real.neg_one_le_sin θ
    norm_num [radius]
    linarith

end concentricLoops

end FurtherTheory.GraphHQFT
