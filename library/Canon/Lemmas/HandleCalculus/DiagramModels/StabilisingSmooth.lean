/-
Smoothness and position of the curves of the stabilising diagram of genus three.
-/
import Canon.Lemmas.HandleCalculus.DiagramModels.Curves
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Trisection.Diagram
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The stabilising curves on the standard surface

The nine curves of the stabilising diagram of genus three are smoothly embedded circles.  Curves
of different blocks are disjoint, and inside a block the doubles of the two chords are disjoint
and each meets the boundary circle of the hole transversally in one point.  The doubles of the
chords between the two fill an annulus, which the boundary circle of the hole crosses in one arc.

## Main results

* `HandleCalculus.DiagramModels.isSmoothEmbedding_stabilisingCurve`, `transverse_stabilisingCurve`,
  `noTriple_stabilisingCurve`, `disjoint_blocks_stabilisingCurve`.
* `HandleCalculus.DiagramModels.chordBand b`: the annulus of the block `b`, with
  `isLocalDiffeomorph_chordBand`, `injective_chordBand`, `image_chordBand_inter_holeLoop` and
  `disjoint_chordBand_stabilisingCurve`.
-/

open Set Metric Function Surface Trisection Complex
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace HandleCalculus.DiagramModels

/-- Three-dimensional Euclidean space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The vertical chords with larger parameters lie further to the right. -/
theorem hasDerivAt_chordX (b : Fin 3) (t : ℝ) :
    ∃ d > 0, HasDerivAt (chordX b) d t := by
  have hp : 0 < 1 + t ^ 2 := by positivity
  have hs : 0 < √(1 + t ^ 2) := Real.sqrt_pos.2 hp
  have hsq := Real.sq_sqrt hp.le
  have h := ((hasDerivAt_id t).div (((hasDerivAt_id t).pow 2).const_add 1 |>.sqrt hp.ne') hs.ne')
    |>.const_mul (holeRadius 3) |>.const_add (holeCentre 3 b)
  refine ⟨_, ?_, h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)⟩
  · refine mul_pos (holeRadius_pos b) (div_pos ?_ (by positivity))
    simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, one_mul, mul_one, sub_pos,
      Pi.pow_apply]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  · simp [chordX, mul_div_assoc]

/-- Different parameters give different chords. -/
theorem injective_chordX (b : Fin 3) : Injective (chordX b) :=
  (strictMono_of_hasDerivAt_pos (fun t => (hasDerivAt_chordX b t).choose_spec.2)
    fun t => (hasDerivAt_chordX b t).choose_spec.1).injective

/-- The coordinate of a point of a curve at the hole `b` along the row of holes. -/
theorem abs_chordX_sub_le (b : Fin 3) (t : ℝ) :
    |chordX b t - holeCentre 3 b| ≤ holeRadius 3 :=
  abs_le_of_sq_le_sq (by nlinarith [sq_chordX_sub b t, sq_nonneg (chordLow t)])
    (holeRadius_pos b).le

/-- The boundary circle of the hole `b` lies over its diameter. -/
theorem abs_holeLoop_sub_le (b : Fin 3) (u : Circle) :
    |(holeLoop 3 b u : E3) 0 - holeCentre 3 b| ≤ holeRadius 3 := by
  have h : |(u : ℂ).re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe u)
  simp only [holeLoop, holeParam, Fin.isValue, ContinuousMap.coe_mk, PiLp.toLp_apply,
    Matrix.cons_val_zero, add_sub_cancel_left, abs_mul, abs_of_pos (holeRadius_pos b)]
  exact mul_le_of_le_one_right (holeRadius_pos b).le h

/-- The diameters of two holes are disjoint. -/
theorem eq_of_abs_sub_le {b b' : Fin 3} {x : ℝ} (h : |x - holeCentre 3 b| ≤ holeRadius 3)
    (h' : |x - holeCentre 3 b'| ≤ holeRadius 3) : b = b' := by
  by_contra hne
  rw [abs_le] at h h'
  revert h h' hne
  fin_cases b <;> fin_cases b' <;> norm_num [holeCentre, holeRadius] <;> intros <;> linarith

/-- The formula of the doubles of the chords on a neighbourhood of the circle. -/
def chordExtension (b : Fin 3) (q : ℂ × ℝ) : E3 :=
  !₂[chordX b q.2,
    (chordLow q.2 + chordHigh b q.2) / 2 - (chordHigh b q.2 - chordLow q.2) / 2 * q.1.re,
    q.1.im * ((chordHigh b q.2 - chordLow q.2) / 2) * √(chordFactor b q.2
      ((chordLow q.2 + chordHigh b q.2) / 2 - (chordHigh b q.2 - chordLow q.2) / 2 * q.1.re))]

/-- The formula is smooth at the points of the circle. -/
theorem contDiffAt_chordExtension (b : Fin 3) (u : Circle) (t : ℝ) :
    ContDiffAt ℝ ∞ (chordExtension b) ((u : ℂ), t) := by
  have hroot : ContDiff ℝ ∞ fun q : ℂ × ℝ => √(1 + q.2 ^ 2) :=
    (contDiff_const.add (contDiff_snd.pow 2)).sqrt fun q => by positivity
  have hne : ∀ q : ℂ × ℝ, √(1 + q.2 ^ 2) ≠ 0 := fun q => by positivity
  have hx : ContDiff ℝ ∞ fun q : ℂ × ℝ => chordX b q.2 :=
    contDiff_const.add ((contDiff_const.mul contDiff_snd).div hroot hne)
  have hl : ContDiff ℝ ∞ fun q : ℂ × ℝ => chordLow q.2 := contDiff_const.div hroot hne
  have hh : ContDiff ℝ ∞ fun q : ℂ × ℝ => chordHigh b q.2 :=
    (contDiff_const.sub (hx.pow 2)).sqrt fun q => by linarith [(chordLow_lt_chordHigh b q.2).2]
  have hre : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have him : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1.im := Complex.imCLM.contDiff.comp contDiff_fst
  have hy : ContDiff ℝ ∞ fun q : ℂ × ℝ =>
      (chordLow q.2 + chordHigh b q.2) / 2 - (chordHigh b q.2 - chordLow q.2) / 2 * q.1.re :=
    ((hl.add hh).div_const 2).sub (((hh.sub hl).div_const 2).mul hre)
  have hF : ContDiff ℝ ∞ fun q : ℂ × ℝ => chordFactor b q.2
      ((chordLow q.2 + chordHigh b q.2) / 2 - (chordHigh b q.2 - chordLow q.2) / 2 * q.1.re) :=
    ((hh.add hy).mul (hy.add hl)).mul (contDiff_prod fun j _ =>
      (((hx.sub contDiff_const).pow 2).add (hy.pow 2)).sub contDiff_const)
  refine (contDiffAt_piLp (p := 2)).2 fun i => ?_
  fin_cases i
  · exact hx.contDiffAt
  · exact hy.contDiffAt
  · exact (him.contDiffAt.mul ((hh.sub hl).div_const 2).contDiffAt).mul
      (hF.contDiffAt.sqrt (chordFactor_pos b t (chordY_mem b t u).1).ne')

/-- The doubles of the chords depend smoothly on the parameter. -/
theorem contMDiff_chordFamily (b : Fin 3) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, E3) ∞
      fun p : Circle × ℝ => (chordLoop b p.2 p.1 : E3) := fun p =>
  ((contDiffAt_chordExtension b p.1 p.2).contMDiffAt.comp
    (f := fun q : Circle × ℝ => ((q.1 : ℂ), q.2)) p
    (((Manifold.contMDiff_circle_coe.comp contMDiff_fst).prodMk_space contMDiff_snd) p) :
      ContMDiffAt ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, E3) ∞
        (fun q : Circle × ℝ => chordExtension b ((q.1 : ℂ), q.2)) p)

/-- The double of a chord is smooth. -/
theorem contMDiff_chordLoop (b : Fin 3) (t : ℝ) :
    ContMDiff (𝓡 1) (𝓡 2) ∞ (chordLoop b t) :=
  contMDiff_standard_of_comp_val 3 ((contMDiff_chordFamily b).comp
    (f := fun u : Circle => (u, t)) (contMDiff_id.prodMk contMDiff_const))

/-- The boundary circle of a hole is smooth. -/
theorem contMDiff_holeLoop_three (b : Fin 3) : ContMDiff (𝓡 1) (𝓡 2) ∞ (holeLoop 3 b) := by
  refine contMDiff_standard_of_comp_val 3 ?_
  have h : ContDiff ℝ ∞ fun z : ℂ =>
      (!₂[holeCentre 3 b + holeRadius 3 * z.re, holeRadius 3 * z.im, 0] : E3) := by
    refine (contDiff_piLp (p := 2)).2 fun i => ?_
    fin_cases i
    · simpa using contDiff_const.add (contDiff_const.mul Complex.reCLM.contDiff)
    · simpa using (contDiff_const (c := holeRadius 3)).mul Complex.imCLM.contDiff
    · simpa using contDiff_const
  exact h.contMDiff.comp Manifold.contMDiff_circle_coe

/-- The derivative of the inclusion of the surface in space at a point. -/
def inclusionDeriv (x : standard 3) : EuclideanSpace ℝ (Fin 2) →L[ℝ] E3 :=
  mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : standard 3 → E3) x

/-- The velocity of a smooth closed curve on the surface, seen in space. -/
theorem hasDerivAt_val_comp {a : Circle → standard 3} (ha : ContMDiff (𝓡 1) (𝓡 2) ∞ a) (s : ℝ) :
    HasDerivAt (fun θ : ℝ => (a (Circle.exp θ) : E3))
      (inclusionDeriv (a (Circle.exp s)) (velocity a s)) s := by
  set L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv 𝓘(ℝ) (𝓡 2) (fun θ : ℝ => a (Circle.exp θ)) s
  have h : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, E3) (fun θ : ℝ => (a (Circle.exp θ) : E3)) s
      ((inclusionDeriv (a (Circle.exp s))).comp L) :=
    ((contMDiff_standard_val 3).mdifferentiableAt (by simp)).hasMFDerivAt.comp s
      ((ha.comp contMDiff_circleExp).mdifferentiableAt (by simp) (x := s)).hasMFDerivAt
  have h2 : HasFDerivAt (fun θ : ℝ => (a (Circle.exp θ) : E3))
      ((inclusionDeriv (a (Circle.exp s))).comp L) s := hasMFDerivAt_iff_hasFDerivAt.1 h
  exact h2.hasDerivAt

/-- A curve in space is differentiable when its coordinates are. -/
theorem hasDerivAt_of_coordinates {f : ℝ → E3} {v : E3} {s : ℝ}
    (h : ∀ i, HasDerivAt (fun θ => f θ i) (v i) s) : HasDerivAt f v s :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_pi.2 h)

/-- Curves that cross with independent velocities in space do so on the surface. -/
theorem linearIndependent_velocity {a a' : Circle → standard 3}
    (ha : ContMDiff (𝓡 1) (𝓡 2) ∞ a) (ha' : ContMDiff (𝓡 1) (𝓡 2) ∞ a') {s t : ℝ}
    (he : a (Circle.exp s) = a' (Circle.exp t)) {v w : E3}
    (hv : HasDerivAt (fun θ : ℝ => (a (Circle.exp θ) : E3)) v s)
    (hw : HasDerivAt (fun θ : ℝ => (a' (Circle.exp θ) : E3)) w t)
    (h : LinearIndependent ℝ ![v, w]) : LinearIndependent ℝ ![velocity a s, velocity a' t] := by
  set D := inclusionDeriv (a (Circle.exp s))
  have e1 : D (velocity a s) = v := (hasDerivAt_val_comp ha s).unique hv
  have e2 : D (velocity a' t) = w := by
    have h2 := (hasDerivAt_val_comp ha' t).unique hw
    rw [← he] at h2
    exact h2
  rw [LinearIndependent.pair_iff] at h ⊢
  intro x y hxy
  refine h x y ?_
  have := congrArg D hxy
  rwa [map_add, map_smul, map_smul, map_zero, e1, e2] at this

/-- The velocity of the boundary circle of a hole in space. -/
theorem hasDerivAt_holeLoop (b : Fin 3) (s : ℝ) :
    HasDerivAt (fun θ : ℝ => (holeLoop 3 b (Circle.exp θ) : E3))
      !₂[-(holeRadius 3 * Real.sin s), holeRadius 3 * Real.cos s, 0] s := by
  refine hasDerivAt_of_coordinates fun i => ?_
  fin_cases i
  · simpa [holeLoop, holeParam, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] using
      ((Real.hasDerivAt_cos s).const_mul (holeRadius 3)).const_add (holeCentre 3 b)
  · simpa [holeLoop, holeParam, Circle.coe_exp, Complex.exp_ofReal_mul_I_im] using
      (Real.hasDerivAt_sin s).const_mul (holeRadius 3)
  · simpa [holeLoop, holeParam] using hasDerivAt_const s (0 : ℝ)

/-- The velocity of the double of a chord in space has no component along the row of holes; it
is not zero, and at the two ends of the chord it is vertical. -/
theorem exists_hasDerivAt_chordLoop (b : Fin 3) (t s : ℝ) :
    ∃ v : E3, HasDerivAt (fun θ : ℝ => (chordLoop b t (Circle.exp θ) : E3)) v s ∧ v ≠ 0 ∧
      v 0 = 0 ∧ (Real.sin s = 0 → v 1 = 0 ∧ v 2 ≠ 0) := by
  set K := (chordHigh b t - chordLow t) / 2 with hK
  have hK0 : 0 < K := by linarith [(chordLow_lt_chordHigh b t).1]
  set Y : ℝ → ℝ := fun θ => (chordLow t + chordHigh b t) / 2 - K * Real.cos θ with hY
  have hYm : chordLow t ≤ Y s := by
    have := (chordY_mem b t (Circle.exp s)).1
    simpa [chordY, hY, hK, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] using this
  have hF : 0 < chordFactor b t (Y s) := chordFactor_pos b t hYm
  have hy : HasDerivAt Y (K * Real.sin s) s := by
    simpa [hY] using ((Real.hasDerivAt_cos s).const_mul K).const_sub
      ((chordLow t + chordHigh b t) / 2)
  obtain ⟨q, hq⟩ : ∃ q, HasDerivAt (fun θ => √(chordFactor b t (Y θ))) q s := by
    refine ⟨_, ((DifferentiableAt.sqrt (f := fun θ => chordFactor b t (Y θ)) (x := s) ?_
      hF.ne').hasDerivAt)⟩
    have := hy.differentiableAt
    unfold chordFactor
    fun_prop
  refine ⟨!₂[0, K * Real.sin s, Real.cos s * K * √(chordFactor b t (Y s)) + Real.sin s * K * q],
    hasDerivAt_of_coordinates fun i => ?_, fun h => ?_, by simp, fun h => ⟨by simp [h], ?_⟩⟩
  · fin_cases i
    · simpa [chordLoop, chordParam] using hasDerivAt_const s (chordX b t)
    · simpa [chordLoop, chordParam, chordY, hY, hK, Circle.coe_exp,
        Complex.exp_ofReal_mul_I_re] using hy
    · simpa [chordLoop, chordParam, chordY, hY, hK, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im] using ((Real.hasDerivAt_sin s).mul_const K).fun_mul hq
  · have h1 : K * Real.sin s = 0 := by simpa using congrArg (fun v : E3 => v 1) h
    have hs : Real.sin s = 0 := (mul_eq_zero.1 h1).resolve_left hK0.ne'
    have h2 : Real.cos s * K * √(chordFactor b t (Y s)) = 0 := by
      simpa [hs] using congrArg (fun v : E3 => v 2) h
    have := Real.sin_sq_add_cos_sq s
    simp [hK0.ne', (Real.sqrt_pos.2 hF).ne'] at h2
    simp [hs, h2] at this
  · have hc : Real.cos s ≠ 0 := fun hc => by simpa [h, hc] using Real.sin_sq_add_cos_sq s
    simpa [h] using mul_ne_zero (mul_ne_zero hc hK0.ne') (Real.sqrt_pos.2 hF).ne'

/-- The double of a chord determines the parameter and runs through each of its points once. -/
theorem chordLoop_eq_iff (b : Fin 3) {t t' : ℝ} {u u' : Circle} :
    chordLoop b t u = chordLoop b t' u' ↔ t = t' ∧ u = u' := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  have hc : ∀ i, chordParam b t u i = chordParam b t' u' i := fun i =>
    congrArg (fun p : standard 3 => (p : E3) i) h
  have ht : t = t' := injective_chordX b (by simpa [chordParam] using hc 0)
  subst ht
  refine ⟨rfl, ?_⟩
  have hK := (chordLow_lt_chordHigh b t).1
  have hre : (u : ℂ).re = (u' : ℂ).re := by
    have h1 : chordY b t u = chordY b t u' := by simpa [chordParam] using hc 1
    simp only [chordY, sub_right_inj] at h1
    exact mul_left_cancel₀ (ne_of_gt (by linarith)) h1
  have hy : chordY b t u = chordY b t u' := by rw [chordY, chordY, hre]
  refine Circle.ext (Complex.ext hre ?_)
  have h2 := hc 2
  simp only [chordParam, hy] at h2
  simpa [(Real.sqrt_pos.2 (chordFactor_pos b t (chordY_mem b t u').1)).ne',
    (show (chordHigh b t - chordLow t) / 2 ≠ 0 by linarith)] using h2

/-- The boundary circle of a hole meets the double of a chord of that hole at the parameter one
only. -/
theorem eq_one_of_chordLoop_eq_holeLoop {b : Fin 3} {t : ℝ} {u z : Circle}
    (h : chordLoop b t u = holeLoop 3 b z) : u = 1 := by
  have hc : ∀ i, chordParam b t u i = holeParam 3 b z i := fun i =>
    congrArg (fun p : standard 3 => (p : E3) i) h
  have h0 : chordX b t = holeCentre 3 b + holeRadius 3 * (z : ℂ).re := by
    simpa [chordParam, holeParam] using hc 0
  have h1 : chordY b t u = holeRadius 3 * (z : ℂ).im := by
    simpa [chordParam, holeParam] using hc 1
  have hz : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have := Circle.normSq_coe z
    rw [Complex.normSq_apply] at this
    linarith
  have hd := sq_chordX_sub b t
  rw [h0, add_sub_cancel_left] at hd
  have hsq : chordY b t u ^ 2 = chordLow t ^ 2 := by
    rw [h1]
    linear_combination (holeRadius 3) ^ 2 * hz - hd
  have hy : chordY b t u = chordLow t :=
    (pow_left_inj₀ ((chordLow_pos t).le.trans (chordY_mem b t u).1) (chordLow_pos t).le
      two_ne_zero).1 hsq
  have hK := (chordLow_lt_chordHigh b t).1
  have hre : (u : ℂ).re = 1 := by
    rw [chordY] at hy
    nlinarith
  have hu := Circle.normSq_coe u
  rw [Complex.normSq_apply, hre] at hu
  refine Circle.ext (Complex.ext (by simpa using hre) ?_)
  have : (u : ℂ).im * (u : ℂ).im = 0 := by linarith
  simpa using mul_self_eq_zero.1 this

/-- The lower end of a chord lies on the boundary circle of its hole. -/
theorem chordLoop_one_mem_range (b : Fin 3) (t : ℝ) :
    chordLoop b t 1 ∈ range (holeLoop 3 b) := by
  have hr := (holeRadius_pos b).ne'
  refine ⟨⟨⟨(chordX b t - holeCentre 3 b) / holeRadius 3, chordLow t / holeRadius 3⟩,
    mem_sphere_zero_iff_norm.2 ?_⟩, Subtype.ext (PiLp.ext fun i => ?_)⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply]
    field_simp
    linear_combination sq_chordX_sub b t
  · fin_cases i <;> simp [holeLoop, holeParam, chordLoop, chordParam, chordY] <;> field_simp <;>
      ring

/-- The curve of colour `c` in the block `b` is the boundary circle of the hole or the double of
one of its two chords. -/
theorem stabilisingCurve_cases (c b : Fin 3) :
    (c = b ∧ stabilisingCurve c b = holeLoop 3 b) ∨
      (c = b + 1 ∧ stabilisingCurve c b = chordLoop b (-1)) ∨
      (c = b + 2 ∧ stabilisingCurve c b = chordLoop b 1) := by
  unfold stabilisingCurve
  fin_cases c <;> fin_cases b <;> simp

/-- A curve of the block `b` lies over the diameter of the hole `b`. -/
theorem abs_stabilisingCurve_sub_le (c b : Fin 3) (u : Circle) :
    |(stabilisingCurve c b u : E3) 0 - holeCentre 3 b| ≤ holeRadius 3 := by
  rcases stabilisingCurve_cases c b with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
  · exact abs_holeLoop_sub_le b u
  · simpa [chordLoop, chordParam] using abs_chordX_sub_le b (-1)
  · simpa [chordLoop, chordParam] using abs_chordX_sub_le b 1

/-- The curves of two blocks are disjoint. -/
theorem disjoint_blocks_stabilisingCurve :
    ∀ b b' c c', b ≠ b' →
      Disjoint (range (stabilisingCurve c b)) (range (stabilisingCurve c' b')) := by
  rintro b b' c c' hne
  rw [disjoint_left]
  rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
  refine hne (eq_of_abs_sub_le (abs_stabilisingCurve_sub_le c b u) ?_)
  rw [← hv]
  exact abs_stabilisingCurve_sub_le c' b' v

/-- The curves are smooth. -/
theorem contMDiff_stabilisingCurve (c b : Fin 3) :
    ContMDiff (𝓡 1) (𝓡 2) ∞ (stabilisingCurve c b) := by
  rcases stabilisingCurve_cases c b with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
  exacts [contMDiff_holeLoop_three b, contMDiff_chordLoop b _, contMDiff_chordLoop b _]

/-- Every curve is smoothly embedded. -/
theorem isSmoothEmbedding_stabilisingCurve (c i : Fin 3) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (stabilisingCurve c i) := by
  have hsm := contMDiff_stabilisingCurve c i
  have hinj : Injective (stabilisingCurve c i) := by
    rcases stabilisingCurve_cases c i with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
    exacts [holeLoop_injective 3 i, fun u v h => ((chordLoop_eq_iff i).1 h).2,
      fun u v h => ((chordLoop_eq_iff i).1 h).2]
  have hne : ∀ s, ∃ v : E3, v ≠ 0 ∧
      HasDerivAt (fun θ : ℝ => (stabilisingCurve c i (Circle.exp θ) : E3)) v s := fun s => by
    rcases stabilisingCurve_cases c i with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
    · refine ⟨_, fun h0 => ?_, hasDerivAt_holeLoop i s⟩
      have h1 : holeRadius 3 * Real.sin s = 0 := by simpa using congrArg (fun v : E3 => v 0) h0
      have h2 : holeRadius 3 * Real.cos s = 0 := by simpa using congrArg (fun v : E3 => v 1) h0
      have h3 : holeRadius 3 ^ 2 = 0 := by
        linear_combination holeRadius 3 * Real.sin s * h1 + holeRadius 3 * Real.cos s * h2 -
          holeRadius 3 ^ 2 * Real.sin_sq_add_cos_sq s
      simp [(holeRadius_pos i).ne'] at h3
    all_goals
      obtain ⟨v, hv, hv0, -⟩ := exists_hasDerivAt_chordLoop i _ s
      exact ⟨v, hv0, hv⟩
  refine Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) hsm hinj fun z => ?_
  obtain ⟨s, rfl⟩ := Circle.exp_surjective z
  refine Manifold.injective_mfderiv_of_comp_circleExp (hsm.mdifferentiableAt (by simp)) fun h0 => ?_
  obtain ⟨v, hv0, hv⟩ := hne s
  refine hv0 (hv.unique ?_)
  have := hasDerivAt_val_comp hsm s
  have hz : velocity (stabilisingCurve c i) s = 0 :=
    DFunLike.congr_fun (F := ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) h0 (1 : ℝ)
  rw [hz] at this
  simpa using this

/-- The boundary circle of a hole crosses a curve transversally where that curve is vertical. -/
theorem transverse_holeLoop_of_vertical (b : Fin 3) {a : Circle → standard 3}
    (ha : ContMDiff (𝓡 1) (𝓡 2) ∞ a) {s t : ℝ} (he : holeLoop 3 b (Circle.exp s) = a (Circle.exp t))
    {v : E3} (hv : HasDerivAt (fun θ : ℝ => (a (Circle.exp θ) : E3)) v t) (hv0 : v 0 = 0)
    (hv1 : v 1 = 0) (hv2 : v 2 ≠ 0) :
    LinearIndependent ℝ ![velocity (holeLoop 3 b) s, velocity a t] := by
  refine linearIndependent_velocity (contMDiff_holeLoop_three b) ha he
    (hasDerivAt_holeLoop b s) hv (LinearIndependent.pair_iff.2 fun x y h => ?_)
  have hy : y = 0 := by simpa [hv2] using congrArg (fun w : E3 => w 2) h
  have h0 : x * (holeRadius 3 * Real.sin s) = 0 := by
    simpa [hv0] using congrArg (fun w : E3 => w 0) h
  have h1 : x * (holeRadius 3 * Real.cos s) = 0 := by
    simpa [hv1] using congrArg (fun w : E3 => w 1) h
  have h2 : x * holeRadius 3 = 0 := by
    linear_combination Real.sin s * h0 + Real.cos s * h1 -
      x * holeRadius 3 * Real.sin_sq_add_cos_sq s
  exact ⟨(mul_eq_zero.1 h2).resolve_right (holeRadius_pos b).ne', hy⟩

/-- The boundary circle of a hole crosses the double of a chord transversally. -/
theorem transverse_holeLoop_chordLoop (b : Fin 3) (t : ℝ) {s s' : ℝ}
    (he : holeLoop 3 b (Circle.exp s) = chordLoop b t (Circle.exp s')) :
    LinearIndependent ℝ ![velocity (holeLoop 3 b) s, velocity (chordLoop b t) s'] := by
  have hu := eq_one_of_chordLoop_eq_holeLoop he.symm
  have hs : Real.sin s' = 0 := by
    have := congrArg (fun z : Circle => (z : ℂ).im) hu
    simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] using this
  obtain ⟨v, hv, -, hv0, hv'⟩ := exists_hasDerivAt_chordLoop b t s'
  exact transverse_holeLoop_of_vertical b (contMDiff_chordLoop b t) he hv hv0 (hv' hs).1 (hv' hs).2

/-- Curves of two colours cross transversally. -/
theorem transverse_stabilisingCurve :
    ∀ c c', c ≠ c' → ∀ i j s t,
      stabilisingCurve c i (Circle.exp s) = stabilisingCurve c' j (Circle.exp t) →
      LinearIndependent ℝ
        ![velocity (stabilisingCurve c i) s, velocity (stabilisingCurve c' j) t] := by
  intro c c' hc i j s t he
  obtain rfl : i = j := by
    by_contra hne
    exact disjoint_left.1 (disjoint_blocks_stabilisingCurve i j c c' hne) (mem_range_self _)
      ⟨_, he.symm⟩
  rcases stabilisingCurve_cases c i with ⟨h0, h⟩ | ⟨h0, h⟩ | ⟨h0, h⟩ <;>
    rcases stabilisingCurve_cases c' i with ⟨h1, h'⟩ | ⟨h1, h'⟩ | ⟨h1, h'⟩ <;>
    rw [h, h'] at he ⊢
  · exact absurd (h0.trans h1.symm) hc
  · exact transverse_holeLoop_chordLoop i (-1) he
  · exact transverse_holeLoop_chordLoop i 1 he
  · exact LinearIndependent.pair_symm_iff.1 (transverse_holeLoop_chordLoop i (-1) he.symm)
  · exact absurd (h0.trans h1.symm) hc
  · exact absurd ((chordLoop_eq_iff i).1 he).1 (by norm_num)
  · exact LinearIndependent.pair_symm_iff.1 (transverse_holeLoop_chordLoop i 1 he.symm)
  · exact absurd ((chordLoop_eq_iff i).1 he).1 (by norm_num)
  · exact absurd (h0.trans h1.symm) hc

/-- No point lies on curves of all three colours. -/
theorem noTriple_stabilisingCurve :
    ∀ i j l, Disjoint (range (stabilisingCurve 0 i) ∩ range (stabilisingCurve 1 j))
      (range (stabilisingCurve 2 l)) := by
  intro i j l
  rw [disjoint_left]
  rintro _ ⟨⟨u, rfl⟩, v, hv⟩ ⟨w, hw⟩
  have key : ∀ {a a' c c'}, (∃ x, x ∈ range (stabilisingCurve c a) ∧
      x ∈ range (stabilisingCurve c' a')) → a = a' := fun {a a' c c'} ⟨x, h1, h2⟩ => by
    by_contra hne
    exact disjoint_left.1 (disjoint_blocks_stabilisingCurve a a' c c' hne) h1 h2
  obtain rfl : i = j := key ⟨_, mem_range_self u, v, hv⟩
  obtain rfl : i = l := key ⟨_, mem_range_self u, w, hw⟩
  fin_cases i <;> simp [stabilisingCurve] at hv hw
  · exact absurd ((chordLoop_eq_iff _).1 (hv.trans hw.symm)).1 (by norm_num)
  · exact absurd ((chordLoop_eq_iff _).1 hw).1 (by norm_num)
  · exact absurd ((chordLoop_eq_iff _).1 hv).1 (by norm_num)

/-- The annulus of the doubles of the chords of the hole `b` between the parameters `-1`, `1`. -/
def chordBand (b : Fin 3) (p : Circle × ℝ) : standard 3 :=
  chordLoop b (2 * p.2 - 1) p.1

/-- The first end of the annulus. -/
theorem range_chordBand_zero (b : Fin 3) :
    range (fun u => chordBand b (u, 0)) = range (stabilisingCurve (b + 1) b) := by
  fin_cases b <;> simp [stabilisingCurve, chordBand]

/-- The second end of the annulus. -/
theorem range_chordBand_one (b : Fin 3) :
    range (fun u => chordBand b (u, 1)) = range (stabilisingCurve (b + 2) b) := by
  fin_cases b <;> norm_num [stabilisingCurve, chordBand, Fin.ext_iff]

/-- The annulus is embedded. -/
theorem injective_chordBand (b : Fin 3) : Injective (chordBand b) := fun p q h => by
  obtain ⟨h1, h2⟩ := (chordLoop_eq_iff b).1 h
  exact Prod.ext h2 (by linarith)

/-- The boundary circle of the hole crosses the annulus in one arc. -/
theorem image_chordBand_inter_holeLoop (b : Fin 3) :
    chordBand b '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ range (holeLoop 3 b) =
      chordBand b '' ({1} ×ˢ Icc (0 : ℝ) 1) := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨⟨p, ⟨-, hp⟩, rfl⟩, z, hz⟩
    exact ⟨p, ⟨eq_one_of_chordLoop_eq_holeLoop hz.symm, hp⟩, rfl⟩
  · rintro _ ⟨⟨u, s⟩, ⟨rfl : u = 1, hs⟩, rfl⟩
    exact ⟨⟨_, ⟨mem_univ _, hs⟩, rfl⟩, chordLoop_one_mem_range b _⟩

/-- The annulus misses the curves of the other blocks. -/
theorem disjoint_chordBand_stabilisingCurve (b : Fin 3) :
    ∀ b' c, b' ≠ b →
      Disjoint (chordBand b '' (univ ×ˢ Icc (0 : ℝ) 1)) (range (stabilisingCurve c b')) := by
  intro b' c hne
  rw [disjoint_left]
  rintro _ ⟨p, -, rfl⟩ ⟨v, hv⟩
  refine hne (eq_of_abs_sub_le (abs_stabilisingCurve_sub_le c b' v) ?_)
  rw [hv]
  simpa [chordBand, chordLoop, chordParam] using abs_chordX_sub_le b (2 * p.2 - 1)

/-- The annulus is smooth. -/
theorem contMDiff_chordBand (b : Fin 3) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ (chordBand b) := by
  refine contMDiff_standard_of_comp_val 3 ((contMDiff_chordFamily b).comp
    (f := fun p : Circle × ℝ => (p.1, 2 * p.2 - 1)) (contMDiff_fst.prodMk ?_))
  exact (ContDiff.contMDiff (by fun_prop : ContDiff ℝ ∞ fun s : ℝ => 2 * s - 1)).comp contMDiff_snd

/-- The annulus is smoothly embedded. -/
theorem isLocalDiffeomorph_chordBand (b : Fin 3) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ (chordBand b) := by
  rintro ⟨z, s⟩
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall (contMDiff_chordBand b)) ?_
  set E : ℝ × ℝ → Circle × ℝ := fun p => (Circle.exp p.1, p.2) with hE
  have hEs : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ)) ∞ E :=
    (contMDiff_circleExp.comp contDiff_fst.contMDiff).prodMk contDiff_snd.contMDiff
  have hP : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E3) (fun p => (chordBand b (E p) : E3)) (θ, s) _ :=
    (((contMDiff_standard_val 3).comp
      ((contMDiff_chordBand b).comp hEs)).mdifferentiableAt (by simp)).hasMFDerivAt
  set L : ℝ × ℝ →L[ℝ] E3 :=
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E3) (fun p => (chordBand b (E p) : E3)) (θ, s)
  have hL : HasFDerivAt (fun p => (chordBand b (E p) : E3)) L (θ, s) := hP.hasFDerivAt
  obtain ⟨v, hv, hv0, hvx, -⟩ := exists_hasDerivAt_chordLoop b (2 * s - 1) θ
  have h1 : L (1, 0) = v :=
    (hL.comp_hasDerivAt_of_eq θ
      (((hasDerivAt_id θ).prodMk (hasDerivAt_const θ s)) :
        HasDerivAt (fun x : ℝ => (x, s)) (1, 0) θ) rfl).unique hv
  obtain ⟨d, hd, hder⟩ := hasDerivAt_chordX b (2 * s - 1)
  have h2 : L (0, 1) 0 = d * 2 := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt s
      (hL.comp_hasDerivAt_of_eq s
        (((hasDerivAt_const s θ).prodMk (hasDerivAt_id s)) :
          HasDerivAt (fun x : ℝ => (θ, x)) (0, 1) s) rfl)
    refine h.unique ?_
    simpa [chordBand, hE, chordLoop, chordParam, Function.comp_def] using
      hder.comp s (((hasDerivAt_id s).const_mul 2).sub_const 1)
  have hinjL : Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun w hw => ?_
    have e : L w = w.1 • L (1, 0) + w.2 • L (0, 1) := by
      rw [← map_smul, ← map_smul, ← map_add]
      simp
    rw [e, h1] at hw
    have hw2 : w.2 = 0 := by
      have h3 : w.2 * (d * 2) = 0 := by simpa [hvx, h2] using congrArg (fun u : E3 => u 0) hw
      exact (mul_eq_zero.1 h3).resolve_right (by positivity)
    simp only [hw2, zero_smul, add_zero, smul_eq_zero, hv0, or_false] at hw
    exact Prod.ext hw hw2
  set A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℝ :=
    mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod 𝓘(ℝ)) E (θ, s)
  set B : EuclideanSpace ℝ (Fin 1) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) (chordBand b) (E (θ, s))
  set C : EuclideanSpace ℝ (Fin 2) →L[ℝ] E3 :=
    mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : standard 3 → E3) (chordBand b (E (θ, s)))
  have hcomp : L = C.comp (B.comp A) :=
    hasMFDerivAt_unique hP
      (((contMDiff_standard_val 3).mdifferentiableAt (by simp)).hasMFDerivAt.comp
      (θ, s) ((((contMDiff_chordBand b).mdifferentiableAt (by simp)).hasMFDerivAt).comp (θ, s)
        (hEs.mdifferentiableAt (by simp)).hasMFDerivAt))
  have hBA : Injective (B.comp A) := fun x y h => hinjL (by
    simp only [hcomp, ContinuousLinearMap.comp_apply] at h ⊢
    rw [h])
  have hdim : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp
  have hdim' : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℝ) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp
  have hsurj : Surjective B.toLinearMap := (Function.Surjective.of_comp (g := A)
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := (B.comp A).toLinearMap)).1 hBA))
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim').2 hsurj, hsurj⟩

end HandleCalculus.DiagramModels

end
