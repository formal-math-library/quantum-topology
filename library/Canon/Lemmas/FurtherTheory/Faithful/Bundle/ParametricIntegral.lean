/-
Parametric integrals of functions that are smooth near a segment.
-/
import Canon.Lemmas.Analysis.ConvexPrimitive

/-!
# Integrals over the unit interval with a parameter

The integral over the unit interval of a function that is smooth at the points `(x, t)` with `t` in
the interval is smooth at `x`, and its derivative is the integral of the derivative.

## Main results

* `FurtherTheory.Faithful.hasFDerivAt_integral`: the derivative.
* `FurtherTheory.Faithful.contDiffAt_integral`: smoothness.
* `FurtherTheory.Faithful.fderiv_integral_integral_sub`: the exterior derivative of an integral over
  a square is given by integrals over its sides.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

namespace FurtherTheory.Faithful

universe u

variable {E V : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- What holds near the points `(x, t)` with `t` in the unit interval holds at all `(y, t)` with
`y` near `x`. -/
theorem eventually_forall_Icc {E : Type*} [TopologicalSpace E] {p : E × ℝ → Prop} {x : E}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ z in 𝓝 (x, t), p z) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc (0 : ℝ) 1, p (y, t) :=
  isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => h t ht

/-- Differentiation under the integral sign. -/
theorem hasFDerivAt_integral {f : E × ℝ → V} {x : E}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 f (x, t)) :
    HasFDerivAt (fun y => ∫ t in (0 : ℝ)..1, f (y, t))
      (∫ t in (0 : ℝ)..1, (fderiv ℝ f (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1
    (eventually_forall_Icc fun t ht => (h t ht).eventually (by simp))
  have hu : UniqueDiffOn ℝ (Metric.ball x r ×ˢ Icc (0 : ℝ) 1) :=
    Metric.isOpen_ball.uniqueDiffOn.prod (uniqueDiffOn_Icc zero_lt_one)
  have hx := Metric.mem_ball_self hr (x := x)
  have hd := ConvexPrimitive.hasFDerivWithinAt_integral (convex_ball x r)
    Metric.isOpen_ball.uniqueDiffOn (f := f)
    (fun z hz => (hb z.1 hz.1 z.2 hz.2).contDiffWithinAt) hx
  refine (hd.hasFDerivAt (Metric.isOpen_ball.mem_nhds hx)).congr_fderiv ?_
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  rw [((h t ht).differentiableAt (by simp)).fderivWithin (hu _ ⟨hx, ht⟩)]

/-- The derivative along a vector of an integral with a parameter. -/
theorem fderiv_integral {f : E × ℝ → V} {x : E}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 f (x, t)) (v : E) :
    fderiv ℝ (fun y => ∫ t in (0 : ℝ)..1, f (y, t)) x v =
      ∫ t in (0 : ℝ)..1, fderiv ℝ f (x, t) (v, 0) := by
  rw [(hasFDerivAt_integral h).fderiv, ContinuousLinearMap.intervalIntegral_apply]
  · rfl
  · refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one fun t ht => ?_
    have h1 : ContinuousAt (fderiv ℝ f) (x, t) :=
      ((h t ht).fderiv_right (m := 0) (by simp)).continuousAt
    exact ((h1.comp (f := fun t : ℝ => (x, t)) (by fun_prop)).clm_comp
      continuousAt_const).continuousWithinAt

/-- The integral of a smooth function over the unit interval is a smooth function of the
parameter. -/
theorem contDiffAt_integral {f : E × ℝ → V} {x : E}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ f (x, t)) :
    ContDiffAt ℝ ∞ (fun y => ∫ t in (0 : ℝ)..1, f (y, t)) x := by
  rw [contDiffAt_infty]
  intro m
  induction m generalizing V with
  | zero =>
    have h1 := eventually_forall_Icc fun t ht =>
      ((h t ht).of_le (m := 1) (by simp)).eventually (by simp)
    exact contDiffAt_zero.2 ⟨_, h1, fun y hy =>
      (hasFDerivAt_integral hy).continuousAt.continuousWithinAt⟩
  | succ m ih =>
    have h1 := eventually_forall_Icc fun t ht =>
      ((h t ht).of_le (m := 1) (by simp)).eventually (by simp)
    exact contDiffAt_succ_iff_hasFDerivAt.2 ⟨_, ⟨_, h1, fun y hy => hasFDerivAt_integral hy⟩,
      ih fun t ht => ((h t ht).fderiv_right (by simp)).clm_comp contDiffAt_const⟩

variable {P F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The derivative of a function of two variables along the first one. -/
theorem fderiv_left {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : P × ℝ → F} {p : P} {t : ℝ} (hf : DifferentiableAt ℝ f (p, t)) (v : P) :
    fderiv ℝ f (p, t) (v, 0) = fderiv ℝ (fun q => f (q, t)) p v := by
  have h := HasFDerivAt.comp (g := f) (f := fun q => (q, t)) p hf.hasFDerivAt
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) p t)
  exact congrArg (fun L : P →L[ℝ] F => L v) h.fderiv.symm

/-- The integral over the unit interval of the derivative along the interval. -/
theorem integral_fderiv_snd [CompleteSpace F] {f : P × ℝ → F} {p : P}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 f (p, t)) :
    ∫ t in (0 : ℝ)..1, fderiv ℝ f (p, t) (0, 1) = f (p, 1) - f (p, 0) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => f (p, t)) (fun t ht => ?_) ?_
  · rw [uIcc_of_le zero_le_one] at ht
    exact ((h t ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t p).prodMk (hasDerivAt_id t))
  · refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one fun t ht => ?_
    have h1 : ContinuousAt (fderiv ℝ f) (p, t) :=
      ((h t ht).fderiv_right (m := 0) (by simp)).continuousAt
    exact ((h1.comp (f := fun t : ℝ => (p, t)) (by fun_prop)).clm_apply
      continuousAt_const).continuousWithinAt

/-- A function that is smooth near a segment is integrable on it. -/
theorem intervalIntegrable_of_contDiffAt {f : P × ℝ → F} {p : P}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ f (p, t)) :
    IntervalIntegrable (fun t => f (p, t)) volume 0 1 :=
  ContinuousOn.intervalIntegrable_of_Icc zero_le_one fun t ht =>
    ((h t ht).continuousAt.comp (f := fun t : ℝ => (p, t)) (by fun_prop)).continuousWithinAt

/-- The derivative of a smooth function along a vector is smooth. -/
theorem contDiffAt_fderiv_apply {f : P → F} {p : P} (h : ContDiffAt ℝ ∞ f p) (v : P) :
    ContDiffAt ℝ ∞ (fun q => fderiv ℝ f q v) p :=
  (h.fderiv_right (by simp)).clm_apply contDiffAt_const

/-- The derivative along a vector of a double integral with a parameter. -/
theorem fderiv_integral_integral {Y : (P × ℝ) × ℝ → F} {p : P}
    (hY : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ Y ((p, s), t)) (v : P) :
    fderiv ℝ (fun p => ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, Y ((p, s), t)) p v =
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, fderiv ℝ Y ((p, s), t) ((v, 0), 0) := by
  have h1 := fderiv_integral (f := fun z : P × ℝ => ∫ t in (0 : ℝ)..1, Y (z, t)) (x := p)
    (fun s hs => (contDiffAt_integral (hY s hs)).of_le (by simp)) v
  rw [h1]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le zero_le_one] at hs
  exact fderiv_integral (fun t ht => (hY s hs t ht).of_le (by simp)) _

/-- The difference of the integrals over two opposite sides of a square, as an integral over the
square. -/
theorem integral_sub_integral [CompleteSpace F] {X Z W : (P × ℝ) × ℝ → F} {p : P}
    (hX : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ X ((p, s), t))
    (hZ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ Z ((p, s), t))
    (hZ' : ∀ s ∈ Icc (0 : ℝ) 1, Z ((p, s), 1) = Z ((p, s), 0))
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      W ((p, s), t) = fderiv ℝ X ((p, s), t) ((0, 1), 0) - fderiv ℝ Z ((p, s), t) (0, 1)) :
    (∫ t in (0 : ℝ)..1, X ((p, 1), t)) - ∫ t in (0 : ℝ)..1, X ((p, 0), t) =
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, W ((p, s), t) := by
  rw [← integral_fderiv_snd (f := fun z : P × ℝ => ∫ t in (0 : ℝ)..1, X (z, t)) (p := p)
    fun s hs => (contDiffAt_integral (hX s hs)).of_le (by simp)]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le zero_le_one] at hs
  have hz := integral_fderiv_snd (f := Z) fun t ht => (hZ s hs t ht).of_le (by simp)
  rw [hZ' s hs, sub_self] at hz
  have e := fderiv_integral (fun t ht => (hX s hs t ht).of_le (by simp)) ((0 : P), (1 : ℝ))
  rw [e, intervalIntegral.integral_congr fun t ht => h s hs t (by
    rwa [uIcc_of_le zero_le_one] at ht), intervalIntegral.integral_sub, hz, sub_zero]
  · exact intervalIntegrable_of_contDiffAt fun t ht => contDiffAt_fderiv_apply (hX s hs t ht) _
  · exact intervalIntegrable_of_contDiffAt fun t ht => contDiffAt_fderiv_apply (hZ s hs t ht) _

/-- **Transgression over a square**: if a combination of derivatives vanishes, then the exterior
derivative of an integral over the square is given by integrals over its sides. -/
theorem fderiv_integral_integral_sub [CompleteSpace F] {Y Y' X Z : (P × ℝ) × ℝ → F} {p v w : P}
    (hY : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ Y ((p, s), t))
    (hY' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ Y' ((p, s), t))
    (hX : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ X ((p, s), t))
    (hZ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ Z ((p, s), t))
    (hZ' : ∀ s ∈ Icc (0 : ℝ) 1, Z ((p, s), 1) = Z ((p, s), 0))
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      fderiv ℝ Y ((p, s), t) ((v, 0), 0) - fderiv ℝ Y' ((p, s), t) ((w, 0), 0) +
        fderiv ℝ Z ((p, s), t) (0, 1) = fderiv ℝ X ((p, s), t) ((0, 1), 0)) :
    fderiv ℝ (fun p => ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, Y ((p, s), t)) p v -
        fderiv ℝ (fun p => ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, Y' ((p, s), t)) p w =
      (∫ t in (0 : ℝ)..1, X ((p, 1), t)) - ∫ t in (0 : ℝ)..1, X ((p, 0), t) := by
  rw [fderiv_integral_integral hY, fderiv_integral_integral hY',
    integral_sub_integral (W := fun z => fderiv ℝ Y z ((v, 0), 0) - fderiv ℝ Y' z ((w, 0), 0)) hX hZ
      hZ' fun s hs t ht => eq_sub_of_add_eq (h s hs t ht), ← intervalIntegral.integral_sub]
  · refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le zero_le_one] at hs
    exact (intervalIntegral.integral_sub
      (intervalIntegrable_of_contDiffAt fun t ht => contDiffAt_fderiv_apply (hY s hs t ht) _)
      (intervalIntegrable_of_contDiffAt fun t ht => contDiffAt_fderiv_apply (hY' s hs t ht) _)).symm
  · exact intervalIntegrable_of_contDiffAt
      (f := fun z : P × ℝ => ∫ t in (0 : ℝ)..1, fderiv ℝ Y (z, t) ((v, 0), 0)) fun s hs =>
      contDiffAt_integral fun t ht => contDiffAt_fderiv_apply (hY s hs t ht) _
  · exact intervalIntegrable_of_contDiffAt
      (f := fun z : P × ℝ => ∫ t in (0 : ℝ)..1, fderiv ℝ Y' (z, t) ((w, 0), 0)) fun s hs =>
      contDiffAt_integral fun t ht => contDiffAt_fderiv_apply (hY' s hs t ht) _

end FurtherTheory.Faithful
