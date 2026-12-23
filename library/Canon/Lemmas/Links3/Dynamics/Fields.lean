/-
Two vector fields on `ℝ³`: a linear saddle, and a field with a trajectory between two zeros.
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.IntegralCurve.Basic

/-!
# A saddle, and a field with a trajectory between two zeros

The field `(x, y, z) ↦ (1 - x², y, -z)` of `ℝ³` vanishes at `(-1, 0, 0)`, where one direction is
contracted and two are expanded, and at `(1, 0, 0)`, where two are contracted and one is expanded.
These are zeros of index one and of index two of a gradient-like field, and the open segment between
them is a trajectory.
-/

open Filter Set
open scoped Manifold Topology

namespace Published3.Dynamics

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- In a vector space the trajectories of a vector field are the solutions of the differential
equation. -/
theorem isMIntegralCurveOn_iff_hasDerivWithinAt {v : F → F} {γ : ℝ → F} {s : Set ℝ} :
    IsMIntegralCurveOn (I := 𝓘(ℝ, F)) γ v s ↔ ∀ t ∈ s, HasDerivWithinAt γ (v (γ t)) s t := by
  refine forall₂_congr fun t _ => ?_
  have h : (1 : ℝ →L[ℝ] ℝ).smulRight (v (γ t)) =
      ContinuousLinearMap.toSpanSingleton ℝ (v (γ t)) := by
    ext; simp
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt, ← h]
  exact hasMFDerivWithinAt_iff_hasFDerivWithinAt

/-- The first component of a differentiable curve. -/
theorem hasDerivWithinAt_fst {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ → F × G}
    {f' : F × G} {s : Set ℝ} {t : ℝ} (h : HasDerivWithinAt f f' s t) :
    HasDerivWithinAt (fun t => (f t).1) f'.1 s t := by
  simpa using h.hasFDerivWithinAt.fst.hasDerivWithinAt

/-- The second component of a differentiable curve. -/
theorem hasDerivWithinAt_snd {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ → F × G}
    {f' : F × G} {s : Set ℝ} {t : ℝ} (h : HasDerivWithinAt f f' s t) :
    HasDerivWithinAt (fun t => (f t).2) f'.2 s t := by
  simpa using h.hasFDerivWithinAt.snd.hasDerivWithinAt

/-- A curve run backwards. -/
theorem hasDerivWithinAt_comp_neg {f : ℝ → F} {f' : F} {t : ℝ}
    (h : HasDerivWithinAt f f' (Iic 0) (-t)) :
    HasDerivWithinAt (fun t => f (-t)) (-f') (Ici 0) t := by
  simpa [Function.comp_def] using h.scomp t (hasDerivAt_neg t).hasDerivWithinAt
    (s := Ici 0) (fun s hs => by simpa using hs)

/-- The linear saddle `(x, y, z) ↦ (-x, y, z)` of `ℝ³`, half the gradient of `-x² + y² + z²`: its
zero has index one. -/
def saddle (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-x.1, x.2)

/-- A field with two zeros: `(-1, 0, 0)`, of index one, and `(1, 0, 0)`, of index two. -/
def link (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 - x.1 ^ 2, x.2.1, -x.2.2)

/-- A trajectory of the field `link`. -/
noncomputable def linkCurve (k t : ℝ) : ℝ × ℝ × ℝ :=
  (1 - 2 / (k * Real.exp (2 * t) + 1), 0)

variable {k : ℝ}

/-- The curve `linkCurve k` is a trajectory of the field `link`. -/
theorem isMIntegralCurve_linkCurve (hk : 0 < k) :
    IsMIntegralCurve (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (linkCurve k) link := by
  refine isMIntegralCurve_iff_isMIntegralCurveOn.2
    (isMIntegralCurveOn_iff_hasDerivWithinAt.2 fun t _ => ?_)
  have h0 : k * Real.exp (2 * t) + 1 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t => k * Real.exp (2 * t) + 1) (k * (Real.exp (2 * t) * 2)) t := by
    simpa using ((((hasDerivAt_id t).const_mul 2).exp).const_mul k).add_const 1
  have h2 := (HasDerivAt.div (hasDerivAt_const t (2 : ℝ)) h1 h0).const_sub 1
  have h3 : -((0 * (k * Real.exp (2 * t) + 1) - 2 * (k * (Real.exp (2 * t) * 2))) /
      (k * Real.exp (2 * t) + 1) ^ 2) = 1 - (1 - 2 / (k * Real.exp (2 * t) + 1)) ^ 2 := by
    field_simp
    ring
  rw [h3] at h2
  have h4 : link (linkCurve k t) =
      (1 - (1 - 2 / (k * Real.exp (2 * t) + 1)) ^ 2, (0 : ℝ × ℝ)) :=
    Prod.ext rfl (Prod.ext rfl neg_zero)
  exact h4 ▸ HasDerivWithinAt.prodMk h2.hasDerivWithinAt
    (hasDerivWithinAt_const t univ (0 : ℝ × ℝ))

/-- It starts at the zero of index one. -/
theorem tendsto_linkCurve_atBot : Tendsto (linkCurve k) atBot (𝓝 (-1, 0, 0)) := by
  have h1 : Tendsto (fun t : ℝ => Real.exp (2 * t)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot two_pos)
  have h2 : Tendsto (fun t : ℝ => 1 - 2 / (k * Real.exp (2 * t) + 1)) atBot
      (𝓝 (1 - 2 / (k * 0 + 1))) :=
    ((tendsto_const_nhds (x := (2 : ℝ))).div ((h1.const_mul k).add_const 1) (by simp)).const_sub 1
  rw [show (1 : ℝ) - 2 / (k * 0 + 1) = -1 by norm_num] at h2
  exact h2.prodMk_nhds tendsto_const_nhds

/-- It ends at the zero of index two. -/
theorem tendsto_linkCurve_atTop (hk : 0 < k) : Tendsto (linkCurve k) atTop (𝓝 (1, 0, 0)) := by
  have h1 : Tendsto (fun t : ℝ => k * Real.exp (2 * t) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 ((Real.tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop two_pos)).const_mul_atTop hk)
  have h2 := (h1.const_div_atTop 2).const_sub 1
  rw [sub_zero] at h2
  exact h2.prodMk_nhds tendsto_const_nhds

/-- Its position at the time zero. -/
theorem linkCurve_zero (hk : 0 < k) : linkCurve k 0 = ((k - 1) / (k + 1), 0) := by
  refine Prod.ext ?_ rfl
  have : k + 1 ≠ 0 := by positivity
  simp only [linkCurve, mul_zero, Real.exp_zero, mul_one]
  field_simp
  ring

/-- If it starts on the positive side of the origin, it stays there. -/
theorem linkCurve_ne_zero_of_nonneg (hk : 1 < k) {t : ℝ} (ht : 0 ≤ t) : linkCurve k t ≠ 0 := by
  intro h
  have h1 : 1 - 2 / (k * Real.exp (2 * t) + 1) = 0 := congrArg Prod.fst h
  have h2 : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
  have h3 : 1 < k * Real.exp (2 * t) := by nlinarith
  have h4 : k * Real.exp (2 * t) + 1 ≠ 0 := by linarith
  field_simp at h1
  linarith

/-- If it ends on the negative side of the origin, it was there before. -/
theorem linkCurve_ne_zero_of_nonpos (hk : 0 < k) (hk' : k < 1) {t : ℝ} (ht : t ≤ 0) :
    linkCurve k t ≠ 0 := by
  intro h
  have h1 : 1 - 2 / (k * Real.exp (2 * t) + 1) = 0 := congrArg Prod.fst h
  have h2 : Real.exp (2 * t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h3 : k * Real.exp (2 * t) < 1 := by nlinarith [Real.exp_pos (2 * t)]
  have h4 : k * Real.exp (2 * t) + 1 ≠ 0 := by positivity
  field_simp at h1
  linarith

end Published3.Dynamics
