/-
Bifold metrics near the singular set: descent, axes and cone angle.
-/
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Tactic
import Canon.InstantonFloer.Webs.Bifold
import Canon.Lemmas.GaugeAnalysis.BifoldSigns

/-!
# Bifold metrics as metrics off the singular set and as cones along it

A bifold metric gives each tangent vector of `M` off `S` one length, in whatever chart and at
whatever preimage it is read.  At a point with a non-trivial stabiliser the fixed directions are
orthogonal to the changed ones, no Riemannian metric of a smooth structure in which the chart is
differentiable pulls back to it, and along an edge of a flat chart the cone angle is `π`.

## Main results

* `GaugeAnalysis.BifoldCone.gram_eq_of_mfderiv_eq`: the metric descends to `M` off `S`.
* `GaugeAnalysis.BifoldCone.gram_eq_zero_of_sign_ne`: fixed and changed axes are orthogonal.
* `GaugeAnalysis.BifoldCone.gram_ne_pullback`: no metric of the target pulls back to a bifold metric.
* `GaugeAnalysis.BifoldCone.circle_length_flat`: a circle of radius `ρ` about an edge has length `πρ`.
-/

noncomputable section

namespace GaugeAnalysis

namespace BifoldCone

open scoped Manifold ContDiff Matrix Topology
open Set Filter InstantonWeb

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S}

/-- A sign change is the linear map with its signs on the diagonal. -/
def signMap (s : Fin n → ℤˣ) : Coord n →L[ℝ] Coord n :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun k => ((s k : ℤ) : ℝ) • EuclideanSpace.proj k)

/-- The linear map of a sign change is the sign change. -/
theorem coe_signMap (s : Fin n → ℤˣ) : ⇑(signMap s) = signAct s := by
  funext x
  ext k
  simp [signMap, signAct]

/-- A map applied to a vector in coordinates is its Jacobian matrix applied to them. -/
theorem jacobian_mulVec (ψ : Coord n → Coord n) (x v : Coord n) :
    jacobian ψ x *ᵥ ⇑v = ⇑(fderiv ℝ ψ x v) := by
  funext a
  conv_rhs => rw [show v = ∑ b, v b • EuclideanSpace.single b (1 : ℝ) by
    ext k; simp [Pi.single_apply]]
  simp [Matrix.mulVec, dotProduct, jacobian, mul_comm]

/-- A bifold metric gives each tangent vector of `M` off the singular set one squared length,
independently of the chart and of the preimage in which it is read. -/
theorem gram_eq_of_mfderiv_eq (g : BifoldMetric A) {i j : A.Index} {x y : Coord n}
    (hx : x ∈ A.domain i) (hy : A.IsRegularPoint j y) (he : A.chart i x = A.chart j y)
    {v w : Coord n}
    (hv : mfderiv 𝓘(ℝ, Coord n) I (A.chart i) x v =
      mfderiv 𝓘(ℝ, Coord n) I (A.chart j) y w) :
    ⇑v ⬝ᵥ g.gram i x *ᵥ ⇑v = ⇑w ⬝ᵥ g.gram j y *ᵥ ⇑w := by
  obtain ⟨U, ψ, hU, hxU, hUi, rfl, hmaps, hψ, hc⟩ :=
    A.exists_lift i j x hx y hy.1 he
  have hl : A.IsLift i j U ψ := ⟨hU, hUi, hmaps, hψ, hc⟩
  have hd : DifferentiableAt ℝ ψ x :=
    (hψ.differentiableOn (by simp) x hxU).differentiableAt (hU.mem_nhds hxU)
  have heq : A.chart j ∘ ψ =ᶠ[𝓝 x] A.chart i := by
    filter_upwards [hU.mem_nhds hxU] with q hq
    exact hc q hq
  have hwv : fderiv ℝ ψ x v = w := by
    apply (A.bijective_mfderiv j _ hy.1 hy.2).injective
    rw [← hv, ← heq.mfderiv_eq, mfderiv_comp x
      ((A.contMDiffAt_chart j _ hy.1 hy.2).mdifferentiableAt (by simp))
      (mdifferentiableAt_iff_differentiableAt.2 hd), mfderiv_eq_fderiv]
    rfl
  rw [← g.gram_lift i j U ψ hl x hxU, ← hwv, ← jacobian_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (⇑v), Matrix.vecMul_transpose]

/-- At a point fixed by a sign change, an axis that it changes is orthogonal to one that it
keeps: an edge is orthogonal to its normal discs. -/
theorem gram_eq_zero_of_sign_ne (g : BifoldMetric A) {i : A.Index} {x : Coord n}
    (hx : x ∈ A.domain i) {s : Fin n → ℤˣ} (hs : s ∈ signGroup (A.axes i))
    (hfix : signAct s x = x) {a b : Fin n} (hab : s a ≠ s b) : g.gram i x a b = 0 := by
  have h := congrFun (congrFun (g.gram_lift i i _ _ (isLift_signAct i hs) x hx) a) b
  rw [jacobian_signAct, hfix, Matrix.diagonal_transpose, Matrix.mul_diagonal,
    Matrix.diagonal_mul] at h
  rcases Int.units_eq_one_or (s a) with ha | ha <;>
    rcases Int.units_eq_one_or (s b) with hb | hb <;>
      simp [ha, hb] at hab h ⊢ <;> linarith

/-- The metric is invariant under the local group. -/
theorem gram_signAct (g : BifoldMetric A) {i : A.Index} {x : Coord n} (hx : x ∈ A.domain i)
    {s : Fin n → ℤˣ} (hs : s ∈ signGroup (A.axes i)) (a b : Fin n) :
    g.gram i x a b = ((s a : ℤ) : ℝ) * g.gram i (signAct s x) a b * ((s b : ℤ) : ℝ) := by
  rw [← g.gram_lift i i _ _ (isLift_signAct i hs) x hx, jacobian_signAct,
    Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- A chart which is differentiable at a point with a non-trivial stabiliser kills a changed
axis, so no form on the target pulls back to a bifold metric there: bifold metrics are not the
restrictions of Riemannian metrics of `M`. -/
theorem gram_ne_pullback {S : Set (Coord n)} {A : BifoldAtlas n 𝓘(ℝ, Coord n) (Coord n) S}
    (g : BifoldMetric A) {i : A.Index} {x : Coord n} (hx : x ∈ A.domain i)
    (hS : ¬ IsFree (A.axes i) x) (hd : DifferentiableAt ℝ (A.chart i) x)
    (G : Matrix (Fin n) (Fin n) ℝ) :
    g.gram i x ≠ (jacobian (A.chart i) x)ᵀ * G * jacobian (A.chart i) x := by
  obtain ⟨s, hs, hfix, hs1⟩ : ∃ s ∈ signGroup (A.axes i), signAct s x = x ∧ s ≠ 1 := by
    by_contra h
    exact hS fun s hs he => by_contra fun h1 => h ⟨s, hs, he, h1⟩
  obtain ⟨k, hk⟩ : ∃ k, s k = -1 := by
    by_contra h
    exact hs1 (funext fun k => (Int.units_eq_one_or (s k)).resolve_right fun e => h ⟨k, e⟩)
  set e : Coord n := EuclideanSpace.single k 1 with hedef
  have hse : ∀ c : ℝ, signAct s (x + c • e) = x + (-c) • e := fun c => by
    rw [← coe_signMap, map_add, map_smul, coe_signMap, hfix]
    congr 1
    ext l
    rcases eq_or_ne l k with rfl | h
    · simp [e, signAct, hk]
    · simp [e, signAct, h]
  have hline : HasDerivAt (fun c : ℝ => A.chart i (x + c • e))
      (fderiv ℝ (A.chart i) x e) 0 := by
    have h0 : HasDerivAt (fun c : ℝ => x + c • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
    exact HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hd.hasFDerivAt h0 (by simp)
  have hev : (fun c : ℝ => A.chart i (x + (-c) • e)) =ᶠ[𝓝 0]
      fun c : ℝ => A.chart i (x + c • e) := by
    have hmem : ∀ᶠ c : ℝ in 𝓝 0, x + c • e ∈ A.domain i :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
        ((A.isOpen_domain i).mem_nhds (by simpa using hx))
    filter_upwards [hmem] with c hc
    exact ((A.chart_eq_iff i _ hc _ (hse c ▸ A.stable_domain i s hs hc)).2
      ⟨s, hs, (hse c).symm⟩).symm
  have hneg : HasDerivAt (fun c : ℝ => A.chart i (x + c • e))
      (-fderiv ℝ (A.chart i) x e) 0 := by
    refine (HasDerivAt.congr_of_eventuallyEq ?_ hev.symm)
    simpa [Function.comp_def] using
      (show HasDerivAt (fun c : ℝ => A.chart i (x + c • e)) (fderiv ℝ (A.chart i) x e) (-0)
        by simpa using hline).scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  have hzero : fderiv ℝ (A.chart i) x e = 0 := by
    have h2 : (2 : ℝ) • fderiv ℝ (A.chart i) x e = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.1 (hline.unique hneg)
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  intro h
  have hpos := (g.posDef_gram i x hx).diag_pos (i := k)
  have hcol : ∀ a, jacobian (A.chart i) x a k = 0 := fun a => by
    simp [jacobian, e] at hzero ⊢
    simp [hzero]
  rw [h] at hpos
  simp [Matrix.mul_apply, hcol] at hpos

/-- The circle of radius `ρ` about the axis `0` at the height `t`, in the coordinates of a
chart along an edge. -/
def circlePath (t ρ θ : ℝ) : Coord 3 :=
  WithLp.toLp 2 ![t, ρ * Real.cos θ, ρ * Real.sin θ]

/-- The velocity of the circle. -/
theorem hasDerivAt_circlePath (t ρ θ : ℝ) :
    HasDerivAt (circlePath t ρ)
      (WithLp.toLp 2 ![0, -(ρ * Real.sin θ), ρ * Real.cos θ]) θ := by
  have h : HasDerivAt (fun u => ![t, ρ * Real.cos u, ρ * Real.sin u])
      ![0, -(ρ * Real.sin θ), ρ * Real.cos θ] θ := by
    refine hasDerivAt_pi.2 fun k => ?_
    fin_cases k
    · exact hasDerivAt_const θ t
    · simpa [mul_neg] using (Real.hasDerivAt_cos θ).const_mul ρ
    · exact (Real.hasDerivAt_sin θ).const_mul ρ
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp_hasDerivAt θ h

section Edge

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}
  {A : BifoldAtlas 3 I M S} {i : A.Index} (hax : A.axes i = {1, 2}) {t ρ : ℝ}
  (hdom : ∀ θ, circlePath t ρ θ ∈ A.domain i)

include hax hdom in
/-- In a chart along an edge the image of the circle closes up after half a turn. -/
theorem chart_circlePath_pi (θ : ℝ) :
    A.chart i (circlePath t ρ (θ + Real.pi)) = A.chart i (circlePath t ρ θ) := by
  refine ((A.chart_eq_iff i _ (hdom θ) _ (hdom _)).2 ⟨![1, -1, -1], ?_, ?_⟩).symm
  · rw [hax]
    simp only [signGroup, mem_ofPred_eq]
    decide
  · ext k
    fin_cases k <;> simp [circlePath, signAct]

include hax hdom in
/-- Before half a turn the image of the circle does not return. -/
theorem injOn_chart_circlePath (hρ : 0 < ρ) :
    InjOn (fun θ => A.chart i (circlePath t ρ θ)) (Ico 0 Real.pi) := by
  intro a ha b hb h
  obtain ⟨s, hs, he⟩ := (A.chart_eq_iff i _ (hdom a) _ (hdom b)).1 h
  rw [hax] at hs
  have h0 : s = 1 ∨ s = ![1, -1, -1] := by
    simp only [signGroup, mem_ofPred_eq] at hs
    clear he
    revert s
    decide
  have h1 := congrArg (fun y : Coord 3 => y 1) he
  have h2 := congrArg (fun y : Coord 3 => y 2) he
  rcases h0 with rfl | rfl
  · simp [circlePath, signAct, hρ.ne'] at h1
    exact (Real.injOn_cos ⟨ha.1, ha.2.le⟩ ⟨hb.1, hb.2.le⟩ h1.symm)
  · simp [circlePath, signAct, ← mul_neg, hρ.ne'] at h1 h2
    have hsa := Real.sin_nonneg_of_nonneg_of_le_pi ha.1 ha.2.le
    have hsb := Real.sin_nonneg_of_nonneg_of_le_pi hb.1 hb.2.le
    have ha0 : Real.sin a = 0 := by linarith
    have hb0 : Real.sin b = 0 := by linarith
    rcases ha.1.eq_or_lt with ha1 | ha1
    · rcases hb.1.eq_or_lt with hb1 | hb1
      · exact ha1.symm.trans hb1
      · exact absurd hb0 (Real.sin_pos_of_pos_of_lt_pi hb1 hb.2).ne'
    · exact absurd ha0 (Real.sin_pos_of_pos_of_lt_pi ha1 ha.2).ne'

include hdom in
/-- **Cone angle `π`.**  Where a chart along an edge is flat the circle of radius `ρ` about the
edge, which closes up after half a turn, has length `πρ`, half that of a Euclidean circle. -/
theorem circle_length_flat (g : BifoldMetric A) (hρ : 0 ≤ ρ)
    (hflat : ∀ x ∈ A.domain i, g.gram i x = 1) :
    ∫ θ in (0 : ℝ)..Real.pi,
      Real.sqrt (⇑(deriv (circlePath t ρ) θ) ⬝ᵥ
        g.gram i (circlePath t ρ θ) *ᵥ ⇑(deriv (circlePath t ρ) θ)) = Real.pi * ρ := by
  have key : ∀ θ : ℝ, Real.sqrt (⇑(deriv (circlePath t ρ) θ) ⬝ᵥ
      g.gram i (circlePath t ρ θ) *ᵥ ⇑(deriv (circlePath t ρ) θ)) = ρ := fun θ => by
    rw [hflat _ (hdom θ), Matrix.one_mulVec, (hasDerivAt_circlePath t ρ θ).deriv]
    calc _ = Real.sqrt (ρ ^ 2) := by
          congr 1
          simp [dotProduct, Fin.sum_univ_three]
          linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq θ
      _ = ρ := Real.sqrt_sq hρ
  rw [intervalIntegral.integral_congr fun θ _ => key θ]
  simp

end Edge

end BifoldCone

end GaugeAnalysis

end
