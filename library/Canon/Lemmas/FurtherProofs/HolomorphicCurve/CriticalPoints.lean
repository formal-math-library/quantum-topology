/-
Critical points of holomorphic curves.
-/
import Canon.Lemmas.FurtherProofs.HolomorphicCurve.Basic
import Canon.Lemmas.FurtherProofs.HolomorphicCurve.SimilarityPrinciple
import Canon.Lemmas.SphereArcs.Separation
import Canon.Lemmas.Topology.Grid.SideFunction
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Critical points of holomorphic curves

The derivative of a holomorphic curve in one direction satisfies an equation of the kind of the
similarity principle, so its zeros are isolated, and the curve is immersed on a connected set.

## Main results

* `HolomorphicCurve.eventually_fderiv_eq_zero_or_ne`: critical points are isolated, also for an
  equation that depends on the point of the plane.
* `HolomorphicCurve.IsHolomorphicOn.forall_fderiv_eq_zero_or`: critical points are isolated.
* `HolomorphicCurve.isPreconnected_diff_of_isolated`: isolated points do not disconnect.
-/

open Set Filter
open scoped Topology ContDiff

noncomputable section

namespace HolomorphicCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A complex linear map is zero if it vanishes in one direction. -/
private theorem eq_zero_iff_of_add_eq_zero {D : ℂ →L[ℝ] E} {T : E →L[ℝ] E}
    (h : D 1 + T (D Complex.I) = 0) : D = 0 ↔ D Complex.I = 0 := by
  refine ⟨fun h => by rw [h]; rfl, fun hI => ContinuousLinearMap.ext fun ζ => ?_⟩
  have h1 : D 1 = 0 := by simpa [hI] using h
  have e1 : ζ = ζ.re • (1 : ℂ) + ζ.im • Complex.I := by simp [Complex.re_add_im]
  rw [e1, map_add, map_smul, map_smul, hI, h1]
  simp

/-- A holomorphic curve is immersed where its derivative in one direction does not vanish. -/
theorem IsHolomorphicOn.fderiv_eq_zero_iff {J : E → E →L[ℝ] E} {f : ℂ → E} {Ω : Set ℂ}
    (hf : IsHolomorphicOn J f Ω) {z : ℂ} (hz : z ∈ Ω) :
    fderiv ℝ f z = 0 ↔ fderiv ℝ f z Complex.I = 0 :=
  eq_zero_iff_of_add_eq_zero (hf.2 z hz)

/-- **The critical points near a point**, for an equation that depends on the point of the plane. -/
theorem eventually_fderiv_eq_zero_or_ne [FiniteDimensional ℝ E] {K : ℂ → E →L[ℝ] E} {f : ℂ → E}
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hK : ContDiffOn ℝ ∞ K Ω) (hK2 : ∀ z ∈ Ω, ∀ v, K z (K z v) = -v)
    (hf : ContDiffOn ℝ ∞ f Ω)
    (hKf : ∀ z ∈ Ω, fderiv ℝ f z 1 + K z (fderiv ℝ f z Complex.I) = 0) {z : ℂ} (hz : z ∈ Ω) :
    (∀ᶠ y in 𝓝 z, fderiv ℝ f y = 0) ∨ ∀ᶠ y in 𝓝[≠] z, fderiv ℝ f y ≠ 0 := by
  set D : ℂ → ℂ →L[ℝ] E := fderiv ℝ f
  have hD : ContDiffOn ℝ ∞ D Ω := hf.fderiv_of_isOpen hΩ (by simp)
  -- the derivative of the equation
  have hle : ∀ y ∈ Ω, ‖fderiv ℝ (fun y => D y Complex.I) y 1 +
      K y (fderiv ℝ (fun y => D y Complex.I) y Complex.I)‖ ≤ ‖fderiv ℝ K y‖ * ‖D y Complex.I‖ := by
    intro y hy
    have hDy : HasFDerivAt D (fderiv ℝ D y) y :=
      (hD.differentiableOn (by simp)).hasFDerivAt (hΩ.mem_nhds hy)
    have hKy : HasFDerivAt K (fderiv ℝ K y) y :=
      (hK.differentiableOn (by simp)).hasFDerivAt (hΩ.mem_nhds hy)
    have hhy : HasFDerivAt (fun y => D y Complex.I) _ y :=
      hDy.clm_apply (hasFDerivAt_const Complex.I y)
    have hky : HasFDerivAt (fun y => D y 1) _ y := hDy.clm_apply (hasFDerivAt_const (1 : ℂ) y)
    have hs : fderiv ℝ D y 1 Complex.I = fderiv ℝ D y Complex.I 1 :=
      (hf.contDiffAt (hΩ.mem_nhds hy)).isSymmSndFDerivAt
        (minSmoothness_of_isRCLikeNormedField.trans_le (WithTop.coe_le_coe.2 le_top)) 1 Complex.I
    have he : ∀ᶠ y in 𝓝 y, D y 1 + K y (D y Complex.I) = 0 := (hΩ.eventually_mem hy).mono hKf
    have he1 := (hky.add (hKy.clm_apply hhy)).unique
      ((hasFDerivAt_const (0 : E) y).congr_of_eventuallyEq he)
    have he2 : fderiv ℝ D y Complex.I 1 + (K y (fderiv ℝ D y Complex.I Complex.I) +
        fderiv ℝ K y Complex.I (D y Complex.I)) = 0 := by
      simpa using congrArg (fun L => L Complex.I) he1
    have h1 : fderiv ℝ (fun y => D y Complex.I) y 1 +
        K y (fderiv ℝ (fun y => D y Complex.I) y Complex.I) =
          -fderiv ℝ K y Complex.I (D y Complex.I) := by
      rw [hhy.fderiv, eq_neg_iff_add_eq_zero, ← he2, ← hs]
      simp [add_assoc]
    rw [h1, norm_neg]
    simpa using (fderiv ℝ K y).le_opNorm₂ Complex.I (D y Complex.I)
  obtain ⟨V, hV, hVo, hzV⟩ := eventually_nhds_iff.1 ((hΩ.eventually_mem hz).and
    (((hK.continuousOn_fderiv_of_isOpen hΩ (by simp)).continuousAt (hΩ.mem_nhds hz)).norm
      |>.eventually_lt continuousAt_const (lt_add_one _)))
  have hVΩ : V ⊆ Ω := fun y hy => (hV y hy).1
  refine (eventually_eq_zero_or_ne hVo ((hK.mono hVΩ).of_le (by simp))
    (fun y hy => hK2 _ (hVΩ hy)) (((hD.clm_apply contDiffOn_const).mono hVΩ).of_le (by simp))
    (fun y hy => (hle y (hVΩ hy)).trans
      (mul_le_mul_of_nonneg_right (hV y hy).2.le (norm_nonneg _))) hzV).imp ?_ ?_
  · intro h
    filter_upwards [h, hVo.mem_nhds hzV] with y h1 h2
      using (eq_zero_iff_of_add_eq_zero (hKf y (hVΩ h2))).2 h1
  · intro h
    filter_upwards [h, mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds hzV)] with y h1 h2
      using (eq_zero_iff_of_add_eq_zero (hKf y (hVΩ h2))).not.2 h1

/-- **Critical points of holomorphic curves are isolated**, or the curve is constant. -/
theorem IsHolomorphicOn.forall_fderiv_eq_zero_or [FiniteDimensional ℝ E] {J : E → E →L[ℝ] E}
    {X : Set E} (hJ : ContDiffOn ℝ ∞ J X) (hJ2 : ∀ x ∈ X, ∀ v, J x (J x v) = -v) {f : ℂ → E}
    {Ω : Set ℂ} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (hf : IsHolomorphicOn J f Ω)
    (hfX : MapsTo f Ω X) :
    (∀ z ∈ Ω, fderiv ℝ f z = 0) ∨ ∀ z ∈ Ω, ∀ᶠ y in 𝓝[≠] z, fderiv ℝ f y ≠ 0 := by
  have key {z} (hz : z ∈ Ω) := eventually_fderiv_eq_zero_or_ne hΩ (hJ.comp hf.1 hfX)
    (fun z hz => hJ2 _ (hfX hz)) hf.1 hf.2 hz
  refine or_iff_not_imp_right.2 fun h => ?_
  push Not at h
  obtain ⟨z₀, hz₀, h0⟩ := h
  have h1 : Ω ⊆ {z | ∀ᶠ y in 𝓝 z, fderiv ℝ f y = 0} := by
    refine hΩc.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds
      ⟨z₀, hz₀, (key hz₀).resolve_right h0⟩ fun z hz => ?_
    refine (key hz.2).resolve_right fun h2 => ?_
    obtain ⟨y, hy, h3⟩ := (mem_closure_iff_frequently.1 hz.1).and_eventually
      (eventually_nhdsWithin_iff.1 h2).eventually_nhds |>.exists
    have h4 : ∀ᶠ y' in 𝓝 y, y' = z := (hy.and h3).mono fun y' h => not_not.1 fun h5 => h.2 h5 h.1
    obtain ⟨y', h5, h6⟩ := ((eventually_nhdsWithin_of_eventually_nhds h4).and
      (self_mem_nhdsWithin (a := y) (s := {y}ᶜ))).exists
    exact h6 (h5.trans h4.self_of_nhds.symm)
  exact fun z hz => (h1 hz).self_of_nhds

/-- **Isolated points do not disconnect** an open set in the plane. -/
theorem isPreconnected_diff_of_isolated {M A : Set ℂ} (hM : IsOpen M) (hMc : IsPreconnected M)
    (hA : ∀ z ∈ M, ∀ᶠ y in 𝓝[≠] z, y ∉ A) : IsPreconnected (M \ A) := by
  refine hMc.sdiff_of_forall_exists_nhds fun z hz U hU => ?_
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1
    (inter_mem (inter_mem hU (hM.mem_nhds hz.1)) (mem_nhdsWithin_iff_eventually.1 (hA z hz.1)))
  have h1 : (Metric.ball z r ∩ M) \ A = Metric.ball z r \ {z} := by
    ext y
    refine ⟨fun hy => ⟨hy.1.1, fun h => hy.2 (h ▸ hz.2)⟩, fun hy =>
      ⟨⟨hy.1, (h hy.1).1.2⟩, (h hy.1).2 hy.2⟩⟩
  refine ⟨_, Metric.ball_mem_nhds z hr, fun y hy => (h hy).1.1, ?_⟩
  rw [h1]
  refine ⟨SphereArcs.isPreconnected_ball_diff_singleton z r, z + (r / 2 : ℝ), ?_, ?_⟩
  · simp [abs_of_pos hr, hr]
  · simpa using hr.ne'

end HolomorphicCurve
