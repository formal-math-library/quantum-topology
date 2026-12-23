/-
Submanifolds as retracts of open sets.
-/
import Canon.Geometry.Manifold.Bordism.CobordismCategory.Construction.Retract
import Canon.Lemmas.Bordism.Torus.GraphChart
import Canon.Lemmas.FurtherNotions.OverLink.Approximation

/-!
# Submanifolds as retracts of open sets

A submanifold of a finite-dimensional real vector space is a retract of an open set around it.  For
points near the submanifold the retraction is the map to the nearest point, in a Euclidean norm.

## Main results

* `FurtherNotions.exists_retraction_of_isSubmanifold`: the retraction.
-/

open Set Topology HigherBord
open scoped ContDiff

noncomputable section

namespace FurtherNotions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ}
  {S : Set E}

/-- Near each of its points a submanifold has unique nearest points, and they depend continuously on
the given point.  Distances are measured in Euclidean coordinates. -/
theorem exists_nearest_of_isSubmanifold {N : ℕ} (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin N))
    (hS : IsSubmanifold k S) {p : E} (hp : p ∈ S) :
    ∃ (O : Set E) (s : E → E), IsOpen O ∧ p ∈ O ∧ ContinuousOn s O ∧ ∀ x ∈ O,
      (s x ∈ S ∧ ∀ z ∈ S, ‖L x - L (s x)‖ ≤ ‖L x - L z‖) ∧
        ∀ y ∈ S, (∀ z ∈ S, ‖L x - L y‖ ≤ ‖L x - L z‖) → y = s x := by
  obtain ⟨C⟩ := hS.exists_graphChart hp
  have hC : ContDiff ℝ ∞ (L ∘ C.param) := L.contDiff.comp C.contDiff_param
  have hA : Function.Injective (fderiv ℝ (L ∘ C.param) 0) := by
    rw [fderiv_comp _ L.differentiableAt (C.contDiff_param.differentiable (by simp) 0), L.fderiv]
    exact L.injective.comp (Function.LeftInverse.injective (C.proj_fderiv_param 0))
  obtain ⟨V, B, hV, hB, hpV, h0, hBC, σ, hσ⟩ := BordismConstruction.NearestPoint.analytic
    (L ∘ C.param) (Metric.ball 0 C.radius) Metric.isOpen_ball 0 (Metric.mem_ball_self C.radius_pos)
    hC.contDiffOn hA
  obtain ⟨U, Z, hU, hZ, rfl⟩ := isLocallyClosed_of_isSubmanifold hS
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ y, ‖L y - L p‖ < ε →
      y ∈ U ∩ C.nhd ∧ C.proj (y - p) ∈ B := by
    have hn : L.symm ⁻¹' ((U ∩ C.nhd) ∩ {x | C.proj (x - p) ∈ B}) ∈ 𝓝 (L p) := by
      refine (((hU.inter C.isOpen_nhd).inter (hB.preimage (by fun_prop))).preimage
        L.symm.continuous).mem_nhds ?_
      simpa using ⟨⟨hp.1, C.mem_nhd⟩, h0⟩
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 hn
    exact ⟨ε, hε, fun y hy => by simpa using h (mem_ball_iff_norm.2 hy)⟩
  have key : ∀ x, L x ∈ V → ‖L x - L p‖ < ε / 2 → ∀ y ∈ U ∩ Z,
      (∀ z ∈ U ∩ Z, ‖L x - L y‖ ≤ ‖L x - L z‖) →
        C.param (σ (L x)) = y ∧ ContDiffAt ℝ ∞ σ (L x) := by
    intro x hxV hx y hy hmin
    have hyp : ‖L y - L p‖ < ε := by
      have h1 := hmin p hp
      have h2 := norm_sub_le (L x - L p) (L x - L y)
      rw [sub_sub_sub_cancel_left] at h2
      linarith
    obtain ⟨⟨-, hyC⟩, hyB⟩ := hball y hyp
    have hy' := (C.param_proj hy hyC).2
    obtain ⟨h1, h2⟩ := hσ (L x) hxV _ hyB (BordismConstruction.NearestPoint.grad_eq_zero _
      (Metric.ball 0 C.radius) Metric.isOpen_ball _ _ (hBC hyB) (hC.differentiable (by simp) _)
      fun v hv => by
        simp only [Function.comp_apply, hy']
        exact hmin _ (C.param_mem hv).1)
    exact ⟨by rw [h1, hy'], h2⟩
  have hex : ∀ x, ‖L x - L p‖ < ε / 4 → ∃ y ∈ U ∩ Z,
      ∀ z ∈ U ∩ Z, ‖L x - L y‖ ≤ ‖L x - L z‖ := by
    intro x hx
    have hp' : p ∈ L.toHomeomorph ⁻¹' Metric.closedBall (L p) (ε / 2) :=
      Metric.mem_closedBall_self (by positivity)
    obtain ⟨y, ⟨hyp, hyZ⟩, hy⟩ := ((L.toHomeomorph.isCompact_preimage.2
      (isCompact_closedBall (L p) (ε / 2))).inter_right hZ).exists_isMinOn (s := _ ∩ Z)
      ⟨p, hp', hp.2⟩ (f := fun y => ‖L x - L y‖) (by fun_prop)
    have hyp' : ‖L y - L p‖ ≤ ε / 2 := by simpa [dist_eq_norm] using hyp
    refine ⟨y, ⟨(hball y (by linarith)).1.1, hyZ⟩, fun z hz => ?_⟩
    by_cases hzp : ‖L z - L p‖ ≤ ε / 2
    · exact hy ⟨by simpa [dist_eq_norm] using hzp, hz.2⟩
    · have h1 : ‖L x - L y‖ ≤ ‖L x - L p‖ := hy ⟨hp', hp.2⟩
      have h2 := norm_sub_le (L x - L p) (L x - L z)
      rw [sub_sub_sub_cancel_left] at h2
      linarith
  refine ⟨L ⁻¹' V ∩ {x | ‖L x - L p‖ < ε / 4}, fun x => C.param (σ (L x)),
    (hV.preimage L.continuous).inter (isOpen_lt (by fun_prop) continuous_const),
    ⟨by simpa [C.param_zero] using hpV, by simpa using hε⟩, fun x hx => ?_, fun x hx => ?_⟩
  all_goals
    have hx' : ‖L x - L p‖ < ε / 4 := hx.2
    obtain ⟨y, hy, hmin⟩ := hex x hx'
    obtain ⟨h1, h2⟩ := key x hx.1 (by linarith) y hy hmin
  · exact (C.contDiff_param.continuous.continuousAt.comp
      (h2.continuousAt.comp L.continuous.continuousAt)).continuousWithinAt
  · simp only [h1]
    exact ⟨⟨hy, hmin⟩, fun z hz hz' => (key x hx.1 (by linarith) z hz hz').1.symm.trans h1⟩

/-- **A submanifold of a vector space is a retract of an open set around it.** -/
theorem exists_retraction_of_isSubmanifold (hS : IsSubmanifold k S) :
    ∃ (W : Set E) (r : C(W, S)), IsOpen W ∧ S ⊆ W ∧ ∀ x : W, x.1 ∈ S → (r x).1 = x.1 := by
  obtain ⟨L⟩ : Nonempty (E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    ⟨ContinuousLinearEquiv.ofFinrankEq (by simp)⟩
  choose O s hO hp hs h using fun p : S => exists_nearest_of_isSubmanifold L hS p.2
  have hW : ∀ x : ⋃ p, O p, ∃ p, x.1 ∈ O p := fun x => mem_iUnion.1 x.2
  choose q hq using hW
  have e : ∀ x : ⋃ p, O p, ∀ p, x.1 ∈ O p → s (q x) x = s p x := fun x p hx =>
    (h p x hx).2 _ (h _ x (hq x)).1.1 (h _ x (hq x)).1.2
  refine ⟨⋃ p, O p, ⟨fun x => ⟨s (q x) x, (h _ x (hq x)).1.1⟩, ?_⟩, isOpen_iUnion hO,
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hp _⟩, fun x hx => ?_⟩
  · refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun x => ?_) _
    have hx := (hO (q x)).mem_nhds (hq x)
    refine (((hs (q x)).continuousAt hx).comp continuousAt_subtype_val).congr ?_
    filter_upwards [continuousAt_subtype_val.preimage_mem_nhds hx] with y hy
    exact (e y _ hy).symm
  · have h' := (h _ x (hq x)).1.2 x hx
    rw [sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero, L.injective.eq_iff] at h'
    exact h'.symm

end FurtherNotions

end
