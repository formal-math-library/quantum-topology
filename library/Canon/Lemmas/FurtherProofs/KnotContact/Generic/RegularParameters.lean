/-
Almost every parameter of a family of equations is regular.
-/
import Canon.Lemmas.FloerAnalysis.TR.ParametrisedRegular
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Regular parameters of a family of equations

Let `F` be a smooth function of a parameter and a variable whose derivative is onto at its zeros.
For almost every parameter the derivative in the variable is onto at the zeros, so there are none
when there are more equations than variables.

## Main results

* `KnotContact.ae_surjective_fderiv`: almost every parameter is regular.
* `KnotContact.ae_ne_zero`: almost every parameter has no zeros.
-/

open Set Function MeasureTheory
open scoped ContDiff Topology

namespace KnotContact

/-- A derivative is onto if the values change linearly in all directions along some lines. -/
theorem surjective_fderiv_of_line {X L : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {F : X → L} {z : X} (hF : DifferentiableAt ℝ F z)
    (h : ∀ v, ∃ δ, ∀ ε : ℝ, F (z + ε • δ) = F z + ε • v) : Surjective (fderiv ℝ F z) := fun v => by
  obtain ⟨δ, hδ⟩ := h v
  refine ⟨δ, hF.lineDeriv_eq_fderiv.symm.trans ?_⟩
  rw [lineDeriv, funext hδ]
  simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (F z)).deriv

variable {P W L : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L] [MeasurableSpace P]
  [BorelSpace P] {μ : Measure P} [μ.IsAddHaarMeasure] {U : Set (P × W)} {F : P × W → L}

/-- **Almost every parameter is regular.** -/
theorem ae_surjective_fderiv (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    (hs : ∀ z ∈ U, F z = 0 → Surjective (fderiv ℝ F z)) :
    ∀ᵐ c ∂μ, ∀ w, (c, w) ∈ U → F (c, w) = 0 → Surjective (fderiv ℝ (fun w => F (c, w)) w) := by
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  have : CompleteSpace L := FiniteDimensional.complete ℝ L
  choose! N hNo hzN hNU hN using fun z (hz : z ∈ U) (h0 : F z = 0) =>
    FloerAnalysis.exists_nhds_null_singular_parameters μ hU hF hz (hs z hz h0)
  obtain ⟨t, htU, htc, ht⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := {z ∈ U | F z = 0}) fun z hz => mem_nhdsWithin_of_mem_nhds
      ((hNo z hz.1 hz.2).mem_nhds (hzN z hz.1 hz.2))
  refine measure_mono_null ?_ ((measure_biUnion_null_iff htc).2 fun z hz =>
    hN z (htU hz).1 (htU hz).2)
  intro c hc
  obtain ⟨w, hw, h0, hns⟩ : ∃ w, (c, w) ∈ U ∧ F (c, w) = 0 ∧
      ¬ Surjective (fderiv ℝ (fun w => F (c, w)) w) := by
    by_contra! h
    exact hc fun w hw h0 => h w hw h0
  obtain ⟨z, hz, hzw⟩ := mem_iUnion₂.1 (ht ⟨hw, h0⟩)
  refine mem_iUnion₂.2 ⟨z, hz, (c, w), ⟨hzw, h0, ?_⟩, rfl⟩
  have h := (((hF.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt.comp w
    (hasFDerivAt_prodMk_right c w)).fderiv
  rwa [← h]

/-- **More equations than variables** have no solutions, for almost every parameter. -/
theorem ae_ne_zero (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    (hs : ∀ z ∈ U, F z = 0 → Surjective (fderiv ℝ F z))
    (hd : Module.finrank ℝ W < Module.finrank ℝ L) :
    ∀ᵐ c ∂μ, ∀ w, (c, w) ∈ U → F (c, w) ≠ 0 :=
  (ae_surjective_fderiv hU hF hs).mono fun c hc w hw h0 =>
    (LinearMap.finrank_le_finrank_of_surjective (f := (fderiv ℝ (fun w => F (c, w)) w).toLinearMap)
      (hc w hw h0)).not_gt hd

end KnotContact
