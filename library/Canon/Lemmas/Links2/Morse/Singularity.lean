import Canon.Lemmas.Links2.Morse.Coordinates
import Canon.Lemmas.Links2.Morse.Unfolding
import Canon.Lemmas.Links2.Morse.UnfoldingFamily
import Canon.Published2.BirthDeath.Singularity

/-!
# The derivatives at a birth–death singularity

At a birth–death singularity the kernel of the Hessian is a line, and the third derivative along
this line is not zero.  The index of the singularity is the index of the Hessian.
-/

open Filter Topology
open scoped Manifold ContDiff

namespace Published2.BirthDeath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {f : M → ℝ} {p : M} {m : ℕ}

/-- The index of a birth–death singularity is the index of the Hessian. -/
theorem IsSingularity.morseIndexB_eq (h : IsSingularity I f p m) :
    Manifold.morseIndexB I f p = m := by
  obtain ⟨n, φ, hm, hp, h0, hf⟩ := h
  have h1 : ContDiff ℝ ∞ (unfolding n m 0) :=
    contDiff_unfolding.comp (contDiff_const.prodMk contDiff_id)
  have h2 : ContDiffAt ℝ 2 (fun y => f p + unfolding n m 0 y) (φ p) :=
    (contDiff_const.add (h1.of_le (by norm_cast))).contDiffAt
  rw [Morse.morseIndexB_coord hp h2 (eventually_of_mem (φ.open_source.mem_nhds hp) hf)
    ((Morse.isCriticalPoint_const_add_iff _).2 (isCriticalPoint_unfolding_zero_iff.2 h0)),
    Morse.morseIndexB_const_add, h0, morseIndexB_unfolding_zero hm]

variable [FiniteDimensional ℝ E]

/-- The derivatives of a function at a birth–death singularity. -/
theorem IsSingularity.exists_ker_eq_span (h : IsSingularity I f p m) :
    Manifold.IsCriticalPoint I f p ∧ ∃ v : E, v ≠ 0 ∧
      LinearMap.ker (Manifold.chartHessianB I f p : E →ₗ[ℝ] E →L[ℝ] ℝ) = ℝ ∙ v ∧
      iteratedDeriv 3 (fun r : ℝ => f ((extChartAt I p).symm (extChartAt I p p + r • v))) 0 ≠ 0 := by
  classical
  obtain ⟨n, φ, -, hp, h0, hf⟩ := h
  set F : ℝ → M → ℝ := fun t y => if y ∈ φ.source then f p + unfolding n m t (φ y) else f y with hF
  have h1 : F 0 = f := by
    funext y
    by_cases hy : y ∈ φ.source
    · simp [hF, hy, hf y hy]
    · simp [hF, hy]
  have h2 : IsBirthDeathPoint I F 0 p := by
    refine isBirthDeathPoint_of_unfolding (n := n) (k := m) hp h0 ?_
    filter_upwards [continuousAt_snd.eventually (φ.open_source.mem_nhds hp)] with q hq
    rw [h1, sub_zero]
    exact if_pos hq
  obtain ⟨-, -, h3, v, hv, h4, h5, -⟩ := h2
  rw [h1] at h3 h4 h5
  exact ⟨h3, v, hv, h4, h5⟩

end Published2.BirthDeath
