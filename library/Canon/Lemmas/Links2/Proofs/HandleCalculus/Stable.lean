/-
Stable properties of families of closed curves in the proofs and in the library.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Sweep.Stable
import Canon.Published2.StableProperty
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-!
# Stable properties of families of closed curves

`HandleCalculus.Wall.IsStable I C` says that small smooth perturbations keep the property `C` of
families of closed curves in a manifold, the perturbations being defined for the vectors of the
model space near zero.  The official `Published2.StableProperty.IsStable` takes perturbations by all
vectors.  The two agree when the model space has smooth bump functions, as every finite-dimensional
space does, because then a perturbation can be reparametrised far from zero.

## Main results

* `Published2.Links.StableProperty.isStable_iff`
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace Published2.Links.StableProperty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Every neighbourhood of zero contains all values of a smooth map that is the identity near
zero. -/
theorem exists_contDiff_mapsTo [HasContDiffBump E] {O : Set E} (hO : O ∈ 𝓝 0) :
    ∃ r : E → E, ContDiff ℝ ∞ r ∧ (∀ v, r v ∈ O) ∧ ∀ᶠ v in 𝓝 0, r v = v := by
  obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhds_iff.1 hO
  let φ : ContDiffBump (0 : E) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  refine ⟨fun v => φ v • v, φ.contDiff.smul contDiff_id, fun v => hεO ?_,
    φ.eventuallyEq_one.mono fun v hv => ?_⟩
  · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg φ.nonneg]
    by_cases hv : ‖v‖ < ε
    · exact (mul_le_of_le_one_left (norm_nonneg v) φ.le_one).trans_lt hv
    · rw [φ.zero_of_le_dist (by simpa using hv), zero_mul]
      exact hε
  · exact (congrArg (· • v) hv).trans (one_smul ℝ v)

/-- **Stable properties of families of closed curves**: a property is stable in the proofs exactly
when it is stable in the official sense, for perturbations with parameters in the model space and
no points that are kept fixed. -/
theorem isStable_iff [HasContDiffBump E] {C : (ℝ × Circle → M) → Prop} :
    HandleCalculus.Wall.IsStable I C ↔ Published2.StableProperty.IsStable E (𝓘(ℝ).prod (𝓡 1)) I ∅
      fun f : Unit → ℝ × Circle → M => C (f ()) := by
  constructor
  · intro h F hF _ hC
    exact h (fun p => F p.1 () p.2) univ isOpen_univ trivial (hF ()).contMDiffOn hC
  · intro h G O hO h0 hG hC
    obtain ⟨r, hr, hrO, hr1⟩ := exists_contDiff_mapsTo (hO.mem_nhds h0)
    have h1 := h (fun v _ p => G (r v, p)) (fun _ => hG.comp_contMDiff
      ((hr.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd) fun p => ⟨hrO _, trivial⟩)
      (fun _ _ => eqOn_empty _ _) (by rwa [hr1.self_of_nhds])
    filter_upwards [h1, hr1] with v h2 h3
    rwa [h3] at h2

end Published2.Links.StableProperty
