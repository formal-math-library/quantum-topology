/-
Families of functions whose zeros are the places of insertions.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Functions of the points of insertions

The functions whose zeros are the places of insertions are given near these zeros.  They extend to
the manifold, and their zeros stay in given neighbourhoods if the functions change little.

## Main results

* `FurtherProofs.PropertyP.exists_contMDiff_eq_of_mem`: smooth extensions.
* `FurtherProofs.PropertyP.exists_forall_mem_of_norm_lt`: the zeros of near functions.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- The zeros of near functions lie in given neighbourhoods. -/
theorem exists_forall_mem_of_norm_lt {M V : Type*} [TopologicalSpace M] [NormedAddCommGroup V]
    {K N : Set M} {T : Set ℝ} (hT : IsCompact T) (hK : IsCompact K) (hN : IsOpen N)
    {φ : ℝ × M → V} (hφ : Continuous φ) (h : ∀ t ∈ T, ∀ x ∈ K, φ (t, x) = 0 → x ∈ N) :
    ∃ δ > 0, ∀ t ∈ T, ∀ x ∈ K, ‖φ (t, x)‖ < δ → x ∈ N := by
  obtain ⟨δ, hδ, h1⟩ := (hT.prod (hK.diff hN)).exists_forall_le' hφ.norm.continuousOn (a := 0)
    fun z hz => norm_pos_iff.2 fun h0 => hz.2.2 (h z.1 hz.1 z.2 hz.2.1 h0)
  exact ⟨δ, hδ, fun t ht x hx hlt => by_contra fun hxN => (h1 (t, x) ⟨ht, hx, hxN⟩).not_gt hlt⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [T2Space M] {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z]
  [NormedSpace ℝ Z]

/-- **Smooth extensions** of families of functions near a compact set. -/
theorem exists_contMDiff_eq_of_mem {U K : Set M} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {f : Z × M → V} (hf : ContMDiffOn (𝓘(ℝ, Z).prod I) 𝓘(ℝ, V) ∞ f (univ ×ˢ U)) :
    ∃ F : Z × M → V, ContMDiff (𝓘(ℝ, Z).prod I) 𝓘(ℝ, V) ∞ F ∧
      ∀ z, ∀ x ∈ K, F (z, x) = f (z, x) := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := ⊤)
    hK.isClosed hKL
  refine ⟨fun y => χ y.2 • f y, fun y => ?_, fun z x hx => ?_⟩
  · by_cases hy : y.2 ∈ U
    · exact (χ.contMDiff.comp contMDiff_snd).contMDiffAt.smul
        (hf.contMDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hy⟩))
    · refine (contMDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.eventually
        (hL.isClosed.isOpen_compl.mem_nhds fun h => hy (hLU h))] with z hz
      rw [hχ0 _ hz, zero_smul]
  · show χ x • f (z, x) = f (z, x)
    rw [(hχ1.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds, one_smul]

end FurtherProofs.PropertyP
