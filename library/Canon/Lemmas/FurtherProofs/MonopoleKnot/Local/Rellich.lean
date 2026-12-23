/-
The compactness of Rellich for the Sobolev norms of framed manifolds.
-/
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.Manifold.SobolevEmbedding.Rellich
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.SobolevProduct

/-!
# The compactness of Rellich over compact sets

A sequence of smooth functions with bounded norm of order one over a compact set has a subsequence
which is Cauchy in square mean over any compact set in the interior.

## Main results

* `FurtherProofs.MonopoleKnot.exists_subseq_sobolevSize`
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x} {K K' : Set M}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The compactness of Rellich** over compact sets: smooth functions with bounded norm of order
one over `K'` have a subsequence that is Cauchy in square mean over a compact set `K` in the
interior of `K'`. -/
theorem exists_subseq_sobolevSize (he : IsLocalFrameOn I E ∞ e univ) (hK : IsCompact K)
    (hK' : IsCompact K') (h : K ⊆ interior K') {f : ℕ → M → V}
    (hf : ∀ n, ContMDiff I 𝓘(ℝ, V) ∞ (f n)) {D : ℝ≥0} (hD : ∀ n, sobolevSize e K' 1 (f n) ≤ D) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun p : ℕ × ℕ => sobolevSize e K 0 (f (φ p.1) - f (φ p.2))) atTop (𝓝 0) := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  set μ := frameVolume e
  obtain ⟨χ, hχ1, hχ0, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior I (n := (⊤ : ℕ∞)) hK.isClosed h
  have hχs : tsupport χ ⊆ K' := closure_minimal (Function.support_subset_iff'.2 hχ0) hK'.isClosed
  obtain ⟨C, hC⟩ := exists_sobolevSize_smul_le he hK' χ.contMDiff hχs 1 V
  let u : ℕ → M → V := fun n x => χ x • f n x
  have hu : ∀ n, ContMDiff I 𝓘(ℝ, V) ∞ (u n) := fun n => χ.contMDiff.smul (hf n)
  have hbound : ∀ n, eLpNorm (u n) 2 μ + ∑ i, eLpNorm (frameDeriv e i (u n)) 2 μ ≤
      (C * D : ℝ≥0) := fun n => by
    have h1 := (hC (f n) (hf n)).trans (mul_le_mul_right (hD n) C)
    simpa [sobolevSize_succ, sobolevSize_zero] using h1
  have hfin : ∀ n, eLpNorm (u n) 2 μ < ⊤ ∧ ∀ i, eLpNorm (frameDeriv e i (u n)) 2 μ < ⊤ := by
    intro n
    have h1 := (hbound n).trans_lt ENNReal.coe_lt_top
    rw [ENNReal.add_lt_top, ENNReal.sum_lt_top] at h1
    exact ⟨h1.1, fun i => h1.2 i (Finset.mem_univ i)⟩
  have hmem : ∀ n, MemLp (u n) 2 μ :=
    fun n => ⟨(hu n).continuous.aestronglyMeasurable, (hfin n).1⟩
  obtain ⟨φ, F, hφ, hF, hlim⟩ := SobolevEmbedding.exists_subseq_tendsto_eLpNorm_of_compact he hK'
    (g := fun n i => frameDeriv e i (u n)) hmem
    (fun n i => ⟨(contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i)
      (hu n)).continuous.aestronglyMeasurable, (hfin n).2 i⟩)
    (fun n i => isWeakFrameDeriv_frameDeriv he i ((hu n).of_le (by simp)))
    (fun n x hx => by simp [u, hχ0 x hx]) hbound
  refine ⟨φ, hφ, ?_⟩
  rw [← prod_atTop_atTop_eq]
  have hsum := (hlim.comp (tendsto_fst (g := (atTop : Filter ℕ)))).add
    (hlim.comp (tendsto_snd (f := (atTop : Filter ℕ))))
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
    fun p => ?_
  have hK1 : ∀ x ∈ K, χ x = 1 := fun x hx =>
    (hχ1.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds
  calc sobolevSize e K 0 (f (φ p.1) - f (φ p.2))
      = eLpNorm (u (φ p.1) - u (φ p.2)) 2 (μ.restrict K) :=
        eLpNorm_congr_ae <| (ae_restrict_mem hK.measurableSet).mono fun x hx => by
          simp [u, hK1 x hx]
    _ ≤ eLpNorm (u (φ p.1) - u (φ p.2)) 2 μ := eLpNorm_mono_measure _ Measure.restrict_le_self
    _ = eLpNorm ((u (φ p.1) - F) - (u (φ p.2) - F)) 2 μ := by rw [sub_sub_sub_cancel_right]
    _ ≤ eLpNorm (u (φ p.1) - F) 2 μ + eLpNorm (u (φ p.2) - F) 2 μ :=
        eLpNorm_sub_le ((hmem _).1.sub hF.1) ((hmem _).1.sub hF.1) one_le_two

end FurtherProofs.MonopoleKnot
