/-
Weak solutions with small support of systems of Dirac type with a potential in `L⁴`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.FlatCoordinates
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.Transfer
import Canon.Lemmas.FurtherProofs.PropertyP.Regularity.SmallField
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.Jets
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-!
# Weak solutions with small support

On a framed four-manifold let `b` be a potential which is in `L⁴` on compact sets.  Each point has a
neighbourhood such that weak solutions of `∑ k, γ k (e k f) + b f = h` in `L²` with support in it
are of class `L²_1`: in a small ball the potential is small, and the ball is part of a complete
manifold with bounded geometry.

## Main result

* `FurtherProofs.InstantonKnot.exists_nhds_memFrameL2Sobolev_one`: the statement.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter Module FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {γ : ι → V →L[ℝ] W}

/-- Weak solutions with a potential which is small in `L⁴`, for a frame of a vector space which is
constant outside a compact set. -/
theorem IsFlatFrame.exists_memFrameL2Sobolev_one {e : ι → (x : E) → TangentSpace 𝓘(ℝ, E) x}
    {b₀ : Basis ι ℝ E} {K : Set E} (h : IsFlatFrame e b₀ K) (hE : finrank ℝ E = 4)
    (hγ : IsDiracSymbol γ) : ∃ ε : ℝ≥0, 0 < ε ∧ ∀ b : E → V →L[ℝ] W, MemLp b 4 (frameVolume e) →
      eLpNorm b 4 (frameVolume e) ≤ ε → ∀ (f : E → V) (k : E → W), MemLp f 2 (frameVolume e) →
        MemLp k 2 (frameVolume e) →
          IsWeakSolution h.isLocalFrameOn γ f (fun x => k x - b x (f x)) →
            MemFrameL2Sobolev h.isLocalFrameOn 1 f := by
  obtain ⟨τ, hτ⟩ := h.exists_isExhaustion
  obtain ⟨N, hN⟩ := h.exists_abs_structureFunction_le
  obtain ⟨C, hC⟩ := h.exists_isSobolevPiece hE
  obtain ⟨ε, hε, hreg⟩ := exists_jet_of_smallField hτ hγ hN
    (fun J => hτ.eLpNorm_four_le hC J) (fun J => hτ.eLpNorm_four_le hC J)
  refine ⟨ε, hε, fun b hb hbε f k hf hk hfk => ?_⟩
  obtain ⟨J, hJ, -⟩ := hreg b hb hbε f k hf hk hfk
  exact ⟨hf, fun i x => (J.1 x).2 i, fun i => ⟨(J.2 i).congr hJ (ae_eq_refl _),
    ((ContinuousLinearMap.proj i : (ι → V) →L[ℝ] V).comp
      (ContinuousLinearMap.snd ℝ V (ι → V))).comp_memLp' (Lp.memLp J.1)⟩⟩

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : ι → (x : M) → TangentSpace I x}

/-- **Weak solutions with small support** are of class `L²_1`, if the potential is in `L⁴` on
compact sets. -/
theorem exists_nhds_memFrameL2Sobolev_one (hE : finrank ℝ E = 4) (he : IsLocalFrameOn I E ∞ e univ)
    (hγ : IsDiracSymbol γ) {b : M → V →L[ℝ] W}
    (hb : ∀ K : Set M, IsCompact K → MemLp b 4 ((frameVolume e).restrict K)) (p : M) :
    ∃ U ∈ 𝓝 p, ∀ (f : M → V) (k : M → W), MemLp f 2 (frameVolume e) →
      MemLp k 2 (frameVolume e) → (∀ x ∉ U, f x = 0) → (∀ x ∉ U, k x = 0) →
        IsWeakSolution he γ f (fun x => k x - b x (f x)) → MemFrameL2Sobolev he 1 f := by
  obtain ⟨e', b₀, K, j, he', hj, hp⟩ := exists_isFrameIdentification_isFlatFrame he p
  obtain ⟨ε, hε, hreg⟩ := he'.exists_memFrameL2Sobolev_one hE hγ
  set y₀ := j.symm p
  have hy₀ : y₀ ∈ j.source := j.map_target hp
  have hjy : j y₀ = p := j.right_inv hp
  obtain ⟨R, hR, hRj⟩ : ∃ R > 0, Metric.closedBall y₀ R ⊆ j.source :=
    Metric.nhds_basis_closedBall.mem_iff.1 (j.open_source.mem_nhds hy₀)
  -- the potential in coordinates
  have hKR : IsCompact (j '' Metric.closedBall y₀ R) :=
    (isCompact_closedBall y₀ R).image_of_continuousOn (j.continuousOn.mono hRj)
  set b₁ : M → V →L[ℝ] W := (j '' Metric.closedBall y₀ R).indicator b
  have hb₁ : MemLp b₁ 4 (frameVolume e) := (memLp_indicator_iff_restrict (p := 4)
    (μ := frameVolume e) (f := b) hKR.measurableSet).2 (hb _ hKR)
  set b' : E → V →L[ℝ] W := j.source.indicator (b₁ ∘ j)
  have hb' : MemLp b' 4 (frameVolume e') := memLp_indicator_of_isFrameIdentification hj hb₁
  -- a small ball
  obtain ⟨δ, hδ, hδb⟩ := MemLp.eLpNorm_indicator_le (by norm_num) (by norm_num) hb'
    (show (0 : ℝ) < ε from hε)
  have := isLocallyFiniteMeasure_frameVolume he'.isLocalFrameOn
  obtain ⟨D, hD, -⟩ := he'.exists_frameVolume_le (finBasis ℝ E).addHaar
  have hy0 : frameVolume e' {y₀} < ENNReal.ofReal δ := by
    have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    refine lt_of_le_of_lt (hD {y₀}) ?_
    rw [Measure.smul_apply, measure_singleton, smul_zero]
    exact ENNReal.ofReal_pos.2 hδ
  obtain ⟨U', hU', hU'o, hU'δ⟩ := ({y₀} : Set E).exists_isOpen_lt_of_lt _ hy0
  obtain ⟨r, hr, hrU⟩ : ∃ r > 0, Metric.closedBall y₀ r ⊆ U' ∩ Metric.closedBall y₀ R :=
    Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem (hU'o.mem_nhds (hU' rfl))
      (Metric.closedBall_mem_nhds y₀ hR))
  set C := Metric.closedBall y₀ r
  have hC : IsCompact C := isCompact_closedBall y₀ r
  have hCR : C ⊆ Metric.closedBall y₀ R := fun y hy => (hrU hy).2
  have hCj : C ⊆ j.source := hCR.trans hRj
  have hbC : eLpNorm (C.indicator b') 4 (frameVolume e') ≤ ε :=
    (hδb C hC.measurableSet ((measure_mono fun y hy => (hrU hy).1).trans hU'δ.le)).trans_eq
      ENNReal.ofReal_coe_nnreal
  have hout : ∀ x ∈ j.source, x ∉ C → j x ∉ j '' C := by
    rintro x hx hxC ⟨z, hz, hzx⟩
    exact hxC (j.injOn (hCj hz) hx hzx ▸ hz)
  refine ⟨j '' C, hjy ▸ j.image_mem_nhds hy₀ (Metric.closedBall_mem_nhds y₀ hr),
    fun f k hf hk hf0 hk0 hfk => ?_⟩
  -- the solution in coordinates
  have hbf : (fun x => k x - b x (f x)) = fun x => k x - b₁ x (f x) := funext fun x => by
    by_cases hx : x ∈ j '' C
    · rw [show b₁ x = b x from indicator_of_mem (image_mono hCR hx) b]
    · rw [hf0 x hx, map_zero, map_zero]
  have hw := isWeakSolution_indicator (he' := he'.isLocalFrameOn) hj hC hCj hf.1
    (h := fun x => k x - b x (f x)) (by
      rw [hbf]
      exact hk.1.sub (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        (hb₁.1.prodMk hf.1))) hf0 (fun y hy => by rw [hk0 y hy, hf0 y hy, map_zero, sub_zero]) hfk
  have heq : (j.source.indicator ((fun x => k x - b x (f x)) ∘ j)) = fun x =>
      j.source.indicator (k ∘ j) x - C.indicator b' x (j.source.indicator (f ∘ j) x) :=
    funext fun x => by
      by_cases hx : x ∈ j.source
      · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx]
        by_cases hxC : x ∈ C
        · rw [indicator_of_mem hxC, show b' x = b₁ (j x) from indicator_of_mem hx _]
          exact congrFun hbf (j x)
        · simp [hf0 _ (hout x hx hxC)]
      · simp [indicator_of_notMem hx]
  rw [heq] at hw
  have hbC' : MemLp (C.indicator b') 4 (frameVolume e') :=
    MemLp.indicator (p := 4) (μ := frameVolume e') (f := b') hC.measurableSet hb'
  have h1 := hreg (C.indicator b') hbC' hbC _ _ (memLp_indicator_of_isFrameIdentification hj hf)
    (memLp_indicator_of_isFrameIdentification hj hk) hw
  have h2 := memFrameL2Sobolev_one_indicator (he' := he) hj.symm
    (hC.image_of_continuousOn (j.continuousOn.mono hCj)) (by
      rintro _ ⟨x, hx, rfl⟩
      exact j.map_source (hCj hx)) (fun x hx => ?_) h1
  · refine h2.congr_ae (ae_of_all _ fun y => ?_)
    by_cases hy : y ∈ j.target
    · rw [indicator_of_mem (show y ∈ j.symm.source from hy), Function.comp_apply,
        indicator_of_mem (j.map_target hy), Function.comp_apply, j.right_inv hy]
    · rw [indicator_of_notMem (show y ∉ j.symm.source from hy), hf0 y]
      rintro ⟨x, hx, rfl⟩
      exact hy (j.map_source (hCj hx))
  · by_cases hxj : x ∈ j.source
    · rw [indicator_of_mem hxj, Function.comp_apply, hf0 _ (hout x hxj fun hxC => hx
        ⟨j x, mem_image_of_mem j hxC, j.left_inv hxj⟩)]
    · exact indicator_of_notMem hxj _

end FurtherProofs.InstantonKnot
