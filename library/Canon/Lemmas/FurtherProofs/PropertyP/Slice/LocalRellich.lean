/-
Compactness of bounded sequences of functions of local class `L²_1`.
-/
import Canon.Lemmas.Gauge.Patching.Extraction
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.LocalJet

/-!
# Compactness on the compact sets of a framed manifold

A sequence of functions which is bounded on every compact set in square mean together with its weak
derivatives has a subsequence that converges in square mean on every compact set and almost
everywhere.

## Main result

* `FurtherProofs.PropertyP.exists_subseq_convergesLocally`.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold MeasureTheory Module Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A subsequence which converges after cutting off by one function. -/
private theorem exists_subseq_cut {u : ℕ → M → V} {g : ℕ → ι → M → V}
    (h : ∀ n, IsLocalJet he (u n) (g n)) {θ : M → ℝ} (hθ : ContMDiff I 𝓘(ℝ) ∞ θ)
    (hθc : HasCompactSupport θ) {C : ℝ≥0}
    (hC : ∀ n, eLpNorm (u n) 2 ((frameVolume e).restrict (tsupport θ)) ≤ C ∧
      ∀ i, eLpNorm (g n i) 2 ((frameVolume e).restrict (tsupport θ)) ≤ C) :
    ∃ (φ : ℕ → ℕ) (F : M → V), StrictMono φ ∧ MemLp F 2 (frameVolume e) ∧
      Tendsto (fun n => eLpNorm ((fun x => θ x • u (φ n) x) - F) 2 (frameVolume e)) atTop (𝓝 0) ∧
      ∀ᵐ x ∂frameVolume e, Tendsto (fun n => θ x • u (φ n) x) atTop (𝓝 (F x)) := by
  set μ := frameVolume e
  have hd : ∀ i, Continuous (frameDeriv e i θ) := fun i =>
    continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hθ (by simp)
  obtain ⟨D, hD⟩ := hθc.exists_bound_of_continuous hθ.continuous
  choose D' hD' using fun i =>
    (hasCompactSupport_frameDeriv e i hθc).exists_bound_of_continuous (hd i)
  have hmul : ∀ {a : M → ℝ} {q : M → V} {c : ℝ}, Function.support a ⊆ tsupport θ →
      (∀ x, ‖a x‖ ≤ c) → eLpNorm q 2 (μ.restrict (tsupport θ)) ≤ C →
      eLpNorm (fun x => a x • q x) 2 μ ≤ c.toNNReal * C := fun {a q c} ha hac hq => by
    have h1 : (fun x => a x • q x) = (tsupport θ).indicator fun x => a x • q x :=
      (indicator_eq_self.2 fun x hx => ha fun h0 => hx (by simp [h0])).symm
    rw [h1, eLpNorm_indicator_eq_eLpNorm_restrict (isClosed_tsupport θ).measurableSet]
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (g := q) (c := c.toNNReal)
      (ae_of_all _ fun x => ?_) 2).trans (mul_le_mul' le_rfl hq)
    rw [nnnorm_smul]
    refine mul_le_mul' (NNReal.coe_le_coe.1 ?_) le_rfl
    exact (hac x).trans (Real.le_coe_toNNReal c)
  have hcut := fun n => (h n).cut hθ hθc
  obtain ⟨φ, F, hφ, hF, hlim⟩ := SobolevEmbedding.exists_subseq_tendsto_eLpNorm_of_compact he
    hθc.isCompact (f := fun n x => θ x • u n x)
    (g := fun n i x => θ x • g n i x + frameDeriv e i θ x • u n x) (fun n => (hcut n).1)
    (fun n i => (hcut n).2.1 i) (fun n i => (hcut n).2.2 i)
    (fun n x hx => by rw [image_eq_zero_of_notMem_tsupport hx, zero_smul])
    (A := D.toNNReal * C + ∑ i, (D.toNNReal * C + (D' i).toNNReal * C)) fun n => by
      push_cast
      refine add_le_add (hmul (subset_tsupport θ) hD (hC n).1) (Finset.sum_le_sum fun i _ => ?_)
      refine (eLpNorm_add_le (memLp_smul_of_restrict ((h n).memLp_deriv i) hθ.continuous hθc).1
        (memLp_smul_of_restrict (h n).memLp (hd i) (hasCompactSupport_frameDeriv e i hθc)).1
        one_le_two).trans (add_le_add (hmul (subset_tsupport θ) hD ((hC n).2 i)) ?_)
      exact hmul (fun x hx => by_contra fun h0 => hx
        (frameDeriv_eq_zero_of_notMem_tsupport e i h0)) (hD' i) (hC n).1
  obtain ⟨ψ, hψ, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
    (fun n => (hcut (φ n)).1.1) hF.1 hlim).exists_seq_tendsto_ae
  exact ⟨φ ∘ ψ, F, hφ.comp hψ, hF, hlim.comp hψ.tendsto_atTop, hae⟩

/-- **Compactness on compact sets.** -/
theorem exists_subseq_convergesLocally {u : ℕ → M → V} {g : ℕ → ι → M → V}
    (h : ∀ n, IsLocalJet he (u n) (g n))
    (hb : ∀ K : Set M, IsCompact K → ∃ C : ℝ≥0, ∀ n,
      eLpNorm (u n) 2 ((frameVolume e).restrict K) ≤ C ∧
        ∀ i, eLpNorm (g n i) 2 ((frameVolume e).restrict K) ≤ C) :
    ∃ (φ : ℕ → ℕ) (f : M → V), StrictMono φ ∧
      ConvergesLocally 2 (frameVolume e) (fun n => u (φ n)) f ∧
      ∀ᵐ x ∂frameVolume e, Tendsto (fun n => u (φ n) x) atTop (𝓝 (f x)) := by
  classical
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  set μ := frameVolume e
  let K : CompactExhaustion M := default
  have hθ : ∀ m, ∃ θ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ θ ∧ HasCompactSupport θ ∧ ∀ x ∈ K m, θ x = 1 :=
    fun m => by
      obtain ⟨θ, hθ1, hθ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I
        (n := (⊤ : ℕ∞)) (K.isCompact m).isClosed (K.subset_interior_succ m)
      exact ⟨θ, θ.contMDiff, HasCompactSupport.intro (K.isCompact (m + 1)) hθ0, fun x hx =>
        (hθ1.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds⟩
  choose θ hθs hθc hθ1 using hθ
  obtain ⟨φ, hφ, hall⟩ := SmoothConvergence.exists_diagonal_subseq
    (P := fun m φ => ∃ F : M → V, MemLp F 2 μ ∧
      Tendsto (fun n => eLpNorm ((fun x => θ m x • u (φ n) x) - F) 2 μ) atTop (𝓝 0) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => θ m x • u (φ n) x) atTop (𝓝 (F x)))
    (fun m φ _ => by
      obtain ⟨C, hC⟩ := hb _ (hθc m).isCompact
      obtain ⟨ψ, F, hψ, h1⟩ := exists_subseq_cut (fun n => h (φ n)) (hθs m) (hθc m)
        fun n => hC (φ n)
      exact ⟨ψ, hψ, F, h1⟩)
    (fun m φ φ' σ ⟨F, h1, h2, h3⟩ hσ heq => by
      refine ⟨F, h1, (h2.comp hσ).congr' ?_, h3.mono fun x hx => (hx.comp hσ).congr' ?_⟩
      · filter_upwards [heq] with n hn
        simp only [Function.comp_apply, hn]
      · filter_upwards [heq] with n hn
        simp only [Function.comp_apply, hn])
  choose F hF hlim hae using hall
  set f : M → V := fun x =>
    if h : ∃ y, Tendsto (fun n => u (φ n) x) atTop (𝓝 y) then h.choose else 0 with hf
  have hfx : ∀ {x y}, Tendsto (fun n => u (φ n) x) atTop (𝓝 y) → f x = y := fun {x y} hy => by
    have hex : ∃ y, Tendsto (fun n => u (φ n) x) atTop (𝓝 y) := ⟨y, hy⟩
    rw [hf]
    simp only [dif_pos hex]
    exact tendsto_nhds_unique hex.choose_spec hy
  have hKf : ∀ᵐ x ∂μ, ∀ m, x ∈ K m → f x = F m x ∧
      Tendsto (fun n => u (φ n) x) atTop (𝓝 (f x)) := by
    filter_upwards [ae_all_iff.2 hae] with x hx m hxm
    have h1 := hx m
    simp only [hθ1 m x hxm, one_smul] at h1
    exact ⟨hfx h1, by rwa [hfx h1]⟩
  refine ⟨φ, f, hφ, fun L hL => ?_, ?_⟩
  · obtain ⟨m, hm⟩ := K.exists_superset_of_isCompact hL
    have heq : ∀ᵐ x ∂μ.restrict L, f x = F m x := by
      filter_upwards [ae_restrict_mem hL.measurableSet, ae_restrict_of_ae hKf] with x hx hx'
      exact (hx' m (hm hx)).1
    refine ⟨fun n => (h (φ n)).memLp L hL, ((hF m).restrict L).ae_eq (heq.mono fun _ => Eq.symm),
      ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlim m)
      (fun _ => zero_le) fun n => le_trans (le_of_eq (eLpNorm_congr_ae ?_))
        (eLpNorm_mono_measure _ Measure.restrict_le_self)
    filter_upwards [ae_restrict_mem hL.measurableSet, heq] with x hx hx'
    rw [Pi.sub_apply, Pi.sub_apply, hx', hθ1 m x (hm hx), one_smul]
  · filter_upwards [hKf] with x hx
    obtain ⟨m, hm⟩ := K.exists_mem x
    exact (hx m hm).2

end FurtherProofs.PropertyP
