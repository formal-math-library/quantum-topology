/-
Small energy bounds the curvature of anti-self-dual connections, uniformly for a family of metrics.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Energy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Family
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.EnergyBound

/-!
# Epsilon-regularity for a family of metrics

The threshold for the energy below which the curvature of anti-self-dual connections is bounded, and
the bound, are the same for all metrics of a smooth family with parameters in a compact set.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.IsSmoothFamily.isFramePath`: the frames of a gauge.
* `FurtherProofs.InstantonKnot.MetricFrame.IsSmoothFamily.exists_energyDensity_le`: the bound.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {G : P → T.Stretch}

/-- The frames of a gauge for the metrics of a family. -/
theorem IsSmoothFamily.isFramePath (hG : IsSmoothFamily G) (k : T.Index) :
    PropertyP.IsFramePath (T.isLocalFrameOn_gaugeFrame k)
      (fun s => (T.stretch (G s)).gaugeFrame k) univ where
  isLocalFrameOn s := (T.stretch (G s)).isLocalFrameOn_gaugeFrame k
  contMDiff i j := by
    have h1 : ContMDiff (𝓘(ℝ, P).prod I) (𝓘(ℝ, P).prod I) ∞
        fun z : P × T.piece k => (z.1, (z.2 : M)) :=
      contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)
    have h2 := (hG k i j).comp_contMDiff h1 fun z => ⟨mem_univ _, z.2.2⟩
    exact h2.congr fun z => congrFun (congrFun ((G z.1).frameMatrix_gaugeFrame k z.2) i) j
  eq_of_notMem _ _ _ hx := (hx (mem_univ _)).elim

variable [I.Boundaryless] [SigmaCompactSpace M] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ P]

/-- Epsilon-regularity in the domain of a gauge. -/
private theorem IsSmoothFamily.exists_energyDensity_le_of_subset (hG : IsSmoothFamily G)
    (F : QuaternionBundle T) (k : T.Index) {L : Set M} (hL : IsCompact L) (hk : L ⊆ T.source k)
    {S : Set P} (hS : IsCompact S) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∃ V' ∈ 𝓝 x, ∃ N : ℝ,
      ∀ s ∈ S, ∀ A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ], F.IsConnection A →
      (∀ y ∈ V, ∀ i, (F.stretch (G s)).selfDualCurvature ((G s).components A) i y = 0) →
      ∫⁻ y in V, ENNReal.ofReal ((F.stretch (G s)).energyDensity ((G s).components A) y)
        ∂(T.stretch (G s)).volume ≤ ENNReal.ofReal ε₀ →
      ∀ y ∈ V', (F.stretch (G s)).energyDensity ((G s).components A) y ≤ N := by
  have hemb : Topology.IsOpenEmbedding (Subtype.val : T.piece k → M) :=
    (T.isOpen_source k).isOpenEmbedding_subtypeVal
  have hL' : IsCompact ((Subtype.val : T.piece k → M) ⁻¹' L) :=
    hemb.isInducing.isCompact_preimage' hL (hk.trans Subtype.range_coe.symm.subset)
  obtain ⟨ε₀, hε₀, h⟩ := (hG.isFramePath k).exists_energyDensity_le hL' hS
  refine ⟨ε₀, hε₀, fun x hx V hV => ?_⟩
  obtain ⟨V', hV', N, h1⟩ := h ⟨x, hk hx⟩ hx (Subtype.val ⁻¹' interior V)
    ((isOpen_interior.preimage continuous_subtype_val).mem_nhds (mem_interior_iff_mem_nhds.2 hV))
  refine ⟨Subtype.val '' V', hemb.image_mem_nhds.2 hV', N, fun s hs A hA hF hE => ?_⟩
  have hA' : (F.stretch (G s)).IsConnection ((G s).components A) :=
    (F.isConnection_components (G s)).2 hA
  have he (y : T.piece k) : PropertyP.energyDensity ((T.stretch (G s)).isLocalFrameOn_gaugeFrame k)
      ((F.stretch (G s)).localForm k ((G s).components A)) y =
        (F.stretch (G s)).energyDensity ((G s).components A) y :=
    QuaternionBundle.energyDensity_localForm (hA'.1.isDiffAt _)
  rintro _ ⟨y, hy, rfl⟩
  rw [← he]
  refine h1 s hs _ (fun i => ((QuaternionBundle.isConnection_iff.1 hA' k) i).1) (fun i y hy => ?_)
    ?_ y hy
  · exact (QuaternionBundle.selfDualCurvature_localForm_eq_zero_iff hA' y).2
      (hF y (interior_subset hy)) i
  · exact (QuaternionBundle.setLIntegral_energyDensity_localForm hA' k
      isOpen_interior.measurableSet).trans_le ((lintegral_mono_set
        (inter_subset_left.trans interior_subset)).trans hE)

/-- **Epsilon-regularity for a family of metrics.**  On a compact set there is one threshold for the
energy near a point below which the curvature of anti-self-dual connections is bounded there, for
all parameters in a compact set. -/
theorem IsSmoothFamily.exists_energyDensity_le (hG : IsSmoothFamily G) (F : QuaternionBundle T)
    {L : Set M} (hL : IsCompact L) {S : Set P} (hS : IsCompact S) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∃ V' ∈ 𝓝 x, ∃ N : ℝ,
      ∀ s ∈ S, ∀ A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ], F.IsConnection A →
      (∀ y ∈ V, ∀ i, (F.stretch (G s)).selfDualCurvature ((G s).components A) i y = 0) →
      ∫⁻ y in V, ENNReal.ofReal ((F.stretch (G s)).energyDensity ((G s).components A) y)
        ∂(T.stretch (G s)).volume ≤ ENNReal.ofReal ε₀ →
      ∀ y ∈ V', (F.stretch (G s)).energyDensity ((G s).components A) y ≤ N := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  refine hL.induction_on (p := fun L => ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∃ V' ∈ 𝓝 x, ∃ N : ℝ,
      ∀ s ∈ S, ∀ A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ], F.IsConnection A →
      (∀ y ∈ V, ∀ i, (F.stretch (G s)).selfDualCurvature ((G s).components A) i y = 0) →
      ∫⁻ y in V, ENNReal.ofReal ((F.stretch (G s)).energyDensity ((G s).components A) y)
        ∂(T.stretch (G s)).volume ≤ ENNReal.ofReal ε₀ →
      ∀ y ∈ V', (F.stretch (G s)).energyDensity ((G s).components A) y ≤ N)
    ⟨1, one_pos, fun x hx => hx.elim⟩
    (fun L L' hLL' ⟨ε, hε, h⟩ => ⟨ε, hε, fun x hx => h x (hLL' hx)⟩)
    (fun L L' ⟨ε, hε, h⟩ ⟨ε', hε', h'⟩ => ⟨min ε ε', lt_min hε hε', fun x hx V hV => ?_⟩)
    fun x _ => ?_
  · rcases hx with hx | hx
    · obtain ⟨V', hV', N, h1⟩ := h x hx V hV
      exact ⟨V', hV', N, fun s hs A hA hF hE => h1 s hs A hA hF
        (hE.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))⟩
    · obtain ⟨V', hV', N, h1⟩ := h' x hx V hV
      exact ⟨V', hV', N, fun s hs A hA hF hE => h1 s hs A hA hF
        (hE.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _)))⟩
  · obtain ⟨K, hK, hKs, hKc⟩ := local_compact_nhds
      ((T.isOpen_source (T.index x)).mem_nhds (T.mem_source_index x))
    exact ⟨K, mem_nhdsWithin_of_mem_nhds hK,
      hG.exists_energyDensity_le_of_subset F (T.index x) hKc hKs hS⟩

end FurtherProofs.InstantonKnot.MetricFrame
