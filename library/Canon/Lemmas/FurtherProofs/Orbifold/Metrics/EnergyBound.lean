/-
Small energy bounds the curvature of anti-self-dual connections over an orbifold, uniformly for a
family of metrics.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.EnergyBound
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Family

/-!
# Epsilon-regularity for a family of metrics on an orbifold

The threshold for the energy below which the curvature of anti-self-dual connections is bounded, and
the bound, are the same for all metrics of a smooth family with parameters in a compact set.

## Main result

* `FurtherProofs.Orbifold.MetricFrame.IsSmoothFamily.exists_energyDensity_le`: the bound.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold Filter MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.MetricFrame

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] [I.Boundaryless] {T : MetricFrame I X 4}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {G : P → T.Stretch}
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]

/-- Epsilon-regularity near a point. -/
private theorem IsSmoothFamily.exists_energyDensity_le_of_isUniformized (hG : IsSmoothFamily G)
    (F : QuaternionBundle T) {W : Set (Cover I X)} {a : Finset (Move I X)} (hW : IsUniformized W a)
    {L : Set (Cover I X)} (hL : IsCompact L) (hLW : L ⊆ W) {S : Set P} (hS : IsCompact S) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ x ∈ proj '' L, ∀ V ∈ 𝓝 x, ∃ V' ∈ 𝓝 x, ∃ N : ℝ,
      ∀ s ∈ S, ∀ A : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ], F.IsConnection A →
      (∀ y ∈ V, ∀ i, (F.stretch (G s)).selfDualCurvature ((G s).components A) i y = 0) →
      ∫⁻ y in V, ENNReal.ofReal ((F.stretch (G s)).energyDensity ((G s).components A) y)
        ∂(T.stretch (G s)).volume ≤ ENNReal.ofReal ε₀ →
      ∀ y ∈ V', (F.stretch (G s)).energyDensity ((G s).components A) y ≤ N := by
  obtain ⟨ε, hε, h⟩ := InstantonKnot.MetricFrame.IsSmoothFamily.exists_energyDensity_le hG F.onCover
    hL hS
  refine ⟨ε / (a.card + 1), by positivity, ?_⟩
  rintro _ ⟨y, hy, rfl⟩ V hV
  have hVo : IsOpen (proj ⁻¹' interior V : Set (Cover I X)) :=
    isOpen_interior.preimage continuous_proj
  obtain ⟨V', hV', N, h1⟩ := h y hy (proj ⁻¹' interior V ∩ W) (inter_mem
    (hVo.mem_nhds (mem_interior_iff_mem_nhds.2 hV)) (hW.isOpen.mem_nhds (hLW hy)))
  refine ⟨proj '' V', (isOpenMap_proj (I := I)).image_mem_nhds hV', N, ?_⟩
  rintro s hs A hA hF hE _ ⟨z, hz, rfl⟩
  have hA' : (F.stretch (G s)).IsConnection ((G s).components A) :=
    (F.isConnection_components (G s)).2 hA
  have hd (z : Cover I X) := hA'.1.isDiffAt (proj z)
  have he : (F.stretch (G s)).onCover.energyDensity ((G s).components A ∘ proj) =
      (F.stretch (G s)).energyDensity ((G s).components A) ∘ proj :=
    funext fun z => QuaternionBundle.energyDensity_proj (hd z)
  have hm : Measurable fun x =>
      ENNReal.ofReal ((F.stretch (G s)).energyDensity ((G s).components A) x) := by
    refine Measurable.ennreal_ofReal (Continuous.measurable
      ((isOpenQuotientMap_proj I X).isQuotientMap.continuous_iff.2 ?_))
    rw [← he]
    exact InstantonKnot.QuaternionBundle.continuous_energyDensity
      (QuaternionBundle.isConnection_comp_proj_iff.2 hA')
  refine (congrFun he z).symm.trans_le (h1 s hs (A ∘ proj)
    (QuaternionBundle.isConnection_comp_proj_iff.2 hA) (fun w hw i =>
      (QuaternionBundle.selfDualCurvature_proj (hd w) i).trans (hF _ (interior_subset hw.1) i)) ?_
        z hz)
  calc _ = ∫⁻ x in interior V, ENNReal.ofReal ((F.stretch (G s)).energyDensity
          ((G s).components A) x) ∂((T.stretch (G s)).cover.volume.restrict W).map proj := by
        rw [setLIntegral_map isOpen_interior.measurableSet hm continuous_proj.measurable,
          Measure.restrict_restrict hVo.measurableSet]
        exact lintegral_congr fun w => congrArg ENNReal.ofReal (congrFun he w)
    _ ≤ a.card * ENNReal.ofReal (ε / (a.card + 1)) := by
        rw [(T.stretch (G s)).map_restrict_of_isUniformized hW, Measure.restrict_smul,
          lintegral_smul_measure]
        refine mul_le_mul' le_rfl (le_trans ?_ hE)
        exact lintegral_mono' (Measure.restrict_mono interior_subset Measure.restrict_le_self)
          le_rfl
    _ ≤ _ := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

/-- **Epsilon-regularity for a family of metrics.**  On a compact set there is one threshold for the
energy near a point below which the curvature of anti-self-dual connections is bounded there, for
all parameters in a compact set. -/
theorem IsSmoothFamily.exists_energyDensity_le (hG : IsSmoothFamily G) (F : QuaternionBundle T)
    {L : Set X} (hL : IsCompact L) {S : Set P} (hS : IsCompact S) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∃ V' ∈ 𝓝 x, ∃ N : ℝ,
      ∀ s ∈ S, ∀ A : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ], F.IsConnection A →
      (∀ y ∈ V, ∀ i, (F.stretch (G s)).selfDualCurvature ((G s).components A) i y = 0) →
      ∫⁻ y in V, ENNReal.ofReal ((F.stretch (G s)).energyDensity ((G s).components A) y)
        ∂(T.stretch (G s)).volume ≤ ENNReal.ofReal ε₀ →
      ∀ y ∈ V', (F.stretch (G s)).energyDensity ((G s).components A) y ≤ N := by
  have : LocallyCompactSpace (Cover I X) := Manifold.locallyCompact_of_finiteDimensional I
  refine hL.induction_on (p := fun L => ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∃ V' ∈ 𝓝 x, ∃ N : ℝ,
      ∀ s ∈ S, ∀ A : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ], F.IsConnection A →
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
  · obtain ⟨W, a, hx, hW⟩ := exists_isUniformized (lift x : Cover I X)
    obtain ⟨K, hK, hKW, hKc⟩ := local_compact_nhds (hW.isOpen.mem_nhds hx)
    have h1 := (isOpenMap_proj (I := I) (X := X)).image_mem_nhds hK
    rw [proj_lift] at h1
    exact ⟨proj '' K, mem_nhdsWithin_of_mem_nhds h1,
      hG.exists_energyDensity_le_of_isUniformized F hW hKc hKW hS⟩

end FurtherProofs.Orbifold.MetricFrame
