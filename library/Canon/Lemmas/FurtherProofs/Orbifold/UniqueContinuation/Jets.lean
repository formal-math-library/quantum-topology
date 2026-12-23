/-
Unique continuation for sections of local class `L²_1` over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.Jets
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Symbol
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.LocalJet

/-!
# Unique continuation for sections of local class `L²_1`

A section of local class `L²_1` which on a connected open set solves an equation of Dirac type with
a smooth potential, and vanishes on an open part of it, vanishes there.  This follows from the same
fact on the manifold over the orbifold.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.IsLocalJet.ae_eq_zero`: unique continuation.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {n : ℕ} {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V]

/-- A measurable function which vanishes on an open set of the manifold vanishes on its image. -/
theorem MetricFrame.ae_eq_zero_of_comp_proj {f : X → V} (hf : AEStronglyMeasurable f T.volume)
    {O : Set (Cover I X)} (hO : IsOpen O)
    (h : ∀ᵐ y ∂T.cover.volume, y ∈ O → f (proj y) = 0) :
    ∀ᵐ x ∂T.volume, x ∈ proj '' O → f x = 0 := by
  have h1 : ∀ᵐ y ∂T.cover.volume.restrict O, hf.mk f (proj y) = 0 := by
    refine (ae_restrict_iff' hO.measurableSet).2 ?_
    filter_upwards [h, T.ae_volume_iff.1 hf.ae_eq_mk] with y hy hy' hyO
    rw [← hy', hy hyO]
  have h2 := ae_mono (T.restrict_image_le hO) ((ae_map_iff continuous_proj.measurable.aemeasurable
    (hf.stronglyMeasurable_mk.measurableSet_eq_fun stronglyMeasurable_zero)).2 h1)
  filter_upwards [(ae_restrict_iff' (isOpenMap_proj O hO).measurableSet).1 h2, hf.ae_eq_mk]
    with x hx hx' hxO
  rw [hx']
  exact hx hxO

namespace MetricBundle

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {W : Type*} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {F : MetricBundle T V} {F' : MetricBundle T W}
  {γ : Fin n → V →L[ℝ] W} {f : X → V} {g : X → PiLp 2 fun _ : Fin n => V}

omit [I.Boundaryless] [FiniteDimensional ℝ V] in
/-- Sections of local class `L²_1` are measurable. -/
theorem IsLocalJet.aestronglyMeasurable (h : F.IsLocalJet f g) :
    AEStronglyMeasurable f T.volume := by
  have : LocallyCompactSpace X := locallyCompactSpace_quotient I X
  have : SigmaCompactSpace X := sigmaCompactSpace_quotient I X
  let K : CompactExhaustion X := default
  rw [← Measure.restrict_univ (μ := T.volume), ← K.iUnion_eq, aestronglyMeasurable_iUnion_iff]
  exact fun k => (h.memLp (K.isCompact k)).1

/-- **Unique continuation.**  A section of local class `L²_1` which on a connected open set solves
an equation of Dirac type with a smooth potential, and vanishes on an open set that meets it,
vanishes there. -/
theorem IsLocalJet.ae_eq_zero [NeZero n] (h : F.IsLocalJet f g) (hγ : PropertyP.IsDiracSymbol γ)
    (hF : IsParallelSymbol F F' γ) {Ω : Set X} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    {B : X → V →L[ℝ] W} (hB : ∀ k p, ContMDiffOn I 𝓘(ℝ, W) ∞
      (fun y => F'.cover.turn k y (B (proj y) ((F.cover.turn k y).symm p)))
      (T.cover.source k ∩ proj ⁻¹' Ω))
    (hfg : ∀ᵐ x ∂T.volume, x ∈ Ω → ∑ i, γ i (g x i) + B x (f x) = 0) {O : Set X} (hO : IsOpen O)
    (hne : (Ω ∩ O).Nonempty) (h0 : ∀ᵐ x ∂T.volume, x ∈ O → f x = 0) :
    ∀ᵐ x ∂T.volume, x ∈ Ω → f x = 0 := by
  have : SecondCountableTopology X :=
    (isOpenQuotientMap_proj I X).isQuotientMap.secondCountableTopology (isOpenMap_proj (I := I))
  obtain ⟨x₀, hx₀⟩ := hne
  refine PropertyP.ae_eq_zero_of_forall_mem fun x hx => hΩc.induction₂'
    (fun x y => (∃ U ∈ 𝓝 x, ∀ᵐ z ∂T.volume, z ∈ U → f z = 0) →
      ∃ U ∈ 𝓝 y, ∀ᵐ z ∂T.volume, z ∈ U → f z = 0)
    (fun x hx => ?_) (fun _ _ _ _ _ _ h1 h2 h => h2 (h1 h)) hx₀.1 hx ⟨O, hO.mem_nhds hx₀.2, h0⟩
  obtain ⟨C, hCΩ, hC, hxC, hCc⟩ := PropertyP.exists_isOpen_isPreconnected (I := I)
    ((hΩ.preimage (continuous_proj (I := I))).mem_nhds
      (show lift x ∈ proj ⁻¹' Ω by rwa [mem_preimage, proj_lift]))
  have hxC' : x ∈ proj '' C := ⟨_, hxC, proj_lift x⟩
  have h1 (y z : X) (hy : y ∈ proj '' C) (hz : z ∈ proj '' C)
      (h2 : ∃ U ∈ 𝓝 y, ∀ᵐ w ∂T.volume, w ∈ U → f w = 0) :
      ∃ U ∈ 𝓝 z, ∀ᵐ w ∂T.volume, w ∈ U → f w = 0 := by
    obtain ⟨U, hU, hU0⟩ := h2
    obtain ⟨y, hyC, rfl⟩ := hy
    refine ⟨proj '' C, (isOpenMap_proj C hC).mem_nhds hz,
      MetricFrame.ae_eq_zero_of_comp_proj h.aestronglyMeasurable hC ?_⟩
    refine h.comp_proj.ae_eq_zero hγ hF hC hCc (fun k p => (hB k p).mono
      (inter_subset_inter_right _ hCΩ)) ?_ (isOpen_interior.preimage continuous_proj)
      ⟨y, hyC, mem_interior_iff_mem_nhds.2 hU⟩ ?_
    · filter_upwards [T.ae_volume_iff.1 hfg] with w hw hwC using hw (hCΩ hwC)
    · filter_upwards [T.ae_volume_iff.1 hU0] with w hw hwU using hw (interior_subset hwU)
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpenMap_proj C hC).mem_nhds hxC')] with y hy
    using ⟨h1 x y hxC' hy, h1 y x hy hxC'⟩

end MetricBundle

end FurtherProofs.Orbifold
