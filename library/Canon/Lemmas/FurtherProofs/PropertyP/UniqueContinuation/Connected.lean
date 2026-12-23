/-
Unique continuation on open sets which are connected modulo a group.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.TwistedReducing
import Canon.Lemmas.FurtherProofs.PropertyP.UniqueContinuation.Jets

/-!
# Unique continuation modulo a group

A twisted jet of class `L²_1` which on an open set, connected modulo the group, solves an equation
of Dirac type with a smooth potential vanishes there if it vanishes on an open set that meets it.

## Main definition

* `FurtherProofs.PropertyP.vanishingSet J`: the points near which the values of a jet vanish.

## Main result

* `FurtherProofs.PropertyP.IsDiracSymbol.ae_eq_zero_of_isPreconnected_image`: unique continuation.
-/

open Set MeasureTheory Filter Topology Manifold
open scoped ContDiff RealInnerProductSpace Quaternion

noncomputable section

namespace FurtherProofs.PropertyP

section Topology

variable {M G : Type*} [Group G] [MulAction G M] [TopologicalSpace M]

/-- An invariant open set contains a set, connected modulo the group, which it meets, if the rest of
the set is open. -/
theorem subset_of_isPreconnected_image [ContinuousConstSMul G M] {A Z : Set M} (hA : IsOpen A)
    (hAc : IsPreconnected (Quotient.mk (MulAction.orbitRel G M) '' A)) (hZ : IsOpen Z)
    (hZG : ∀ (g : G), ∀ x ∈ Z, g • x ∈ Z) (hAZ : IsOpen (A \ Z)) (hne : (A ∩ Z).Nonempty) :
    A ⊆ Z := by
  have ho : IsOpenMap (Quotient.mk (MulAction.orbitRel G M)) := isOpenMap_quotient_mk'_mul
  by_contra h
  obtain ⟨x, hxA, hxZ⟩ := not_subset.1 h
  obtain ⟨y, hyA, hyZ⟩ := hne
  obtain ⟨p, -, ⟨a, ha, hap⟩, ⟨b, hb, hbp⟩⟩ := hAc _ _ (ho _ (hA.inter hZ)) (ho _ hAZ) (by
      rw [← image_union, inter_union_sdiff])
    ⟨_, mem_image_of_mem _ hyA, mem_image_of_mem _ ⟨hyA, hyZ⟩⟩
    ⟨_, mem_image_of_mem _ hxA, mem_image_of_mem _ ⟨hxA, hxZ⟩⟩
  obtain ⟨g, rfl⟩ : b ∈ MulAction.orbit G a := Quotient.exact (hbp.trans hap.symm)
  exact hb.2 (hZG g a ha.2)

/-- An invariant open and closed set contains the components modulo the group which it meets. -/
theorem mem_of_mem_connectedComponent [ContinuousConstSMul G M] {Z : Set M} (hZ : IsClopen Z)
    (hZG : ∀ (g : G), ∀ x ∈ Z, g • x ∈ Z) {x y : M} (hy : y ∈ Z)
    (hxy : Quotient.mk (MulAction.orbitRel G M) y ∈ connectedComponent (Quotient.mk _ x)) :
    x ∈ Z := by
  have ho : IsOpenMap (Quotient.mk (MulAction.orbitRel G M)) := isOpenMap_quotient_mk'_mul
  have hmem : ∀ {a b : M}, a ∈ Z → Quotient.mk (MulAction.orbitRel G M) a = Quotient.mk _ b →
      b ∈ Z := fun {a b} ha hab => by
    obtain ⟨g, rfl⟩ : b ∈ MulAction.orbit G a := Quotient.exact hab.symm
    exact hZG g a ha
  have h1 : (Quotient.mk (MulAction.orbitRel G M) '' Z)ᶜ = Quotient.mk _ '' Zᶜ := by
    ext p
    induction p using Quotient.inductionOn with | _ a => ?_
    exact ⟨fun h => ⟨a, fun ha => h ⟨a, ha, rfl⟩, rfl⟩,
      fun ⟨b, hb, hba⟩ ⟨c, hc, hca⟩ => hb (hmem hc (hca.trans hba.symm))⟩
  have h2 : IsClopen (Quotient.mk (MulAction.orbitRel G M) '' Z) :=
    ⟨⟨h1 ▸ ho _ hZ.compl.isOpen⟩, ho _ hZ.isOpen⟩
  rw [← connectedComponent_eq_iff_mem] at hxy
  obtain ⟨a, ha, hax⟩ := h2.connectedComponent_subset (mem_image_of_mem _ hy)
    (hxy.superset mem_connectedComponent)
  exact hmem ha hax

/-- A function which vanishes almost everywhere near every point of a set vanishes almost everywhere
there. -/
theorem ae_eq_zero_of_forall_mem {V : Type*} [Zero V] [SecondCountableTopology M]
    [MeasurableSpace M] {μ : Measure M} {u : M → V} {A : Set M}
    (h : ∀ x ∈ A, ∃ U ∈ 𝓝 x, ∀ᵐ y ∂μ, y ∈ U → u y = 0) : ∀ᵐ y ∂μ, y ∈ A → u y = 0 := by
  refine measure_mono_null (t := A ∩ {y | u y ≠ 0}) (fun y hy => Classical.not_imp.1 hy)
    (measure_null_of_locally_null _ fun x hx => ?_)
  obtain ⟨U, hU, hU0⟩ := h x hx.1
  exact ⟨(A ∩ {y | u y ≠ 0}) ∩ U, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hU),
    measure_mono_null (fun y hy => Classical.not_imp.2 ⟨hy.2, hy.1.2⟩) hU0⟩

end Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A manifold without boundary has small connected open sets. -/
theorem exists_isOpen_isPreconnected [BoundarylessManifold I M] {x : M} {U : Set M}
    (hU : U ∈ 𝓝 x) : ∃ C ⊆ U, IsOpen C ∧ x ∈ C ∧ IsPreconnected C := by
  have h1 : (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U ∈ 𝓝 (extChartAt I x x) := by
    refine inter_mem (mem_interior_iff_mem_nhds.1
      (I.isInteriorPoint_iff.1 (BoundarylessManifold.isInteriorPoint (I := I) (x := x)))) ?_
    refine (continuousAt_extChartAt_symm x).preimage_mem_nhds ?_
    rwa [extChartAt_to_inv]
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 h1
  have h2 := (extChartAt I x).symm_image_eq_source_inter_preimage (hrU.trans inter_subset_left)
  refine ⟨(extChartAt I x).symm '' Metric.ball (extChartAt I x x) r, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (hrU hy).2
  · rw [h2]
    exact (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
      Metric.isOpen_ball
  · rw [h2]
    exact ⟨mem_extChartAt_source x, Metric.mem_ball_self hr⟩
  · exact (convex_ball _ _).isPreconnected.image _
      ((continuousOn_extChartAt_symm x).mono (hrU.trans inter_subset_left))

variable [IsManifold I ∞ M] [BoundarylessManifold I M] {G : Type*} [Group G] [MulAction G M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {he : IsLocalFrameOn I E ∞ e univ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {J : ↥(frameSobolevJets V he)}

/-- The points near which the values of the jet vanish. -/
def vanishingSet (J : ↥(frameSobolevJets V he)) : Set M :=
  {x | ∃ U ∈ 𝓝 x, ∀ᵐ y ∂frameVolume e, y ∈ U → (J.1 y).1 = 0}

theorem isOpen_vanishingSet : IsOpen (vanishingSet J) :=
  isOpen_iff_mem_nhds.2 fun x ⟨U, hU, hU0⟩ => by
    filter_upwards [eventually_mem_nhds_iff.2 hU] with y hy using ⟨U, hy, hU0⟩

variable [SigmaCompactSpace M] {q : G → ℍ[ℝ]} {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V}

theorem smul_mem_vanishingSet (ht : IsTwist e q) (hJ : J ∈ twistedJets r V₀ he) (g : G) {x : M}
    (hx : x ∈ vanishingSet J) : g • x ∈ vanishingSet J := by
  obtain ⟨U, hU, hU0⟩ := hx
  obtain ⟨F, hF, hFG⟩ := hJ
  replace hF : J.1 =ᵐ[frameVolume e] F := hF
  refine ⟨(fun y => g⁻¹ • y) ⁻¹' U,
    (ht.contMDiff_smul g⁻¹).continuous.continuousAt.preimage_mem_nhds (by rwa [inv_smul_smul]), ?_⟩
  filter_upwards [hF, (ht.measurePreserving g⁻¹).quasiMeasurePreserving.ae (hU0.and hF)]
    with y h1 h2 hy
  have h3 := hFG.smul g (g⁻¹ • y)
  rw [smul_inv_smul, ← h2.2, jetAction_apply, h2.1 hy, map_zero] at h3
  exact congrArg Prod.fst (h1.trans h3)

variable [T2Space M] [DecidableEq ι] [Nonempty ι]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {γ : ι → V →L[ℝ] W} {Ω : Set M} {B : M → V →L[ℝ] W}

/-- Where a jet solves an equation of Dirac type, the set where it vanishes is open and closed. -/
theorem IsDiracSymbol.exists_subset_vanishingSet (hγ : IsDiracSymbol γ) (hΩ : IsOpen Ω)
    (hB : ContMDiffOn I 𝓘(ℝ, V →L[ℝ] W) ∞ B Ω)
    (hJ : ∀ᵐ x ∂frameVolume e, x ∈ Ω → ∑ i, γ i ((J.1 x).2 i) + B x (J.1 x).1 = 0) {x : M}
    (hx : x ∈ Ω) :
    ∃ C, IsOpen C ∧ x ∈ C ∧ ((C ∩ vanishingSet J).Nonempty → C ⊆ vanishingSet J) := by
  obtain ⟨C, hCΩ, hC, hxC, hCc⟩ := exists_isOpen_isPreconnected (I := I) (hΩ.mem_nhds hx)
  refine ⟨C, hC, hxC, fun ⟨y, hyC, U, hU, hU0⟩ z hz => ⟨C, hC.mem_nhds hz, ?_⟩⟩
  have h1 := hγ.ae_eq_zero_of_jet hC hCc (hB.mono hCΩ) (J := J) (by
    filter_upwards [hJ] with w hw hwC using hw (hCΩ hwC)) isOpen_interior
    ⟨y, hyC, mem_interior_iff_mem_nhds.2 hU⟩ (by
      filter_upwards [hU0] with w hw hwU using hw (interior_subset hwU))
  filter_upwards [h1] with w hw hwC
  rw [hw hwC]
  rfl

theorem IsDiracSymbol.isOpen_sdiff_vanishingSet (hγ : IsDiracSymbol γ) (hΩ : IsOpen Ω)
    (hB : ContMDiffOn I 𝓘(ℝ, V →L[ℝ] W) ∞ B Ω)
    (hJ : ∀ᵐ x ∂frameVolume e, x ∈ Ω → ∑ i, γ i ((J.1 x).2 i) + B x (J.1 x).1 = 0) :
    IsOpen (Ω \ vanishingSet J) :=
  isOpen_iff_mem_nhds.2 fun x hx => by
    obtain ⟨C, hC, hxC, hCZ⟩ := hγ.exists_subset_vanishingSet hΩ hB hJ hx.1
    filter_upwards [hΩ.mem_nhds hx.1, hC.mem_nhds hxC] with y hyΩ hyC
    exact ⟨hyΩ, fun hyZ => hx.2 (hCZ ⟨y, hyC, hyZ⟩ hxC)⟩

/-- **Unique continuation modulo a group.**  A twisted jet which solves an equation of Dirac type on
an open set, connected modulo the group, and vanishes on an open set that meets it vanishes
there. -/
theorem IsDiracSymbol.ae_eq_zero_of_isPreconnected_image (hγ : IsDiracSymbol γ) (ht : IsTwist e q)
    (hJG : J ∈ twistedJets r V₀ he) (hΩ : IsOpen Ω)
    (hΩc : IsPreconnected (Quotient.mk (MulAction.orbitRel G M) '' Ω))
    (hB : ContMDiffOn I 𝓘(ℝ, V →L[ℝ] W) ∞ B Ω)
    (hJ : ∀ᵐ x ∂frameVolume e, x ∈ Ω → ∑ i, γ i ((J.1 x).2 i) + B x (J.1 x).1 = 0)
    {O : Set M} (hO : IsOpen O) (hne : (Ω ∩ O).Nonempty)
    (h0 : ∀ᵐ x ∂frameVolume e, x ∈ O → (J.1 x).1 = 0) :
    ∀ᵐ x ∂frameVolume e, x ∈ Ω → (J.1 x).1 = 0 := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have : ContinuousConstSMul G M := ⟨fun g => (ht.contMDiff_smul g).continuous⟩
  obtain ⟨x, hxΩ, hxO⟩ := hne
  exact ae_eq_zero_of_forall_mem fun y hy => subset_of_isPreconnected_image hΩ hΩc
    isOpen_vanishingSet (fun g y hy => smul_mem_vanishingSet ht hJG g hy)
    (hγ.isOpen_sdiff_vanishingSet hΩ hB hJ) ⟨x, hxΩ, O, hO.mem_nhds hxO, h0⟩ hy

end FurtherProofs.PropertyP
