/-
Unique continuation on framed manifolds with necks.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.UniqueContinuation.Connected
import Canon.Lemmas.FurtherProofs.PropertyP.UniqueContinuation.Neck

/-!
# Unique continuation on manifolds with necks

A framed manifold with a group action is covered by an open set and disjoint necks.  A twisted jet
of class `L²_1` which solves an equation of Dirac type with a smooth potential on the open set, and
an equation with terms on the slices on the necks, is zero if it vanishes on an open set that meets
the first one in every component modulo the group.

## Main definition

* `FurtherProofs.PropertyP.IsNeckSystem G he Ω t N T`: the set `Ω` and the necks `N k` with the
  times `t k` in `T k`.

## Main result

* `FurtherProofs.PropertyP.IsNeckSystem.eq_zero`: unique continuation.
-/

open Set MeasureTheory Filter Topology Manifold
open scoped ContDiff RealInnerProductSpace Quaternion
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable [IsManifold I ∞ M] {G : Type*} [Group G] [MulAction G M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x} {κ : Type*}

/-- The manifold is covered by the open set `Ω` and disjoint necks, each of which meets `Ω` in full
slices.  The group preserves them, and the slices are connected modulo the group. -/
structure IsNeckSystem (G : Type*) [Group G] [MulAction G M] (he : IsLocalFrameOn I E ∞ e univ)
    (Ω : Set M) (t : κ → M → ℝ) (N : κ → Set M) (T : κ → Set ℝ) : Prop where
  isOpen : IsOpen Ω
  isNeck (k : κ) : IsNeck he (t k) (N k) (T k)
  mem_or_exists_mem (x : M) : x ∈ Ω ∨ ∃ k, x ∈ N k
  eq_of_mem (k l : κ) (x : M) : x ∈ N k → x ∈ N l → k = l
  smul_mem (g : G) (x : M) : x ∈ Ω → g • x ∈ Ω
  smul_mem_neck (k : κ) (g : G) (x : M) : x ∈ N k → g • x ∈ N k
  exists_inter_eq (k : κ) : ∃ O, IsOpen O ∧ N k ∩ Ω = N k ∩ t k ⁻¹' O
  isPreconnected (k : κ) (O : Set ℝ) : IsOpen O → O.OrdConnected → O ⊆ T k →
    IsPreconnected (Quotient.mk (MulAction.orbitRel G M) '' (N k ∩ t k ⁻¹' O))

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M] [DecidableEq ι] [Nonempty ι]
  {he : IsLocalFrameOn I E ∞ e univ} {q : G → ℍ[ℝ]}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {γ : ι → V →L[ℝ] W} {Ω : Set M} {t : κ → M → ℝ} {N : κ → Set M} {T : κ → Set ℝ}

/-- **Unique continuation on a manifold with necks.**  A twisted jet which solves an equation of
Dirac type on `Ω`, and an equation with terms on the slices on the necks, and vanishes on an open
set that meets `Ω` in every component modulo the group is zero. -/
theorem IsNeckSystem.eq_zero (hS : IsNeckSystem G he Ω t N T) (ht : IsTwist e q)
    (hγ : IsDiracSymbol γ) {J : ↥(frameSobolevJets V he)} (hJG : J ∈ twistedJets r V₀ he)
    {B : M → V →L[ℝ] W} (hB : ContMDiffOn I 𝓘(ℝ, V →L[ℝ] W) ∞ B Ω)
    (hJ : ∀ᵐ x ∂frameVolume e, x ∈ Ω → ∑ i, γ i ((J.1 x).2 i) + B x (J.1 x).1 = 0)
    (hN : ∀ k, ∃ C, IsTimeBounded (t k) (N k) γ J C) {O : Set M} (hO : IsOpen O)
    (hne : ∀ x, ∃ y ∈ Ω ∩ O,
      Quotient.mk (MulAction.orbitRel G M) y ∈ connectedComponent (Quotient.mk _ x))
    (h0 : ∀ᵐ x ∂frameVolume e, x ∈ O → (J.1 x).1 = 0) : J = 0 := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have : ContinuousConstSMul G M := ⟨fun g => (ht.contMDiff_smul g).continuous⟩
  set Z := vanishingSet J
  have hZo : IsOpen Z := isOpen_vanishingSet
  have hZG : ∀ (g : G), ∀ x ∈ Z, g • x ∈ Z := fun g x hx => smul_mem_vanishingSet ht hJG g hx
  -- the necks
  have hneck : ∀ k, (N k ∩ Ω ∩ Z).Nonempty → N k ⊆ Z := fun k ⟨x, hx, hxZ⟩ => by
    obtain ⟨O', hO', hNΩ⟩ := hS.exists_inter_eq k
    have hxO : t k x ∈ O' := (hNΩ.subset hx).2
    obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 (hO'.inter (hS.isNeck k).isOpen_times) _
      ⟨hxO, (hS.isNeck k).mapsTo hx.1⟩
    have hA : IsOpen (N k ∩ t k ⁻¹' Metric.ball (t k x) ε) :=
      (hS.isNeck k).contMDiffOn.continuousOn.isOpen_inter_preimage (hS.isNeck k).isOpen
        Metric.isOpen_ball
    have hAΩ : N k ∩ t k ⁻¹' Metric.ball (t k x) ε ⊆ Ω := fun y hy =>
      (hNΩ.superset ⟨hy.1, (hεO hy.2).1⟩).2
    have h1 := subset_of_isPreconnected_image hA (hS.isPreconnected k _ Metric.isOpen_ball
      (by rw [Real.ball_eq_Ioo]; exact ordConnected_Ioo) (hεO.trans inter_subset_right)) hZo hZG
      (hγ.isOpen_sdiff_vanishingSet hA (hB.mono hAΩ) (by
        filter_upwards [hJ] with y hy hyA using hy (hAΩ hyA)))
      ⟨x, ⟨hx.1, Metric.mem_ball_self hε⟩, hxZ⟩
    obtain ⟨C, hC⟩ := hN k
    have h2 := (hS.isNeck k).ae_eq_zero hγ hC Metric.isOpen_ball
      ⟨t k x, (hS.isNeck k).mapsTo hx.1, Metric.mem_ball_self hε⟩ (by
        filter_upwards [ae_eq_zero_of_forall_mem fun y hy => h1 hy] with y hy hyN hyt
        exact hy ⟨hyN, hyt⟩)
    exact fun y hy => ⟨N k, (hS.isNeck k).isOpen.mem_nhds hy, h2⟩
  -- everywhere
  set Z₁ : Set M := Z ∩ Ω ∪ ⋃ k ∈ {k | N k ⊆ Z}, N k
  have hZ₁Z : Z₁ ⊆ Z := union_subset inter_subset_left (iUnion₂_subset fun k hk => hk)
  have hZ₁ : IsClopen Z₁ := by
    refine ⟨⟨isOpen_iff_mem_nhds.2 fun x hx => ?_⟩,
      (hZo.inter hS.isOpen).union (isOpen_biUnion fun k _ => (hS.isNeck k).isOpen)⟩
    obtain hxΩ | ⟨k, hk⟩ := hS.mem_or_exists_mem x
    · obtain ⟨C, hC, hxC, hCZ⟩ := hγ.exists_subset_vanishingSet hS.isOpen hB hJ hxΩ
      filter_upwards [hC.mem_nhds hxC] with y hyC
      exact fun hy => hx (Or.inl ⟨hCZ ⟨y, hyC, hZ₁Z hy⟩ hxC, hxΩ⟩)
    · have hkZ : ¬N k ⊆ Z := fun h => hx (Or.inr (mem_iUnion₂.2 ⟨k, h, hk⟩))
      filter_upwards [(hS.isNeck k).isOpen.mem_nhds hk] with y hyk
      refine fun hy => hkZ ?_
      obtain hy | hy := hy
      · exact hneck k ⟨y, ⟨hyk, hy.2⟩, hy.1⟩
      · obtain ⟨l, hl, hyl⟩ := mem_iUnion₂.1 hy
        exact hS.eq_of_mem k l y hyk hyl ▸ hl
  have hZ₁G : ∀ (g : G), ∀ x ∈ Z₁, g • x ∈ Z₁ := by
    rintro g x (⟨hxZ, hxΩ⟩ | hx)
    · exact Or.inl ⟨hZG g x hxZ, hS.smul_mem g x hxΩ⟩
    · obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 hx
      exact Or.inr (mem_iUnion₂.2 ⟨k, hk, hS.smul_mem_neck k g x hxk⟩)
  have h1 : ∀ x, x ∈ Z := fun x => by
    obtain ⟨y, ⟨hyΩ, hyO⟩, hxy⟩ := hne x
    exact hZ₁Z (mem_of_mem_connectedComponent hZ₁ hZ₁G
      (Or.inl ⟨⟨O, hO.mem_nhds hyO, h0⟩, hyΩ⟩) hxy)
  refine frameSobolevJets_eq_zero_of_fst_ae_eq_zero he J ?_
  filter_upwards [ae_eq_zero_of_forall_mem fun x _ => h1 x] with x hx using hx (mem_univ x)

end FurtherProofs.PropertyP
