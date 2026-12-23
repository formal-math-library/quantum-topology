/-
Every graph of a cellulated manifold moves into the core, where a loop counts with its dimension.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Realisation.Axes
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Realisation.PushFamily
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Realisation.PushGraph
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Removal.Chain

/-!
# Reaching the core

A small move puts a graph off the centres of the balls and off the axes of the slabs. Then the
pushes of balls and slabs and a compression of the thickened graph carry it into the core.

## Main results

* `LatticeConjectures.Skein.exists_isLooseIsotopic_off_curves`: a small move off curves.
* `LatticeConjectures.Skein.IsCellSystem.exists_isLooseIsotopic_core`: graphs of the thin part off
  the axes move into the core there.
* `LatticeConjectures.Skein.IsCellSystem.exists_isLooseIsotopic_core_univ`: all graphs move into
  the core.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set Function RibbonGraphB RibbonGraphB.Exists
open RibbonSkein RibbonSkein.EmbeddedRibbonGraph TensorCat
open LatticeConjectures.Removal (exists_nearMove exists_constFamily exists_isLooseMove_of_moves)
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M}

/-- **A small move puts a graph off finitely many curves.** -/
theorem exists_isLooseIsotopic_off_curves {W A : Set M} (hW : IsOpen W) (hU : IsOpen (W \ A))
    {m : ℕ} {γ : Fin m → ℝ → M} (hγ : ∀ j, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ j))
    (hA : A ⊆ ⋃ j, range (γ j)) (T : InManifold C o) (hT : T.support ⊆ W) :
    ∃ T' : InManifold C o, T'.support ⊆ W \ A ∧ IsLooseIsotopic W T T' := by
  obtain rfl | ⟨P, rfl⟩ := T.eq_void_or_exists_graph_eq
  · refine ⟨InManifold.void o, ?_, .refl _⟩
    simp [InManifold.support_eq_figure, InManifold.void]
  have hψ := isSpaceChart_drawing P
  have hS : P.diagram.shape.IsLoose := P.diagram.isLoose_shape
  set V := P.nhd ∩ P.chart ⁻¹' W
  have hV : IsOpen V := hψ.contMDiffOn.continuousOn.isOpen_inter_preimage hψ.isOpen hW
  have hSV : shapePoints P.diagram.shape ⊆ V := fun p hp =>
    ⟨P.support_subset_nhd hp, hT (P.support_graph.symm ▸ mem_image_of_mem _ hp)⟩
  obtain ⟨G, B, hG, -, hB, hfix, -, T', hT', hoff⟩ :=
    exists_nearMove hU hγ hA hψ hS hV Subset.rfl hSV
  obtain ⟨F, hF⟩ := exists_constFamily hS
  refine ⟨T', hoff, .rel _ _ (exists_isLooseMove_of_moves hψ F (fun t _ => (hF t).symm ▸ hSV)
    isMove_id hG (empty_subset _) hB (fun _ _ _ _ => rfl) hfix ?_ ((hF 1).symm ▸ hT'))⟩
  rw [hF 0, LooseFamily.move_id _ fun _ => rfl, figure_graph_drawing]

variable {D : Type*} [Finite D] [DecidableEq D] {V' E' F' P ι : Type*}
  {Γ : CombinatorialMapB D V' E' F'} {G : ThickGraph Γ}
  {tube : P → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {Ω : Set (ℝ × ℝ × ℝ)} {chart : ℝ × ℝ × ℝ → M}
  {slab : P → ℝ × ℝ × ℝ → M} {ball : ι → ℝ × ℝ × ℝ → M}
  {κ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

omit [CompleteSpace E] [MonoidalCategory C] [RightRigidCategory C] in
/-- The pushes of the slabs keep the thin part off the axes. -/
theorem IsCellSystem.mapsTo_slabPush_thinPart (hs : IsCellSystem o G tube Ω chart slab ball)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    MapsTo (chartPush slab slabDom (slabPush t)) (thinPart chart Ω slab \ slabAxes slab)
      (thinPart chart Ω slab \ slabAxes slab) := by
  rintro y ⟨hy, hya⟩
  by_cases hex : ∃ p, y ∈ slab p '' slabDom
  · obtain ⟨p, q, hq, rfl⟩ := hex
    rw [chartPush_apply hs.slab_family _ p hq]
    have hq0 : planarNorm q ≠ 0 := fun e => hya (mem_iUnion.2 ⟨p, q, ⟨hq, e⟩, rfl⟩)
    obtain ⟨hq', hq0'⟩ := slabPush_mem ht hq hq0
    refine ⟨?_, fun ha => ?_⟩
    · by_cases hw : |q.2.2| < 1 / 2
      · exact Or.inr (mem_iUnion.2 ⟨p, _, ⟨hq', hw⟩, rfl⟩)
      refine Or.inl (hs.slab_mem_chart p hq' ?_)
      have hr : 1 < planarNorm q := by
        by_contra hr
        rcases hy with hy | hy
        · exact Set.disjoint_left.1 (hs.slab_inner p)
            (mem_image_of_mem _ ⟨hq, not_lt.1 hr⟩) hy
        · obtain ⟨p', q', ⟨hq₁, hq₂⟩, he⟩ := mem_iUnion.1 hy
          obtain rfl : p' = p := by
            by_contra hne
            exact Set.disjoint_left.1 (hs.slab_family.disjoint hne) (mem_image_of_mem _ hq₁)
              (he ▸ mem_image_of_mem _ hq)
          obtain rfl := (hs.slab_family.isSpaceChart p').injOn hq₁ hq he
          exact hw hq₂
      rw [planarNorm_slabPush ht hq0]
      exact lt_add_of_lt_of_nonneg hr (mul_nonneg (time_mul_heightCut_mem ht _).1
        (pushWeight_nonneg _))
    · obtain ⟨p', q', ⟨hq₁, hq₂⟩, he⟩ := mem_iUnion.1 ha
      obtain rfl : p' = p := by
        by_contra hne
        exact Set.disjoint_left.1 (hs.slab_family.disjoint hne) (mem_image_of_mem _ hq₁)
          (he ▸ mem_image_of_mem _ hq')
      obtain rfl := (hs.slab_family.isSpaceChart p').injOn hq₁ hq' he
      exact hq0' hq₂
  · rw [chartPush_of_notMem fun p hp => hex ⟨p, hp⟩]
    exact ⟨hy, hya⟩

omit [CompleteSpace E] [MonoidalCategory C] [RightRigidCategory C] in
/-- The chart lies in the thin part off the axes. -/
theorem IsCellSystem.image_subset_thinPart_diff (hs : IsCellSystem o G tube Ω chart slab ball) :
    chart '' Ω ⊆ thinPart chart Ω slab \ slabAxes slab := by
  refine fun y hy => ⟨Or.inl hy, fun ha => ?_⟩
  obtain ⟨p, z, ⟨hz, h0⟩, rfl⟩ := mem_iUnion.1 ha
  exact Set.disjoint_left.1 (hs.slab_inner p)
    (mem_image_of_mem _ ⟨hz, (h0 : planarNorm z = 0).le.trans zero_le_one⟩) hy

variable [T2Space M]

/-- **Graphs of the thin part off the axes move into the core there**, when a family of
embeddings of the domain of the chart into itself ends in the core. -/
theorem IsCellSystem.exists_isLooseIsotopic_core [Finite P]
    (hs : IsCellSystem o G tube Ω chart slab ball)
    (hκ : IsEmbeddingFamily (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) Ω κ)
    (hκΩ : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (κ t) Ω Ω) (hκ1 : MapsTo (κ 1) Ω G.core)
    (T : InManifold C o) (hT : T.support ⊆ thinPart chart Ω slab \ slabAxes slab) :
    ∃ T₀ : InManifold C o, T₀.support ⊆ chart '' G.core ∧
      IsLooseIsotopic (thinPart chart Ω slab \ slabAxes slab) T T₀ := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hΦ := isEmbeddingFamily_chartPush hs.slab_family isPush_slabPush
    hs.isOpen_thinPart_diff_slabAxes (fun y hy => hy.2)
  have hmove := hΦ.isLooseIsotopic_pushGraph hT
    fun t ht => ((hs.mapsTo_slabPush_thinPart ht).mono_left hT).image_subset
  set T₁ : InManifold C o := pushGraph (chartPush slab slabDom (slabPush 1)) T
  have hT₁ : T₁.support ⊆ chart '' Ω := by
    rw [(hΦ.isRegionEmbedding h1).support_pushGraph hT]
    exact (hs.mapsTo_slabPush.mono_left hT).image_subset
  have hΨ := hs.chart_isSpaceChart.isEmbeddingFamily_conj hκ hκΩ
  have hstage : ∀ {t : ℝ} {W : Set (ℝ × ℝ × ℝ)}, MapsTo (κ t) Ω W →
      MapsTo (chart ∘ κ t ∘ invFunOn chart Ω) (chart '' Ω) (chart '' W) := fun h => by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨_, h hq, by simp [hs.chart_isSpaceChart.injOn.leftInvOn_invFunOn hq]⟩
  refine ⟨pushGraph (chart ∘ κ 1 ∘ invFunOn chart Ω) T₁, ?_, .trans _ _ _ hmove
    (hΨ.isLooseIsotopic_pushGraph hT₁
      fun t ht => (((hstage (hκΩ t ht)).mono_left hT₁).image_subset).trans
        hs.image_subset_thinPart_diff)⟩
  rw [(hΨ.isRegionEmbedding h1).support_pushGraph hT₁]
  exact ((hstage hκ1).mono_left hT₁).image_subset

/-- **Every graph moves into the core.** -/
theorem IsCellSystem.exists_isLooseIsotopic_core_univ [Finite P] [Finite ι]
    (hs : IsCellSystem o G tube Ω chart slab ball)
    (hκ : IsEmbeddingFamily (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) Ω κ)
    (hκΩ : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (κ t) Ω Ω) (hκ1 : MapsTo (κ 1) Ω G.core)
    (T : InManifold C o) :
    ∃ T₀ : InManifold C o, T₀.support ⊆ chart '' G.core ∧ IsLooseIsotopic univ T T₀ := by
  have hc : IsOpen (ballCentres ball)ᶜ := isOpen_compl_ballCentres ball
  obtain ⟨m, γ, hγ, hcov⟩ := exists_curves_ballCentres (I := I) ball
  obtain ⟨T₁, hT₁, hiso₁⟩ := exists_isLooseIsotopic_off_curves isOpen_univ
    (by rwa [← compl_eq_univ_sdiff]) hγ hcov T (subset_univ _)
  have hT₁' : T₁.support ⊆ (ballCentres ball)ᶜ := fun x hx => (hT₁ hx).2
  have hΦ := isEmbeddingFamily_chartPush hs.ball_family isPush_ballPush hc Subset.rfl
  have hiso₂ := hΦ.isLooseIsotopic_pushGraph hT₁' fun t _ => subset_univ _
  set T₂ : InManifold C o := pushGraph (chartPush ball univ (ballPush 1)) T₁
  have hT₂ : T₂.support ⊆ thinPart chart Ω slab := by
    rw [(hΦ.isRegionEmbedding (right_mem_Icc.2 zero_le_one)).support_pushGraph hT₁']
    exact (hs.mapsTo_ballPush.mono_left hT₁').image_subset
  obtain ⟨m', γ', hγ', hcov'⟩ := hs.exists_curves_slabAxes
  obtain ⟨T₃, hT₃, hiso₃⟩ := exists_isLooseIsotopic_off_curves hs.isOpen_thinPart
    hs.isOpen_thinPart_diff_slabAxes hγ' hcov' T₂ hT₂
  obtain ⟨T₀, hT₀, hiso₄⟩ := hs.exists_isLooseIsotopic_core hκ hκΩ hκ1 T₃ hT₃
  exact ⟨T₀, hT₀, .trans _ _ _ hiso₁ (.trans _ _ _ hiso₂
    (.trans _ _ _ (hiso₃.mono (subset_univ _)) (hiso₄.mono (subset_univ _))))⟩

end LatticeConjectures.Skein
