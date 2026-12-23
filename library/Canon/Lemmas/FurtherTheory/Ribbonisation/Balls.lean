/-
Disjoint cubes about points of the ribbons of a graph.
-/
import Canon.Lemmas.DGGPR.Operations.Basic
import Canon.Lemmas.LatticeConjectures.Skein.Realisation.CubeSquash
import Canon.Lemmas.RibbonGraph.RoundGraph
import Canon.Lemmas.RibbonGraph.StrandTube
import Canon.RibbonDiagram.Figure
import Canon.Skein.Module.RibbonCoefficients

/-!
# A cube about a point of every ribbon

In a bordism with a ribbon graph the middle points of the ribbons have disjoint coordinate cubes
in each of which the graph is one vertical strand, directed upwards.

## Main results

* `FurtherTheory.Orbifold.exists_balls`.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set DGGPR

noncomputable section

universe v u

namespace FurtherTheory.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The coloured points of a single strand: the segment of the axis of the cube. -/
private theorem mem_figure_id_of {c : C}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ (RibbonDiagramB.id (FreeMonoidalCategory.of (c, true))).figure.1 ↔
      ∃ t, ((1 / 2 : ℝ), (1 / 2 : ℝ), t) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 ∧ ∃ x > (0 : ℝ), ∃ y > (0 : ℝ),
        ∃ w : ℝ, z = ((1 / 2, 1 / 2, t), (0, 0, x), (y, 0, w), c) := by
  have ht : ∀ t : ℝ, ((1 / 2 : ℝ), (1 / 2 : ℝ), t) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 ↔ t ∈ Icc (0 : ℝ) 1 :=
    fun t => by
      simp only [mem_Icc, Prod.le_def, Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one]
      norm_num
  simp only [ht]
  simp [RibbonDiagramB.figure, Boundary.cylinder, RibbonDiagramB.boundary, RibbonDiagramB.point,
    outward]

variable {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}

/-- **Cubes about the ribbons.** Every ribbon of a graph in a bordism has a coordinate cube about
one of its points in which the graph is one strand, and these cubes are disjoint. -/
theorem exists_balls (G : CobordismGraph W) :
    ∃ β : Fin G.diagram.graph.ribbons → ℝ × ℝ × ℝ → W.carrier,
      (∀ r, IsOrientedCube W.orientation (β r) ∧
        (∃ h, ∃ u ∈ Icc (0 : ℝ) 1, G.diagram.strand r u ∈ openCube ∧
          G.chart h (G.diagram.strand r u) ∈ β r '' Icc 0 1) ∧
        ManifoldFigure.part G.figure (β r '' Icc 0 1) = Figure.image (𝓡∂ (2 + 1)) (β r)
          (RibbonDiagramB.id
            (FreeMonoidalCategory.of (G.diagram.colouring.ribbon r, true))).figure) ∧
      Pairwise (Function.onFun Disjoint fun r => β r '' Icc 0 1) := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hsupp : ∀ r, ∀ u ∈ Icc (0 : ℝ) 1, G.diagram.strand r u ∈ G.diagram.support := fun r u hu =>
    Or.inl (mem_iUnion.2 ⟨r, u, hu, rfl⟩)
  have hcube : ∀ r, G.diagram.strand r (1 / 2) ∈ openCube := fun r =>
    G.diagram.strand_mem_openCube r _ (Ioo_subset_Icc_self hhalf) fun e _ he => by
      cases e <;> norm_num [level] at he
  obtain ⟨N, hN, hNd⟩ := (finite_range fun r => G.diagram.strand r (1 / 2)).t2_separation
  have hnhd : ∀ r, G.diagram.strand r (1 / 2) ∈ G.nhd := fun r =>
    G.support_subset_nhd ⟨hsupp r _ (Ioo_subset_Icc_self hhalf), hcube r⟩
  have key : ∀ r, ∃ β : ℝ × ℝ × ℝ → W.carrier, IsOrientedCube W.orientation β ∧
      (∃ h, ∃ u ∈ Icc (0 : ℝ) 1, G.diagram.strand r u ∈ openCube ∧
        G.chart h (G.diagram.strand r u) ∈ β '' Icc 0 1) ∧
      ManifoldFigure.part G.figure (β '' Icc 0 1) = Figure.image (𝓡∂ (2 + 1)) β
        (RibbonDiagramB.id (FreeMonoidalCategory.of (G.diagram.colouring.ribbon r, true))).figure ∧
      ∃ h, β '' Icc 0 1 ⊆ G.chart h '' (G.nhd ∩ N (G.diagram.strand r (1 / 2))) := by
    intro r
    have h : G.nhd.Nonempty := ⟨_, hnhd r⟩
    obtain ⟨Ψ, U, hUo, hU, hΨ, hinj, hmaps, hq, hpos, hplaque, hfig⟩ :=
      G.diagram.exists_strandTube r hhalf ((G.isOpen_nhd.inter isOpen_openCube).inter
        (hN (G.diagram.strand r (1 / 2))).2) ⟨⟨hnhd r, hcube r⟩, (hN _).1⟩ (r := 1) one_pos
    have hU' : Icc (0 : ℝ × ℝ × ℝ) 1 ⊆ U := fun p hp => hU <| by
      obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := hp
      simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at h1 h2 h3 h4 h5 h6
      rw [Metric.mem_closedBall, dist_eq_norm]
      simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, max_le_iff, abs_le]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    obtain ⟨s, hs, hdet, hid, hsU⟩ := LatticeConjectures.Skein.exists_cubeSquash hUo hU'
    have hn : ∀ p ∈ U, Ψ p ∈ G.nhd := fun p hp => (hmaps hp).1.1
    have hc : ∀ p ∈ U, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h ∘ Ψ) p :=
      fun p hp => (G.mdifferentiableAt_chart h (hn p hp)).comp p
        (hΨ.differentiable (by simp) p).mdifferentiableAt
    have hev : ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, G.chart h ∘ Ψ ∘ s =ᶠ[𝓝 p] G.chart h ∘ Ψ := fun p hp =>
      (hid p hp).fun_comp (G.chart h ∘ Ψ)
    have himage : (G.chart h ∘ Ψ ∘ s) '' Icc 0 1 = (G.chart h ∘ Ψ) '' Icc 0 1 :=
      image_congr fun p hp => (hev p hp).self_of_nhds
    have hpush : ∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C, z.1 ∈ Icc (0 : ℝ × ℝ × ℝ) 1 →
        pushPoint (G.chart h)
            (Ψ z.1, fderiv ℝ Ψ z.1 z.2.1, fderiv ℝ Ψ z.1 z.2.2.1, z.2.2.2) =
          pushPoint (G.chart h ∘ Ψ ∘ s) z := fun z hz => by
      unfold pushPoint
      rw [(hev z.1 hz).mfderiv_eq, (hev z.1 hz).self_of_nhds,
        mfderiv_comp z.1 (G.mdifferentiableAt_chart h (hn _ (hU' hz)))
          (hΨ.differentiable (by simp) z.1).mdifferentiableAt, mfderiv_eq_fderiv]
      rfl
    refine ⟨G.chart h ∘ Ψ ∘ s, ⟨?_, fun x => ?_, fun p hp q hq e => ?_⟩,
      ⟨h, 1 / 2, Ioo_subset_Icc_self hhalf, hcube r, ?_⟩, Prod.ext (Set.ext fun z => ?_) ?_, h, ?_⟩
    · exact (G.contMDiffOn_chart h).comp_contMDiff (hΨ.comp hs).contMDiff fun x => hn _ (hsU x)
    · exact ((G.preservesAt_chart h _ (hn _ (hsU x))).comp (hpos _ (hsU x))
        (G.mdifferentiableAt_chart h (hn _ (hsU x)))
        (hΨ.differentiable (by simp) _).mdifferentiableAt).comp
        (preservesAt_space_of_det3_pos (hdet x)) (hc _ (hsU x))
        (hs.differentiable (by simp) x).mdifferentiableAt
    · rw [(hev p hp).self_of_nhds, (hev q hq).self_of_nhds] at e
      exact hinj (hU' hp) (hU' hq) (G.injOn_chart h (hn p (hU' hp)) (hn q (hU' hq)) e)
    · rw [himage]
      exact ⟨(1 / 2, 1 / 2, 1 / 2), by norm_num [Prod.le_def], congrArg (G.chart h) hq⟩
    · constructor
      · rintro ⟨hz, hzc⟩
        rw [himage] at hzc
        obtain ⟨p, hp, hpz⟩ := hzc
        obtain ⟨h', w, hw, hwc, rfl⟩ := (G.mem_figure_fst_iff z).1 hz
        have hwn : w.1 ∈ G.nhd := by
          obtain ⟨r', u, hu, a, ha, b, hb, c, rfl⟩ := id hw
          exact G.support_subset_nhd ⟨hsupp r' u hu, hwc⟩
        have e : Ψ p = w.1 := G.injOn_chart h (hn p (hU' hp)) hwn hpz
        obtain ⟨v, ⟨t, ht, hv⟩, rfl⟩ := (hfig _ hU').subset ⟨hw, p, hp, e⟩
        exact ⟨v, mem_figure_id_of.2 ⟨t, ht, hv⟩, (hpush v (by
          obtain ⟨x, -, y, -, w', rfl⟩ := hv
          exact ht)).symm⟩
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨t, ht, hv'⟩ := mem_figure_id_of.1 hv
        have hv1 : v.1 ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
          obtain ⟨x, -, y, -, w', rfl⟩ := hv'
          exact ht
        obtain ⟨hw, -⟩ := (hfig _ hU').superset (mem_image_of_mem _ ⟨t, ht, hv'⟩)
        exact ⟨(G.mem_figure_fst_iff _).2 ⟨h, _, hw, (hmaps (hU' hv1)).1.2, hpush v hv1⟩,
          mem_image_of_mem _ hv1⟩
    · refine (eq_empty_of_forall_notMem ?_).trans (eq_empty_of_forall_notMem ?_).symm
      · rintro w ⟨hw, _, ⟨q, rfl⟩, hwq⟩
        obtain ⟨h', _, ⟨c, rfl⟩, -, e, he, -⟩ := (G.mem_figure_snd_iff w).1 hw
        rw [himage, he] at hwq
        obtain ⟨p, hp, hpq⟩ := hwq
        refine hplaque c _ (e q).2 ⟨p, hU' hp, ?_⟩
        exact G.injOn_chart h (hn p (hU' hp)) (G.support_subset_nhd
          ⟨Or.inr (mem_iUnion.2 ⟨c, _, (e q).2, rfl⟩),
            G.diagram.plaque_mem_openCube c _ (e q).2⟩) hpq
      · rintro w ⟨w₀, hw₀, -⟩
        exact hw₀.elim
    · rw [himage, image_comp]
      exact image_mono fun x hx => by
        obtain ⟨p, hp, rfl⟩ := hx
        exact ⟨hn p (hU' hp), (hmaps (hU' hp)).2⟩
  choose β hβ hz hpart h hsub using key
  refine ⟨β, fun r => ⟨hβ r, hz r, hpart r⟩, fun r r' hne => disjoint_left.2 fun x hx hx' => ?_⟩
  obtain ⟨p, ⟨hp, hpN⟩, rfl⟩ := hsub r hx
  obtain ⟨q, ⟨hq, hqN⟩, e⟩ := hsub r' hx'
  obtain rfl := G.injOn_chart (h r) hp hq e.symm
  refine disjoint_left.1 (hNd (mem_range_self r) (mem_range_self r') fun e' => hne ?_) hpN hqN
  exact (G.diagram.strand_injective r r' _ _ (Ioo_subset_Icc_self hhalf)
    (Ioo_subset_Icc_self hhalf) e').1

end FurtherTheory.Orbifold

end
