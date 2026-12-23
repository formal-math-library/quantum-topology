/-
Homeomorphisms of closed four-manifolds are made standard over finite graphs.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.EdgeStep
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.GraphSubdivision
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.JoinFibres
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.SmallCharts
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Vertices

/-!
# Homeomorphisms made standard over a graph

An orientation preserving homeomorphism of closed four-manifolds is homotopic, by a small homotopy,
to a map that is standard over a given finite graph, such as the 1-skeleton of a triangulation.

The edges are made short.  The map is made standard over the vertices, then regular over the edges.
The fibres over each edge lie in a small ball of the source, where they are joined by connected sets
which are mapped into the tube of the edge.  So one step in each tube makes the map standard.

## Main results

* `HandleCalculus.Gompf.IsGraph.exists_isStandardOver`: standard over a finite graph.
-/

open Set Function Filter Topology
open HandleCalculus.Wall (ClosedFour)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {M N : ClosedFour} {k l : ℕ}

/-- The part over a thin set is thin where the map is standard. -/
theorem IsStandardOver.isThin_preimage {f : C(M.carrier, N.carrier)} {W Γ : Set N.carrier}
    (hf : IsStandardOver f W) (hW : IsOpen W) (hΓ : IsThin (𝓡∂ 4) Γ) :
    IsThin (𝓡∂ 4) (f ⁻¹' (Γ ∩ W)) := by
  rcases isEmpty_or_nonempty M.carrier with hM | hM
  · exact .countable (to_countable _)
  obtain ⟨g, -, hg, hgd⟩ := hf.exists_inverse hW
  obtain ⟨C, hC, hCs, hΓC⟩ := hΓ
  have : Countable C := hC
  refine (IsThin.iUnion fun c : C => .image_of_isOpen (u := g ∘ c)
    (hW.preimage (hCs c c.2).continuous) fun t ht => ?_).mono fun y hy => ?_
  · exact ((hgd _ ht).1.contMDiffAt.comp t (hCs c c.2 t)).contMDiffWithinAt
  · obtain ⟨c, hc, t, ht⟩ := mem_iUnion₂.1 (hΓC hy.1)
    exact mem_iUnion.2 ⟨⟨c, hc⟩, t, show c t ∈ W from ht ▸ hy.2,
      (congrArg g ht).trans (hg y hy.2)⟩

variable {ι : Type*} {S : Set N.carrier} {c : ι → EuclideanSpace ℝ (Fin 1) → N.carrier}

/-- **Standard over several edges.** -/
theorem exists_isStandardOver_of_joined [Finite ι] {B : Set N.carrier}
    {φ : ι → CellModel 1 3 → N.carrier} (hφ : ∀ i, IsCellTube N (φ i))
    (hd : Pairwise fun i j => Disjoint (range (φ i)) (range (φ j)))
    (hφB : ∀ i p, φ i p ∈ B → p.2 = 0)
    (hB : ∀ i, φ i '' {p | 1 ≤ ‖p.1‖ ∧ p.2 = 0} ⊆ B)
    {f : C(M.carrier, N.carrier)} (hf : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ f) (hs : IsStandardOver f B)
    (hr : ∀ i y, f y ∈ φ i '' {p | p.2 = 0} →
      Surjective (mfderiv (𝓡∂ 4) (𝓡 3) (fun y => (invFun (φ i) (f y)).2) y))
    {D : ι → Set M.carrier} (hD : ∀ i, IsPreconnected (D i))
    (hDf : ∀ i, f ⁻¹' (φ i '' (Metric.closedBall 0 1 ×ˢ {0})) ⊆ D i)
    (hDφ : ∀ i, MapsTo f (D i) (range (φ i))) :
    ∃ g : C(M.carrier, N.carrier), f.Homotopic g ∧
      (∀ y, g y = f y ∨ ∃ i, f y ∈ range (φ i) ∧ g y ∈ range (φ i)) ∧
      IsStandardOver g (B ∪ ⋃ i, φ i '' {p | p.2 = 0}) := by
  classical
  cases nonempty_fintype ι
  have key : ∀ s : Finset ι, ∃ g : C(M.carrier, N.carrier), f.Homotopic g ∧
      (∀ y, g y = f y ∨ ∃ i ∈ s, f y ∈ range (φ i) ∧ g y ∈ range (φ i)) ∧
      IsStandardOver g (B ∪ ⋃ i ∈ s, φ i '' {p | p.2 = 0}) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨f, .refl f, fun _ => .inl rfl, by simpa using hs⟩
    | insert a s ha ih =>
      obtain ⟨g, hfg, hg, hgs⟩ := ih
      -- over the next tube nothing has changed
      have hga : ∀ y, f y ∈ range (φ a) ∨ g y ∈ range (φ a) → g y = f y := fun y hy =>
        (hg y).resolve_right fun ⟨i, hi, h1, h2⟩ => by
          have h3 := hd (ne_of_mem_of_not_mem hi ha)
          exact hy.elim (disjoint_left.1 h3 h1) (disjoint_left.1 h3 h2)
      have hga' : ∀ y, g y ∈ range (φ a) → g =ᶠ[𝓝 y] f := fun y hy => by
        filter_upwards [((hφ a).isOpen_range.preimage g.continuous).mem_nhds hy] with z hz
        exact hga z (.inr hz)
      obtain ⟨g', K, hK, hKφ, hgg', hg', hg's⟩ := (hφ a).exists_standard_arc
        (fun y hy => (hf y).congr_of_eventuallyEq (hga' y hy))
        (hgs.mono ((hB a).trans subset_union_left)) (fun y hy => by
          have h1 := hga' y (image_subset_range _ _ hy)
          have h2 : (fun y => (invFun (φ a) (g y)).2) =ᶠ[𝓝 y] fun y => (invFun (φ a) (f y)).2 :=
            h1.mono fun z hz => by simp only [hz]
          rw [h2.mfderiv_eq]
          exact hr a y (h1.eq_of_nhds ▸ hy)) (hD a)
        (fun y hy => hDf a (mem_preimage.2 (hga y (.inr (image_subset_range _ _ hy)) ▸
          mem_preimage.1 hy)))
        (fun y hy => (hga y (.inl (hDφ a hy))).symm ▸ hDφ a hy)
      refine ⟨g', hfg.trans hgg', fun y => ?_, fun q hq => ?_⟩
      · by_cases h1 : g' y = g y
        · rw [h1]
          exact (hg y).imp_right fun ⟨i, hi, h2⟩ => ⟨i, Finset.mem_insert_of_mem hi, h2⟩
        · obtain ⟨h2, h3⟩ := hg' y h1
          exact .inr ⟨a, Finset.mem_insert_self a s, hga y (.inr (hKφ h2)) ▸ hKφ h2, hKφ h3⟩
      · by_cases h1 : q ∈ φ a '' {p | p.2 = 0}
        · exact hg's q h1
        have h2 : q ∈ B ∪ ⋃ i ∈ s, φ i '' {p | p.2 = 0} := by
          rw [Finset.set_biUnion_insert] at hq
          exact hq.imp_right fun h => h.resolve_left h1
        have h3 : q ∉ K := fun hqK => by
          obtain ⟨p, rfl⟩ := hKφ hqK
          refine h1 ⟨p, ?_, rfl⟩
          rcases h2 with h2 | h2
          · exact hφB a p h2
          · obtain ⟨i, hi, h2⟩ := mem_iUnion₂.1 h2
            exact (disjoint_left.1 (hd (ne_of_mem_of_not_mem hi ha)) (image_subset_range _ _ h2)
              (mem_range_self p)).elim
        refine (hgs q h2).congr (fun y hy => ?_) fun y hy => ?_
        · filter_upwards [(hK.isClosed.isOpen_compl.preimage g.continuous).mem_nhds
            (show g y ∈ Kᶜ from hy ▸ h3)] with z hz
          exact by_contra fun h => hz (hg' z h).1
        · rw [← hy]
          exact (by_contra fun h => h3 (hy ▸ (hg' y (Ne.symm h)).2))
  obtain ⟨g, h1, h2, h3⟩ := key Finset.univ
  exact ⟨g, h1, fun y => (h2 y).imp_right fun ⟨i, _, h⟩ => ⟨i, h⟩, by simpa using h3⟩

/-- **A homeomorphism is made standard over a graph with small edges.** -/
theorem IsGraph.exists_isStandardOver_of_charts [Finite ι] (hG : IsGraph S c)
    {h : M.carrier ≃ₜ N.carrier} (hh : M.orientation.HomeomorphPreserves N.orientation h)
    {ψ : ι → CellModel k l → N.carrier} (hψ : ∀ i, IsCellTube N (ψ i))
    (hcψ : ∀ i, range (c i) ⊆ ψ i '' Metric.ball 0 1) {P Q R : Set (M.carrier × N.carrier)}
    (hP : IsOpen P) (hhP : ∀ y, (y, h y) ∈ P) (hQ : IsOpen Q)
    (hPQ : ∀ y q q', (y, q) ∈ P → (q' = q ∨ ∃ i, q ∈ range (ψ i) ∧ q' ∈ range (ψ i)) → (y, q') ∈ Q)
    (hQR : ∀ y q q', (y, q) ∈ Q → (q' = q ∨ ∃ i, q ∈ range (ψ i) ∧ q' ∈ range (ψ i)) →
      (y, q') ∈ R) :
    ∃ G : C(M.carrier, N.carrier), (h : C(M.carrier, N.carrier)).Homotopic G ∧
      (∀ y, (y, G y) ∈ R) ∧ IsStandardOver G (graph S c) := by
  have hψc : ∀ i, Continuous (ψ i) := fun i => (hψ i).isLocalDiffeomorph.contMDiff.continuous
  have hψo : ∀ i r, IsOpen (ψ i '' Metric.ball 0 r) := fun i r =>
    (hψ i).isLocalDiffeomorph.isOpenMap _ Metric.isOpen_ball
  have hψK : ∀ i r, IsClosed (ψ i '' Metric.closedBall 0 r) := fun i r =>
    ((isCompact_closedBall _ _).image (hψc i)).isClosed
  -- the maps near `h`
  let P₀ : Set (M.carrier × N.carrier) := P ∩ ⋂ i,
    ((h ⁻¹' (ψ i '' Metric.ball 0 2)ᶜ) ×ˢ (ψ i '' Metric.closedBall 0 1))ᶜ ∩
      ((h ⁻¹' (ψ i '' Metric.closedBall 0 2)) ×ˢ (range (ψ i))ᶜ)ᶜ
  have hP₀ : IsOpen P₀ := hP.inter (isOpen_iInter_of_finite fun i =>
    (((hψo i 2).isClosed_compl.preimage h.continuous).prod (hψK i 1)).isOpen_compl.inter
      (((hψK i 2).preimage h.continuous).prod (hψ i).isOpen_range.isClosed_compl).isOpen_compl)
  have hhP₀ : ∀ y, (y, h y) ∈ P₀ := fun y => ⟨hhP y, mem_iInter.2 fun i =>
    ⟨fun h1 => h1.1 (image_mono (Metric.closedBall_subset_ball one_lt_two) h1.2),
      fun h1 => h1.2 (image_subset_range _ _ h1.1)⟩⟩
  -- the vertices
  obtain ⟨O, hO, hOd, hOP⟩ := exists_isOpen_forall_mem (h : C(M.carrier, N.carrier)) hP₀ hhP₀
  obtain ⟨f₁, F, hF, hf₁S⟩ := exists_homotopy_isStandardOver_finite hh hG.finite hO hOd
  have hf₁P : ∀ y, (y, f₁ y) ∈ P₀ := fun y => by
    have h1 := hF (1, y)
    rw [F.apply_one] at h1
    exact hOP y _ h1
  obtain ⟨W, hW, hSW, hf₁W⟩ := hf₁S.exists_isOpen f₁.continuous
  -- the tubes of the edges
  obtain ⟨φ, hφ, hφψ, hφd, hφg, -, hgW⟩ := hG.exists_tubes hW hSW (fun i => hψo i 1) hcψ
  have hφψ' : ∀ i, range (φ i) ⊆ range (ψ i) := fun i => (hφψ i).trans (image_subset_range _ _)
  let C : ι → Set N.carrier := fun i => φ i '' (Metric.closedBall 0 1 ×ˢ {0})
  have hC : ∀ i, C i ⊆ range (φ i) := fun i => image_subset_range _ _
  let B : Set N.carrier := graph S c ∩ (⋃ i, φ i '' (Metric.ball 0 1 ×ˢ univ))ᶜ
  have hB : IsClosed B := hG.isClosed_graph.inter (isOpen_iUnion fun i =>
    (hφ i).isLocalDiffeomorph.isOpenMap _ (Metric.isOpen_ball.prod isOpen_univ)).isClosed_compl
  have hBW : B ⊆ W := fun q hq => (hgW q hq.1).resolve_right fun ⟨i, x, hx, he⟩ =>
    hq.2 (mem_iUnion.2 ⟨i, (x, 0), ⟨mem_ball_zero_iff.2 hx, trivial⟩, he⟩)
  have hφB : ∀ i x, 1 ≤ ‖x‖ → φ i (x, 0) ∈ B := fun i x hx => ⟨(hφg i _).2 rfl, fun h1 => by
    obtain ⟨j, p, hp, he⟩ := mem_iUnion.1 h1
    rcases eq_or_ne j i with rfl | hij
    · rw [(hφ j).injective he] at hp
      exact (mem_ball_zero_iff.1 hp.1).not_ge hx
    · exact disjoint_left.1 (hφd hij) (mem_range_self p) (he ▸ mem_range_self _)⟩
  have hBC : graph S c ⊆ B ∪ ⋃ i, C i := fun q hq => by
    by_cases h1 : q ∈ ⋃ i, φ i '' (Metric.ball 0 1 ×ˢ univ)
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h1
      exact .inr (mem_iUnion.2
        ⟨i, p, ⟨Metric.ball_subset_closedBall hp.1, (hφg i p).1 hq⟩, rfl⟩)
    · exact .inl ⟨hq, h1⟩
  -- the map is made regular
  obtain ⟨f₂, hf₁₂, hf₂, hf₂P, hf₂B, hf₂r⟩ := exists_regular_cells hφ hB
    (fun i x hx => hφB i x hx.ge) (fun i j x x' hij _ _ he =>
      disjoint_left.1 (hφd hij) (mem_range_self _) ⟨_, he.symm⟩) (hf₁W.mono hBW) hP₀ hf₁P
  have hf₂C : ∀ i y, f₂ y ∈ C i →
      Surjective (mfderiv (𝓡∂ 4) (𝓡 3) (fun y => (invFun (φ i) (f₂ y)).2) y) := by
    rintro i y ⟨⟨x, v⟩, ⟨hx, hv⟩, he⟩
    obtain rfl : v = 0 := hv
    exact hf₂r i y x (mem_closedBall_zero_iff.1 hx) he.symm
  -- the part over the graph is thin
  have hfC : ∀ i, IsThin (𝓡∂ 4) (f₂ ⁻¹' C i) := fun i => by
    obtain ⟨s, γ, hs, -, hγ, hsub⟩ := exists_curves (hφ i) hf₂
      ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).prod isCompact_singleton)
      (fun p hp => hp.2) (hf₂C i) isOpen_univ (subset_univ _)
    have : Countable s := hs.countable
    rw [biUnion_eq_iUnion] at hsub
    exact (IsThin.iUnion fun y : s => IsThin.range (hγ y y.2).1).mono hsub
  have hfΓ : IsThin (𝓡∂ 4) (f₂ ⁻¹' graph S c) := by
    obtain ⟨W₂, hW₂, hBW₂, hf₂W⟩ := hf₂B.exists_isOpen f₂.continuous
    refine ((hf₂W.isThin_preimage hW₂ hG.isThin).union (.iUnion hfC)).mono fun y hy => ?_
    rw [← preimage_iUnion]
    exact (hBC hy).imp_left fun h1 => ⟨hy, hBW₂ h1⟩
  -- the fibres are joined
  choose ψ' T hψ' hψψ' hTo hTc hCT hTφ using fun i => (hφ i).exists_convex_part (hψ i) (hφψ' i)
  obtain ⟨f₃, hf₂₃, hf₃, hf₃Q, hf₃Γ, hD⟩ := exists_joined_fibres hG.isClosed_graph hG.isThin hf₂ hfΓ
    hφ (fun i x => (hφg i _).2 rfl) (C := C) (fun _ => rfl)
    (fun i j hij => (hφd hij).mono (hC i) (hC j)) hf₂C hψ'
    (V := fun i => h ⁻¹' (ψ i '' Metric.ball 0 2)) (fun i => (hψo i 2).preimage h.continuous)
    (fun i => h.isPreconnected_preimage.2
      ((convex_ball _ _).isPreconnected.image _ (hψc i).continuousOn))
    (fun i y hy => by_contra fun h1 => (mem_iInter.1 (hf₂P y).2 i).1
      ⟨h1, image_mono Metric.ball_subset_closedBall (hφψ i (hC i hy))⟩)
    (fun i y hy => by_contra fun h1 => (mem_iInter.1 (hf₂P y).2 i).2
      ⟨image_mono Metric.ball_subset_closedBall hy, hψψ' i ▸ h1⟩)
    hTo hTc hCT hQ (fun y => hPQ y _ _ (hf₂P y).1 (.inl rfl))
    fun i y hy q hq => hPQ y _ _ (hf₂P y).1 (.inr ⟨i, hψψ' i ▸ hy, hψψ' i ▸ hq⟩)
  choose D hD hDf hDT using hD
  -- the map is made standard
  have hf₃r : ∀ i y, f₃ y ∈ φ i '' {p | p.2 = 0} →
      Surjective (mfderiv (𝓡∂ 4) (𝓡 3) (fun y => (invFun (φ i) (f₃ y)).2) y) := by
    rintro i y ⟨⟨x, v⟩, hv, he⟩
    obtain rfl : v = 0 := hv
    have h1 := hf₃Γ y (.inr (he ▸ (hφg i _).2 rfl))
    have h2 : (fun y => (invFun (φ i) (f₃ y)).2) =ᶠ[𝓝 y] fun y => (invFun (φ i) (f₂ y)).2 :=
      h1.mono fun z hz => by simp only [hz]
    rw [h2.mfderiv_eq]
    rw [h1.eq_of_nhds] at he
    rcases le_total ‖x‖ 1 with hx | hx
    · exact hf₂r i y x hx he.symm
    · exact (hφ i).surjective_mfderiv (hf₂B.isLocalDiffeomorphAt (he ▸ hφB i x hx)) ⟨_, he⟩
  obtain ⟨G, hf₃G, hG', hGs⟩ := exists_isStandardOver_of_joined hφ hφd
    (fun i p hp => (hφg i p).1 hp.1) (by
      rintro i _ ⟨⟨x, v⟩, ⟨hx, hv⟩, rfl⟩
      obtain rfl : v = 0 := hv
      exact hφB i x hx) hf₃
    (hf₂B.of_eventuallyEq fun y hy => hf₃Γ y (hy.imp (fun h1 => h1.1) fun h1 => h1.1))
    hf₃r hD hDf fun i => (hDT i).mono_right (hTφ i)
  exact ⟨G, .trans ⟨F⟩ (hf₁₂.trans (hf₂₃.trans hf₃G)), fun y => hQR y _ _ (hf₃Q y)
    ((hG' y).imp_right fun ⟨i, h1, h2⟩ => ⟨i, hφψ' i h1, hφψ' i h2⟩),
    hGs.mono (hBC.trans (union_subset_union_right _ (iUnion_mono fun i =>
      image_mono fun p hp => hp.2)))⟩

/-- **A homeomorphism is made standard over a finite graph.** -/
theorem IsGraph.exists_isStandardOver [Finite ι] (hG : IsGraph S c) {h : M.carrier ≃ₜ N.carrier}
    (hh : M.orientation.HomeomorphPreserves N.orientation h) {P : Set (M.carrier × N.carrier)}
    (hP : IsOpen P) (hhP : ∀ y, (y, h y) ∈ P) :
    ∃ G : C(M.carrier, N.carrier), (h : C(M.carrier, N.carrier)).Homotopic G ∧
      (∀ y, (y, G y) ∈ P) ∧ IsStandardOver G (graph S c) := by
  have := Manifold.metrizableSpace (𝓡∂ 4) N.carrier
  let _ : MetricSpace N.carrier := TopologicalSpace.metrizableSpaceMetric N.carrier
  obtain ⟨O, hO, hOd, hOP⟩ := exists_isOpen_forall_mem (h : C(M.carrier, N.carrier)) hP hhP
  obtain ⟨ε, hε, hεO⟩ : ∃ ε > 0, ∀ p q : N.carrier, dist p q < 3 * ε → (p, q) ∈ O := by
    have h1 : O ∈ uniformity N.carrier := by
      rw [← nhdsSet_diagonal_eq_uniformity]
      refine hO.mem_nhdsSet.2 fun ⟨p, q⟩ hpq => ?_
      obtain rfl : p = q := hpq
      exact hOd p
    obtain ⟨ε, hε, h2⟩ := Metric.mem_uniformity_dist.1 h1
    exact ⟨ε / 3, by positivity, fun p q hpq => h2 (by linarith)⟩
  choose ψ hψ hψε hψ0 using fun q : N.carrier => exists_isCellTube_of_mem
    (Metric.isOpen_ball (x := q) (ε := ε / 2)) (Metric.mem_ball_self (half_pos hε))
  obtain ⟨n, S', c', hG', hsub, hc'⟩ := hG.exists_subdivision
    (O := fun q : N.carrier => ψ q '' Metric.ball 0 1)
    (fun q => (hψ q).isLocalDiffeomorph.isOpenMap _ Metric.isOpen_ball)
    (eq_univ_of_forall fun q => mem_iUnion.2 ⟨q, 0, Metric.mem_ball_self one_pos, hψ0 q⟩)
  choose q hq using hc'
  have hd : ∀ e, ∀ p ∈ range (ψ (q e)), ∀ p' ∈ range (ψ (q e)), dist p p' < ε :=
    fun e p hp p' hp' => by
      have h1 := Metric.mem_ball.1 (hψε _ hp)
      have h2 := Metric.mem_ball'.1 (hψε _ hp')
      linarith [dist_triangle p (q e) p']
  have hPo : ∀ r, IsOpen {p : M.carrier × N.carrier | dist (h p.1) p.2 < r} := fun r =>
    isOpen_lt ((h.continuous.comp continuous_fst).dist continuous_snd) continuous_const
  have hstep : ∀ r y p p', dist (h y) p < r →
      (p' = p ∨ ∃ e, p ∈ range (ψ (q e)) ∧ p' ∈ range (ψ (q e))) → dist (h y) p' < r + ε := by
    rintro r y p p' h1 (rfl | ⟨e, h2, h3⟩)
    · linarith
    · linarith [dist_triangle (h y) p p', hd e p h2 p' h3]
  obtain ⟨G, hG1, hG2, hG3⟩ := hG'.exists_isStandardOver_of_charts hh (fun e => hψ (q e)) hq
    (hPo ε) (fun y => show dist (h y) (h y) < ε by rwa [dist_self]) (hPo (ε + ε))
    (R := {p | dist (h p.1) p.2 < ε + ε + ε}) (hstep ε) (hstep (ε + ε))
  refine ⟨G, hG1, fun y => hOP y _ (hεO (h y) (G y) ?_), hG3.mono hsub⟩
  have h1 : dist (h y) (G y) < ε + ε + ε := hG2 y
  linarith

end HandleCalculus.Gompf
