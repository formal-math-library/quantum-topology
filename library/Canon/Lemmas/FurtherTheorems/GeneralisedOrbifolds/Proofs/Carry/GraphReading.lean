/-
A graph carried into the chart of a graph of another category.
-/
import Canon.Lemmas.DGGPR.PlainCobordism
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Carry.DrawnGraph

/-!
# Graphs near another graph

Let `R₀` be a ribbon graph in a bordism and `V` a part of its chart that holds it and reaches its
marked points.  A graph of another category with some of these marked points that lies near `R₀` is
drawn in the chart of `R₀` by a diagram in `V`.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_graphReading`.
-/

open BordismB CategoryTheory DGGPR DGGPR.Gluing Filter Manifold MonoidalCategory RibbonGraphB Set
open SkeinStructure.GraphBasis (figure_eq_empty figure_eq_image_innerFigure)
open scoped ContDiff Manifold Topology

noncomputable section

universe v u v' u'

namespace FurtherTheorems.GeneralisedOrbifolds

section End

variable {C : Type u} {C₀ : Type u'} {F : ClosedOrientedManifold 2} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] {c : EuclideanHalfSpace 1 × F.carrier → X}
  {N V : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → X} {top : Bool}
  {a : (ℝ × ℝ) × (ℝ × ℝ) × C₀ × Bool} {p : MarkedPoint C₀ F} {Q : Set (ℝ × ℝ)} {ε : ℝ}

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] in
/-- A product end in a smaller part of the chart and with another colour. -/
theorem isProductEnd_recolour (h : IsProductEnd c N φ top a p) (hQ : IsOpen Q) (haQ : a.1 ∈ Q)
    (hε : 0 < ε) (hV : ∀ q ∈ Q, ∀ t ∈ Ioo (0 : ℝ) 1, |t - level top| < ε → (q.1, q.2, t) ∈ V)
    (Y : C) : IsProductEnd c V φ top (a.1, a.2.1, Y, a.2.2.2)
      (⟨p.pt, p.positive, p.vec, p.vec_ne_zero, Y⟩ : MarkedPoint C F) := by
  obtain ⟨-, hs, g, k, U, δ, hU, haU, hδ, hk, hk01, hlim, hga, hgv, hp⟩ := h
  obtain ⟨δ', hδ', hδV⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (hlim (Metric.ball_mem_nhds (level top) hε))
  exact ⟨rfl, hs, g, k, U ∩ Q, min δ δ', hU.inter hQ, ⟨haU, haQ⟩, lt_min hδ hδ',
    hk.mono (Ioo_subset_Ioo_right (min_le_left _ _)),
    fun u hu => hk01 u (Ioo_subset_Ioo_right (min_le_left _ _) hu), hlim, hga, hgv,
    fun q hq u hu => ⟨hV q hq.2 _ (hk01 u (Ioo_subset_Ioo_right (min_le_left _ _) hu))
      (hδV (Ioo_subset_Ioo_right (min_le_right _ _) hu)),
      (hp q hq.1 u (Ioo_subset_Ioo_right (min_le_left _ _) hu)).2⟩⟩

/-- Near a marked point the inner points are in the image of a part of the chart that reaches it. -/
theorem exists_endNhd (G : FaceGerm c N φ top a p)
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) (hQ : IsOpen Q) (haQ : a.1 ∈ Q)
    (hε : 0 < ε) (hV : ∀ q ∈ Q, ∀ t ∈ Ioo (0 : ℝ) 1, |t - level top| < ε → (q.1, q.2, t) ∈ V) :
    ∃ U : Set X, IsOpen U ∧ c (halfLineMk 0, p.pt) ∈ U ∧
      ∀ x ∈ U, (∀ y, x ≠ c (halfLineMk 0, y)) → x ∈ φ '' V := by
  obtain ⟨z₁, hz₁, hz₁', -⟩ := exists_height_lt G hε one_pos
  refine ⟨c '' {q | halfLineCoord q.1 < G.height z₁ ∧ q.2 ∈ interior (G.map '' (G.dom ∩ Q))},
    hc.isLocalHomeomorph.isOpenMap _ (((isOpen_gt' (G.height z₁)).preimage
      (continuous_halfLineCoord.comp continuous_fst)).inter
      (isOpen_interior.preimage continuous_snd)), ⟨_, ⟨?_, ?_⟩, rfl⟩, ?_⟩
  · show halfLineCoord (halfLineMk 0) < _
    rw [halfLineCoord_mk_of_nonneg le_rfl]
    exact G.height_pos _ hz₁'
  · have hl : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ G.map a.1 :=
      isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
        (by
          filter_upwards [G.isOpen_dom.mem_nhds G.mem_dom] with q hq using
            G.contMDiffOn_map.contMDiffAt (G.isOpen_dom.mem_nhds hq)) G.bijective_map
    obtain ⟨Φ, hΦ, heq⟩ := hl
    show p.pt ∈ interior _
    rw [mem_interior_iff_mem_nhds, show p.pt = G.map a.1 from G.map_eq.symm, heq hΦ]
    refine mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      ((Φ.open_source.inter (G.isOpen_dom.inter hQ))) inter_subset_left).mem_nhds
      ⟨_, ⟨hΦ, G.mem_dom, haQ⟩, rfl⟩) ?_
    rintro _ ⟨q, ⟨hq, hq'⟩, rfl⟩
    exact ⟨q, hq', heq hq⟩
  · rintro _ ⟨⟨u, y⟩, ⟨hu, hy⟩, rfl⟩ hne
    obtain ⟨q, ⟨hq, hqQ⟩, rfl⟩ := interior_subset hy
    have h0 : 0 < halfLineCoord u := (halfLineCoord_nonneg u).lt_of_ne fun h0 => hne (G.map q)
      (by rw [h0, halfLineMk_coord])
    obtain ⟨z, hz, e⟩ := G.exists_height_eq hz₁' h0 hu.le
    have hlt : outward top * (level top - z) < ε := by
      refine lt_of_not_ge fun hle => ?_
      have := height_lt_height G hz₁' hz (hz₁.2.trans_le hle)
      exact (this.trans (e ▸ hu)).false
    refine ⟨_, hV q hqQ z hz.1 ?_, ?_⟩
    · cases top <;> simp [outward, level] at hlt ⊢
      · rwa [abs_of_pos hz.1.1]
      · rw [abs_sub_comm, abs_of_pos (sub_pos.2 hz.1.2)]
        linarith
    · rw [(G.product q hq z hz).2, e, halfLineMk_coord]

/-- **Ends with other colours.** Some of the marked points of a chart, with other colours, are
reached by the same points of the face, with these colours, in a smaller part of the chart. -/
theorem exists_recolouredEnds (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c)
    (hinj : Function.Injective c) (hN : IsOpen N)
    (hφ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ φ N)
    (hφd : ∀ z ∈ N, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ z))
    (hφi : InjOn φ N) {P : Set (MarkedPoint C F)} {P₀ : Set (MarkedPoint C₀ F)} (hP : P.Finite)
    (hPi : InjOn MarkedPoint.pt P)
    (hPP : ∀ p ∈ P, ∃ p₀ ∈ P₀, ∃ Y, p = ⟨p₀.pt, p₀.positive, p₀.vec, p₀.vec_ne_zero, Y⟩)
    {E : Boundary C₀} (hE : ∀ p₀ ∈ P₀, ∃ a ∈ E.pts, IsProductEnd c N φ top a p₀)
    (hV : ∀ a ∈ E.pts, ∃ Q ε, IsOpen Q ∧ a.1 ∈ Q ∧ 0 < ε ∧
      ∀ q ∈ Q, ∀ t ∈ Ioo (0 : ℝ) 1, |t - level top| < ε → (q.1, q.2, t) ∈ V) :
    ∃ A : Boundary C, (∀ b ∈ A.pts, ∃ p ∈ P, IsProductEnd c V φ top b p) ∧
      (∀ p ∈ P, ∃ b ∈ A.pts, IsProductEnd c V φ top b p) ∧
      ∀ b ∈ A.pts, ∃ a ∈ E.pts, ∃ Y, b = (a.1, a.2.1, Y, a.2.2.2) := by
  choose p₀ hp₀ Y hY using fun p : ↥P => hPP p.1 p.2
  choose a ha hend using fun p => hE (p₀ p) (hp₀ p)
  choose Q ε hQ haQ hε hQV using fun p => hV (a p) (ha p)
  have hb : ∀ p, IsProductEnd c V φ top ((a p).1, (a p).2.1, Y p, (a p).2.2.2) p.1 := fun p => by
    rw [hY p]
    exact isProductEnd_recolour (hend p) (hQ p) (haQ p) (hε p) (hQV p) (Y p)
  have : Finite ↥P := hP.to_subtype
  refine ⟨{
    pts := range fun p => ((a p).1, (a p).2.1, Y p, (a p).2.2.2)
    finite := finite_range _
    mem_openSquare := ?_
    framing_ne_zero := ?_
    position_injective := ?_ }, ?_, fun p hp => ⟨_, ⟨⟨p, hp⟩, rfl⟩, hb ⟨p, hp⟩⟩, ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact E.mem_openSquare _ (ha p)
  · rintro _ ⟨p, rfl⟩
    exact E.framing_ne_zero _ (ha p)
  · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ e
    obtain ⟨G⟩ := exists_faceGerm hc hinj hN hφ hφd hφi (hend p) (E.mem_openSquare _ (ha p))
    obtain ⟨H⟩ := exists_faceGerm hc hinj hN hφ hφd hφi (hend q) (E.mem_openSquare _ (ha q))
    have h1 := G.pt_eq hinj H e
    have h2 : p.1.pt = q.1.pt := by rw [hY p, hY q]; exact h1
    rw [Subtype.ext (hPi p.2 q.2 h2)]
  · rintro _ ⟨p, rfl⟩
    exact ⟨p.1, p.2, hb p⟩
  · rintro _ ⟨p, rfl⟩
    exact ⟨a p, ha p, Y p, rfl⟩

end End

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {C₀ : Type u'} [Category.{v'} C₀] [MonoidalCategory C₀] [RightRigidCategory C₀]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface} {V : Set (ℝ × ℝ × ℝ)}

/-- **A neighbourhood of a graph** whose inner points are in the image of a part of its chart that
holds it and reaches its marked points. -/
theorem exists_graphNhd (R₀ : CobordismGraph (S := S) (S' := S') W) (h : R₀.nhd.Nonempty)
    (hV : IsOpen V) (hVR : V ⊆ R₀.nhd) (hR : R₀.diagram.support ∩ openCube ⊆ V)
    (hend : ∀ top, ∀ a ∈ (if top then R₀.top else R₀.bottom).pts, ∃ Q ε, IsOpen Q ∧ a.1 ∈ Q ∧
      0 < ε ∧ ∀ q ∈ Q, ∀ t ∈ Ioo (0 : ℝ) 1, |t - level top| < ε → (q.1, q.2, t) ∈ V) :
    ∃ U : Set W.carrier, IsOpen U ∧ R₀.support ⊆ U ∧
      ∀ x ∈ U, (∀ y, x ≠ W.inEnd y) → (∀ y, x ≠ W.outEnd y) → x ∈ R₀.chart h '' V := by
  refine ⟨⋃₀ {O | IsOpen O ∧
    ∀ x ∈ O, (∀ y, x ≠ W.inEnd y) → (∀ y, x ≠ W.outEnd y) → x ∈ R₀.chart h '' V},
    isOpen_sUnion fun O hO => hO.1, ?_, fun x ⟨O, hO, hx⟩ => hO.2 x hx⟩
  rintro x ((hx | ⟨_, ⟨p, hp, rfl⟩, rfl⟩) | ⟨_, ⟨p, hp, rfl⟩, rfl⟩)
  · obtain ⟨_, z, hz, rfl⟩ := mem_iUnion.1 hx
    refine ⟨R₀.chart h '' V, ⟨Manifold.isOpen_image_of_isLocalDiffeomorphAt hV fun v hv =>
      (isLocalDiffeomorphAt_chart R₀.isOpen_nhd (R₀.contMDiffOn_chart h)
        (R₀.preservesAt_chart h) (hVR hv)).1, fun x hx _ _ => hx⟩, z, hR hz, rfl⟩
  · obtain ⟨_, -, a, ha, -, -, hg, -⟩ := exists_bottomGerms R₀
    obtain ⟨_, G, -⟩ := hg ⟨p, hp⟩
    obtain ⟨Q, ε, hQ, haQ, hε, hV'⟩ := hend false (a ⟨p, hp⟩) (ha ▸ mem_range_self _)
    obtain ⟨U, hU, hpU, hUV⟩ := exists_endNhd G W.isLocalDiffeomorph_inCollar hQ haQ hε hV'
    exact ⟨U, ⟨hU, fun x hx hne _ => hUV x hx hne⟩, hpU⟩
  · obtain ⟨_, -, a, ha, -, -, hg, -⟩ := exists_topGerms R₀
    obtain ⟨_, G, -⟩ := hg ⟨p, hp⟩
    obtain ⟨Q, ε, hQ, haQ, hε, hV'⟩ := hend true (a ⟨p, hp⟩) (ha ▸ mem_range_self _)
    obtain ⟨U, hU, hpU, hUV⟩ := exists_endNhd G W.isLocalDiffeomorph_outCollar hQ haQ hε hV'
    exact ⟨U, ⟨hU, fun x hx _ hne => hUV x hx hne⟩, hpU⟩

variable {M : Set (MarkedPoint C₀ S.surface)} {hM : M.Finite} {hMi : InjOn MarkedPoint.pt M}
  {M' : Set (MarkedPoint C₀ S'.surface)} {hM' : M'.Finite} {hMi' : InjOn MarkedPoint.pt M'}

/-- **A graph near a graph of another category** is drawn in the chart of this graph, with ends at
some of its ends. -/
theorem exists_graphReading
    (R₀ : CobordismGraph (S := (⟨S.toExtendedSurface, M, hM, hMi⟩ : DecoratedSurface C₀))
      (S' := ⟨S'.toExtendedSurface, M', hM', hMi'⟩) W)
    (hV : IsOpen V) (hVR : V ⊆ R₀.nhd) (hVc : V ⊆ openCube)
    (hR : R₀.diagram.support ∩ openCube ⊆ V)
    (hend : ∀ top, ∀ a ∈ (if top then R₀.top else R₀.bottom).pts, ∃ Q ε, IsOpen Q ∧ a.1 ∈ Q ∧
      0 < ε ∧ ∀ q ∈ Q, ∀ t ∈ Ioo (0 : ℝ) 1, |t - level top| < ε → (q.1, q.2, t) ∈ V)
    (hS : ∀ p ∈ S.marks, ∃ p₀ ∈ M, ∃ Y, p = ⟨p₀.pt, p₀.positive, p₀.vec, p₀.vec_ne_zero, Y⟩)
    (hS' : ∀ p ∈ S'.marks, ∃ p₀ ∈ M', ∃ Y,
      p = ⟨p₀.pt, p₀.positive, p₀.vec, p₀.vec_ne_zero, Y⟩) :
    ∃ U : Set W.carrier, IsOpen U ∧ R₀.support ⊆ U ∧
      ∀ T : CobordismGraph (S := S) (S' := S') W, T.support ⊆ U →
        ∃ T' : CobordismGraph (S := S) (S' := S') W,
          (∀ n, (⟨W, T, n⟩ : DecoratedCobordism S S').IsDiffeomorphic ⟨W, T', n⟩) ∧
          T'.nhd = R₀.nhd ∧ (∀ h h₀, T'.chart h = R₀.chart h₀) ∧
          T'.diagram.support ∩ openCube ⊆ V ∧
          ∀ top : Bool, ∀ b ∈ (if top then T'.top else T'.bottom).pts,
            ∃ a ∈ (if top then R₀.top else R₀.bottom).pts, ∃ Y, b = (a.1, a.2.1, Y, a.2.2.2) := by
  by_cases h : R₀.nhd.Nonempty
  · obtain ⟨U, hU, hRU, hUV⟩ := exists_graphNhd R₀ h hV hVR hR hend
    have hφd : ∀ z ∈ R₀.nhd, Function.Injective
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (R₀.chart h) z) := fun z hz =>
      (R₀.bijective_mfderiv_chart h hz).injective
    obtain ⟨A, hA, hA', hAR⟩ := exists_recolouredEnds W.isLocalDiffeomorph_inCollar
      W.injective_inCollar R₀.isOpen_nhd (R₀.contMDiffOn_chart h) hφd (R₀.injOn_chart h)
      S.finite_marks S.injOn_pt hS
      (fun p hp => by obtain ⟨a, ha, _, e⟩ := R₀.marks_bottom p hp; exact ⟨a, ha, e⟩) (hend false)
    obtain ⟨B, hB, hB', hBR⟩ := exists_recolouredEnds W.isLocalDiffeomorph_outCollar
      W.injective_outCollar R₀.isOpen_nhd (R₀.contMDiffOn_chart h) hφd (R₀.injOn_chart h)
      S'.finite_marks S'.injOn_pt hS'
      (fun p hp => by obtain ⟨a, ha, _, e⟩ := R₀.marks_top p hp; exact ⟨a, ha, e⟩) (hend true)
    refine ⟨U, hU, hRU, fun T hT => ?_⟩
    obtain ⟨D, ψ, hD, hψ, e⟩ := exists_drawnDiagram hV hVc ((R₀.contMDiffOn_chart h).mono hVR)
      ((R₀.injOn_chart h).mono hVR) (fun p hp => R₀.preservesAt_chart h p (hVR hp)) hA hA' hB hB' T
      fun h' x hx => hUV _ (hT (Or.inl (Or.inl (mem_iUnion.2 ⟨h', x, hx, rfl⟩))))
        (T.chart_ne_inEnd h' (T.support_subset_nhd hx))
        (T.chart_ne_outEnd h' (T.support_subset_nhd hx))
    have hmono : ∀ {F : ClosedOrientedManifold 2} {c : EuclideanHalfSpace 1 × F.carrier → W.carrier}
        {top : Bool} {b : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} {p : MarkedPoint C F},
        IsProductEnd c V (R₀.chart h) top b p → IsProductEnd c R₀.nhd (R₀.chart h) top b p := by
      rintro F c top b p ⟨h1, h2, g, k, U, δ, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
      exact ⟨h1, h2, g, k, U, δ, h3, h4, h5, h6, h7, h8, h9, h10, fun q hq u hu =>
        (h11 q hq u hu).imp_left (hVR ·)⟩
    let T' : CobordismGraph (S := S) (S' := S') W :=
      { bottom := A
        top := B
        diagram := D
        nhd := R₀.nhd
        chart := R₀.chart
        isOpen_nhd := R₀.isOpen_nhd
        support_subset_nhd := hD.trans hVR
        contMDiffOn_chart := R₀.contMDiffOn_chart
        injOn_chart := R₀.injOn_chart
        preservesAt_chart := R₀.preservesAt_chart
        bottom_end := fun a ha => (hA a ha).imp fun p hp => ⟨hp.1, h, hmono hp.2⟩
        marks_bottom := fun p hp => (hA' p hp).imp fun a ha => ⟨ha.1, h, hmono ha.2⟩
        top_end := fun a ha => (hB a ha).imp fun p hp => ⟨hp.1, h, hmono hp.2⟩
        marks_top := fun p hp => (hB' p hp).imp fun a ha => ⟨ha.1, h, hmono ha.2⟩ }
    refine ⟨T', fun n => ⟨ψ, hψ, e.trans (figure_eq_image_innerFigure T' h).symm, rfl⟩, rfl,
      fun _ _ => rfl, hD, ?_⟩
    rintro (_ | _) b hb
    exacts [hAR b hb, hBR b hb]
  · -- there is nothing to draw
    have hM₀ : ∀ p₀ ∈ M, False := fun p₀ hp₀ => by
      obtain ⟨_, -, h', -⟩ := R₀.marks_bottom p₀ hp₀
      exact h h'
    have hM₁ : ∀ p₀ ∈ M', False := fun p₀ hp₀ => by
      obtain ⟨_, -, h', -⟩ := R₀.marks_top p₀ hp₀
      exact h h'
    have hS₀ : ∀ p ∈ S.marks, False := fun p hp => (hS p hp).elim fun p₀ hp₀ => hM₀ p₀ hp₀.1
    have hS₁ : ∀ p ∈ S'.marks, False := fun p hp => (hS' p hp).elim fun p₀ hp₀ => hM₁ p₀ hp₀.1
    refine ⟨∅, isOpen_empty, ?_, fun T hT => ?_⟩
    · rintro x ((hx | ⟨_, ⟨p, hp, rfl⟩, rfl⟩) | ⟨_, ⟨p, hp, rfl⟩, rfl⟩)
      exacts [absurd (mem_iUnion.1 hx).1 h, hM₀ p hp, hM₁ p hp]
    have hD : ∀ x ∈ T.diagram.support ∩ openCube, False := fun x hx =>
      hT (Or.inl (Or.inl (mem_iUnion.2 ⟨⟨x, T.support_subset_nhd hx⟩, x, hx, rfl⟩)))
    have hbot : ∀ a ∈ T.bottom.pts, False := fun a ha =>
      (T.bottom_end a ha).elim fun p hp => hS₀ p hp.1
    have htop : ∀ a ∈ T.top.pts, False := fun a ha => (T.top_end a ha).elim fun p hp => hS₁ p hp.1
    let T' : CobordismGraph (S := S) (S' := S') W :=
      { T with
        nhd := R₀.nhd
        chart := R₀.chart
        isOpen_nhd := R₀.isOpen_nhd
        support_subset_nhd := fun x hx => (hD x hx).elim
        contMDiffOn_chart := R₀.contMDiffOn_chart
        injOn_chart := R₀.injOn_chart
        preservesAt_chart := R₀.preservesAt_chart
        bottom_end := fun a ha => (hbot a ha).elim
        marks_bottom := fun p hp => (hS₀ p hp).elim
        top_end := fun a ha => (htop a ha).elim
        marks_top := fun p hp => (hS₁ p hp).elim }
    refine ⟨T', fun n => ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _, ?_, rfl⟩, rfl,
      fun _ _ => rfl, fun x hx => (hD x hx).elim, ?_⟩
    · refine (BordismFigure.map_id_eq _).trans (Eq.trans ?_ (figure_eq_empty T' h).symm)
      refine Prod.ext (eq_empty_of_forall_notMem fun z hz => ?_)
        (eq_empty_of_forall_notMem fun w hw => ?_)
      · obtain ⟨_, z, hz, hc, -⟩ := (T.mem_figure_fst_iff z).1 hz
        exact hD _ ⟨T.diagram.fst_mem_support_of_mem_figure hz, hc⟩
      · obtain ⟨_, _, ⟨c, rfl⟩, -⟩ := (T.mem_figure_snd_iff w).1 hw
        have hq : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
        exact hD _ ⟨T.diagram.plaque_mem_support c hq, T.diagram.plaque_mem_openCube c _ hq⟩
    · rintro (_ | _) b hb
      exacts [(hbot b hb).elim, (htop b hb).elim]

end FurtherTheorems.GeneralisedOrbifolds

end
