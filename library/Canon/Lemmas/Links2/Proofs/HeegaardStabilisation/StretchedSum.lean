/-
Stretched stabilisations in the region of the basepoint as split pairs of diagrams.
-/
import Canon.Lemmas.FloerTheory.Naturality.StabilisationPlacement
import Canon.Lemmas.FloerTheory.Naturality.StageEdges.Datum
import Canon.Lemmas.FloerAnalysis.LINK.FreeRegions
import Canon.Lemmas.FloerAnalysis.Stab.ModelPieces
import Canon.Lemmas.FloerAnalysis.Stab.SplitDiscs
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.JoinedPaths
import Canon.Lemmas.FurtherProofs.FloerNaturality.Summand.Proofs.TorusDiffeomorph
import Canon.Lemmas.Sutured.PathClamp

/-!
# Stretched stabilisations and split pairs

The proof of stabilisation invariance compares the discs of two diagrams that are a *split pair*:
the new surface contains most of the old one and a piece with two further circles, and where one
point is in this piece and the others are in the old surface the almost complex structures are
products.  Officially a stabilisation is a connected sum with a torus along a thin neck, at any disc
off the circles.  If the disc is in the region of the basepoint, then the diagram and the connected
sum are a split pair, for every thickness of the neck.

## Main results

* `Published2.Links.HeegaardStabilisation.isSplitPair_of_stabilisationDatum`: they are a split pair.
-/

open Set Metric HeegaardFloer FloerAnalysis SymmetricProductSpace FloerTheory.StageEdges
open FloerTheory.NaturalityStabilisation FurtherProofs.FloerNaturality
open scoped Manifold ContDiff

namespace Published2.Links.HeegaardStabilisation

/-- An open connected set without a disc stays connected, if it contains a larger concentric
disc. -/
theorem isPreconnected_diff_disc {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {c : OpenPartialHomeomorph Z ℂ} (hc : closedBall 0 1 ⊆ c.target) {r : ℝ} (hr : 0 ≤ r)
    (hr' : r < 1) {O : Set Z} (hO : IsOpen O) (hOc : IsPreconnected O)
    (h : c.symm '' closedBall 0 1 ⊆ O) : IsPreconnected (O \ c.symm '' closedBall 0 r) :=
  Stab.isPreconnected_sdiff_disc (c.symm.restrOpen (ball 0 1) isOpen_ball).symm (R := 1)
    (inter_eq_right.2 (ball_subset_closedBall.trans hc)) hr hr' hO hOc fun x hx =>
      h ⟨c x, ball_subset_closedBall hx.2, c.left_inv hx.1⟩

variable {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation} {J : D.StructurePath}
  {K : StabilisationDatum D J} {ε : Ioo (0 : ℝ) (1 / 4)}

variable (K) in
/-- The two new circles have no interior in the torus, and their complement is connected. -/
theorem interior_circles_and_isPreconnected :
    interior (range K.lowerCircle ∪ range K.upperCircle) = ∅ ∧
      IsPreconnected (range K.lowerCircle ∪ range K.upperCircle)ᶜ := by
  obtain ⟨ψ, -, hl, hu, -⟩ := exists_torus_diffeomorph K.isOfType
    K.isSmoothEmbedding_lowerCircle K.isSmoothEmbedding_upperCircle K.inter_eq K.positive
    K.torusChart_mem K.closedBall_subset_torusChart K.disjoint_torusDisc (r := 3) (by norm_num)
    Real.pi_gt_three
  rw [← hl, ← hu, ← image_union]
  constructor
  · exact (ψ.toHomeomorph.image_interior _).symm.trans (by
      rw [Stab.interior_torusCircles, image_empty])
  · rw [show (ψ '' (range Stab.torusLower ∪ range Stab.torusUpper))ᶜ = ψ '' _ from
      (image_compl_eq ψ.bijective).symm]
    exact Stab.isPreconnected_compl_torusCircles.image _ ψ.continuous.continuousOn

/-- The tuples with a point in the unit disc of the chart lie in the open set of the data. -/
theorem mem_nearDiagonal_of_disc {x : D.SymProduct}
    (hx : ∃ a ∈ points x, a ∈ K.chart.symm '' closedBall 0 1) : x ∈ D.nearDiagonal := by
  obtain ⟨a, ha, ha'⟩ := hx
  obtain ⟨p, rfl⟩ := mk_surjective x
  obtain ⟨k, rfl⟩ := mem_points_mk.1 ha
  exact K.mem_nearDiagonal p ⟨k, ha'⟩

/-- The path of the connected sum is the complex structure near the tuples with the point `p`, if
`p` does not come from the torus off the disc of radius one half and, if it comes from the old
surface off the unit disc, the tuples there with this point lie in the open set of the data. -/
theorem isStandardNear_path {p : K.ConnectedSum ε}
    (h₁ : ∀ x ∉ K.chart.symm '' closedBall 0 1, K.oldPart ε x = p →
      ∀ t : D.SymProduct, x ∈ points t → t ∈ D.nearDiagonal)
    (h₂ : p ∉ K.newPart ε '' (K.torusChart.symm '' ball 0 (1 / 2))ᶜ) :
    Stab.IsStandardNear (K.path ε) p := by
  have := compactSpace_surface D
  have := K.isOfType.compactSpace
  obtain ⟨J₀, ⟨-, -, hVo, -⟩, -⟩ := D.exists_isNearlySymmetric
  refine ⟨(joinedCore K.torusChart (K.oldPart ε) (K.newPart ε) D.nearDiagonal)ᶜ,
    (isClosed_joinedCore K.closedBall_subset_torusChart ε.2 (K.isPlumbing ε)
      (fun x hx => mem_nearDiagonal_of_disc hx) hVo).isOpen_compl, ?_, fun t ht s hs v =>
      joinedPath_apply_of_notMem K.closedBall_subset K.closedBall_subset_torusChart ε.2
        (K.isPlumbing ε) (K.isJoinedPath ε) K.isNearlySymmetric_interp K.interp_of_le_half ht hs v⟩
  rintro _ hp ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  obtain ⟨r, rfl⟩ := mk_surjective x
  dsimp only at hp
  rw [map_mk, appendPoint_mk] at hp
  obtain ⟨i, hi⟩ := mem_points_mk.1 hp
  induction i using Fin.cases with
  | zero => exact h₂ ⟨y, hy, hi⟩
  | succ k =>
    have hk : r k ∈ points (SymmetricProductSpace.mk r) := mem_points_mk.2 ⟨k, rfl⟩
    exact hx (h₁ (r k) (fun hn => hx (mem_nearDiagonal_of_disc ⟨_, hk, hn⟩)) hi _ hk)

variable (D) in
/-- The circles are closed, and the basepoint is on none. -/
theorem isClosed_circles_and_notMem (i : Fin (D.genus + 1 - 1)) :
    (IsClosed (range (D.lower i)) ∧ IsClosed (range (D.upper i))) ∧
      D.basepoint ∉ range (D.lower i) ∧ D.basepoint ∉ range (D.upper i) := by
  obtain ⟨ha, hb, -⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram
    (a := D.lower) (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  exact ⟨⟨(isCompact_range (ha.continuous i)).isClosed,
      (isCompact_range (hb.continuous i)).isClosed⟩,
    DiagramClasses.basepoint_notMem D.isDiagram (a := D.lower) (b := D.upper)
      (fun _ _ => ⟨rfl, rfl⟩) (w' := fun _ => D.basepoint) (fun _ => rfl) 0 i⟩

/-- A point of the connected sum outside the two sides of the product is a point of the neck. -/
theorem exists_oldPart_eq {p : K.ConnectedSum ε}
    (hp : p ∉ (outerPart (K.oldPart ε) K.closedBall_subset ε.2).target ∪
      torusSide K.torusChart ε (K.newPart ε)) :
    ∃ x ∈ (K.oldPart ε).source, x ∈ K.chart.symm '' closedBall 0 (√ε) ∧ K.oldPart ε x = p := by
  obtain ⟨hε, hε'⟩ := ε.2
  have hsq := Real.mul_self_sqrt hε.le
  have hs := Real.sqrt_pos.2 hε
  have h2 := sqrt_lt_half ε.2
  obtain ⟨h₁, h₂, -, -, hu, hglue⟩ := K.isPlumbing ε
  have ht : p ∈ (K.oldPart ε).target := by
    refine (eq_univ_iff_forall.1 hu p).elim id fun ht => ?_
    have hy := (K.newPart ε).map_target ht
    obtain ⟨u, hu, hy'⟩ : (K.newPart ε).symm p ∈ K.torusChart.symm '' closedBall 0 (√ε) :=
      not_not.1 fun h => hp (Or.inr ⟨_, h, (K.newPart ε).right_inv ht⟩)
    rw [mem_closedBall_zero_iff] at hu
    have hut : u ∈ K.torusChart.target :=
      K.closedBall_subset_torusChart (mem_closedBall_zero_iff.2 (by linarith))
    have hu' : (ε : ℝ) < ‖u‖ := by
      by_contra hn
      rw [h₂] at hy
      exact hy ⟨u, mem_closedBall_zero_iff.2 (not_lt.1 hn), hy'⟩
    have hn : ‖(ε : ℂ) / u‖ = ε / ‖u‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hε.le]
    have hn1 : ‖(ε : ℂ) / u‖ < 1 := hn ▸ (div_lt_one (hε.trans hu')).2 hu'
    have hn2 : (ε : ℝ) < ‖(ε : ℂ) / u‖ := by
      rw [hn, lt_div_iff₀ (hε.trans hu')]
      nlinarith
    have hzt : (ε : ℂ) / u ∈ K.chart.target :=
      K.closedBall_subset (mem_closedBall_zero_iff.2 hn1.le)
    have hx : K.chart.symm (ε / u) ∈ (K.oldPart ε).source := by
      rw [h₁]
      intro h
      have := norm_le_of_mem_image K.closedBall_subset (by linarith) h
      rw [K.chart.right_inv hzt] at this
      linarith
    have he := (hglue _ hx _ hy).2 ⟨K.chart.map_target hzt, hy' ▸ K.torusChart.map_target hut,
      by rwa [K.chart.right_inv hzt], by
        rw [← hy', K.chart.right_inv hzt, K.torusChart.right_inv hut, div_mul_cancel₀]
        exact norm_pos_iff.1 (hε.trans hu')⟩
    rw [(K.newPart ε).right_inv ht] at he
    exact he ▸ (K.oldPart ε).map_source hx
  refine ⟨_, (K.oldPart ε).map_target ht, not_not.1 fun h => hp (Or.inl ?_),
    (K.oldPart ε).right_inv ht⟩
  have := (outerPart (K.oldPart ε) K.closedBall_subset ε.2).map_source (x := (K.oldPart ε).symm p)
    (by rwa [outerPart_source K.closedBall_subset ε.2 (K.isPlumbing ε)])
  rwa [show outerPart (K.oldPart ε) K.closedBall_subset ε.2 ((K.oldPart ε).symm p) = p from
    (K.oldPart ε).right_inv ht] at this

/-- The disc lies in the region of its centre. -/
theorem disc_subset_component
    (hreg : K.chart.symm 0 ∈
      connectedComponentIn (⋃ i, range (D.lower i) ∪ range (D.upper i))ᶜ D.basepoint) :
    K.chart.symm '' closedBall 0 1 ⊆
      connectedComponentIn (⋃ i, range (D.lower i) ∪ range (D.upper i))ᶜ D.basepoint := by
  rw [connectedComponentIn_eq hreg]
  refine ((convex_closedBall _ _).isPreconnected.image _
    (K.chart.continuousOn_symm.mono K.closedBall_subset)).subset_connectedComponentIn
    (mem_image_of_mem _ (mem_closedBall_self zero_le_one)) fun a ha haC => notMem_disc ?_ ha
  rwa [iUnion_union_distrib] at haC

/-- The points of the neck lie in the region of the basepoint, if the disc does. -/
theorem mem_component_neck
    (hreg : K.chart.symm 0 ∈
      connectedComponentIn (⋃ i, range (D.lower i) ∪ range (D.upper i))ᶜ D.basepoint)
    {x : D.Surface} (hx : x ∈ (K.oldPart ε).source) (hx' : x ∈ K.chart.symm '' closedBall 0 (√ε)) :
    K.oldPart ε x ∈ connectedComponentIn
      ((K.newPart ε '' range K.lowerCircle ∪ K.newPart ε '' range K.upperCircle) ∪
        ⋃ i, K.oldPart ε '' range (D.lower i) ∪ K.oldPart ε '' range (D.upper i))ᶜ
      (K.oldPart ε D.basepoint) := by
  simp only [← image_union, ← image_iUnion]
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  obtain ⟨hε, hε'⟩ := ε.2
  have h2 := sqrt_lt_half ε.2
  obtain ⟨h₁, -, -, -, -, hglue⟩ := K.isPlumbing ε
  set C := ⋃ i, range (D.lower i) ∪ range (D.upper i)
  have hCU : C = (⋃ i, range (D.lower i)) ∪ ⋃ i, range (D.upper i) := iUnion_union_distrib _ _
  have hCc : IsClosed C := isClosed_iUnion_of_finite fun i =>
    (isClosed_circles_and_notMem D i).1.1.union (isClosed_circles_and_notMem D i).1.2
  have hdisc := disc_subset_component hreg
  have hle : K.chart.symm '' closedBall 0 ε ⊆ K.chart.symm '' closedBall 0 1 :=
    image_mono (closedBall_subset_closedBall (by linarith))
  have hsub : connectedComponentIn Cᶜ D.basepoint \ K.chart.symm '' closedBall 0 ε ⊆
      (K.oldPart ε).source := fun a ha => h₁ ▸ ha.2
  refine ((isPreconnected_diff_disc K.closedBall_subset hε.le (by linarith)
    hCc.isOpen_compl.connectedComponentIn isPreconnected_connectedComponentIn hdisc).image _
    ((K.oldPart ε).continuousOn.mono hsub)).subset_connectedComponentIn
    ⟨_, ⟨mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hreg⟩),
      fun h => basepoint_notMem_disc (hle h)⟩, rfl⟩ ?_
    ⟨x, ⟨hdisc (image_mono (closedBall_subset_closedBall (by linarith)) hx'),
      by rwa [h₁] at hx⟩, rfl⟩
  rintro _ ⟨a, ha, rfl⟩ (⟨t, ht, he⟩ | ⟨b, hb, he⟩)
  swap
  · exact connectedComponentIn_subset _ _ ha.1
      ((K.oldPart ε).injOn (mem_oldPart_source (hCU ▸ hb)) (hsub ha) he ▸ hb)
  · obtain ⟨has, hts, -, hprod⟩ := (hglue a (hsub ha) t (mem_newPart_source ht)).1 he.symm
    have hn : (ε : ℝ) < ‖K.chart a‖ := not_le.1 fun h =>
      ha.2 ⟨_, mem_closedBall_zero_iff.2 h, K.chart.left_inv has⟩
    have hm := congrArg norm hprod
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le] at hm
    refine disjoint_left.1 K.disjoint_torusDisc ⟨_, mem_closedBall_zero_iff.2 ?_,
      K.torusChart.left_inv hts⟩ ht
    by_contra hc
    nlinarith [norm_nonneg (K.chart a)]

variable (K ε) in
/-- **Stretched stabilisations are split pairs.**  If the disc at which the connected sum with the
torus is formed is in the region of the basepoint, then the diagram and the connected sum with any
thickness of the neck, with the path of the stabilisation, are a split pair. -/
theorem isSplitPair_of_stabilisationDatum
    (hreg : K.chart.symm 0 ∈
      connectedComponentIn (⋃ i, range (D.lower i) ∪ range (D.upper i))ᶜ D.basepoint) :
    Stab.IsSplitPair (outerPart (K.oldPart ε) K.closedBall_subset ε.2)
      (torusSide K.torusChart ε (K.newPart ε)) (K.newPart ε '' range K.lowerCircle)
      (K.newPart ε '' range K.upperCircle) (K.newPart ε K.crossing) (range ∘ D.lower)
      (range ∘ D.upper) (fun _ : Fin 1 => D.basepoint) J
      (Fin.cons (K.newPart ε '' range K.lowerCircle) fun i => K.oldPart ε '' range (D.lower i))
      (Fin.cons (K.newPart ε '' range K.upperCircle) fun i => K.oldPart ε '' range (D.upper i))
      (fun _ : Fin 1 => K.oldPart ε D.basepoint) (K.path ε) := by
  have := compactSpace_surface D
  have := K.isOfType.compactSpace
  have := K.isOfType.connectedSpace
  obtain ⟨hε, hε'⟩ := ε.2
  have h2 := sqrt_lt_half ε.2
  have hw := K.closedBall_subset_torusChart
  have hplumb := K.isPlumbing ε
  obtain ⟨J₀, ⟨-, -, hVo, -, hVB, -⟩, -⟩ := D.exists_isNearlySymmetric
  have hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J :=
    (K.isNearlySymmetric_interp 1).congr fun s hs => (K.interp_of_one_le 1 le_rfl s hs).symm
  have hsource := outerPart_source K.closedBall_subset ε.2 hplumb
  have hle : K.chart.symm '' closedBall 0 (√ε) ⊆ K.chart.symm '' closedBall 0 1 :=
    image_mono (closedBall_subset_closedBall (by linarith))
  have hle' : K.torusChart.symm '' closedBall 0 (√ε) ⊆ K.torusChart.symm '' closedBall 0 1 :=
    image_mono (closedBall_subset_closedBall (by linarith))
  have hsourceₒ : (K.chart.symm '' closedBall 0 1)ᶜ ⊆ (K.oldPart ε).source :=
    (compl_subset_compl.2 hle).trans (mem_source_of_notMem ε.2 hplumb).1
  have hhalf : (K.torusChart.symm '' ball 0 (1 / 2))ᶜ ⊆
      (K.torusChart.symm '' closedBall 0 (√ε))ᶜ :=
    compl_subset_compl.2 (image_mono (closedBall_subset_ball h2))
  -- the two circles of the torus
  set N := range K.lowerCircle ∪ range K.upperCircle
  have hNd : N ⊆ (K.torusChart.symm '' closedBall 0 (√ε))ᶜ := fun t ht h =>
    disjoint_left.1 K.disjoint_torusDisc (hle' h) ht
  have hUs := (mem_source_of_notMem ε.2 hplumb).2
  have hNs : N ⊆ (K.newPart ε).source := hNd.trans hUs
  have hNc : IsClosed (range K.lowerCircle) ∧ IsClosed (range K.upperCircle) :=
    ⟨(isCompact_range K.isSmoothEmbedding_lowerCircle.isEmbedding.continuous).isClosed,
      (isCompact_range K.isSmoothEmbedding_upperCircle.isEmbedding.continuous).isClosed⟩
  obtain ⟨hint, hconn⟩ := interior_circles_and_isPreconnected K
  have hdiff : torusSide K.torusChart ε (K.newPart ε) \ (K.newPart ε '' range K.lowerCircle ∪
      K.newPart ε '' range K.upperCircle) =
      K.newPart ε '' (Nᶜ \ K.torusChart.symm '' closedBall 0 (√ε)) := by
    rw [← image_union, torusSide, ← ((K.newPart ε).injOn.mono hUs).image_sdiff_subset hNd,
      sdiff_eq, sdiff_eq, inter_comm]
  have hnew : ∀ {A : Set K.Torus}, IsClosed A → A ⊆ N → IsClosed (K.newPart ε '' A) :=
    fun hA hAN => (hA.isCompact.image_of_continuousOn
      ((K.newPart ε).continuousOn.mono (hAN.trans hNs))).isClosed
  have hold : ∀ {A : Set D.Surface}, IsClosed A →
      A ⊆ (⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)) → IsClosed (K.oldPart ε '' A) :=
    fun hA hAN => (hA.isCompact.image_of_continuousOn
      ((K.oldPart ε).continuousOn.mono fun x hx => mem_oldPart_source (hAN hx))).isClosed
  -- the basepoint
  have hb : D.basepoint ∈ (K.oldPart ε).source :=
    (mem_source_of_notMem ε.2 hplumb).1 fun h => basepoint_notMem_disc (hle h)
  have hbn : ∀ t ∈ (K.newPart ε).source, K.oldPart ε D.basepoint ≠ K.newPart ε t := by
    intro t ht he
    obtain ⟨hs, -, hn, -⟩ := (hplumb.2.2.2.2.2 _ hb t ht).1 he
    exact basepoint_notMem_disc ⟨_, mem_closedBall_zero_iff.2 hn.le, K.chart.left_inv hs⟩
  have hV : ∀ x ∈ K.chart.symm '' closedBall 0 1, Stab.IsStandardNear J x := fun x hx =>
    ⟨D.nearDiagonal, hVo, fun s hs => mem_nearDiagonal_of_disc ⟨x, hs, hx⟩, fun t ht => hJ.2.1 t ht⟩
  have hVw : ∀ x : D.SymProduct, D.basepoint ∈ points x → x ∈ D.nearDiagonal := fun x hx => by
    obtain ⟨p, rfl⟩ := mk_surjective x
    obtain ⟨k, hk⟩ := mem_points_mk.1 hx
    exact hVB ⟨p, ⟨k, hk ▸ D.basepoint_mem_marked⟩, rfl⟩
  exact
    { contMDiffOn := (contMDiffOn_outerPart K.closedBall_subset ε.2 hplumb).1
      contMDiffOn_symm := (contMDiffOn_outerPart K.closedBall_subset ε.2 hplumb).2
      disjoint := disjoint_outerPart_torusSide K.closedBall_subset ε.2 hplumb
      isOpen := isOpen_torusSide hw ε.2 hplumb
      lower_new := image_mono (subset_union_left.trans hNd)
      upper_new := image_mono (subset_union_right.trans hNd)
      inter_eq := by
        rw [← ((K.newPart ε).injOn.mono hNs).image_inter subset_union_left subset_union_right,
          K.inter_eq, image_singleton]
      interior_eq := by
        rw [← image_union]
        have hO : interior (K.newPart ε '' N) ⊆ (K.newPart ε).target := interior_subset.trans
          (image_subset_iff.2 fun t ht => (K.newPart ε).map_source (hNs ht))
        refine image_eq_empty.1 (subset_empty_iff.1 (hint ▸ interior_maximal ?_
          ((K.newPart ε).symm.isOpen_image_of_subset_source isOpen_interior hO)))
        exact (image_mono interior_subset).trans
          ((K.newPart ε).toPartialEquiv.symm_image_image_of_subset_source hNs).subset
      isPreconnected := by
        rw [hdiff]
        exact (isPreconnected_diff_disc hw (Real.sqrt_nonneg _) (by linarith)
          (hNc.1.union hNc.2).isOpen_compl hconn
          (subset_compl_iff_disjoint_right.2 K.disjoint_torusDisc)).image _
          ((K.newPart ε).continuousOn.mono fun t ht => hUs ht.2)
      not_subset_compact := fun C hC hCc hsub => by
        have hW : torusSide K.torusChart ε (K.newPart ε) = C ∪ K.newPart ε '' N := by
          refine Subset.antisymm (fun q hq => or_iff_not_imp_right.2 fun hn => hsub ⟨hq, ?_⟩)
            (union_subset hC (image_mono hNd))
          rwa [← image_union]
        have hWc : IsCompact (torusSide K.torusChart ε (K.newPart ε)) :=
          hW ▸ hCc.union ((hNc.1.union hNc.2).isCompact.image_of_continuousOn
            ((K.newPart ε).continuousOn.mono hNs))
        have hU : IsCompact (K.torusChart.symm '' closedBall 0 (√ε))ᶜ := by
          rw [← (K.newPart ε).toPartialEquiv.symm_image_image_of_subset_source hUs]
          exact hWc.image_of_continuousOn (f := (K.newPart ε).symm)
            ((K.newPart ε).continuousOn_symm.mono (image_subset_iff.2 fun t ht =>
              (K.newPart ε).map_source (hUs ht)))
        rcases isClopen_iff.1 ⟨hU.isClosed, isOpen_compl_disc hw (by linarith)⟩ with h | h
        · exact h.subset (hNd (Or.inl (crossing_mem (K := K)).1))
        · exact h.symm.subset (mem_univ (K.torusChart.symm 0))
            ⟨0, mem_closedBall_self (Real.sqrt_nonneg _), rfl⟩
      lower_source := fun i x hx => by
        rw [hsource]
        exact fun h => notMem_disc (Or.inl (mem_iUnion.2 ⟨i, hx⟩)) (hle h)
      upper_source := fun i x hx => by
        rw [hsource]
        exact fun h => notMem_disc (Or.inr (mem_iUnion.2 ⟨i, hx⟩)) (hle h)
      torus_lower := rfl
      torus_upper := rfl
      isClosed_lower := fun i => (isClosed_circles_and_notMem D i).1.1
      isClosed_upper := fun i => (isClosed_circles_and_notMem D i).1.2
      isClosed_lower' := Fin.cases (hnew hNc.1 subset_union_left) fun i =>
        hold (isClosed_circles_and_notMem D i).1.1 fun x hx => Or.inl (mem_iUnion.2 ⟨i, hx⟩)
      isClosed_upper' := Fin.cases (hnew hNc.2 subset_union_right) fun i =>
        hold (isClosed_circles_and_notMem D i).1.2 fun x hx => Or.inr (mem_iUnion.2 ⟨i, hx⟩)
      w_off := fun _ j => (isClosed_circles_and_notMem D j).2
      w_off' := fun _ => Fin.cases
        ⟨fun ⟨t, ht, he⟩ => hbn t (hNs (Or.inl ht)) he.symm,
          fun ⟨t, ht, he⟩ => hbn t (hNs (Or.inr ht)) he.symm⟩ fun i =>
        ⟨fun ⟨x, hx, he⟩ => (isClosed_circles_and_notMem D i).2.1 ((K.oldPart ε).injOn
            (mem_oldPart_source (Or.inl (mem_iUnion.2 ⟨i, hx⟩))) hb he ▸ hx),
          fun ⟨x, hx, he⟩ => (isClosed_circles_and_notMem D i).2.2 ((K.oldPart ε).injOn
            (mem_oldPart_source (Or.inr (mem_iUnion.2 ⟨i, hx⟩))) hb he ▸ hx)⟩
      w_source := fun _ => by
        rw [hsource]
        exact fun h => basepoint_notMem_disc (hle h)
      w_eq := fun _ => rfl
      standard_w := fun _ => ⟨D.nearDiagonal, hVo, hVw, fun t ht => hJ.2.1 t ht⟩
      standard_w' := fun _ => isStandardNear_path (fun x hx he => by
          rw [(K.oldPart ε).injOn (hsourceₒ hx) hb he]
          exact hVw) fun ⟨t, ht, he⟩ => hbn t (hUs (hhalf ht)) he.symm
      isAlmostComplexPath := hJ.1
      isAlmostComplexPath' := (K.isJoinedPath ε).1
      exists_split := by
        refine ⟨fun s q => K.interp (neckRadius K.torusChart ((K.newPart ε).symm q)) s, ?_, ?_⟩
        · rintro s hs ⟨x, _⟩ ⟨hx, y, hy, rfl⟩ v τ
          dsimp only
          rw [(K.newPart ε).left_inv (hUs hy)]
          exact joinedPath_apply K.closedBall_subset hw ε.2 hplumb (K.isJoinedPath ε)
            (fun r => (K.isNearlySymmetric_interp r).1) hs (fun a ha => by
              have := hx a ha
              rwa [hsource] at this) hy v τ
        · intro s hs x _
          dsimp only
          rw [(K.newPart ε).left_inv (hNs (Or.inl crossing_mem.1)), neckRadius, if_neg fun h =>
            disjoint_left.1 K.disjoint_torusDisc h (Or.inl crossing_mem.1),
            K.interp_of_one_le 1 le_rfl s hs]
      neck := fun p hp => by
        rw [hsource, notMem_compl_iff] at hp
        exact ⟨⟨0, disc_subset_component hreg (hle hp)⟩, hV p (hle hp)⟩
      neck' := fun p hp => by
        obtain ⟨x, hx, hx', rfl⟩ := exists_oldPart_eq hp
        refine ⟨⟨0, ?_⟩, isStandardNear_path (fun a ha he => ?_) fun ⟨t, ht, he⟩ =>
          hp (Or.inr (he ▸ mem_image_of_mem _ (hhalf ht)))⟩
        · rw [Link.iUnion_cons_union]
          exact mem_component_neck hreg hx hx'
        · exact absurd (hle hx') ((K.oldPart ε).injOn (hsourceₒ ha) hx he ▸ ha) }

end Published2.Links.HeegaardStabilisation
