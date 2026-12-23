/-
Discs show that a knot is the core dual to a circle of a diagram.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.Placed.Proofs.Joined
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.Proofs.Bouquet

/-!
# Discs show the dual core

Let diagrams of the manifold of a knot and of a surgered manifold lie on a common surface, with the
upper circles in subordinate position.  If the circles of the knot's diagram bound discs, of which
one meets the knot in one point and the others miss it, then the upper body is, outside two-handles
along the other circles, a solid torus about the knot.  So there is also an annulus from the knot to
the surface that shows it to be the core dual to the circle.

## Main results

* `FurtherProofs.ContactClass.DualCore.Placed.IsCoreSystem.exists_solidTorus`
* `FurtherProofs.ContactClass.DualCore.Placed.isDualCore_of_discs`
-/

open scoped Manifold ContDiff Real
open Set Metric Topology Function HeegaardFloer FloerAnalysis
  BorderedFloer FloerTheory.BorderedUniqueness

noncomputable section

namespace FurtherProofs.ContactClass.DualCore.Placed

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {D₀ : AnalyticDiagram (-X₀.orientation)} {D : AnalyticDiagram (-X.orientation)}
  {σ : PlacedPair T D₀ D} {n : ℕ} {b g : Fin (n + 1) → C(Circle, D₀.Surface)}

/-- The circle dual to the knot and the framing circle cross in a chart. -/
theorem IsCoreSystem.exists_isCrossingChart (hs : IsCoreSystem σ b g) :
    ∃ c, Manifold3.IsCrossingChart univ (range (b 0)) (range (g 0)) (b 0 1) c := by
  have hfam : ∀ {γ : C(Circle, D₀.Surface)}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ →
      CurveFamily.IsCurveFamily fun _ : Fin 1 => ⇑γ := fun hγ =>
    Diag.isCurveFamily_of_isSmoothEmbedding (fun _ => hγ) fun i k hik =>
      (hik (Subsingleton.elim _ _)).elim
  obtain ⟨c, hc⟩ := MOV.exists_isCrossingChart_of_crosses (hfam (hs.smooth 0).1)
    (hfam (hs.smooth 0).2) (p := b 0 1) (fun _ _ s t hst h0 => by
      obtain ⟨rfl, rfl⟩ := (hs.apply_eq_iff s t).1 hst
      exact hs.crossing (by simp [crossingSign, h0]))
    ⟨mem_iUnion.2 ⟨0, mem_range_self _⟩,
      mem_iUnion.2 ⟨0, 1, ((hs.apply_eq_iff 1 1).2 ⟨rfl, rfl⟩).symm⟩⟩
  exact ⟨c, by simpa [Manifold3.circleSet, iUnion_const] using hc⟩

/-- **The upper body in the exterior is a weak compression body.** -/
theorem IsCoreSystem.exists_isWeakCompressionBody [ChartedSpace (EuclideanHalfSpace 3) ↥T.exterior]
    [IsManifold (𝓡∂ 3) ∞ ↥T.exterior] {φ : ℝ × ℝ → ↥T.exterior}
    (hφ : IsBorderedStructure ((𝓡∂ 3).boundary ↥T.exterior) φ)
    (hφT : ∀ x, (φ x : X.carrier) = tubeTorus T x) (hs : IsCoreSystem σ b g) :
    ∃ (a : Fin n → Circle → ↥T.exterior) (l : Fin 2 → Circle → ↥T.exterior),
      (∀ i u, (a i u : X.carrier) = surfaceMap σ (b i.succ u)) ∧
      Subtype.val '' range (l 0) = range (surfaceMap σ ∘ b 0) ∧
      Subtype.val '' range (l 1) = range (surfaceMap σ ∘ g 0) ∧
      IsWeakCompressionBody ((𝓡∂ 3).boundary ↥T.exterior) φ n (Subtype.val ⁻¹' D.upperBody)
        (Subtype.val ⁻¹' (D.lowerBody ∩ D.upperBody)) a l := by
  have hι := isEmbedding_surfaceMap (σ := σ)
  have hsp := D.isDiagram.isPointed.isHeegaardSplitting
  have hTU := σ.tube_subset
  have hT : T.closedTube ⊆ D.upperBody := hTU.trans sdiff_subset
  have hop : T.openTube ⊆ T.closedTube := by
    rw [T.closedTube_eq]
    exact subset_union_left
  have hKT : range (K 0) ⊆ T.openTube := by
    rintro _ ⟨t, rfl⟩
    exact T.core 0 t ▸ T.apply_mem_openTube_iff.2 (by simp)
  have hSH : ∀ x, surfaceMap σ x ∈ D.lowerBody ∩ D.upperBody := fun x =>
    range_surfaceMap.subset (mem_range_self x)
  have hSE : ∀ x, surfaceMap σ x ∈ T.exterior := fun x hx => (hTU (hop hx)).2 (hSH x).1
  -- the surface in the exterior and in the complement of the knot
  set j : D₀.Surface → ↥T.exterior := fun x => ⟨surfaceMap σ x, hSE x⟩
  have hj : IsEmbedding j := hι.codRestrict _ _
  have hjr : range j = Subtype.val ⁻¹' (D.lowerBody ∩ D.upperBody) := by
    ext y
    rw [mem_preimage, ← range_surfaceMap (σ := σ)]
    exact ⟨fun ⟨x, hx⟩ => ⟨x, congrArg Subtype.val hx⟩, fun ⟨x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  let i : C(D₀.Surface, ↥(D.upperBody \ range (K 0))) :=
    ⟨fun x => ⟨surfaceMap σ x, (hSH x).2, fun hx => hSE x (hKT hx)⟩, by
      exact hι.continuous.subtype_mk _⟩
  obtain ⟨ρ, hρ⟩ := exists_tube_retraction T hT
  obtain ⟨⟨d, hg, hb⟩, hsurj⟩ := hs.exists_isJoined hT (i := i) fun _ => rfl
  obtain ⟨ε, G, hε, hG0, hGd, hG1⟩ := hb.exists_homeomorph
  obtain ⟨ε', G', hε', hG0', hGd', hG1'⟩ := hg.exists_homeomorph
  let ρ' : C(↥(D.upperBody \ range (K 0)), ↥(Subtype.val ⁻¹' D.upperBody : Set ↥T.exterior)) :=
    (exteriorPiece T D.upperBody : C(_, _)).comp ρ
  let k : C(↥(Subtype.val ⁻¹' D.upperBody : Set ↥T.exterior), ↥(D.upperBody \ range (K 0))) :=
    ⟨fun y => ⟨y.1, y.2, fun hy => y.1.2 (hKT hy)⟩, by fun_prop⟩
  have hρk : ρ'.comp k = .id _ := ContinuousMap.ext fun y =>
    Subtype.ext (Subtype.ext (hρ (k y) y.1.2))
  have hρi : ∀ x, (ρ' (i x) : ↥T.exterior) = j x := fun x => Subtype.ext (hρ (i x) (hSE x))
  let jS : D₀.Surface ≃ₜ ↥(Subtype.val ⁻¹' (D.lowerBody ∩ D.upperBody) : Set ↥T.exterior) :=
    hj.toHomeomorph.trans (.setCongr hjr)
  have := hφ.compactSpace
  obtain ⟨e, he⟩ := hsp.exists_homeomorph_snd
  obtain ⟨-, _, -, -⟩ := good_complement T e hT
  have hgen : D.genus = n + 1 := by
    obtain ⟨r, -⟩ := hs.range_fst
    simpa using (Fintype.card_congr r).symm
  have hone : b 0 1 = g 0 1 := (hs.apply_eq_iff 1 1).2 ⟨rfl, rfl⟩
  have hbd : ∀ y : ↥T.exterior, y ∈ (𝓡∂ 3).boundary ↥T.exterior ↔
      (y : X.carrier) ∈ T.boundaryTorus 0 := fun y => by
    rw [← hφ.range_eq, mem_range_iff_of_tubeTorus hφT]
  obtain ⟨hman, hbdy⟩ := isTopologicalManifold_sdiff_openTube T
    (S := D.lowerBody ∩ D.upperBody) inter_subset_right e
    (fun x => (and_iff_left x.2).trans (he x)) fun y hy => mem_interior.2
      ⟨D.lowerBodyᶜ, fun z hz => (hsp.union_eq_univ.symm.subset (mem_univ z)).resolve_left hz,
        hsp.isClosed_fst.isOpen_compl, (hTU hy).2⟩
  have hdj : ∀ {γ γ' : Circle → D₀.Surface}, Disjoint (range γ) (range γ') →
      Disjoint (range fun u => j (γ u)) (range fun u => j (γ' u)) := fun hγ => disjoint_left.2 (by
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    exact disjoint_left.1 hγ (mem_range_self u) ⟨v, hj.injective hv⟩)
  refine ⟨fun k u => j (b k.succ u), ![fun u => j (b 0 (ε u)), fun u => j (g 0 (ε' u))],
    fun _ _ => rfl, ?_, ?_, (hsp.isClosed_snd.preimage continuous_subtype_val).isCompact, ?_,
    hman.of_homeomorph (exteriorPiece T _), ?_, ?_, fun y hy => hy.2, ?_, ⟨?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact (range_comp _ _).symm.trans (ε.surjective.range_comp (surfaceMap σ ∘ b 0))
  · exact (range_comp _ _).symm.trans (ε'.surjective.range_comp (surfaceMap σ ∘ g 0))
  · -- the body is connected
    have : Surjective ρ' := fun y => ⟨k y, ContinuousMap.congr_fun hρk y⟩
    exact isConnected_iff_connectedSpace.2 (this.connectedSpace ρ'.continuous)
  · -- its boundary
    ext y
    rw [← TopManifold.image_boundary (exteriorPiece T D.upperBody), mem_union, hbd y, mem_preimage,
      ← mem_union, ← hbdy]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, hzy⟩
      exact ⟨_, ⟨z, hz, rfl⟩, Subtype.ext hzy⟩
  · exact disjoint_left.2 fun y hy hy' =>
      (hTU (T.closedTube_eq ▸ .inr (mem_iUnion.2 ⟨0, (hbd y).1 hy'⟩))).2 hy.1
  · exact hgen ▸ hsp.isOfType_inter.of_homeomorph
      ((hι.toHomeomorph.trans (.setCongr range_surfaceMap)).symm.trans jS)
  · exact fun k => ⟨hj.comp (hs.smooth _).1.isEmbedding, range_subset_iff.2 fun u => hSH _⟩
  · exact Fin.forall_fin_two.2 ⟨⟨hj.comp ((hs.smooth 0).1.isEmbedding.comp ε.isEmbedding),
      range_subset_iff.2 fun u => hSH _⟩, hj.comp ((hs.smooth 0).2.isEmbedding.comp ε'.isEmbedding),
      range_subset_iff.2 fun u => hSH _⟩
  · exact fun k k' hk => hdj (hs.disjoint _ _ ((Fin.succ_injective n).ne hk)).1
  · exact fun k => Fin.forall_fin_two.2
      ⟨hdj ((hs.disjoint _ _ k.succ_ne_zero).1.mono_right (range_comp_subset_range ε (b 0))),
        hdj ((hs.disjoint _ _ k.succ_ne_zero).2.2.mono_right (range_comp_subset_range ε' (g 0)))⟩
  · refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨mem_range_self _, 1, congrArg j ?_⟩)
    · rintro _ ⟨⟨u, rfl⟩, v, hv⟩
      exact congrArg (fun u => j (b 0 u))
        (((hs.apply_eq_iff _ _).1 (hj.injective hv).symm).1.trans hε.symm)
    · simp [hε, hε', hone]
  · exact congrArg j (by simp [hε, hε', hone])
  · -- the crossing
    obtain ⟨c, hc, hc0, hcz⟩ := hs.exists_isCrossingChart
    refine ⟨(jS.symm.trans (Homeomorph.Set.univ _).symm).transOpenPartialHomeomorph c, hc, ?_,
      fun z hz => ?_⟩
    · exact congrArg j (hc0.trans (congrArg (b 0) hε.symm))
    · have hmem : ∀ {γ : Circle → D₀.Surface} (ε : Circle ≃ₜ Circle) (x : D₀.Surface),
          (j x ∈ range fun u => j (γ (ε u))) ↔ x ∈ range γ := fun {γ} ε x => by
        rw [← ε.surjective.range_comp γ]
        exact ⟨fun ⟨u, hu⟩ => ⟨u, hj.injective hu⟩, fun ⟨u, hu⟩ => ⟨u, congrArg j hu⟩⟩
      exact ⟨(hmem ε _).trans (hcz z hz).1, (hmem ε' _).trans (hcz z hz).2⟩
  · -- the discs
    intro k
    obtain ⟨F, hF, hFr, hFb⟩ := hs.exists_disc_off k
    refine ⟨⟨fun z => ρ' ⟨F z, hFr (mem_range_self z)⟩, by fun_prop⟩,
      range_subset_iff.2 fun z => (ρ' _).2, fun z u hzu => ?_⟩
    rw [← hρi]
    exact congrArg (fun y => (ρ' y : ↥T.exterior)) (Subtype.ext (hFb z u hzu))
  · -- the annuli
    let q : C(↥(D.upperBody \ range (K 0)), ↥T.exterior) := ⟨fun y => ρ' y, by fun_prop⟩
    have hq : ∀ (t : ℝ) (w : Circle) (y : ↥(D.upperBody \ range (K 0))),
        (y : X.carrier) = T 0 (t, w) → (q y : X.carrier) = T 0 (t, w) := fun t w y hy =>
      (hρ y (hy ▸ fun h1 => (T.apply_mem_openTube_iff.1 h1).ne (Circle.norm_coe w))).trans hy
    refine ⟨![q.comp G, q.comp G'], Fin.forall_fin_two.2
      ⟨⟨range_subset_iff.2 fun z => (ρ' _).2, fun u => ?_, fun t => Subtype.ext ?_⟩,
        range_subset_iff.2 fun z => (ρ' _).2, fun u => ?_, fun t => Subtype.ext ?_⟩, fun r => ?_⟩
    · exact (congrArg q (hG0 u)).trans (hρi _)
    · rw [hφT]
      exact (hq _ _ _ (congrArg Subtype.val (hG1 t))).trans (by simp [axisPoint, tubeTorus])
    · exact (congrArg q (hG0' u)).trans (hρi _)
    · rw [hφT]
      exact (hq _ _ _ (congrArg Subtype.val (hG1' t))).trans (by simp [axisPoint, tubeTorus])
    · exact congrArg q ((hGd r).trans (hGd' r).symm)
  · -- the loops
    intro x
    obtain ⟨x, rfl⟩ := jS.surjective x
    let p : C(↥(Subtype.val ⁻¹' (D.lowerBody ∩ D.upperBody) : Set ↥T.exterior),
      ↥(Subtype.val ⁻¹' D.upperBody : Set ↥T.exterior)) :=
      ⟨inclusion fun _ hy => hy.2, continuous_inclusion _⟩
    refine surjective_map_of_retraction (p := p) hρk fun z => ?_
    obtain ⟨w, hw⟩ := hsurj x z
    exact ⟨FundamentalGroup.map ⟨jS, jS.continuous⟩ x w,
      (FundamentalGroup.map_comp_apply (k.comp p) ⟨jS, jS.continuous⟩ x w).symm.trans hw⟩
  · -- the circle maps
    intro u hu
    obtain ⟨V, hV⟩ := hs.exists_extension (i := i) (fun _ => rfl) (u.comp jS) fun k => by
      obtain ⟨θ, hθ⟩ := hu k
      exact Bruschlinsky.isNull_iff_degree_eq_zero.1 ⟨θ, fun t => hθ t _ rfl⟩
    refine ⟨V.comp k, fun x => ?_⟩
    obtain ⟨x, rfl⟩ := jS.surjective x
    exact ContinuousMap.congr_fun hV x

/-- **The handlebody cut along the two-handles off the knot is a solid torus about the knot.** -/
theorem IsCoreSystem.exists_solidTorus (hs : IsCoreSystem σ b g) :
    ∃ (E : Fin n → closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → X.carrier)
      (V : Circle × closedBall (0 : ℂ) 1 → X.carrier),
      (∀ i, IsEmbedding (E i) ∧ range (E i) ⊆ D.upperBody \ T.closedTube ∧
        (∀ w, E i w ∈ D.lowerBody ↔ ‖(w.1 : ℂ)‖ = 1) ∧
        E i '' {w | ‖(w.1 : ℂ)‖ = 1 ∧ (w.2 : ℝ) = 0} = range (surfaceMap σ ∘ b i.succ)) ∧
      (Pairwise fun i j => Disjoint (range (E i)) (range (E j))) ∧
      IsEmbedding V ∧ range V = D.upperBody \ ⋃ i, E i '' {w | |(w.2 : ℝ)| < 1} ∧
      (∀ (t : ℝ) (w : closedBall (0 : ℂ) 1), ‖(w : ℂ)‖ ≤ 1 / 2 →
        V (Circle.exp t, w) = T 0 (t, 2 * w)) ∧
      V '' {w | w.1 = 1 ∧ ‖(w.2 : ℂ)‖ = 1} = range (surfaceMap σ ∘ b 0) ∧
      V '' {w | (w.2 : ℂ) = 1} = range (surfaceMap σ ∘ g 0) := by
  have hsp := D.isDiagram.isPointed.isHeegaardSplitting
  have hTU := σ.tube_subset
  have hT : T.closedTube ⊆ D.upperBody := hTU.trans sdiff_subset
  have hTo : T.openTube ⊆ T.closedTube := by
    rw [T.closedTube_eq]
    exact subset_union_left
  obtain ⟨_, _, φ, hφT, hφ⟩ := exists_exterior T
  obtain ⟨a, l, ha, hl0, hl1, hweak⟩ := hs.exists_isWeakCompressionBody hφ hφT
  -- the upper body lies in space
  obtain ⟨k, -⟩ := hsp.exists_homeomorph_snd
  obtain ⟨ψ⟩ : Nonempty ((ℂ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    ⟨ContinuousLinearEquiv.ofFinrankEq (by simp [Complex.finrank_real_complex])⟩
  classical
  let j : ↥T.exterior → EuclideanSpace ℝ (Fin 3) := fun y =>
    if hy : (y : X.carrier) ∈ D.upperBody then ψ (k ⟨y, hy⟩) else 0
  have hj : ∀ y : (Subtype.val ⁻¹' D.upperBody : Set ↥T.exterior),
      j y = ψ (k ⟨(y : ↥T.exterior), y.2⟩) := fun y => dif_pos y.2
  have hjc : ContinuousOn j (Subtype.val ⁻¹' D.upperBody) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr ?_ fun y => (hj y).symm
    fun_prop
  have hji : InjOn j (Subtype.val ⁻¹' D.upperBody) := fun y hy z hz hyz => by
    rw [hj ⟨y, hy⟩, hj ⟨z, hz⟩] at hyz
    exact Subtype.ext (congrArg (fun x : D.upperBody => (x : X.carrier))
      (k.injective (Subtype.ext (ψ.injective hyz))))
  obtain ⟨e, P, hP⟩ := exists_isTameCompressionBody_of_injOn hφ hweak hjc hji
  obtain ⟨V, hV, hVr, hVin, hVout⟩ := DualCore.exists_solidTorus T (P := fun p => P p)
    (continuous_subtype_val.comp_continuousOn hP.continuousOn)
    (fun x y r hr r' hr' => by
      rw [← hφT, ← hφT, ← Subtype.ext_iff, ← Subtype.ext_iff, hP.apply_eq_iff x y r hr r' hr'])
    (fun x => (congrArg Subtype.val (hP.apply_zero x)).trans (hφT x)) fun x r hr => (P (x, r)).2
  have hoff : ∀ i w, (e i w : X.carrier) ∉ T.closedTube := fun i w hw => by
    rw [T.closedTube_eq] at hw
    refine ((hP.slab_isEmbedding i).2 (mem_range_self w)).2 ?_
    rw [← hφ.range_eq, mem_range_iff_of_tubeTorus hφT]
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hw.resolve_left (e _ w).2)
    rwa [Subsingleton.elim i 0] at hi
  refine ⟨fun i w => e i w, V, fun i => ⟨IsEmbedding.subtypeVal.comp (hP.slab_isEmbedding i).1,
    ?_, fun w => ?_, ?_⟩, fun i i' hi => ?_, hV, ?_, hVin, ?_, ?_⟩
  · rintro _ ⟨w, rfl⟩
    exact ⟨((hP.slab_isEmbedding i).2 (mem_range_self w)).1, hoff i w⟩
  · rw [← hP.slab_mem_iff i w]
    exact (and_iff_left ((hP.slab_isEmbedding i).2 (mem_range_self w)).1).symm
  · exact (image_image _ _ _).symm.trans ((congrArg _ (hP.slab_rim i)).trans
      ((range_comp _ _).symm.trans (congrArg range (funext (ha i)))))
  · show Disjoint (range (Subtype.val ∘ e i)) (range (Subtype.val ∘ e i'))
    rw [range_comp, range_comp, disjoint_image_iff Subtype.val_injective]
    exact hP.slab_disjoint hi
  · rw [hVr, show (fun p => (P p : X.carrier)) '' (univ ×ˢ Icc 0 1) =
      Subtype.val '' (P '' (univ ×ˢ Icc 0 1)) from (image_image _ _ _).symm, hP.image_eq]
    ext y
    constructor
    · rintro (hy | ⟨y, ⟨hy, hy'⟩, rfl⟩)
      · refine ⟨hT hy, fun h => ?_⟩
        obtain ⟨i, w, -, rfl⟩ := mem_iUnion.1 h
        exact hoff i w hy
      · refine ⟨hy, fun h => hy' ?_⟩
        obtain ⟨i, w, hw, h⟩ := mem_iUnion.1 h
        exact mem_iUnion.2 ⟨i, w, hw, Subtype.ext h⟩
    · rintro ⟨hy, hy'⟩
      by_cases h : y ∈ T.closedTube
      · exact .inl h
      · refine .inr ⟨⟨y, fun h' => h (hTo h')⟩, ⟨hy, fun h' => hy' ?_⟩, rfl⟩
        obtain ⟨i, w, hw, h⟩ := mem_iUnion.1 h'
        exact mem_iUnion.2 ⟨i, w, hw, congrArg Subtype.val h⟩
  · rw [← hl0]
    have key : ∀ (y : ℝ) (w : closedBall (0 : ℂ) 1), (w : ℂ) = Circle.exp (2 * π * y) →
        V (1, w) = l 0 (Circle.exp (2 * π * y)) := fun y w hw => by
      have h1 := hVout 0 y w hw
      rw [mul_zero, Circle.exp_zero] at h1
      rw [h1, ← hP.apply_axis 0 y]
      rfl
    ext z
    constructor
    · rintro ⟨⟨_, w⟩, ⟨rfl, hw⟩, rfl⟩
      obtain ⟨y, hy⟩ := exists_fraction ⟨w, mem_sphere_zero_iff_norm.2 hw⟩
      exact ⟨_, ⟨_, rfl⟩, (key y w (by rw [hy])).symm⟩
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      obtain ⟨y, rfl⟩ := exists_fraction u
      exact ⟨(1, ⟨Circle.exp (2 * π * y), mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩),
        ⟨rfl, Circle.norm_coe _⟩, key y _ rfl⟩
  · rw [← hl1]
    have key : ∀ (x : ℝ) (w : closedBall (0 : ℂ) 1), (w : ℂ) = 1 →
        V (Circle.exp (2 * π * x), w) = l 1 (Circle.exp (2 * π * x)) := fun x w hw => by
      rw [hVout x 0 w (by simp [hw]), ← hP.apply_axis 1 x]
      rfl
    ext z
    constructor
    · rintro ⟨⟨u, w⟩, hw, rfl⟩
      obtain ⟨x, rfl⟩ := exists_fraction u
      exact ⟨_, ⟨_, rfl⟩, (key x w hw).symm⟩
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      obtain ⟨x, rfl⟩ := exists_fraction u
      exact ⟨(_, ⟨1, by simp⟩), rfl, key x _ rfl⟩

/-- A circle that crosses the upper circles of the surgered manifold in one point bounds no disc
off the knot. -/
theorem not_disjoint_of_crossing (σ : PlacedPair T D₀ D)
    {third : Fin (D₀.genus + 1 - 1) → Circle → D₀.Surface}
    (htriple : IsTwoHandleTriple D₀.lower third D₀.upper D₀.basepoint 1)
    (htr : ∀ i j s t, D₀.upper i s = third j t →
      ((starRingEnd ℂ) (velocity (D₀.upper i) s) * velocity (third j) t).im ≠ 0)
    {i j : Fin (D₀.genus + 1 - 1)} {s₀ t₀ : Circle} (hst : D₀.upper j t₀ = third i s₀)
    (hone : ∀ s, third i s ∈ range (D₀.upper j) → s = s₀)
    {F : closedBall (0 : ℂ) 1 → X.carrier} (hF : Continuous F) (hFU : range F ⊆ D.upperBody)
    (hFb : ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u →
      F z = surfaceMap σ (third i u)) : ¬Disjoint (range F) (range (K 0)) := by
  intro hFK
  obtain ⟨⟨hS, -, ⟨hb, -⟩, ⟨hg, hgd, -⟩, -⟩, -⟩ := htriple
  have : CompactSpace D₀.Surface := hS.compactSpace
  obtain ⟨u, -, hu0, -, hu⟩ := GenusDetection.exists_dualMaps hg hgd
  let δ : C(Circle, D₀.Surface) :=
    ⟨third i, (hb i).isEmbedding.continuous⟩
  -- the degree along the circle is a sign
  have h1 : Circle.degree ((u j).comp δ) ≠ 0 := by
    rw [hu j δ (((hb i).contMDiff.comp contMDiff_circleExp).of_le (by simp))
      {s₀} (fun _ => t₀) (fun v => ?_) (fun v hv => ?_), Finset.sum_singleton]
    · exact Units.ne_zero _
    · rw [Finset.mem_singleton]
      exact ⟨hone v, fun hv => ⟨t₀, hv ▸ hst⟩⟩
    · obtain rfl := Finset.mem_singleton.1 hv
      exact ⟨hst, htr _ _ _ _ hst⟩
  -- and zero, as the map extends over the disc
  obtain ⟨V, hV⟩ := exists_extension D₀ (u j) (fun _ => rfl) (hu0 j)
  obtain ⟨E, hE, -, hEU⟩ := exists_dualTube σ
  refine h1 ?_
  have hFE : Continuous fun z => E.toBase.symm (F z) := continuous_iff_continuousAt.2 fun z => by
    have hz : E.toBase.symm (F z) ∉ range (E.knot 0) := by
      rw [← E.toBase_mem_core_iff, Equiv.apply_symm_apply]
      exact disjoint_left.1 hFK (mem_range_self z)
    exact (DualTube.contMDiffAt_symm_of_isLocalDiffeomorphAt
      (E.isLocalDiffeomorphAt_toBase hz)).continuousAt.comp hF.continuousAt
  let G : C(closedBall (0 : ℂ) 1, Circle) :=
    ⟨fun z => V ⟨E.toBase.symm (F z), (hEU _).2 (by
      rw [Equiv.apply_symm_apply]; exact hFU (mem_range_self z))⟩,
      V.continuous.comp (hFE.subtype_mk _)⟩
  let r : C(Circle, closedBall (0 : ℂ) 1) :=
    ⟨fun v => ⟨v, mem_closedBall_zero_iff.2 (Circle.norm_coe v).le⟩,
      continuous_subtype_val.subtype_mk _⟩
  have hG : (u j).comp δ = G.comp r := ContinuousMap.ext fun v => by
    refine (hV _ _ ?_).symm
    show E.toBase.symm (F (r v)) = _
    rw [Equiv.symm_apply_eq, hE, hFb (r v) v rfl]
    rfl
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  rw [hG, ← Bruschlinsky.isNull_iff_degree_eq_zero]
  exact (Bruschlinsky.isNull_of_contractibleSpace G).comp r

/-- The circles can be numbered, when one of them bounds a disc that meets the knot once and the
others bound discs off the knot. -/
theorem exists_isCoreSystem (σ : PlacedPair T D₀ D)
    {third : Fin (D₀.genus + 1 - 1) → Circle → D₀.Surface}
    (htriple : IsTwoHandleTriple D₀.lower third D₀.upper D₀.basepoint 1)
    (htr : ∀ i j s t, D₀.upper i s = third j t →
      ((starRingEnd ℂ) (velocity (D₀.upper i) s) * velocity (third j) t).im ≠ 0)
    (hthird : (range fun i => range (σ.surface ∘ third i)) = range (range ∘ D.upper))
    {F : Fin (D₀.genus + 1 - 1) → closedBall (0 : ℂ) 1 → X.carrier}
    (hF : ∀ i, IsEmbedding (F i) ∧ range (F i) ⊆ D.upperBody ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F i z = surfaceMap σ (third i u))
    {i₀ : Fin (D₀.genus + 1 - 1)} (hoff : ∀ i, i ≠ i₀ → Disjoint (range (F i)) (range (K 0)))
    (hone : (range (F i₀) ∩ range (K 0)).ncard = 1) :
    ∃ (n : ℕ) (b g : Fin (n + 1) → C(Circle, D₀.Surface)), IsCoreSystem σ b g ∧
      ∃ q : Fin (n + 1) ≃ Fin (D₀.genus + 1 - 1), ∀ i, range (b i) = range (third (q i)) := by
  obtain ⟨⟨-, -, ⟨hb, hbd, hbc, -⟩, ⟨hg, hgd, hgc, -⟩, -, -, hcross, -⟩,
    τ, L, hL, hdis, hsingle, -⟩ := id htriple
  have hFb (i) (z : closedBall (0 : ℂ) 1) (u : Circle) (hz : (z : ℂ) = u) :
      F i z = surfaceMap σ (third i u) := (hF i).2.2 z u hz
  obtain ⟨l, rfl⟩ := Finset.card_eq_one.1 hL
  obtain ⟨p, hp⟩ := ncard_eq_one.1 (hsingle l (Finset.mem_singleton_self l))
  obtain ⟨⟨s₀, hs₀⟩, t₀, ht₀⟩ : p ∈ range (third l) ∩ range (D₀.upper (τ l)) := hp ▸ rfl
  have hmeet : ∀ s t, third l s = D₀.upper (τ l) t ↔ s = s₀ ∧ t = t₀ := fun s t => by
    refine ⟨fun hst => ?_, fun hst => by rw [hst.1, hst.2, hs₀, ht₀]⟩
    have hsp : third l s = p := by
      have : third l s ∈ ({p} : Set D₀.Surface) := hp ▸ ⟨mem_range_self s, t, hst.symm⟩
      exact this
    exact ⟨(hb l).isEmbedding.injective (hsp.trans hs₀.symm),
      (hg (τ l)).isEmbedding.injective (hst.symm.trans (hsp.trans ht₀.symm))⟩
  -- the disc of this circle meets the knot
  obtain rfl : i₀ = l := by
    by_contra hne
    exact not_disjoint_of_crossing σ htriple htr (ht₀.trans hs₀.symm)
      (fun s ⟨t, ht⟩ => ((hmeet s t).1 ht.symm).1) (hF l).1.continuous (hF l).2.1 (hFb l)
      (hoff l (Ne.symm hne))
  -- the knot is off the common surface
  have hsurface (u : Circle) : surfaceMap σ (third i₀ u) ∉ range (K 0) := fun ⟨s, hs⟩ =>
    (σ.tube_subset ((Knot.Tube.mem_closedTube_iff_one T).2
      ⟨(s, 0), by simp, (T.core 0 s).trans hs⟩)).2
      (D.isDiagram.complexStructure.range_eq.le (mem_range_self _)).1
  obtain ⟨p₀, hp₀⟩ := ncard_eq_one.1 hone
  obtain ⟨⟨w, hw⟩, hpK⟩ : p₀ ∈ range (F i₀) ∩ range (K 0) := hp₀ ▸ rfl
  have hw1 : ‖(w : ℂ)‖ < 1 := (mem_closedBall_zero_iff.1 w.2).lt_of_ne fun h1 => by
    obtain ⟨u, hu⟩ : ∃ u : Circle, (w : ℂ) = u := ⟨⟨w, mem_sphere_zero_iff_norm.2 h1⟩, rfl⟩
    exact hsurface u ((hw.symm.trans (hFb i₀ w u hu)) ▸ hpK)
  -- the numbers and the parameters
  obtain ⟨n, hn⟩ : ∃ n, D₀.genus + 1 - 1 = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos i₀.pos).symm⟩
  obtain ⟨q, rfl⟩ : ∃ q : Fin (n + 1) ≃ Fin (D₀.genus + 1 - 1), q 0 = i₀ :=
    ⟨(finCongr hn.symm).trans (Equiv.swap (finCongr hn.symm 0) i₀), by simp⟩
  let turn (s : Circle) : Diffeomorph (𝓡 1) (𝓡 1) Circle Circle ∞ :=
    ⟨Equiv.mulLeft s, contMDiff_mul_left, contMDiff_mul_left⟩
  have hturn (γ : Circle → D₀.Surface) (s : Circle) : range (γ ∘ turn s) = range γ :=
    (turn s).surjective.range_comp γ
  have hvel (γ : Circle → D₀.Surface) (s : Circle) : velocity (γ ∘ turn s) 1 = velocity γ s := by
    show deriv (fun θ : ℝ => chartAt ℂ (γ (s * 1)) (γ (s * (1 * Circle.exp θ)))) 0 = _
    simp only [mul_one, one_mul, velocity]
  have hb' (i) := (hb (q i)).comp_diffeomorph (turn s₀)
  have hg' (i) := (hg (τ (q i))).comp_diffeomorph (turn t₀)
  -- the circles of the diagram of the knot
  have hdisj {S M : Type} {f : S → M} (hf : Injective f) (a b : Circle → S) :
      Disjoint (range (f ∘ a)) (range (f ∘ b)) ↔ Disjoint (range a) (range b) := by
    rw [range_comp, range_comp, disjoint_image_iff hf]
  obtain ⟨r, hr⟩ := Transport.exists_equiv_of_range_eq (f := range ∘ D.upper)
    (Transport.injective_range_of_disjoint fun i j hij =>
      (hdisj D.isDiagram.complexStructure.isEmbedding.injective _ _).1
        (D.isDiagram.isPointed.upper_disjoint hij))
    (Transport.injective_range_of_disjoint fun i j hij =>
      (hdisj σ.surface.injective _ _).2 (hbd hij)) hthird.symm
  refine ⟨n, fun i => ⟨third (q i) ∘ turn s₀, (hb' i).isEmbedding.continuous⟩,
    fun i => ⟨D₀.upper (τ (q i)) ∘ turn t₀, (hg' i).isEmbedding.continuous⟩, ?_, q,
    fun i => hturn _ _⟩
  exact {
    range_fst := ⟨q.trans r, fun i => by
      have h1 : range (σ.surface ∘ third (q i)) = range (D.upper (r (q i))) := hr (q i)
      simp only [ContinuousMap.coe_mk, range_comp (surfaceMap σ), hturn]
      rw [surfaceMap, ← range_comp, comp_assoc, range_comp, h1, ← range_comp]
      rfl⟩
    range_snd := ⟨q.trans τ, fun i => hturn _ _⟩
    smooth := fun i => ⟨hb' i, hg' i⟩
    disjoint := fun i k hik => by
      simp only [ContinuousMap.coe_mk, hturn]
      exact ⟨hbd (q.injective.ne hik), hgd ((q.trans τ).injective.ne hik),
        hdis _ _ ((q.trans τ).injective.ne hik.symm)⟩
    connected := by
      simp only [ContinuousMap.coe_mk, hturn]
      rw [q.surjective.iUnion_comp fun i => range (third i),
        q.surjective.iUnion_comp fun i => range (D₀.upper (τ i)),
        τ.surjective.iUnion_comp fun i => range (D₀.upper i)]
      exact ⟨hbc, hgc⟩
    apply_eq_iff := fun s t => (hmeet (s₀ * s) (t₀ * t)).trans (by simp)
    crossing := by
      have := hcross _ _ _ _ ((hmeet s₀ t₀).2 ⟨rfl, rfl⟩)
      simpa only [crossingSign, ContinuousMap.coe_mk, hvel] using this
    exists_disc := by
      obtain ⟨k, hk, hk0, hku⟩ := exists_disc_embedding s₀ hw1
      refine ⟨F (q 0) ∘ k, (hF _).1.comp hk, (range_comp_subset_range _ _).trans (hF _).2.1,
        fun z => ?_, fun z u hz => hFb _ _ _ (hku z u hz)⟩
      rw [← hk0]
      refine ⟨fun hz => ?_, fun hz => ?_⟩
      · have : F (q 0) (k z) ∈ ({p₀} : Set X.carrier) := hp₀ ▸ ⟨mem_range_self _, hz⟩
        exact congrArg Subtype.val ((hF _).1.injective (this.trans hw.symm))
      · rwa [comp_apply, show k z = w from Subtype.ext hz, hw]
    exists_disc_off := fun i => by
      obtain ⟨k, hk, -, hku⟩ := exists_disc_embedding s₀ (z₀ := 0) (by simp)
      refine ⟨F (q i.succ) ∘ k, (hF _).1.continuous.comp hk.continuous, ?_,
        fun z u hz => hFb _ _ _ (hku z u hz)⟩
      exact (range_comp_subset_range _ _).trans (subset_sdiff.2
        ⟨(hF _).2.1, hoff _ (q.injective.ne (Fin.succ_ne_zero i))⟩) }

/-- **Discs show the dual core**: if the circles `third` of the diagram of the knot's manifold bound
discs of which one meets the knot, in one point, then the knot is the core dual to that circle. -/
theorem isDualCore_of_discs (σ : PlacedPair T D₀ D)
    {third : Fin (D₀.genus + 1 - 1) → Circle → D₀.Surface}
    (htriple : IsTwoHandleTriple D₀.lower third D₀.upper D₀.basepoint 1)
    (htr : ∀ i j s t, D₀.upper i s = third j t →
      ((starRingEnd ℂ) (velocity (D₀.upper i) s) * velocity (third j) t).im ≠ 0)
    (hthird : (range fun i => range (σ.surface ∘ third i)) = range (range ∘ D.upper))
    {F : Fin (D₀.genus + 1 - 1) → closedBall (0 : ℂ) 1 → X.carrier}
    (hF : ∀ i, IsEmbedding (F i) ∧ range (F i) ⊆ D.upperBody ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F i z = surfaceMap σ (third i u))
    {i₀ : Fin (D₀.genus + 1 - 1)} (hoff : ∀ i, i ≠ i₀ → Disjoint (range (F i)) (range (K 0)))
    (hone : (range (F i₀) ∩ range (K 0)).ncard = 1) :
    TurnedTwoHandleTriple.IsDualCore D.upperBody (fun i => surfaceMap σ ∘ third i)
      (range (K 0)) := by
  obtain ⟨n, b, g, hs, f, hf⟩ := exists_isCoreSystem σ htriple htr hthird hF hoff hone
  obtain ⟨E, V, hE, hdis, hV, hVr, hVT, hVb, hVg⟩ := hs.exists_solidTorus
  have hι := isEmbedding_surfaceMap (σ := σ)
  have hsp := D.isDiagram.isPointed.isHeegaardSplitting
  have hfr : range (surfaceMap σ) = frontier D.upperBody := by
    rw [range_surfaceMap, hsp.isClosed_snd.frontier_eq, MOV.interior_fst_eq hsp.symm, sdiff_compl,
      inter_comm]
  have hf' (i) : range (surfaceMap σ ∘ b i) = range (surfaceMap σ ∘ third (f i)) := by
    rw [range_comp, hf, ← range_comp]
  have hne (i) (hi : i ≠ f 0) : ∃ m : Fin n, i = f m.succ := by
    obtain ⟨k, rfl⟩ := f.surjective i
    obtain ⟨m, rfl⟩ := Fin.exists_succ_eq.2 fun h => hi (congrArg f h)
    exact ⟨m, rfl⟩
  let E' (i : Fin (D₀.genus + 1 - 1)) : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → X.carrier :=
    Fin.cases (fun _ => T 0 0) E (f.symm i)
  have hE' (m : Fin n) : E' (f m.succ) = E m := by
    simp only [E', Equiv.symm_apply_apply, Fin.cases_succ]
  refine isDualCore_of_solidTorus (i₀ := f 0) (E := E') (V := V) (γ := surfaceMap σ ∘ g 0)
    (fun i => hι.comp (htriple.1.2.2.1.1 i).isEmbedding)
    ((range_comp_subset_range (g 0) _).trans hfr.subset) (fun i hi => ?_) hV ?_ ?_
    (hVb.trans (hf' 0)) hVg ?_
  · obtain ⟨m, rfl⟩ := hne i hi
    rw [hE']
    exact ⟨(hE m).1, (hE m).2.1.trans sdiff_subset, (hE m).2.2.2.trans (hf' _)⟩
  · rw [hVr]
    congr 1
    ext y
    simp only [mem_iUnion]
    constructor
    · rintro ⟨m, hm⟩
      exact ⟨f m.succ, f.injective.ne (Fin.succ_ne_zero m), (hE' m).symm ▸ hm⟩
    · rintro ⟨i, hi, hm⟩
      obtain ⟨m, rfl⟩ := hne i hi
      exact ⟨m, hE' m ▸ hm⟩
  · ext y
    constructor
    · rintro ⟨⟨u, w⟩, hw, rfl⟩
      obtain ⟨t, rfl⟩ := Circle.exp_surjective u
      have hw : (w : ℂ) = 0 := hw
      exact ⟨t, by rw [hVT t w (by simp [hw]), hw, mul_zero, T.core]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨(Circle.exp t, ⟨0, by simp⟩), rfl, by rw [hVT _ _ (by simp), mul_zero, T.core]⟩
  · -- the circles cross where the meridian and the parallel do
    obtain ⟨c, hc, hc0, hcz⟩ := hs.exists_isCrossingChart
    have hone : b 0 1 = g 0 1 := (hs.apply_eq_iff 1 1).2 ⟨rfl, rfl⟩
    obtain ⟨s, hs'⟩ := hVb.subset (mem_image_of_mem V (show (1, ⟨1, by simp⟩) ∈
      {w : Circle × closedBall (0 : ℂ) 1 | w.1 = 1 ∧ ‖(w.2 : ℂ)‖ = 1} from ⟨rfl, norm_one⟩))
    obtain ⟨t, ht⟩ := hVg.subset (mem_image_of_mem V
      (show (1, ⟨1, by simp⟩) ∈ {w : Circle × closedBall (0 : ℂ) 1 | (w.2 : ℂ) = 1} from rfl))
    obtain ⟨rfl, rfl⟩ := (hs.apply_eq_iff s t).1 (hι.injective (hs'.trans ht.symm))
    let k : D₀.Surface ≃ₜ frontier D.upperBody := hι.toHomeomorph.trans (.setCongr hfr)
    refine ⟨(k.symm.trans (Homeomorph.Set.univ _).symm).transOpenPartialHomeomorph c, hc, ?_,
      fun z hz => ?_⟩
    · exact (congrArg (surfaceMap σ) hc0).trans hs'
    · have hmem {γ : Circle → D₀.Surface} (x : D₀.Surface) :
          surfaceMap σ x ∈ range (surfaceMap σ ∘ γ) ↔ x ∈ range γ :=
        ⟨fun ⟨u, hu⟩ => ⟨u, hι.injective hu⟩, fun ⟨u, hu⟩ => ⟨u, congrArg (surfaceMap σ) hu⟩⟩
      exact ⟨(hmem _).trans ((hf 0) ▸ (hcz z hz).1), (hmem _).trans (hcz z hz).2⟩

end FurtherProofs.ContactClass.DualCore.Placed

end
