/-
The upper body of a turned two-handle triple in the exterior of the knot.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Weak
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.MOV.AdmissibleIsotopy
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.Exterior
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.PieceManifold
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.Proofs.Joined
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.TubeRetraction

/-!
# The upper body in the exterior of the knot

In the exterior of the knot of a turned two-handle triple the upper body is a weak compression body
between the common surface and the torus of the knot.  Its loops are the circle dual to the knot,
which is joined to the meridian, and the framing circle, which is joined to the parallel.

## Main results

* `FurtherProofs.ContactClass.DualCore.IsCoreSystem.exists_isWeakCompressionBody`: this.
-/

open scoped Manifold ContDiff Real
open Set Metric Topology Function HeegaardFloer FloerAnalysis
  BorderedFloer FloerTheory.BorderedUniqueness

noncomputable section

namespace FurtherProofs.ContactClass.DualCore

/-- With the first curve reversed if need be, an annulus ends at the second curve. -/
theorem IsJoined.exists_homeomorph {Y : Type*} [TopologicalSpace Y] {γ : Circle → Y} {l : ℝ → Y}
    {d : unitInterval → Y} (h : IsJoined γ l d) :
    ∃ (ε : Circle ≃ₜ Circle) (G : C(Circle × unitInterval, Y)), ε 1 = 1 ∧
      (∀ u, G (u, 0) = γ (ε u)) ∧ (∀ t, G (1, t) = d t) ∧
      ∀ t : ℝ, G (Circle.exp (2 * π * t), 1) = l t := by
  obtain ⟨G, h0, hd, h1 | h1⟩ := h
  · exact ⟨.refl _, G, rfl, h0, hd, h1⟩
  · refine ⟨.inv Circle, G.comp ⟨fun p => (p.1⁻¹, p.2), by fun_prop⟩, inv_one, fun u => h0 _,
      fun t => by simp [hd], fun t => ?_⟩
    simpa [← Circle.exp_neg] using h1 (-t)

/-- The loops of a retract come from a subspace if those of the whole space do. -/
theorem surjective_map_of_retraction {A B Y : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Y] {p : C(A, B)} {k : C(B, Y)} {r : C(Y, B)} (hr : r.comp k = .id B) {x : A}
    (h : Surjective (FundamentalGroup.map (k.comp p) x)) :
    Surjective (FundamentalGroup.map p x) := by
  have key : ∀ q : C(A, B), q = p → Surjective (FundamentalGroup.map q x) →
      Surjective (FundamentalGroup.map p x) := by
    rintro _ rfl h
    exact h
  refine key (r.comp (k.comp p)) (by rw [← ContinuousMap.comp_assoc, hr, ContinuousMap.id_comp])
    fun z => ?_
  obtain ⟨w, rfl⟩ := FundamentalGroup.map_surjective_of_comp_eq_id r k hr (p x) z
  obtain ⟨v, rfl⟩ := h w
  exact ⟨v, FundamentalGroup.map_comp_apply _ _ _ _⟩

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀}
  {T : Knot.Tube K} {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle T c}
  {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}
  {σ : TurnedTwoHandleTriple h D₀ J₀ D J} {n : ℕ} {b g : Fin (n + 1) → C(Circle, D₀.Surface)}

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

/-- The boundary of the exterior is the torus of the tube. -/
theorem mem_range_iff_of_tubeTorus {φ : ℝ × ℝ → ↥T.exterior}
    (hφT : ∀ x, (φ x : X.carrier) = tubeTorus T x) {y : ↥T.exterior} :
    y ∈ range φ ↔ (y : X.carrier) ∈ T.boundaryTorus 0 := by
  rw [← range_tubeTorus]
  exact exists_congr fun x => Subtype.ext_iff.trans (by rw [hφT])

/-- The part of a piece outside the tube as a piece of the exterior. -/
def exteriorPiece (T : Knot.Tube K) (U : Set X.carrier) :
    ↥(U \ T.openTube) ≃ₜ ↥(Subtype.val ⁻¹' U : Set ↥T.exterior) where
  toFun y := ⟨⟨y, y.2.2⟩, y.2.1⟩
  invFun y := ⟨y.1, y.2, y.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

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
  have hTU := σ.surfaceEquiv.2.2.1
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

end FurtherProofs.ContactClass.DualCore

end
