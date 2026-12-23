/-
In a manifold with a balanced diagram every component and every boundary component is met.
-/
import Canon.Lemmas.FurtherTheory.SuturedDiagram.ClosedEnds
import Canon.Lemmas.Manifold.HalfSpaceLocalInverse
import Canon.Lemmas.Sutured.Slides.LowerKilled

/-!
# Components of a manifold with a balanced diagram

No component of a manifold with a balanced diagram is closed, since the height would have its
least and its greatest value there at zeros of index two and of index one, which lie above and
below the surface.  Every boundary component meets the annuli: otherwise it would be a closed
component of `R₋` or of `R₊`, and a component of the surface without the lower or without the upper
circles would not reach the boundary.

## Main results

* `FurtherTheory.SuturedDiagram.connectedComponent_inter_boundary_nonempty`
* `FurtherTheory.SuturedDiagram.connectedComponentIn_inter_annuli_nonempty`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace FurtherTheory.SuturedDiagram

open Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- No component of a manifold with a balanced diagram is closed. -/
theorem connectedComponent_inter_boundary_nonempty (D : BalancedDiagram γ) (x : M) :
    (connectedComponent x ∩ (𝓡∂ 3).boundary M).Nonempty := by
  by_contra hno
  have hgl := D.isGradientLike
  have hgc := hgl.2.1.continuous
  have hint : ∀ q ∈ connectedComponent x, q ∈ (𝓡∂ 3).interior M := fun q hq => by
    rw [← ModelWithCorners.compl_boundary]
    exact fun hb => hno ⟨q, hq, hb⟩
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) M
  have hC : IsCompact (connectedComponent x) := isClosed_connectedComponent.isCompact
  have hCo : IsOpen (connectedComponent x) := isOpen_connectedComponent
  have hzero : ∀ q ∈ connectedComponent x, IsLocalExtr D.height q →
      q ∈ range D.lowerZero ∪ range D.upperZero := fun q hq hext => by
    refine (hgl.2.2.2.1 q).1 (by_contra fun h0 => ?_)
    have hpos := D.height_deriv_pos (hint q hq) h0
    rw [Manifold.HalfSpace.mfderiv_eq_zero_of_isLocalExtr (hint q hq)
      (hgl.2.1.mdifferentiableAt (by simp)) hext] at hpos
    exact lt_irrefl (0 : ℝ) hpos
  obtain ⟨m, hm, hmin⟩ := hC.exists_isMinOn ⟨x, mem_connectedComponent⟩ hgc.continuousOn
  obtain ⟨n, hn, hmax⟩ := hC.exists_isMaxOn ⟨x, mem_connectedComponent⟩ hgc.continuousOn
  have hm' : IsLocalMin D.height m := hmin.isLocalMin (hCo.mem_nhds hm)
  have hn' : IsLocalMax D.height n := hmax.isLocalMax (hCo.mem_nhds hn)
  rcases hzero m hm hm'.isExtr with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · obtain ⟨q, hq, hq'⟩ := ((D.frequently_height_lt_lowerZero i).and_eventually hm').exists
    exact hq.not_ge hq'
  rcases hzero n hn hn'.isExtr with ⟨i, rfl⟩ | ⟨j', rfl⟩
  · exact lt_asymm (hgl.2.2.2.2.1 i).2 ((hgl.2.2.2.2.2.1 j).2.trans_le (hmax hm))
  · obtain ⟨q, hq, hq'⟩ := ((D.frequently_lt_height_upperZero j').and_eventually hn').exists
    exact (neg_lt_neg_iff.1 hq).not_ge hq'

/-- A boundary point whose component misses the annuli lies in a part of the boundary that is
closed, open in the boundary and inside `R₋` or inside `R₊`. -/
theorem exists_closed_side (hT : γ.tori = ∅) {x : M} (hx : x ∈ (𝓡∂ 3).boundary M)
    (hno : ¬ (connectedComponentIn ((𝓡∂ 3).boundary M) x ∩ γ.annuli).Nonempty) :
    ∃ K : Set M, IsClosed K ∧ IsClosed ((𝓡∂ 3).boundary M \ K) ∧ K.Nonempty ∧
      (K ⊆ γ.rMinus ∨ K ⊆ γ.rPlus) := by
  set B := (𝓡∂ 3).boundary M
  have hB : IsClosed B := Brouwer.isClosed_manifoldBoundary (𝓡∂ 3)
  have : CompactSpace B := isCompact_iff_compactSpace.1 hB.isCompact
  have hA : IsClosed γ.annuli := isClosed_iUnion_of_finite fun i =>
    ((isCompact_univ.prod isCompact_Icc).of_isClosed_subset
      (isClosed_Icc.preimage continuous_snd) fun p hp => ⟨mem_univ _, hp⟩).image
      (γ.collar i).contMDiff.continuous |>.isClosed
  set E : Set B := Subtype.val ⁻¹' γ.annuli
  have hE : IsCompact E := (hA.preimage continuous_subtype_val).isCompact
  have hdis : E ∩ connectedComponent (⟨x, hx⟩ : B) = ∅ :=
    eq_empty_of_forall_notMem fun y ⟨hyE, hyc⟩ => hno ⟨y, by
      rw [connectedComponentIn_eq_image hx]
      exact mem_image_of_mem _ hyc, hyE⟩
  rw [connectedComponent_eq_iInter_isClopen] at hdis
  have : Nonempty {Q : Set B // IsClopen Q ∧ (⟨x, hx⟩ : B) ∈ Q} :=
    ⟨⟨univ, isClopen_univ, mem_univ _⟩⟩
  obtain ⟨⟨Q, hQ, hxQ⟩, hQE⟩ := hE.elim_directed_family_closed
    (fun Q : {Q : Set B // IsClopen Q ∧ (⟨x, hx⟩ : B) ∈ Q} => Q.1) (fun Q => Q.2.1.isClosed) hdis
    fun P Q => ⟨⟨P.1 ∩ Q.1, P.2.1.inter Q.2.1, P.2.2, Q.2.2⟩, inter_subset_left,
      inter_subset_right⟩
  have himg : ∀ {R : Set B}, IsClosed R → IsClosed (Subtype.val '' R) := fun hR =>
    hB.isClosedEmbedding_subtypeVal.isClosedMap _ hR
  -- the part lies on the two sides
  have hside : Subtype.val '' Q ⊆ γ.rMinus ∪ γ.rPlus := by
    rintro _ ⟨y, hy, rfl⟩
    have hyb := γ.boundary_eq.subset y.2
    rw [hT, union_empty] at hyb
    rcases hyb with (h | h) | h
    · exact Or.inr h
    · exact Or.inl h
    · obtain ⟨i, p, hp, he⟩ := mem_iUnion.1 h
      exact (hQE.subset ⟨mem_iUnion.2 ⟨i, p, Ioo_subset_Icc_self hp, he⟩, hy⟩).elim
  have key : ∀ R R' : Set M, IsClosed R → IsClosed R' → Disjoint R R' →
      Subtype.val '' Q ⊆ R ∪ R' → IsClosed (Subtype.val '' Q ∩ R) ∧
        IsClosed (B \ (Subtype.val '' Q ∩ R)) := fun R R' hR hR' hd hsub => by
    refine ⟨(himg hQ.isClosed).inter hR, ?_⟩
    rw [show B \ (Subtype.val '' Q ∩ R) = Subtype.val '' Qᶜ ∪ (Subtype.val '' Q ∩ R') from ?_]
    · exact (himg hQ.compl.isClosed).union ((himg hQ.isClosed).inter hR')
    ext y
    constructor
    · rintro ⟨hyB, hy⟩
      by_cases hyQ : (⟨y, hyB⟩ : B) ∈ Q
      · have hyQ' : y ∈ Subtype.val '' Q := ⟨⟨y, hyB⟩, hyQ, rfl⟩
        exact Or.inr ⟨hyQ', (hsub hyQ').resolve_left fun h => hy ⟨hyQ', h⟩⟩
      · exact Or.inl ⟨⟨y, hyB⟩, hyQ, rfl⟩
    · rintro (⟨y, hy, rfl⟩ | ⟨⟨y, hy, rfl⟩, hyR⟩)
      · exact ⟨y.2, fun ⟨⟨z, hz, he⟩, _⟩ => hy (Subtype.ext he ▸ hz)⟩
      · exact ⟨y.2, fun h => disjoint_left.1 hd h.2 hyR⟩
  have hxQ' : x ∈ Subtype.val '' Q := ⟨⟨x, hx⟩, hxQ, rfl⟩
  rcases hside hxQ' with hxR | hxR
  · obtain ⟨h1, h2⟩ := key γ.rMinus γ.rPlus γ.isClosed_rMinus γ.isClosed_rPlus
      γ.disjoint_rPlus_rMinus.symm hside
    exact ⟨_, h1, h2, ⟨x, hxQ', hxR⟩, Or.inl inter_subset_right⟩
  · obtain ⟨h1, h2⟩ := key γ.rPlus γ.rMinus γ.isClosed_rPlus γ.isClosed_rMinus
      γ.disjoint_rPlus_rMinus (union_comm _ _ ▸ hside)
    exact ⟨_, h1, h2, ⟨x, hxQ', hxR⟩, Or.inr inter_subset_right⟩

/-- Every component of the boundary of a manifold with a balanced diagram meets the annuli. -/
theorem connectedComponentIn_inter_annuli_nonempty (D : BalancedDiagram γ) {x : M}
    (hx : x ∈ (𝓡∂ 3).boundary M) :
    (connectedComponentIn ((𝓡∂ 3).boundary M) x ∩ γ.annuli).Nonempty := by
  by_contra hno
  obtain ⟨K, hK, hK', hne, hside⟩ := exists_closed_side D.tori_eq_empty hx hno
  obtain ⟨v, Θ, s, hs0, hs1, hvw, hzs, Hl, Hu⟩ := D.exists_isSideFlow
  obtain ⟨-, hf, -, hzero, hlz, huz, ⟨-, hm, hp, -⟩, -, -⟩ := D.isGradientLike
  have hband : IsOpen {q | |D.height q| < s} := isOpen_lt hf.continuous.abs continuous_const
  rcases hside with hside | hside
  · obtain ⟨p, hp, hd⟩ := exists_region_of_bottom Hl (fun i => by
      have h0 := (hzero _).2 (Or.inl (mem_range_self i))
      obtain ⟨Φ, hΦ, -⟩ := (hlz i).1.exists_isSaddleChart (v := v) hband (hzs _ h0)
        fun q hq => hvw q (le_of_lt hq)
      exact ⟨(hvw _ (hzs _ h0).le).trans h0, 0, Φ, hΦ⟩) hK hK' hne fun q hq => hm q (hside hq)
    obtain ⟨q, hq, hqb⟩ := D.lower_reaches p hp
    exact disjoint_left.1 hd hq hqb
  · obtain ⟨p, hp, hd⟩ := exists_region_of_bottom Hu (fun j => by
      have h0 := (hzero _).2 (Or.inr (mem_range_self j))
      obtain ⟨Φ, hΦ, -⟩ := (huz j).1.exists_isSaddleChart_neg (v := fun q => -v q) hband
        (hzs _ h0) fun q hq => congrArg Neg.neg (hvw q (le_of_lt hq))
      exact ⟨neg_eq_zero.2 ((hvw _ (hzs _ h0).le).trans h0), 2, Φ, hΦ⟩) hK hK' hne
        fun q hq => by rw [hp q (hside hq)]
    obtain ⟨q, hq, hqb⟩ := D.upper_reaches p hp
    exact disjoint_left.1 hd hq hqb

end FurtherTheory.SuturedDiagram

end
