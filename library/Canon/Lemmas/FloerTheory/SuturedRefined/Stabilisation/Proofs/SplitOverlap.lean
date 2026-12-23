/-
Split data whose map is the identity of the manifold.
-/
import Canon.Lemmas.FloerApplications.Sutured.Split.SplitData

/-!
# Split data along the overlap

`FarFloer.Sutured.exists_isSplitStabilisation_of_overlap` gives split data of an outer
stabilisation without saying how its map sits in the manifold.  The overlap off the closure of
the new piece, with the same piece, is split data too: that closure is outer off the new circles,
so it misses everything that has to lie in the core.  Its map is the identity of the manifold,
which carries crossings to the same points.

## Main results

* `FarFloer.Sutured.exists_isSplitStabilisation_inclusion_eq`: the data.
-/

open scoped Manifold ContDiff Topology
open Set Sutured Sutured.BalancedDiagram
open Manifold3 (circleSet)

noncomputable section

namespace FarFloer.Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D D' : BalancedDiagram γ}

/-- **Split data along the inclusions.**  A stabilisation whose disc is outer, with a biholomorphic
overlap outside the ball and a coordinate with the new circles as axes, is split along a map that
does not move the points in the manifold, with a relatively compact piece. -/
theorem exists_isSplitStabilisation_inclusion_eq {h : D'.size = D.size + 1} {B : Set M}
    (hB : BalancedDiagram.IsInteriorBall B)
    (hd : BalancedDiagram.IsDiscReplacement (range D.inclusion) (range D'.inclusion) B)
    (hP : D.inclusion ⁻¹' B ⊆ D.outerRegions) {a b : Fin (D.size + 1) ≃ Fin (D.size + 1)}
    (hold : ∀ i : Fin D.size, Disjoint (range (D.lowerInM i)) B ∧
      Disjoint (range (D.upperInM i)) B ∧
      range (D'.lowerInM (Fin.cast h.symm (a i.castSucc))) = range (D.lowerInM i) ∧
      range (D'.upperInM (Fin.cast h.symm (b i.castSucc))) = range (D.upperInM i))
    (hnew : BalancedDiagram.MeetOnceInside B
      (range (D'.lowerInM (Fin.cast h.symm (a (Fin.last _)))))
      (range (D'.upperInM (Fin.cast h.symm (b (Fin.last _))))))
    {j : OpenPartialHomeomorph D.Surface D'.Surface} (hjs : j.source = D.inclusion ⁻¹' Bᶜ)
    (hjt : j.target = D'.inclusion ⁻¹' Bᶜ)
    (hjι : ∀ x ∈ j.source, D'.inclusion (j x) = D.inclusion x)
    (hj : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω j j.source)
    (hj' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω j.symm j.target)
    {c : D'.Surface} {φ : OpenPartialHomeomorph D'.Surface ℂ}
    (hφ : FloerAnalysis.Stab.IsCrossingCoord φ univ
      (range (D'.lower (Fin.cast h.symm (a (Fin.last _)))))
      (range (D'.upper (Fin.cast h.symm (b (Fin.last _))))) c) :
    ∃ (e : OpenPartialHomeomorph D.Surface D'.Surface) (W : Set D'.Surface)
      (σ τ : Option (Fin D.size) ≃ Fin D'.size),
      (∀ x ∈ e.source, D'.inclusion (e x) = D.inclusion x) ∧
      IsSplitStabilisation D D' e W σ τ c ∧ IsCompact (closure W) := by
  classical
  obtain ⟨e₀, W, σ₀, τ₀, hsp, hW⟩ :=
    exists_isSplitStabilisation_of_overlap (h := h) hB hd hP hold hnew hjs hjt hjι hj hj' hφ
  have hBc : IsClosed B := hB.isClosed
  have hBi : B ⊆ (𝓡∂ 3).interior M := fun z hz => by
    obtain ⟨Φ, c', r, -, hsub, rfl⟩ := hB.exists_flat
    obtain ⟨u, hu, rfl⟩ := hz
    exact Manifold.isInteriorPoint_of_mem_flat_source (Φ.map_target' (hsub hu))
  obtain ⟨-, -, hPp, hPsep⟩ := D.exists_disc_of_replacement hd.1
  have : T2Space D.Surface := D.t2Space_surface
  have : T2Space D'.Surface := D'.t2Space_surface
  have : LocallyCompactSpace D.Surface := ChartedSpace.locallyCompactSpace ℂ D.Surface
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have : LocallyConnectedSpace D'.Surface := ChartedSpace.locallyConnectedSpace ℂ D'.Surface
  -- the circles
  set σ : Option (Fin D.size) ≃ Fin D'.size :=
    finSuccEquivLast.symm.trans (a.trans (finCongr h.symm))
  set τ : Option (Fin D.size) ≃ Fin D'.size :=
    finSuccEquivLast.symm.trans (b.trans (finCongr h.symm))
  have hσn : σ none = Fin.cast h.symm (a (Fin.last _)) := by simp [σ]
  have hτn : τ none = Fin.cast h.symm (b (Fin.last _)) := by simp [τ]
  obtain ⟨hl, hln, hlA⟩ := image_circles_overlap hjs hjι (c := D.lower) (c' := D'.lower) σ
    (fun i => ⟨(hold i).1, by simp [σ]; exact (hold i).2.2.1⟩) (by rw [hσn]; exact hnew.1)
  obtain ⟨hu, hun, huA⟩ := image_circles_overlap hjs hjι (c := D.upper) (c' := D'.upper) τ
    (fun i => ⟨(hold i).2.1, by simp [τ]; exact (hold i).2.2.2⟩) (by rw [hτn]; exact hnew.2.1)
  have hcmem := hsp.inter_eq.symm.subset rfl
  have hσ : σ₀ none = σ none := hσn ▸ not_not.1 fun hne =>
    disjoint_left.1 (D'.lower_pairwise_disjoint hne) hcmem.1
      ((hφ.mem_left_iff c hφ.mem_source).2 (by simp [hφ.apply_self]))
  have hτ : τ₀ none = τ none := hτn ▸ not_not.1 fun hne =>
    disjoint_left.1 (D'.upper_pairwise_disjoint hne) hcmem.2
      ((hφ.mem_right_iff c hφ.mem_source).2 (by simp [hφ.apply_self]))
  set N := range (D'.lower (σ none)) ∪ range (D'.upper (τ none))
  have hNB : N ⊆ D'.inclusion ⁻¹' B :=
    union_subset (hln.trans (preimage_mono interior_subset))
      (hun.trans (preimage_mono interior_subset))
  set A := circleSet D.lower ∪ circleSet D.upper
  have hAs : A ⊆ j.source := union_subset (iUnion_subset fun i => (hl i).1)
    (iUnion_subset fun i => (hu i).1)
  have hAc : IsClosed A := (isClosed_iUnion_of_finite fun i =>
    (isCompact_range (D.isCurveFamily_lower.continuous i)).isClosed).union
      (isClosed_iUnion_of_finite fun i =>
        (isCompact_range (D.isCurveFamily_upper.continuous i)).isClosed)
  set A' := circleSet D'.lower ∪ circleSet D'.upper
  have hA'c : IsClosed A' := (isClosed_iUnion_of_finite fun i =>
    (isCompact_range (D'.isCurveFamily_lower.continuous i)).isClosed).union
      (isClosed_iUnion_of_finite fun i =>
        (isCompact_range (D'.isCurveFamily_upper.continuous i)).isClosed)
  have hWA : ∀ p ∈ W, p ∈ A' → p ∈ N := by
    rintro p hp (hpl | hpu)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hpl
      obtain ⟨_ | i, rfl⟩ := σ₀.surjective k
      · exact Or.inl (hσ ▸ hk)
      · obtain ⟨y, hy, rfl⟩ := (hsp.lower_old i).2.symm.subset hk
        exact absurd hp (disjoint_left.1 hsp.disjoint (e₀.map_source ((hsp.lower_old i).1 hy)))
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hpu
      obtain ⟨_ | i, rfl⟩ := τ₀.surjective k
      · exact Or.inr (hτ ▸ hk)
      · obtain ⟨y, hy, rfl⟩ := (hsp.upper_old i).2.symm.subset hk
        exact absurd hp (disjoint_left.1 hsp.disjoint (e₀.map_source ((hsp.upper_old i).1 hy)))
  -- points of one component are outer together
  have hcomp : ∀ p ∉ A', ∀ w ∈ connectedComponentIn A'ᶜ p, w ∈ D'.outerRegions →
      p ∈ D'.outerRegions := fun p hp w hw hwo =>
    ⟨hp, connectedComponentIn_eq hw ▸ hwo.2⟩
  -- the closure of the piece is outer off the new circles
  have hedge : ∀ p ∈ closure W, p ∉ W → p ∈ D'.outerRegions := fun p hp hpW =>
    hsp.outer_of_notMem p fun hm => hm.elim (fun ht =>
      disjoint_left.1 (hsp.disjoint.closure_right e₀.open_target) ht hp) hpW
  have hWouter : ∀ p ∈ closure W, p ∉ N → p ∈ D'.outerRegions := fun p hp hpN => by
    by_cases hpW : p ∈ W
    · obtain ⟨r, hr, hrW⟩ : ∃ r ∈ closure (W \ N), r ∉ W := by
        by_contra hall
        push Not at hall
        refine hsp.not_subset_compact _ hall
          (hW.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)) ?_
        rw [hσ, hτ]
        exact subset_closure
      obtain ⟨w, hwo, hw⟩ := mem_closure_iff.1 hr _ D'.isOpen_outerRegions
        (hedge r (closure_mono sdiff_subset hr) hrW)
      refine hcomp p (fun hpA => hpN (hWA p hpW hpA)) w ?_ hwo
      refine IsPreconnected.subset_connectedComponentIn (s := W \ N) ?_ ⟨hpW, hpN⟩
        (fun z hz hzA => hz.2 (hWA z hz.1 hzA)) hw
      show IsPreconnected (W \ N)
      have := hsp.isPreconnected
      rwa [hσ, hτ] at this
    · exact hedge p hp hpW
  -- outer points correspond on the overlap
  have hsep : ∀ x ∉ A, IsPreconnected (connectedComponentIn Aᶜ x ∩ j.source) := fun x _ => by
    rw [hjs]
    by_cases hmeet : (D.inclusion ⁻¹' B ∩ connectedComponentIn Aᶜ x).Nonempty
    · obtain ⟨z, hzB, hzx⟩ := hmeet
      refine hPsep _ hAc.isOpen_compl.connectedComponentIn isPreconnected_connectedComponentIn ?_
      rw [connectedComponentIn_eq hzx]
      exact hPp.subset_connectedComponentIn hzB fun y hy => (hP hy).1
    · rw [inter_eq_left.2 (show connectedComponentIn Aᶜ x ⊆ D.inclusion ⁻¹' Bᶜ from
        fun w hw hwB => hmeet ⟨w, hwB, hw⟩)]
      exact isPreconnected_connectedComponentIn
  have houter : ∀ x ∈ j.source, j x ∈ D'.outerRegions ↔ x ∈ D.outerRegions := fun x hx =>
    mem_outerRegions_overlap_iff hBc hBi hjs hjι (fun y hy => or_congr (hlA y hy) (huA y hy))
      hAs hsep
      (fun y hy hyout z hz => by
        rw [hjs]
        exact fun hzB => hyout ⟨hy, connectedComponentIn_eq hz ▸ (hP hzB).2⟩) hx
  -- the overlap off the closure of the piece
  set L := D'.inclusion '' closure W
  have hL : IsClosed L := (hW.image D'.isEmbedding.continuous).isClosed
  have hLi : B ∪ L ⊆ (𝓡∂ 3).interior M := union_subset hBi fun z ⟨w, _, hw⟩ =>
    hw ▸ (D'.range_inclusion.subset (mem_range_self w)).1
  set e := j.restrOpen (D.inclusion ⁻¹' Lᶜ) (hL.isOpen_compl.preimage D.isEmbedding.continuous)
  have hjsymm : ∀ q ∈ j.target, D.inclusion (j.symm q) = D'.inclusion q := fun q hq => by
    rw [← hjι _ (j.map_target hq), j.right_inv hq]
  have hes : ∀ x, x ∈ e.source ↔ x ∈ j.source ∧ j x ∉ closure W := fun x =>
    and_congr_right fun hx => not_congr
      (by rw [← hjι x hx]; exact D'.isEmbedding.injective.mem_set_image)
  have het : ∀ q, q ∈ e.target ↔ q ∈ j.target ∧ q ∉ closure W := fun q => by
    show q ∈ j.target ∧ D.inclusion (j.symm q) ∉ L ↔ _
    refine and_congr_right fun hq => not_congr ?_
    rw [hjsymm q hq]
    exact D'.isEmbedding.injective.mem_set_image
  have hinner : D.outerRegionsᶜ ⊆ e.source := fun x hx => by
    have hxj : x ∈ j.source := by
      rw [hjs]
      exact fun hxB => hx (hP hxB)
    refine (hes x).2 ⟨hxj, fun hcl => hx ((houter x hxj).1 (hWouter _ hcl fun hN => ?_))⟩
    exact hjt.subset (j.map_source hxj) (hNB hN)
  have hAe : A ⊆ e.source := fun x hx => hinner fun ho => ho.1 hx
  obtain ⟨K, hK, hKout, hKs⟩ :=
    exists_compact_between (isCompact_compl_outerRegions D) e.open_source hinner
  have hnσ : range (D'.lower (σ none)) ⊆ W := hσ ▸ hsp.lower_new
  have hnτ : range (D'.upper (τ none)) ⊆ W := hτ ▸ hsp.upper_new
  refine ⟨e, W, σ, τ, fun x hx => hjι x hx.1,
    { contMDiffOn := hj.mono fun z hz => hz.1
      contMDiffOn_symm := hj'.mono fun z hz => hz.1
      disjoint := disjoint_left.2 fun q hq hqW => ((het q).1 hq).2 (subset_closure hqW)
      isOpen := hsp.isOpen
      lower_old := fun k => ⟨fun z hz => hAe (Or.inl (mem_iUnion.2 ⟨k, hz⟩)), (hl k).2⟩
      upper_old := fun k => ⟨fun z hz => hAe (Or.inr (mem_iUnion.2 ⟨k, hz⟩)), (hu k).2⟩
      lower_new := hnσ
      upper_new := hnτ
      inter_eq := by rw [← hσ, ← hτ]; exact hsp.inter_eq
      interior_eq := by rw [← hσ, ← hτ]; exact hsp.interior_eq
      isPreconnected := by rw [← hσ, ← hτ]; exact hsp.isPreconnected
      not_subset_compact := by rw [← hσ, ← hτ]; exact hsp.not_subset_compact
      exists_crossingCoord := by rw [← hσ, ← hτ]; exact hsp.exists_crossingCoord
      exists_core := ⟨K, hK, hKs, fun z hz => hKout fun hout => hout.1 hz,
        compl_subset_comm.1 (hKout.trans interior_subset), fun p hp => ?_⟩
      outer_of_notMem := fun q hq => ?_
      mem_outer_iff := fun p hp => houter p hp.1
      exists_mem_target := fun q hq => ?_ }, hW⟩
  · obtain ⟨z, hz, hzK⟩ := inter_compl_compact_nonempty D hp
      (hK.union (isCompact_preimage_of_subset_interior D (hBc.union hL) hLi))
    exact ⟨z, hz, ⟨hjs.symm ▸ fun hzB => hzK (Or.inr (Or.inl hzB)),
      fun hzL => hzK (Or.inr (Or.inr hzL))⟩, fun h' => hzK (Or.inl h')⟩
  · by_cases hqcl : q ∈ closure W
    · exact hWouter q hqcl fun hN => hq (Or.inr (hN.elim (fun hN => hnσ hN) fun hN => hnτ hN))
    have hqB : D'.inclusion q ∈ B := by_contra fun hqB =>
      hq (Or.inl ((het q).2 ⟨hjt.symm.subset hqB, hqcl⟩))
    have hBA : ∀ p, D'.inclusion p ∈ B → p ∈ A' → p ∈ N := by
      rintro p hp (hpl | hpu)
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hpl
        obtain ⟨_ | i, rfl⟩ := σ.surjective k
        · exact Or.inl hk
        · obtain ⟨y, hy, rfl⟩ := (hl i).2.symm.subset hk
          exact absurd hp (hjt.subset (j.map_source ((hl i).1 hy)))
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hpu
        obtain ⟨_ | i, rfl⟩ := τ.surjective k
        · exact Or.inr hk
        · obtain ⟨y, hy, rfl⟩ := (hu i).2.symm.subset hk
          exact absurd hp (hjt.subset (j.map_source ((hu i).1 hy)))
    have hqA : q ∉ A' := fun hqA =>
      (hBA q hqB hqA).elim (fun hN => hqcl (subset_closure (hnσ hN)))
        fun hN => hqcl (subset_closure (hnτ hN))
    set C := connectedComponentIn A'ᶜ q
    have hCA : C ⊆ A'ᶜ := connectedComponentIn_subset _ _
    have hqC : q ∈ C := mem_connectedComponentIn hqA
    have hCo : IsOpen C := hA'c.isOpen_compl.connectedComponentIn
    -- the component leaves the ball
    obtain ⟨w, hwC, hwt⟩ : (C ∩ j.target).Nonempty := by
      by_contra hCt
      have hclC : closure C ⊆ D'.inclusion ⁻¹' B := closure_minimal
        (fun z hz => by_contra fun hzB => hCt ⟨z, hz, hjt.symm.subset hzB⟩)
        (hBc.preimage D'.isEmbedding.continuous)
      refine not_bounded_of_crossingCoord D' hφ (inter_eq_singleton_of_meetOnceInside D' hnew hφ) C
        hCo ⟨q, hqC⟩
        ((isCompact_preimage_of_subset_interior D' hBc hBi).of_isClosed_subset isClosed_closure
          hclC) ?_ ?_
      · rw [← hσn, ← hτn]
        exact disjoint_left.2 fun z hz hzN => hCA hz (hzN.imp
          (fun hm => mem_iUnion.2 ⟨_, hm⟩) fun hm => mem_iUnion.2 ⟨_, hm⟩)
      · rw [← hσn, ← hτn, hCo.frontier_eq]
        rintro z ⟨hz, hzC⟩
        refine hBA z (hclC hz) (by_contra fun hzA => hzC ?_)
        exact (isPreconnected_connectedComponentIn.subset_closure (subset_insert z C)
          (insert_subset hz subset_closure)).subset_connectedComponentIn
            (mem_insert_of_mem _ hqC) (insert_subset hzA hCA) (mem_insert _ _)
    obtain ⟨v, hvC, hvB, hvcl⟩ : ∃ v ∈ C, D'.inclusion v ∈ B ∧ v ∈ closure j.target := by
      by_contra hall
      push Not at hall
      obtain ⟨z, -, hz1, hz2⟩ := isPreconnected_connectedComponentIn _ _ j.open_target
        isClosed_closure.isOpen_compl
        (fun z hz => by
          by_cases hzB : D'.inclusion z ∈ B
          · exact Or.inr (hall z hz hzB)
          · exact Or.inl (hjt.symm.subset hzB))
        ⟨w, hwC, hwt⟩ ⟨q, hqC, hall q hqC hqB⟩
      exact hz2 (subset_closure hz1)
    -- near the sphere the component is that of an outer point of the first surface
    have hvi : D'.inclusion v ∉ interior B := fun hvi => by
      obtain ⟨z, hzB, hzt⟩ := mem_closure_iff.1 hvcl _
        (isOpen_interior.preimage D'.isEmbedding.continuous) hvi
      exact hjt.subset hzt (interior_subset hzB)
    obtain ⟨x, hx⟩ : D'.inclusion v ∈ range D.inclusion :=
      (hd.2.subset ⟨mem_range_self v, hvi⟩).1
    obtain ⟨U, hU, hUout⟩ :=
      D.isEmbedding.toIsInducing.isOpen_iff.1 D.isOpen_outerRegions
    have hvU : D'.inclusion v ∈ U :=
      hx ▸ hUout.symm.subset (hP (show D.inclusion x ∈ B from hx ▸ hvB))
    obtain ⟨z, ⟨hzC, hzU⟩, hzt⟩ := mem_closure_iff.1 hvcl _
      (hCo.inter (hU.preimage D'.isEmbedding.continuous)) ⟨hvC, hvU⟩
    refine hcomp q hqA z hzC ?_
    rw [← j.right_inv hzt]
    refine (houter _ (j.map_target hzt)).2 (hUout.subset ?_)
    show D.inclusion (j.symm z) ∈ U
    rw [hjsymm z hzt]
    exact hzU
  · obtain ⟨z, hz, hzK⟩ := inter_compl_compact_nonempty D' hq
      ((isCompact_preimage_of_subset_interior D' hBc hBi).union hW)
    exact ⟨z, hz, (het z).2 ⟨hjt.symm.subset fun hzB => hzK (Or.inl hzB),
      fun hzW => hzK (Or.inr hzW)⟩⟩

end FarFloer.Sutured

end
