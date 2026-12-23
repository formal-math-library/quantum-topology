/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.FollowPush
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Collar.Box
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Collar.Squeeze
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Exterior.BodyChart

/-!
# Collars that follow the arcs of a graph

The boundary of a 3-manifold with a cut graph has a collar whose lines over the tiles of the cut
arcs are those of the arcs, and which meets the graph only there.

## Main definitions

* `FurtherTheorems.GraphHQFT.CutGraph.Collar`: collars that follow the arcs.

## Main results

* `FurtherTheorems.GraphHQFT.CutGraph.nonempty_collar`: their existence.
-/

open Set Function Metric Manifold RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheorems.GraphHQFT

open FurtherTheory.GraphHQFT (IsThick within)
open FieldTheoryResults.SurgeryHQFT (box)

variable {W : HQFT.Cobordism.{0} 2} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]

namespace CutGraph

/-- A **collar that follows the arcs** of the graph `Γ`, for the part `i` of the boundary: over the
tile of a cut arc its lines are those of the arc, and it does not meet the graph elsewhere. -/
structure Collar (Γ : CutGraph W) (i : M → W.W) where
  /-- The collar. -/
  map : EuclideanHalfSpace 1 × M → W.W
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ map
  injective : Injective map
  map_zero : ∀ x, map (halfLineMk 0, x) = i x
  /-- The height in the arcs. -/
  height : ℝ → ℝ
  contDiff_height : ContDiff ℝ ∞ height
  deriv_height_pos : ∀ t, 0 < deriv height t
  height_zero : height 0 = 0
  height_lt : ∀ t, height t < 1 / 2
  map_tile : ∀ a ∈ Γ.cut, ∀ e, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ x, i x = Γ.tile a e p →
    ∀ t, map (t, x) = Γ.arc a e (p.1, inward e (height (halfLineCoord t)), p.2)
  mem_tile : ∀ t x, map (t, x) ∈ Γ.body →
    ∃ a ∈ Γ.cut, ∃ e, i x ∈ Γ.tile a e '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)

variable (Γ : CutGraph W)

theorem isThick_singleton {a : Γ.Arc} (ha : a ∈ Γ.cut) (e : Bool) : IsThick W {e} (Γ.arc a e) := by
  simpa [ha] using Γ.isThick_arc a e

theorem level_mem (e : Bool) : level e ∈ Icc (0 : ℝ) 1 := by
  cases e <;> simp [level]

/-- The body meets the boundary in the tiles. -/
theorem exists_tile_of_mem_body {x : W.W} (hx : x ∈ Γ.body) (hb : x ∈ (𝓡∂ (2 + 1)).boundary W.W) :
    ∃ a ∈ Γ.cut, ∃ e, x ∈ Γ.tile a e '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  rcases hx with hx | hx
  · obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨U, -, hU, -, -, H⟩ := Γ.isThick_coupon c
    obtain ⟨_, h, -⟩ := (H p ⟨hU hp, by simp [within]⟩).2.1.1 hb
    exact h.elim
  · simp only [mem_iUnion] at hx
    obtain ⟨a, e, p, hp, rfl⟩ := hx
    obtain ⟨U, -, hU, -, -, H⟩ := Γ.isThick_arc a e
    obtain ⟨i, ⟨ha, rfl⟩, h⟩ := (H p ⟨hU hp, fun _ => hp.2.1.1, fun _ => hp.2.1.2⟩).2.1.1 hb
    exact ⟨a, ha, i, (p.1, p.2.2), ⟨hp.1, hp.2.2⟩, by rw [tile, ← h]⟩

/-- The tiles have disjoint neighbourhoods, which meet the body only in their own arc. -/
theorem exists_tile_nhds : ∃ O : Γ.cut × Bool → Set W.W, (∀ i, IsOpen (O i)) ∧
    (∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, Γ.tile i.1 i.2 p ∈ O i) ∧
    (Pairwise fun i j => Disjoint (O i) (O j)) ∧
    ∀ i, O i ∩ Γ.body ⊆ Γ.arc i.1 i.2 '' box := by
  classical
  set T : Γ.cut × Bool → Set W.W := fun i =>
    Γ.arc i.1 i.2 '' (Icc 0 1 ×ˢ {level i.2} ×ˢ Icc (-1) 1) with hT
  have hb : ∀ e, Icc (0 : ℝ) 1 ×ˢ {level e} ×ˢ Icc (-1 : ℝ) 1 ⊆ box := fun e p hp =>
    ⟨hp.1, (show p.2.1 = level e from hp.2.1) ▸ level_mem e, hp.2.2⟩
  have hTc : ∀ i, IsCompact (T i) := fun i => (isClosed_image_of_isThick (Γ.isThick_arc _ _)
    (isClosed_Icc.prod (isClosed_singleton.prod isClosed_Icc)) (hb _)).isCompact
  -- the other pieces of the body
  set R : Γ.cut × Bool → Set W.W := fun i => (⋃ c, Γ.coupon c '' box) ∪
    ⋃ a, ⋃ e, ⋃ _ : Γ.arc a e ≠ Γ.arc i.1 i.2, Γ.arc a e '' box with hR
  have hRc : ∀ i, IsClosed (R i) := fun i => (isClosed_iUnion_of_finite fun c =>
      isClosed_image_of_isThick (Γ.isThick_coupon c) isCompact_box.isClosed subset_rfl).union
    (isClosed_iUnion_of_finite fun a' => isClosed_iUnion_of_finite fun e' =>
      isClosed_iUnion_of_finite fun _ =>
        isClosed_image_of_isThick (Γ.isThick_arc a' e') isCompact_box.isClosed subset_rfl)
  have hd : ∀ (i : Γ.cut × Bool) (a : Γ.Arc) (e : Bool), (a, e) ≠ ((i.1 : Γ.Arc), i.2) →
      Disjoint (Γ.arc a e '' box) (Γ.arc i.1 i.2 '' box) := by
    rintro ⟨⟨a', ha'⟩, e'⟩ a e hne
    by_cases h : a = a'
    · subst h
      have hd := Γ.cut_disjoint a ha'
      cases e <;> cases e'
      exacts [absurd rfl hne, hd, hd.symm, absurd rfl hne]
    · exact Γ.arc_disjoint a a' e e' h
  have hTb : ∀ i, T i ⊆ Γ.arc i.1 i.2 '' box := fun i => image_mono (hb _)
  have hTR : ∀ i, Disjoint (T i) (R i) := fun i => by
    refine disjoint_union_right.2 ⟨disjoint_iUnion_right.2 fun c => disjoint_left.2 ?_,
      disjoint_iUnion_right.2 fun a => disjoint_iUnion_right.2 fun e => disjoint_iUnion_right.2
        fun hne => ((hd i a e fun h => hne ?_).mono_right (hTb i)).symm⟩
    · rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
      obtain ⟨U, -, hU, -, -, H⟩ := Γ.isThick_coupon c
      obtain ⟨U', -, hU', -, -, H'⟩ := Γ.isThick_singleton i.1.2 i.2
      have h := (H' p ⟨hU' (hb _ hp), box_subset_within _ (hb _ hp)⟩).2.1.2 ⟨_, rfl, hp.2.1⟩
      rw [← hqp] at h
      obtain ⟨_, h, -⟩ := (H q ⟨hU hq, box_subset_within _ hq⟩).2.1.1 h
      exact h
    · exact congrArg (fun q : Γ.Arc × Bool => Γ.arc q.1 q.2) h
  have hTT : Pairwise fun i j => Disjoint (T i) (T j) := fun i j hij =>
    (hd j i.1 i.2 fun h => hij (Prod.ext (Subtype.ext (Prod.ext_iff.1 h).1)
      (Prod.ext_iff.1 h).2)).mono (hTb i) (hTb j)
  obtain ⟨O, hO, hOd⟩ := Pairwise.exists_mem_filter_of_disjoint (l := fun i => 𝓝ˢ (T i))
    fun i j hij => separatedNhds_iff_disjoint.1
      (SeparatedNhds.of_isCompact_isCompact (hTc i) (hTc j) (hTT hij))
  refine ⟨fun i => interior (O i) ∩ (R i)ᶜ, fun i => isOpen_interior.inter (hRc i).isOpen_compl,
    fun i p hp => ?_, fun i j hij => (hOd hij).mono (inter_subset_left.trans interior_subset)
      (inter_subset_left.trans interior_subset), fun i x hx => ?_⟩
  · have h : Γ.tile i.1 i.2 p ∈ T i := ⟨(p.1, level i.2, p.2), ⟨hp.1, rfl, hp.2⟩, rfl⟩
    exact ⟨subset_interior_iff_mem_nhdsSet.2 (hO i) h, disjoint_left.1 (hTR i) h⟩
  · rcases hx.2 with h | h
    · exact absurd (Or.inl h) hx.1.2
    · obtain ⟨a, e, h⟩ := mem_iUnion₂.1 h
      by_cases hae : Γ.arc a e = Γ.arc i.1 i.2
      · exact hae ▸ h
      · exact absurd (Or.inr (mem_iUnion₂.2 ⟨a, e, mem_iUnion.2 ⟨hae, h⟩⟩)) hx.1.2

/-- **There are collars that follow the arcs** of a graph. -/
theorem nonempty_collar [CompactSpace M] [IsManifold (𝓡 2) ∞ M] {i : M → W.W}
    (hi : ContMDiff (𝓡 2) (𝓡∂ (2 + 1)) ∞ i) (hii : Injective i)
    (hib : ∀ x, (𝓡∂ (2 + 1)).IsBoundaryPoint (i x))
    (hid : ∀ x, Injective (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) i x)) : Nonempty (Γ.Collar i) := by
  obtain ⟨O, hO, hOt, hOd, hOb⟩ := Γ.exists_tile_nhds
  choose θ K ε hε hK hKθ hg using fun j : Γ.cut × Bool =>
    exists_boxCollar (Γ.isThick_singleton j.1.2 j.2) (hO j) (hOt j)
  obtain ⟨ε₀, hε₀, hε₀'⟩ : ∃ ε₀ > 0, ∀ j, ε₀ ≤ ε j := by
    rcases isEmpty_or_nonempty (Γ.cut × Bool) with h | h
    · exact ⟨1, one_pos, fun j => h.elim j⟩
    · obtain ⟨j, hj⟩ := Finite.exists_min ε
      exact ⟨ε j, hε j, hj⟩
  obtain ⟨κ₀, hκ₀, hκ₀d, hκ₀i, hκ₀l⟩ := exists_contDiff_squeeze hε₀
  have hκ₀0 : κ₀ 0 = 0 := hκ₀i 0 (by positivity)
  set g : Γ.cut × Bool → EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 2) → W.W := fun j =>
    boxCollar (Γ.arc j.1 j.2) j.2 (θ j) κ₀ with hgdef
  choose hgl hgi hgO hgb using fun j => hg j κ₀ hκ₀ hκ₀d hκ₀0 fun t => (hκ₀l t).trans_le (hε₀' j)
  have hg0 : ∀ j q, g j (halfLineMk 0, q) = Γ.tile j.1 j.2 (θ j q) := fun j q => by
    have h : inward j.2 (κ₀ (halfLineCoord (halfLineMk 0))) = level j.2 := by
      rw [halfLineCoord_mk_of_nonneg le_rfl, hκ₀0]
      cases j.2 <;> simp [inward, level]
    show Γ.arc j.1 j.2 (_, inward j.2 _, _) = _
    rw [h]
    rfl
  obtain ⟨Ψ, hΨ, hN⟩ := exists_isBoundaryPush_follow (m := 2) (g := g) hgl hgi
    (fun j l hjl => (hOd hjl).mono (hgO j) (hgO l)) hK
  choose N hNo hKN hN using hN
  set c₀ : EuclideanHalfSpace 1 × M → W.W := fun p => Ψ (p.1, i p.2) with hc₀
  have hc₀s : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c₀ :=
    hΨ.contMDiff.comp (contMDiff_fst.prodMk (hi.comp contMDiff_snd))
  have hc₀0 : ∀ x, c₀ (halfLineMk 0, x) = i x := fun x => hΨ.zero _
  obtain ⟨ε₁, hε₁, hsq⟩ := exists_collar_of_squeeze hc₀s (by simpa only [hc₀0] using hii)
    (by simpa only [hc₀0] using hib)
    (bijective_mfderiv_of_normalSpeed_pos hΨ.contMDiff hΨ.zero hΨ.normalSpeed_pos hi hib hid)
  -- the lines that start outside the tiles miss the body near the boundary
  obtain ⟨ε₂, hε₂, hbody⟩ : ∃ ε₂ > 0, ∀ t x, halfLineCoord t < ε₂ → c₀ (t, x) ∈ Γ.body →
      ∃ a ∈ Γ.cut, ∃ e, i x ∈ Γ.tile a e '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    set S : Set (EuclideanHalfSpace 1 × M) := {p | c₀ p ∈ Γ.body →
      ∃ a ∈ Γ.cut, ∃ e, i p.2 ∈ Γ.tile a e '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)} with hS
    have hS0 : {halfLineMk 0} ×ˢ univ ⊆ interior S := by
      rintro ⟨_, x⟩ ⟨rfl, -⟩
      by_cases hx : i x ∈ Γ.body
      · obtain ⟨a, ha, e, p, hp, hpx⟩ := Γ.exists_tile_of_mem_body hx (hib x)
        obtain ⟨q, hq, rfl⟩ := hKθ (⟨a, ha⟩, e) p hp
        set j : Γ.cut × Bool := (⟨a, ha⟩, e)
        have hV : IsOpen (g j '' (univ ×ˢ N j)) := (hgl j).isOpenMap _ (isOpen_univ.prod (hNo j))
        refine mem_interior.2 ⟨_, ?_, (hV.preimage hi.continuous).preimage continuous_snd,
          ⟨(halfLineMk 0, q), ⟨trivial, hKN j hq⟩, (hg0 j q).trans hpx⟩⟩
        rintro ⟨t, x'⟩ ⟨⟨u, q'⟩, ⟨-, hq'⟩, hx'⟩ hb
        have hbd : (𝓡∂ (2 + 1)).IsBoundaryPoint (g j (u, q')) := by
          rw [hx']
          exact hib x'
        have hu : (u, q') ∈ ((𝓡∂ 1).prod (𝓡 2)).boundary
            (EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 2)) :=
          (IsLocalDiffeomorphAt.isBoundaryPoint_iff (by simp) (hgl j (u, q'))).2 hbd
        rw [ModelWithCorners.boundary_of_boundaryless_right] at hu
        have hu := (mem_boundary_euclideanHalfSpace_iff _).1 hu.1
        obtain rfl : u = halfLineMk 0 := halfLine_ext (by
          rw [halfLineCoord_mk_of_nonneg le_rfl]
          exact hu)
        have hx' : g j (halfLineMk 0, q') = i x' := hx'
        have hc : c₀ (t, x') = g j (t, q') := by
          rw [← hN j q' hq' t, hx']
        rw [hc] at hb
        exact ⟨a, ha, e, θ j q', hgb j _ (hOb j ⟨hgO j (mem_range_self _), hb⟩),
          (hg0 j q').symm.trans hx'⟩
      · refine mem_interior.2 ⟨c₀ ⁻¹' Γ.bodyᶜ, fun p hp hb => absurd hb hp,
          Γ.isCompact_body.isClosed.isOpen_compl.preimage hc₀s.continuous, ?_⟩
        rw [mem_preimage, hc₀0]
        exact hx
    obtain ⟨u, v, hu, -, hSu, hSv, huv⟩ := generalized_tube_lemma isCompact_singleton
      isCompact_univ isOpen_interior hS0
    obtain ⟨ε₂, hε₂, h⟩ := exists_halfLineCoord_lt_subset hu (hSu rfl)
    exact ⟨ε₂, hε₂, fun t x ht => interior_subset (huv ⟨h t ht, hSv trivial⟩)⟩
  obtain ⟨κ, hκ, hκd, hκi, hκl⟩ := exists_contDiff_squeeze
    (lt_min (lt_min hε₁ hε₂) (lt_min (show 0 < ε₀ / 4 by positivity) one_half_pos))
  have hκ0 : κ 0 = 0 := hκi 0 (by positivity)
  have hκnn : ∀ t : EuclideanHalfSpace 1, 0 ≤ κ (halfLineCoord t) := fun t =>
    hκ0 ▸ (strictMono_of_deriv_pos hκd).monotone (halfLineCoord_nonneg t)
  have hκc : ∀ t, halfLineCoord (halfLineMap κ t) = κ (halfLineCoord t) := fun t =>
    halfLineCoord_map (hκnn t)
  obtain ⟨hl, hinj⟩ := hsq κ hκ hκd hκ0 fun t =>
    (hκl t).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  refine ⟨⟨_, hl, hinj, fun x => ?_, κ, hκ, hκd, hκ0, fun t =>
    (hκl t).trans_le ((min_le_right _ _).trans (min_le_right _ _)), fun a ha e p hp x hx t => ?_,
    fun t x hx => hbody _ x ?_ hx⟩⟩
  · have h0 : halfLineMap κ (halfLineMk 0) = halfLineMk 0 := halfLine_ext (by
      rw [hκc, halfLineCoord_mk_of_nonneg le_rfl, hκ0])
    show c₀ (halfLineMap κ (halfLineMk 0), x) = i x
    rw [h0, hc₀0]
  · obtain ⟨q, hq, rfl⟩ := hKθ (⟨a, ha⟩, e) p hp
    have hx' : i x = g (⟨a, ha⟩, e) (halfLineMk 0, q) := hx.trans (hg0 (⟨a, ha⟩, e) q).symm
    show Ψ (halfLineMap κ t, i x) = _
    rw [hx', hN _ q (hKN _ hq)]
    show Γ.arc a e (_, inward e (κ₀ (halfLineCoord (halfLineMap κ t))), _) = _
    rw [hκc, hκ₀i _ ((hκl _).le.trans ((min_le_right _ _).trans (min_le_left _ _)))]
  · rw [hκc]
    exact (hκl _).trans_le ((min_le_left _ _).trans (min_le_right _ _))

end CutGraph

end FurtherTheorems.GraphHQFT

end
