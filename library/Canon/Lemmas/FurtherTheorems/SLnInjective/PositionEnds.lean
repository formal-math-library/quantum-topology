/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.BottomWord
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionEndsPicture

/-!
# Webs in standard position at the boundary edges

Every web over a triangulated surface is isotopic, by an isotopy near the boundary, to one that
consists of straight strands through the ports near the boundary edges.

## Main results

* `FurtherTheorems.SLnInjective.exists_isotopic_hasBoundaryPorts`: the isotopy.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Bundle

noncomputable section

namespace FurtherTheorems.SLnInjective

open Skein Skein.SLnCut Skein.WallTangle Skein.WebPicture FurtherTheory.CornerGeneration

/-- The elements of a finite set, numbered by increasing values of an injective function. -/
theorem exists_strictMono_range_eq {Y : Type*} {A : Set Y} (hA : A.Finite) {h : Y → ℝ}
    (hinj : InjOn h A) : ∃ (N : ℕ) (σ : Fin N → Y), range σ = A ∧ StrictMono (h ∘ σ) := by
  classical
  set B := hA.toFinset.image h with hB
  have hmem : ∀ i : Fin B.card, ∃ y ∈ A, h y = B.orderEmbOfFin rfl i := fun i => by
    obtain ⟨y, hy, h2⟩ := Finset.mem_image.1 (B.orderEmbOfFin_mem rfl i)
    exact ⟨y, hA.mem_toFinset.1 hy, h2⟩
  choose σ hσ hσh using hmem
  refine ⟨B.card, σ, subset_antisymm (range_subset_iff.2 hσ) fun y hy => ?_, fun i j hij => ?_⟩
  · have h1 : h y ∈ (B : Set ℝ) := Finset.mem_image_of_mem h (hA.mem_toFinset.2 hy)
    rw [← B.range_orderEmbOfFin rfl] at h1
    obtain ⟨i, hi⟩ := h1
    exact ⟨i, hinj (hσ i) hy ((hσh i).trans hi)⟩
  · show h (σ i) < h (σ j)
    rw [hσh, hσh]
    exact (B.orderEmbOfFin rfl).strictMono hij

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n : ℕ} {F E : Type*} {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : Surface.IdealTriangulation S F E} {κ : F → EuclideanSpace ℝ (Fin 2) → S}
  {ε : F → Fin 3 → ℝ}

/-- **Standard position at the boundary edges.**  Every web is isotopic, by an isotopy near the
boundary, to one that consists of straight strands through the ports near the boundary edges. -/
theorem exists_isotopic_hasBoundaryPorts (hk : IsFaceCharts o lam κ)
    (hε : ∀ f k, lam.IsBoundaryEdge (lam.side f k) → ε f k = 1 ∨ ε f k = -1)
    (W : FramedWeb (𝓡∂ 2) S n) {N : Set S} (hN : IsOpen N) (hbN : (𝓡∂ 2).boundary S ⊆ N) :
    ∃ (w : F → Fin 3 → List Bool) (δ : ℝ) (W' : FramedWeb (𝓡∂ 2) S n), 0 < δ ∧ W.Isotopic W' ∧
      HasBoundaryPorts lam κ ε w δ W' ∧ W'.vertices = W.vertices ∧
        W'.frames \ pairsOver (Prod.fst ⁻¹' N) = W.frames \ pairsOver (Prod.fst ⁻¹' N) := by
  obtain ⟨nC, nE, c, e, s, hW⟩ := W.exists_param
  replace hW : IsDrawing W c e s := hW
  have hside : ∀ {f g k l}, lam.IsBoundaryEdge (lam.side f k) → lam.side g l = lam.side f k →
      (g, l) = (f, k) := fun {f g k l} hb h => hb.unique (y₁ := (g, l)) (y₂ := (f, k)) h rfl
  -- the ends on the boundary edges, in the order of the strands
  have hσ : ∀ f k, ∃ (m : ℕ) (σ : Fin m → Fin nE × Bool), lam.IsBoundaryEdge (lam.side f k) →
      range σ = {x | (endFrame e x).proj.1 ∈ lam.edgeSet (lam.side f k)} ∧
        StrictMono fun j => ε f k * (endFrame e (σ j)).proj.2 := by
    intro f k
    by_cases hb : lam.IsBoundaryEdge (lam.side f k)
    · have hbd := Surface.IdealTriangulation.edgeSet_subset_boundary hb
      obtain ⟨m, σ, hσ, hσ'⟩ := exists_strictMono_range_eq (toFinite
        {x | (endFrame e x).proj.1 ∈ lam.edgeSet (lam.side f k)})
        (h := fun x => ε f k * (endFrame e x).proj.2) fun x hx y hy hxy => by
          refine hW.1.2.2.2.2.2.2.1 x y (hbd hx) (hbd hy) ?_ ?_
          · rw [Surface.IdealTriangulation.connectedComponentIn_boundary_eq hb hx,
              Surface.IdealTriangulation.connectedComponentIn_boundary_eq hb hy]
          · have h1 : ε f k ≠ 0 := by rcases hε f k hb with h1 | h1 <;> rw [h1] <;> norm_num
            exact mul_left_cancel₀ h1 hxy
      exact ⟨m, σ, fun _ => ⟨hσ, hσ'⟩⟩
    · exact ⟨0, Fin.elim0, fun h => absurd h hb⟩
  choose m σ hσ using hσ
  have hmem : ∀ {f k}, lam.IsBoundaryEdge (lam.side f k) → ∀ x,
      (endFrame e x).proj.1 ∈ lam.edgeSet (lam.side f k) ↔ x ∈ range (σ f k) := fun hb x => by
    rw [(hσ _ _ hb).1]
    rfl
  have hnum : ∀ x, (endFrame e x).proj.1 ∈ (𝓡∂ 2).boundary S →
      ∃ f k, lam.IsBoundaryEdge (lam.side f k) ∧ ∃ j, σ f k j = x := fun x hx => by
    rw [lam.boundary_eq_iUnion_edgeSet] at hx
    obtain ⟨_, hb, hx⟩ := mem_iUnion₂.1 hx
    obtain ⟨⟨f, k⟩, rfl, -⟩ := id hb
    exact ⟨f, k, hb, (hmem hb x).1 hx⟩
  -- their new places, and charts there
  have hZ : ∀ x, ∃ (z : S × ℝ) (ch : OpenPartialHomeomorph S (EuclideanHalfSpace 2)), ∀ f k j,
      lam.IsBoundaryEdge (lam.side f k) → σ f k j = x →
        z = (κ f !₂[0, strandPlace k (m f k) j], ε f k * (strandPos (m f k) j / 4)) ∧
          (ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ch ch.source ∧
            ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ch.symm ch.target ∧ z.1 ∈ ch.source) ∧
          (ch z.1).1 1 = strandPlace k (m f k) j ∧ ∀ q ∈ ch.target, ch.symm q = κ f q.1 := by
    intro x
    by_cases hx : (endFrame e x).proj.1 ∈ (𝓡∂ 2).boundary S
    · obtain ⟨f, k, hb, j, rfl⟩ := hnum x hx
      have h0 := val_halfPoint le_rfl (strandPlace k (m f k) j)
      obtain ⟨ch, h1, h2, h3, h4⟩ := hk.exists_boundaryChart hb
        (x := halfPoint 0 (strandPlace k (m f k) j)) (by rw [h0]; rfl) (by
          rw [h0]
          show portPlace k + strandPos (m f k) j / 4 - portPlace k ∈ _
          rw [add_sub_cancel_left]
          have h5 := strandPos_mem_Ioo j
          exact ⟨by linarith [h5.1], by linarith [h5.2]⟩)
      have h5 := h4 _ h3
      rw [h0] at h5
      refine ⟨(κ f !₂[0, strandPlace k (m f k) j], ε f k * (strandPos (m f k) j / 4)), ch,
        fun g l i hb' hi => ?_⟩
      have h6 := (hmem hb' _).2 ⟨i, hi⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hside hb (by
        by_contra h7
        exact Set.disjoint_left.1 (lam.edgeSet_disjoint h7) h6 ((hmem hb _).2 ⟨j, rfl⟩)))
      obtain rfl : i = j := (hσ _ _ hb).2.injective (congrArg (fun x =>
        ε g l * (endFrame e x).proj.2) hi)
      refine ⟨rfl, ⟨h1, h2, ?_⟩, ?_, h4⟩
      · rw [← h5]
        exact ch.map_target h3
      · show (ch (κ g _)).1 1 = _
        rw [← h5, ch.right_inv h3, h0]
        rfl
    · exact ⟨(endFrame e x).proj, chartAt _ (endFrame e x).proj.1, fun f k j hb hj =>
        absurd (Surface.IdealTriangulation.edgeSet_subset_boundary hb ((hmem hb x).2 ⟨j, hj⟩)) hx⟩
  choose Z ch hZ using hZ
  have hZedge : ∀ {f k}, lam.IsBoundaryEdge (lam.side f k) → ∀ j,
      (Z (σ f k j)).1 ∈ lam.edgeSet (lam.side f k) := fun hb j => by
    rw [(hZ _ _ _ _ hb rfl).1]
    have h5 := strandPos_mem_Ioo j
    exact hk.apply_mem_edgeSet _ _ ⟨by linarith [h5.1], by linarith [h5.2]⟩
  set O : Set (S × ℝ) := Prod.fst ⁻¹' N with hOdef
  have hO : IsOpen O := hN.preimage continuous_fst
  have hbO : Prod.fst ⁻¹' (𝓡∂ 2).boundary S ⊆ O := preimage_mono hbN
  -- the ends are moved there
  have key := exists_isEndMove_targets hO hbO hW (Z := Z) (fun x hx => ?_)
    fun x y hx hy hxy hlt => ?_
  · obtain ⟨W₁, e₁, h₁, he₁⟩ := key
    set Y : Set (Fin nE × Bool) := {x | (endFrame e x).proj.1 ∈ (𝓡∂ 2).boundary S} with hY
    have hZb : ∀ x ∈ Y, (Z x).1 ∈ (𝓡∂ 2).boundary S := fun x hx => by
      obtain ⟨f, k, hb, j, rfl⟩ := hnum x hx
      exact Surface.IdealTriangulation.edgeSet_subset_boundary hb (hZedge hb j)
    have hZc : ∀ x ∈ Y, ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ (ch x) (ch x).source ∧
        ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ (ch x).symm (ch x).target ∧ (Z x).1 ∈ (ch x).source :=
      fun x hx => by
        obtain ⟨f, k, hb, j, rfl⟩ := hnum x hx
        exact (hZ _ f k j hb rfl).2.1
    -- the ends are made straight
    obtain ⟨W₂, e₂, h₂, hline⟩ := exists_isEndMove_isLineEnds hO hbO h₁.isDrawing (Y := Y)
      (ch := ch) (fun x hx => by rw [he₁ x hx]; exact hZb x hx) fun x hx => by
        rw [he₁ x hx]
        exact hZc x hx
    choose! ρ ξ hline using hline
    have he₂ : ∀ x ∈ Y, (endFrame e₂ x).proj = Z x := fun x hx => by
      have h1 := hline x hx
      rw [he₁ x hx] at h1
      exact h1.endFrame_proj (hZb x hx) (hZc x hx).2.2
    have h := h₁.trans h₂
    have hend : ∀ x, (endFrame e₂ x).proj.1 ∈ (𝓡∂ 2).boundary S → x ∈ Y := fun x hx => by
      by_contra h1
      rw [h.endFrame_eq h1] at hx
      exact h1 hx
    -- the picture at the ports
    have hpic : ∀ p : F × Fin 3, ∃ δ₀ : Ioi (0 : ℝ), lam.IsBoundaryEdge (lam.side p.1 p.2) →
        ∀ δ ≤ (δ₀ : ℝ), W₂.frames ∩ pairsOver (halfThickChart (κ p.1) (ε p.1) ''
            {q | q.1.1 ∈ portWindow p.2 δ}) =
          tangentPairMap (halfThickChart (κ p.1) (ε p.1)) ''
            (halfPortPicture p.2 (List.ofFn fun j => !(σ p.1 p.2 j).2) ∩
              pairsOver {q | q.1.1 ∈ portWindow p.2 δ}) := by
      rintro ⟨f, k⟩
      by_cases hb : lam.IsBoundaryEdge (lam.side f k)
      · have hYσ : ∀ j, σ f k j ∈ Y := fun j =>
          Surface.IdealTriangulation.edgeSet_subset_boundary hb ((hmem hb _).2 ⟨j, rfl⟩)
        have key := hk.exists_pos_picture hb h.isDrawing (ε := ε f) (σ := σ f k)
          (fun x hx => ?_) (ch := ch) (fun j => (hZ _ f k j hb rfl).2.2.2) (ρ := ρ) (ξ := ξ)
          fun j => ?_
        · obtain ⟨δ₀, hδ₀, hδ⟩ := key
          exact ⟨⟨δ₀, hδ₀⟩, fun _ => hδ⟩
        · have hxY := hend x (Surface.IdealTriangulation.edgeSet_subset_boundary hb hx)
          obtain ⟨g, l, hb', j, rfl⟩ := hnum x hxY
          rw [he₂ _ hxY] at hx
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hside hb (by
            by_contra h7
            exact Set.disjoint_left.1 (lam.edgeSet_disjoint h7) (hZedge hb' j) hx))
          exact ⟨j, rfl⟩
        · have h1 := hline _ (hYσ j)
          rw [he₁ _ (hYσ j), (hZ _ f k j hb rfl).2.2.1, (hZ _ f k j hb rfl).1] at h1
          exact h1
      · exact ⟨⟨1, mem_Ioi.2 one_pos⟩, fun h => absurd h hb⟩
    choose δ₀ hδ₀ using hpic
    have := lam.finite_faces
    obtain ⟨δ, hδ⟩ := Finite.exists_ge δ₀
    refine ⟨fun f k => List.ofFn fun j => !(σ f k j).2, δ, W₂, δ.2, h.isotopic,
      ⟨fun f k hb => hδ₀ (f, k) hb δ (hδ (f, k)), fun p hp hpb => ?_⟩, h.vertices_eq, h.frames_eq⟩
    obtain ⟨Q, -, hQc, hQe, hQb⟩ := exists_isCompact_rest h.isDrawing.1 ∅ (ρ := 1) (by simp)
    obtain ⟨x, -, rfl⟩ := hQb p (by
      rw [FramedWeb.carrier, h.isDrawing.2.1] at hp
      rcases mem_fst_webFrames_iff.1 hp with ⟨i, t, rfl⟩ | ⟨j, t, ht, rfl⟩
      exacts [hQc i t, hQe j t ht (by simp)]) hpb
    have hxY := hend x hpb
    obtain ⟨f, k, hb, j, rfl⟩ := hnum x hxY
    exact ⟨f, k, hb, _, strandPos_mem_Ioo j, by rw [he₂ _ hxY, (hZ _ f k j hb rfl).1]; rfl⟩
  · obtain ⟨f, k, hb, j, rfl⟩ := hnum x hx
    rw [Surface.IdealTriangulation.connectedComponentIn_boundary_eq hb ((hmem hb _).2 ⟨j, rfl⟩)]
    exact hZedge hb j
  · obtain ⟨f, k, hb, i, rfl⟩ := hnum x hx
    obtain ⟨g, l, hb', j, rfl⟩ := hnum y hy
    have hi := (hmem hb _).2 ⟨i, rfl⟩
    have hj := (hmem hb' _).2 ⟨j, rfl⟩
    rw [Surface.IdealTriangulation.connectedComponentIn_boundary_eq hb hi,
      Surface.IdealTriangulation.connectedComponentIn_boundary_eq hb' hj] at hxy
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hside hb (by
      by_contra h7
      exact Set.disjoint_left.1 (lam.edgeSet_disjoint h7) hj (hxy ▸ hj)))
    rw [(hZ _ _ _ _ hb rfl).1, (hZ _ _ _ _ hb rfl).1]
    have hmono := (hσ _ _ hb).2
    rcases hε g l hb with h1 | h1
    · have h2 : i < j := hmono.lt_iff_lt.1 (by simpa [h1] using hlt)
      have h3 := strictMono_strandPos _ h2
      simp only [h1]
      linarith
    · have h2 : j < i := hmono.lt_iff_lt.1 (by simpa [h1] using hlt)
      have h3 := strictMono_strandPos _ h2
      simp only [h1]
      linarith

end FurtherTheorems.SLnInjective
