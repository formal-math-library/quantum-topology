import Canon.Lemmas.Port.Manifold.Sphere.Discs

/-!
# Innermost circles in a sphere

Finitely many disjoint circles in a topological sphere cut it into pieces; at least one of them
bounds a disc that contains none of the others and not a given point.

## Main results

* `FurtherProofs.TightWeb.exists_innermost_disc`
-/

noncomputable section

open Set Metric Function Topology

namespace FurtherProofs.TightWeb

variable {M : Type*} [TopologicalSpace M] {A B C D E : Set M}

/-- A connected set off the common part of two closed sets that cover it lies in one of them, and
off the other one. -/
private theorem subset_and_disjoint (hA : IsClosed A) (hB : IsClosed B) (hC : A ∩ B ⊆ C)
    (hE : IsPreconnected E) (hEU : E ⊆ A ∪ B) (hEC : Disjoint E C) :
    E ⊆ A ∧ Disjoint E B ∨ E ⊆ B ∧ Disjoint E A := by
  have h (x : M) (hx : x ∈ E) (hxA : x ∈ A) (hxB : x ∈ B) : False :=
    disjoint_left.1 hEC hx (hC ⟨hxA, hxB⟩)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hE A B hA hB hEU
    (eq_empty_of_forall_notMem fun x hx => h x hx.1 hx.2.1 hx.2.2) with h' | h'
  · exact .inl ⟨h', disjoint_left.2 fun x hx hxB => h x hx (h' hx) hxB⟩
  · exact .inr ⟨h', disjoint_left.2 fun x hx hxA => h x hx hxA (h' hx)⟩

/-- One of finitely many disjoint circles in a sphere bounds a disc that is disjoint from the
others and avoids a given point off the circles. -/
theorem exists_innermost_disc [T2Space M] {Z : Set M}
    (hZ : Nonempty (Z ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) {ι : Type*} {J : Finset ι}
    (hJ : J.Nonempty) {γ : ι → Circle → M} (hγ : ∀ j ∈ J, Continuous (γ j))
    (hi : ∀ j ∈ J, Injective (γ j)) (hγZ : ∀ j ∈ J, range (γ j) ⊆ Z)
    (hd : ∀ j ∈ J, ∀ k ∈ J, j ≠ k → Disjoint (range (γ j)) (range (γ k))) {x : M} (hxZ : x ∈ Z)
    (hx : ∀ j ∈ J, x ∉ range (γ j)) :
    ∃ j ∈ J, ∃ φ : Port.planeDisc → M, IsEmbedding φ ∧ range φ ⊆ Z ∧
      φ '' {p | ‖p.1‖ = 1} = range (γ j) ∧ x ∉ range φ ∧
      ∀ k ∈ J, k ≠ j → Disjoint (range φ) (range (γ k)) := by
  classical
  -- the disc off the point, and the disc round it
  have h (j : ι) (hj : j ∈ J) : ∃ f g : Port.planeDisc → M, IsEmbedding f ∧ IsEmbedding g ∧
      f '' {p | ‖p.1‖ = 1} = range (γ j) ∧ g '' {p | ‖p.1‖ = 1} = range (γ j) ∧
      range f ∩ range g ⊆ range (γ j) ∧ range f ∪ range g = Z ∧ x ∉ range f := by
    obtain ⟨f, g, hf, hg, hfr, hgr, hfg, hfgZ⟩ :=
      Port.exists_discs_of_homeomorph_sphere hZ.some (hγ j hj) (hi j hj) (hγZ j hj)
    by_cases hxf : x ∈ range f
    · exact ⟨g, f, hg, hf, hgr, hfr, inter_comm _ _ ▸ hfg, union_comm _ _ ▸ hfgZ,
        fun hxg => hx j hj (hfg ⟨hxf, hxg⟩)⟩
    · exact ⟨f, g, hf, hg, hfr, hgr, hfg, hfgZ, hxf⟩
  have : Nonempty M := ⟨x⟩
  choose! f g hf hg hfr hgr hfg hfgZ hxf using h
  have : CompactSpace Port.planeDisc := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have : PreconnectedSpace Port.planeDisc :=
    Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
  have hfc (j) (hj : j ∈ J) : IsClosed (range (f j)) :=
    (isCompact_range (hf j hj).continuous).isClosed
  have hgc (j) (hj : j ∈ J) : IsClosed (range (g j)) :=
    (isCompact_range (hg j hj).continuous).isClosed
  have hγf (j) (hj : j ∈ J) : range (γ j) ⊆ range (f j) := hfr j hj ▸ image_subset_range _ _
  have hγg (j) (hj : j ∈ J) : range (γ j) ⊆ range (g j) := hgr j hj ▸ image_subset_range _ _
  -- the disc which contains the fewest circles
  obtain ⟨j, hj, hmin⟩ := J.exists_min_image
    (fun j => {k ∈ J | k ≠ j ∧ range (γ k) ⊆ range (f j)}.card) hJ
  refine ⟨j, hj, f j, hf j hj, hfgZ j hj ▸ subset_union_left, hfr j hj, hxf j hj,
    fun k hk hkj => ?_⟩
  rcases subset_and_disjoint (hfc j hj) (hgc j hj) (hfg j hj)
    (isPreconnected_range (hγ k hk)) ((hγZ k hk).trans (hfgZ j hj).ge) (hd k hk j hj hkj)
    with ⟨hkf, hkg⟩ | ⟨-, hkf⟩
  · -- then the disc of this circle lies in that disc and contains fewer circles
    rcases subset_and_disjoint (hfc k hk) (hgc k hk) (hfg k hk) (isPreconnected_range
      (hg j hj).continuous) ((hfgZ j hj ▸ subset_union_right).trans (hfgZ k hk).ge) hkg.symm
      with ⟨h1, -⟩ | ⟨-, h1⟩
    · exact absurd (h1 (((hfgZ j hj).ge hxZ).resolve_left (hxf j hj))) (hxf k hk)
    · have h2 : range (f k) ⊆ range (f j) := fun y hy => ((hfgZ j hj).ge
        ((hfgZ k hk).le (.inl hy))).resolve_right fun hyg => disjoint_left.1 h1 hyg hy
      refine absurd (hmin k hk) (not_le.2 (Finset.card_lt_card ⟨fun l hl => ?_, fun h3 => ?_⟩))
      · rw [Finset.mem_filter] at hl ⊢
        refine ⟨hl.1, ?_, hl.2.2.trans h2⟩
        rintro rfl
        exact disjoint_left.1 h1 (hγg l hj (mem_range_self 1)) (hl.2.2 (mem_range_self 1))
      · exact (Finset.mem_filter.1 (h3 (Finset.mem_filter.2 ⟨hk, hkj, hkf⟩))).2.1 rfl
  · exact hkf.symm

end FurtherProofs.TightWeb
