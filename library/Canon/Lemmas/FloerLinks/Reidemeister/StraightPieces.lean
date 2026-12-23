/-
The points of the piece of a straight foam in a disc.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.RenamedWebs
import Canon.Lemmas.FoamCategories.Reidemeister.CurlPieceDiscs

/-!
# The points of a straight piece

The piece in a disc of the straight foam between two webs with one set of segments is the product
of the segments inside with the interval.

* `FoamCat.iUnion_hull_localPieces_downFoam`: the points.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram

namespace FoamCat

set_option maxSynthPendingDepth 3

variable {U : Set (ℝ × ℝ)} {Γ Γ' : PlaneWeb} {parent : Fin Γ'.numEdges → Fin Γ.numEdges}

/-- **The points of the piece of a straight foam**: walls over the segments inside. -/
theorem iUnion_hull_localPieces_downFoam (h : IsSubdivision Γ Γ' parent)
    (hends : ∀ e', Γ'.tail e' = Γ.tail (parent e') ∧ Γ'.head e' = Γ.head (parent e'))
    (hU : Convex ℝ U) (hΓ : IsClearOutside U Γ) :
    ⋃ p ∈ localPieces U h.downFoam, convexHull ℝ (Set.range p.1) =
      innerSupport U Γ ×ˢ Set.Icc (0 : ℝ) 1 := by
  set W := h.downFoam with hW
  set S := ⋃ t ∈ {t | ∀ i, (W.vertex t i).1 ∈ U}, convexHull ℝ (Set.range (W.vertex t))
  have piece : (⋃ p ∈ localPieces U W, convexHull ℝ (Set.range p.1)) = S := by
    refine subset_antisymm (Set.iUnion₂_subset ?_) (Set.iUnion₂_subset fun t hall => ?_)
    · rintro p ⟨t, r, hall, hp, -⟩ x hx
      refine Set.mem_iUnion₂.2 ⟨t, hall, convexHull_mono ?_ hx⟩
      rw [hp]
      rintro _ ⟨i, rfl⟩
      exact ⟨_, rfl⟩
    · intro x hx
      refine Set.mem_iUnion₂.2
        ⟨(fun i => W.vertex t (i + 0), W.thickness (W.toFoam.facet t)), ⟨t, 0, hall, rfl, rfl⟩, ?_⟩
      simpa only [add_zero] using hx
  rw [piece]
  have wall : ∀ t, ∃ e, convexHull ℝ (Set.range (W.vertex t)) ⊆
      segment ℝ (Γ.tail e) (Γ.head e) ×ˢ Set.Icc (0 : ℝ) 1 ∧
        ((∀ i, (W.vertex t i).1 ∈ U) ↔ Γ.tail e ∈ U ∧ Γ.head e ∈ U) := fun t => by
    obtain ⟨e, hseg, -, hiff⟩ := exists_segment_downFoam_iff h hends hU hΓ t
    refine ⟨e, convexHull_min ?_ ((convex_segment _ _).prod (convex_Icc _ _)), hiff⟩
    rintro _ ⟨i, rfl⟩
    exact ⟨hseg i, W.mem_slab _ (Finset.mem_image.2 ⟨(t, i), Finset.mem_univ _, rfl⟩)⟩
  refine subset_antisymm (Set.iUnion₂_subset fun t hall => ?_) ?_
  · obtain ⟨e, hsub, hiff⟩ := wall t
    obtain ⟨ht, hh⟩ := hiff.1 hall
    exact fun x hx => ⟨Set.mem_iUnion₂.2 ⟨_, ⟨e, ht, hh, rfl⟩, (hsub hx).1⟩, (hsub hx).2⟩
  · rintro ⟨x, z⟩ ⟨hx, hz⟩
    obtain ⟨s, ⟨e, ht, hh, rfl⟩, hx⟩ := Set.mem_iUnion₂.1 hx
    have closed : IsClosed S := ((Set.toFinite _).isCompact_biUnion fun t _ =>
      (Set.finite_range _).isCompact_convexHull (𝕜 := ℝ)).isClosed
    have inner : openSegment ℝ (Γ.tail e) (Γ.head e) ×ˢ Set.Icc (0 : ℝ) 1 ⊆ S := by
      rintro ⟨y, w⟩ ⟨hy, hw⟩
      have hys := openSegment_subset_segment ℝ _ _ hy
      have hmem : (y, w) ∈ foamSupport W := by
        rw [hW, foamSupport_downFoam_renaming h hends]
        exact ⟨Set.mem_iUnion.2 ⟨e, hys⟩, hw⟩
      obtain ⟨t, hy'⟩ := Set.mem_iUnion.1 hmem
      obtain ⟨e', hsub, hiff⟩ := wall t
      rcases eq_or_ne e' e with rfl | hne
      · exact Set.mem_iUnion₂.2 ⟨t, hiff.2 ⟨ht, hh⟩, hy'⟩
      · rcases (Γ.meet e e' hne.symm ⟨hys, (hsub hy').1⟩).1 with q | q <;> subst q
        · exact absurd (left_mem_openSegment_iff.1 hy) (Γ.tail_ne_head e)
        · exact absurd (right_mem_openSegment_iff.1 hy) (Γ.tail_ne_head e)
    refine closure_minimal inner closed ?_
    rw [closure_prod_eq, closure_openSegment, isClosed_Icc.closure_eq]
    exact ⟨hx, hz⟩

end FoamCat
