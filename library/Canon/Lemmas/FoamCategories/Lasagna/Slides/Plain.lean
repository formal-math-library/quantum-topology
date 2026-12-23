/-
Sliding the plain segments of a diagram along themselves.
-/
import Canon.Lemmas.FoamCategories.Lasagna.Slides.Pieces

/-!
# Slides of the plain segments

An isotopy of the plane may end with every plain point of a diagram further along its arc between
two crossings, or along its closed curve, the corners of the crossings being fixed.  Then these
points are taken there by an isotopy that keeps the plain segments all the time and does not move
the quadrilaterals of the crossings.

## Main results

* `FoamCat.exists_slide_plain`: the statement.
-/

open Set GlFoam Jordan FloerLinks FloerLinks.TraceMatching

noncomputable section

namespace FoamCat

variable {D : DrawnDiagram}

/-- A map that keeps the plain segments and moves their points along free arcs keeps every piece. -/
theorem mapsTo_plainPiece (hA : CrossingsApart D) {κ : ℝ × ℝ → ℝ × ℝ}
    (hp : MapsTo κ (plainSupport D) (plainSupport D))
    (hf : ∀ x ∈ plainSupport D, JoinedIn (freeSupport D) x (κ x))
    (i : (Fin D.numCrossings × Bool) ⊕ D.PlainLoop) :
    MapsTo κ (plainPiece D i) (plainPiece D i) := by
  intro z hz
  have hzp : z ∈ plainSupport D := iUnion_plainPiece (D := D) ▸ mem_iUnion.2 ⟨i, hz⟩
  obtain ⟨e, he, hze⟩ := mem_iUnion₂.1 hz
  obtain ⟨e', he', hze'⟩ := mem_iUnion₂.1 (hp hzp)
  have hcol := apply_eq_of_joinedIn hA (fun e => {j | e ∈ pieceEdges D j}) (fun a b ha hb hab => by
    obtain ⟨j, hj⟩ := exists_mem_pieceEdges ha
    obtain rfl := D.follows_iff.1 hab
    have hj' := succEdge_mem_pieceEdges hj hb
    ext k
    exact ⟨fun hk => eq_of_mem_pieceEdges hj hk ▸ hj', fun hk => eq_of_mem_pieceEdges hj' hk ▸ hj⟩)
    (isPlain_of_mem_pieceEdges he) he' hze hze' (hf z hzp)
  exact mem_iUnion₂.2 ⟨e', hcol.subset he, hze'⟩

/-- **Slides of the plain segments.** -/
theorem exists_slide_plain (hA : CrossingsApart D) {Ψ : PlaneIsotopy}
    (hp : Ψ.toFun 1 '' plainSupport D = plainSupport D)
    (hc : ∀ c, ∀ z ∈ TraceMatching.corners D c, Ψ.toFun 1 z = z)
    (hf : ∀ x ∈ plainSupport D, JoinedIn (freeSupport D) x (Ψ.toFun 1 x)) :
    ∃ P : PlaneIsotopy,
      (∀ τ c, ∀ z ∈ convexHull ℝ (TraceMatching.corners D c), P.toFun τ z = z) ∧
      (∀ τ, P.toFun τ '' plainSupport D = plainSupport D) ∧
      EqOn (P.toFun 1) (Ψ.toFun 1) (plainSupport D) := by
  have hmaps := mapsTo_plainPiece hA (mapsTo_iff_image_subset.2 hp.subset) hf
  have hclosed : ∀ i, IsClosed (plainPiece D i) := fun i =>
    (toFinite _).isClosed_biUnion fun e _ => by
      rw [edgePoints, segment_eq_image_lineMap]
      exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed
  set F : Set (ℝ × ℝ) := ⋃ c, convexHull ℝ (TraceMatching.corners D c) with hF
  have hFc : IsClosed F := isClosed_iUnion_of_finite fun c =>
    ((((finite_singleton _).insert _).insert _).insert _).isClosed_convexHull ℝ
  have hFi : ∀ i, IsClosed (F ∪ ⋃ j ∈ {j | j ≠ i}, plainPiece D j) := fun i =>
    hFc.union ((toFinite _).isClosed_biUnion fun j _ => hclosed j)
  have hoff : ∀ {i z}, z ∈ F ∪ ⋃ j ∈ {j | j ≠ i}, plainPiece D j → z ∈ plainPiece D i → z ∈ F := by
    rintro i z (h | h) hz
    · exact h
    · obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 h
      exact absurd hz (disjoint_left.1 (disjoint_plainPiece hj) hzj)
  have hstrand : ∀ x, Ψ.toFun 1 (D.tail (D.strand x)) = D.tail (D.strand x) ∧
      Ψ.toFun 1 (D.head (D.strand x)) = D.head (D.strand x) := fun x => by
    obtain ⟨c, h | h⟩ := exists_crossing_of_not_isPlain (D.not_isPlain_strand x) <;> rw [h]
    · exact ⟨hc c _ (.inl rfl), hc c _ (.inr (.inl rfl))⟩
    · exact ⟨hc c _ (.inr (.inr (.inl rfl))), hc c _ (.inr (.inr (.inr rfl)))⟩
  obtain ⟨P, hPF, hPi, hP1⟩ := exists_slide_iUnion (α := plainPiece D) (F := F)
    (κ := Ψ.toFun 1) fun i => by
    rcases i with x | S
    · have hx : 0 < D.arcLength x := Nat.pos_of_ne_zero fun h0 => by
        have h := D.strand_arcEnd x
        rw [h0] at h
        exact (hA _ _ (D.tail_succEdge (D.strand x))).elim (D.not_isPlain_strand x)
          (h ▸ D.not_isPlain_strand _ : ¬ D.IsPlain (D.succEdge^[0 + 1] (D.strand x)))
      refine exists_slide_arc (isArc_plainPiece hx) (hFi _) (fun z hz => ?_) (hmaps _)
        (hstrand _).2 (hstrand _).1
      obtain ⟨c, hzc⟩ := mem_iUnion.1 (hoff hz.1 hz.2)
      exact mem_ends_of_mem_hull hzc hz.2
    · refine exists_slide_jordan (isJordanCurve_plainPiece S) (hFi _)
        (disjoint_left.2 fun z hz hz' => ?_) (Subset.antisymm (hmaps _).image_subset fun z hz => ?_)
      · obtain ⟨c, hzc⟩ := mem_iUnion.1 (hoff hz hz')
        exact notMem_hull_of_mem hzc hz'
      · obtain ⟨w, hw, rfl⟩ := hp.superset (iUnion_plainPiece (D := D) ▸ mem_iUnion.2 ⟨_, hz⟩)
        obtain ⟨j, hj⟩ := mem_iUnion.1 ((iUnion_plainPiece (D := D)).superset hw)
        rcases eq_or_ne j (.inr S) with rfl | hne
        · exact ⟨w, hj, rfl⟩
        · exact absurd hz (disjoint_left.1 (disjoint_plainPiece hne) (hmaps j hj))
  refine ⟨P, fun τ c z hz => hPF τ z (mem_iUnion.2 ⟨c, hz⟩), fun τ => ?_, ?_⟩
  · rw [← iUnion_plainPiece, image_iUnion, iUnion_congr (hPi τ)]
  · rwa [← iUnion_plainPiece]

end FoamCat
