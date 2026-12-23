/-
The plain pieces at a curl turning right.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.RightCurlMove
import Canon.Lemmas.FoamCategories.Reidemeister.StandardCurlMap

/-!
# The plain pieces at a curl turning right

The plain pieces at the curl turning right are the strip over the strand and the bowl of the
standard curl.

* `FloerLinks.RightCurl.support_cupTerm`, `FloerLinks.RightCurl.support_capTerm`: the pieces.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram GlFoam.Triangulation FoamCat

namespace FloerLinks.RightCurl

open FoamCat.StandardCurl (disc centre centre_mem curlPoints strandPoints strandLine rim plate bowl
  curlDots)

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ}

/-- The strand of the standard curl, from its upper end. -/
theorem strandLine_eq : strandLine = segment ℝ (intPoint (4, 4)) (intPoint (3, 3)) ∪
    segment ℝ (intPoint (3, 3)) (intPoint (3, 1)) ∪
      segment ℝ (intPoint (3, 1)) (intPoint (4, 0)) := by
  rw [StandardCurl.strandLine_eq, segment_symm ℝ (intPoint (4, 4)),
    segment_symm ℝ (intPoint (3, 3)) (intPoint (3, 1)), segment_symm ℝ (intPoint (3, 1))
      (intPoint (4, 0)), Set.union_comm, ← Set.union_assoc]
  exact Set.union_right_comm _ _ _

/-- The sides of the loop cover the rim. -/
theorem rim_eq : rim = ⋃ k, segment ℝ (corners k) (corners (k + 1)) := by
  have hk : ∀ k : Fin 5, (k + 1).rev + 1 = k.rev := by decide
  rw [StandardCurl.rim_eq]
  refine (Set.iUnion_congr_of_surjective (fun k => (k + 1).rev) (by decide) fun k => ?_).symm
  rw [hk, segment_symm]
  rfl

/-- The fan about the centre covers the pentagon. -/
theorem plate_eq' : plate = ⋃ k, convexHull ℝ {corners k, corners (k + 1), centre} :=
  StandardCurl.plate_eq_rev

/-- So it does when the corners are read backwards. -/
theorem plate_eq_symm : plate =
    ⋃ k : Fin 5, convexHull ℝ {(corners ∘ Fin.rev) k, (corners ∘ Fin.rev) (k + 1), centre} := by
  simp only [Function.comp_apply, corners, pentagon, Fin.rev_rev]
  exact StandardCurl.plate_eq

/-- The segments inside of the standard strand. -/
theorem innerSupport_strand : innerSupport disc (strand.resolution 0) = strandLine := by
  rw [strandLine_eq]
  have plain : ∀ e, strand.IsPlain e := fun e d => d.elim0
  have seg : ∀ e : Fin 5, e ≠ 3 ∧ e ≠ 4 →
      segment ℝ (intPoint (mirrored (strandPoints e)))
        (intPoint (mirrored (strandPoints (e + 1)))) ⊆
        innerSupport disc (strand.resolution 0) := fun e he => by
    obtain ⟨i, hit, hih, -⟩ := ResolutionPieces.exists_segment strand 0 (.inl e)
      (by simp [DrawnDiagram.pieceThickness, plain])
    intro x hx
    refine Set.mem_iUnion₂.2 ⟨_, ⟨i, ?_, ?_, rfl⟩, ?_⟩
    · rw [hit]; exact ((inDisc_strand e).2 he).1
    · rw [hih]; exact ((inDisc_strand e).2 he).2
    · simp only [hit, hih]; exact hx
  refine subset_antisymm (Set.iUnion₂_subset ?_)
    (Set.union_subset (Set.union_subset (seg 0 (by decide)) (seg 1 (by decide)))
      (seg 2 (by decide)))
  rintro _ ⟨i, hit, hih, rfl⟩
  show segment ℝ (strand.pieceTail (strand.pieceAt 0 i)) (strand.pieceHead (strand.pieceAt 0 i)) ⊆ _
  change strand.pieceTail (strand.pieceAt 0 i) ∈ disc at hit
  change strand.pieceHead (strand.pieceAt 0 i) ∈ disc at hih
  generalize strand.pieceAt 0 i = x at hit hih ⊢
  rcases x with e | ⟨d, -⟩
  · have h := (inDisc_strand e).1 ⟨hit, hih⟩
    change Fin 5 at e
    fin_cases e
    exacts [Set.subset_union_left.trans Set.subset_union_left,
      Set.subset_union_right.trans Set.subset_union_left, Set.subset_union_right,
      (h.1 rfl).elim, (h.2 rfl).elim]
  · exact d.elim0

/-- The segments inside of the smoothed standard curl are those of the strand and of the loop. -/
theorem innerSupport_curl (pos : Bool) :
    innerSupport disc ((curl pos).resolution 0) = strandLine ∪ rim := by
  rw [strandLine_eq, rim_eq]
  let c : Fin (curl pos).numCrossings := (0 : Fin 1)
  have hn := node_curl pos c
  have hmem : ∀ k : Fin 8, intPoint (nodePoints k) ∈ disc := fun k => by
    fin_cases k <;> simp [disc, roundDisc, intPoint, nodePoints] <;> norm_num
  have hth : ∀ k : Fin 8, (curl pos).pieceThickness 0 (.inr (c, k)) = ladderLabel 1 1 0 k :=
    fun k => pieceThickness_ladder (fun _ => rfl) 0 c k
  have cross : ∀ k : Fin 8, ladderLabel 1 1 0 k ≠ 0 →
      segment ℝ (intPoint (nodePoints (ladderSource k))) (intPoint (nodePoints (ladderTarget k))) ⊆
        innerSupport disc ((curl pos).resolution 0) := fun k hk => by
    obtain ⟨i, hit, hih, -⟩ :=
      ResolutionPieces.exists_segment (curl pos) 0 (.inr (c, k)) (by rwa [hth])
    intro x hx
    refine Set.mem_iUnion₂.2 ⟨_, ⟨i, ?_, ?_, rfl⟩, ?_⟩
    · rw [hit, DrawnDiagram.pieceTail, Sum.elim_inr, hn]; exact hmem _
    · rw [hih, DrawnDiagram.pieceHead, Sum.elim_inr, hn]; exact hmem _
    · simp only [hit, hih, DrawnDiagram.pieceTail, DrawnDiagram.pieceHead, Sum.elim_inr, hn]
      exact hx
  have plain : ∀ e : Fin 6, e = 1 ∨ e = 2 →
      segment ℝ (intPoint (mirrored (curlPoints e)))
        (intPoint (mirrored (curlPoints (e + 1)))) ⊆
        innerSupport disc ((curl pos).resolution 0) := fun e he => by
    have hp : (curl pos).IsPlain e := fun d => by
      cases pos <;> rcases he with rfl | rfl <;> simp
    obtain ⟨i, hit, hih, -⟩ := ResolutionPieces.exists_segment (curl pos) 0 (.inl e)
      (by simp [DrawnDiagram.pieceThickness, hp])
    intro x hx
    refine Set.mem_iUnion₂.2 ⟨_, ⟨i, ?_, ?_, rfl⟩, ?_⟩
    · rw [hit]; exact ((inDisc_curl pos e).2 (by rcases he with rfl | rfl <;> decide)).1
    · rw [hih]; exact ((inDisc_curl pos e).2 (by rcases he with rfl | rfl <;> decide)).2
    · simp only [hit, hih]; exact hx
  refine subset_antisymm (Set.iUnion₂_subset ?_) (Set.union_subset (Set.union_subset
    (Set.union_subset (cross 0 (by decide)) (cross 2 (by decide))) (cross 7 (by decide)))
    (Set.iUnion_subset fun k => ?_))
  · rintro _ ⟨i, hit, hih, rfl⟩
    show segment ℝ ((curl pos).pieceTail ((curl pos).pieceAt 0 i))
      ((curl pos).pieceHead ((curl pos).pieceAt 0 i)) ⊆ _
    change (curl pos).pieceTail ((curl pos).pieceAt 0 i) ∈ disc at hit
    change (curl pos).pieceHead ((curl pos).pieceAt 0 i) ∈ disc at hih
    have hy := (curl pos).pieceThickness_pieceAt 0 i
    generalize (curl pos).pieceAt 0 i = x at hit hih hy ⊢
    have side : ∀ k : Fin 5, segment ℝ (corners k) (corners (k + 1)) ⊆
        segment ℝ (intPoint (4, 4)) (intPoint (3, 3)) ∪
          segment ℝ (intPoint (3, 3)) (intPoint (3, 1)) ∪
            segment ℝ (intPoint (3, 1)) (intPoint (4, 0)) ∪
          ⋃ j, segment ℝ (corners j) (corners (j + 1)) := fun k =>
      (Set.subset_iUnion (fun j => segment ℝ (corners j) (corners (j + 1))) k).trans
        Set.subset_union_right
    rcases x with e | ⟨d, k⟩
    · have h := (inDisc_curl pos e).1 ⟨hit, hih⟩
      have hp := (curl pos).isPlain_of_present 0 hy
      change Fin 6 at e
      fin_cases e
      · exact absurd (hp c) (by cases pos <;> simp)
      · exact side 1
      · exact side 2
      · exact absurd (hp c) (by cases pos <;> simp)
      · simp at h
      · simp at h
    · obtain rfl : d = c := Subsingleton.elim (α := Fin 1) d c
      rw [hth] at hy
      simp only [DrawnDiagram.pieceTail, DrawnDiagram.pieceHead, Sum.elim_inr, hn]
      fin_cases k
      exacts [Set.subset_union_left.trans' (Set.subset_union_left.trans Set.subset_union_left),
        side 3, Set.subset_union_left.trans' (Set.subset_union_right.trans Set.subset_union_left),
        side 4, absurd rfl hy, absurd rfl hy, side 0,
        Set.subset_union_left.trans' Set.subset_union_right]
  · fin_cases k
    exacts [cross 6 (by decide), plain 1 (.inl rfl), plain 2 (.inr rfl), cross 1 (by decide),
      cross 3 (by decide)]

/-- What the standard resolutions are in the disc. -/
theorem isClearOutside_standard (pos : Bool) :
    IsClearOutside disc (strand.resolution 0) ∧ IsClearOutside disc ((curl pos).resolution 0) := by
  have hU := strictConvex_roundDisc (4 / 3, 2) (10 / 3)
  exact ⟨isClearOutside_resolution hU.convex ⟨_, centre_mem⟩ fitsDisc_strand
      (hasClearSegments_of_strictConvex hU fitsDisc_strand) 0,
    isClearOutside_resolution hU.convex ⟨_, centre_mem⟩ (fitsDisc_curl pos)
      (hasClearSegments_of_strictConvex hU (fitsDisc_curl pos)) 0⟩

/-- The corners are in the disc. -/
theorem corners_mem (k : Fin 5) : corners k ∈ disc :=
  interior_subset (hull_corners_subset (subset_convexHull ℝ _ ⟨k, rfl⟩)).1

/-- The plain cup is the strip over the strand and a bowl. -/
theorem support_cupTerm (pos : Bool) :
    (cupTerm (N := N) pos 1 0 0).support = strandLine ×ˢ Set.Icc (0 : ℝ) 1 ∪ bowl 1 := by
  obtain ⟨h₁, h₂⟩ := isClearOutside_standard pos
  refine (iUnion_hull_localPieces (U := disc)
    (isPolygonShaped_polygonStep (isPolygonStep_standard pos) 1)
    (strictConvex_roundDisc _ _).convex corners_mem (interior_subset centre_mem) h₁ h₂).trans ?_
  rw [← plate_eq', innerSupport_strand, innerSupport_curl]
  ext ⟨x, z⟩
  simp only [bowl, Set.mem_union, Set.mem_prod, Set.mem_Icc, Set.mem_singleton_iff,
    Set.mem_ofPred_eq, one_mul]
  constructor
  · rintro ((⟨h, h₀, h₁⟩ | ⟨h | h, h₀, h₁⟩) | h)
    exacts [.inl ⟨h, h₀, by linarith⟩, .inl ⟨h, by linarith, h₁⟩,
      .inr (.inl ⟨h, by linarith, by linarith⟩), .inr (.inr h)]
  · rintro (⟨h, h₀, h₁⟩ | ⟨h, h₀, h₁⟩ | h)
    · rcases le_total z (1 / 2) with hz | hz
      exacts [.inl (.inl ⟨h, h₀, hz⟩), .inl (.inr ⟨.inl h, hz, h₁⟩)]
    · exact .inl (.inr ⟨.inr h, by linarith, by linarith⟩)
    · exact .inr h

/-- The plain cap is the strip over the strand and a bowl. -/
theorem support_capTerm (pos : Bool) :
    (capTerm (N := N) pos 1 0 0).support = strandLine ×ˢ Set.Icc (0 : ℝ) 1 ∪ bowl (-1) := by
  obtain ⟨h₁, h₂⟩ := isClearOutside_standard pos
  refine (iUnion_hull_localPieces (U := disc)
    (isPolygonShaped_polygonStep (isPolygonStep_standard pos).symm 1)
    (strictConvex_roundDisc _ _).convex (fun k => corners_mem _) (interior_subset centre_mem) h₂
    h₁).trans ?_
  rw [← plate_eq_symm, innerSupport_strand, innerSupport_curl]
  ext ⟨x, z⟩
  simp only [bowl, Set.mem_union, Set.mem_prod, Set.mem_Icc, Set.mem_singleton_iff,
    Set.mem_ofPred_eq]
  constructor
  · rintro ((⟨h | h, h₀, h₁⟩ | ⟨h, h₀, h₁⟩) | h)
    exacts [.inl ⟨h, h₀, by linarith⟩, .inr (.inl ⟨h, by linarith, by linarith⟩),
      .inl ⟨h, by linarith, h₁⟩, .inr (.inr h)]
  · rintro (⟨h, h₀, h₁⟩ | ⟨h, h₀, h₁⟩ | h)
    · rcases le_total z (1 / 2) with hz | hz
      exacts [.inl (.inl ⟨.inl h, h₀, hz⟩), .inl (.inr ⟨h, hz, h₁⟩)]
    · exact .inl (.inl ⟨.inr h, by linarith, by linarith⟩)
    · exact .inr h

end FloerLinks.RightCurl
