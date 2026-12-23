/-
The web of a collapsed bigon inside a disc.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.RenamedWebs
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondParallelCycle

/-!
# Collapsed bigons inside a disc

The unit of flow round a bigon changes the thickness of a piece by an amount that is read off its
ends and the corners of the cycle.  So where two diagrams have equal cycles and resolutions with
the same segments in a disc, the webs with the bigon collapsed have the same segments there too.

* `FoamCat.innerSegments_pieceWeb_congr`: the segments inside of the collapsed webs.
* `FoamCat.outerSegments_pieceWeb`: those leaving a convex disc that has the cycle.
-/

namespace FoamCat

open GlFoam GlFoam.DrawnDiagram

variable {D F : DrawnDiagram} {r : D.State} {s : F.State} {U : Set (ℝ × ℝ)}

/-- A piece of a resolution is known from its ends. -/
theorem piece_eq_of_ends {x y : D.Piece} (hx : D.pieceThickness r x ≠ 0)
    (hy : D.pieceThickness r y ≠ 0) (ht : D.pieceTail x = D.pieceTail y)
    (hh : D.pieceHead x = D.pieceHead y) : x = y := by
  obtain ⟨i, rfl⟩ := D.exists_pieceAt hx
  obtain ⟨j, rfl⟩ := D.exists_pieceAt hy
  exact congrArg _ (edge_eq_of_ends (Γ := D.resolution r) ht hh)

variable {A B : Fin D.numCrossings} {A' B' : Fin F.numCrossings} (h : D.IsParallelBigon A B)
  (h' : F.IsParallelBigon A' B') (hD : ∀ e, D.colour e = 1) (hF : ∀ e, F.colour e = 1)
  (hA : (r A : ℕ) = 1) (hB : (r B : ℕ) = 1) (hA' : (s A' : ℕ) = 1) (hB' : (s B' : ℕ) = 1)
  (hlen : ∀ l, F.arcLength (A', l) = D.arcLength (A, l))
  (hpt : ∀ j < D.bigonSize A, F.bigonPoint A' B' j = D.bigonPoint A B j)

include h h' hD hF hA hB hA' hB' hlen hpt

/-- **The change of thickness depends on the ends alone.** -/
theorem collapsedThickness_congr {x : D.Piece} {y : F.Piece} (hx : D.pieceThickness r x ≠ 0)
    (hy : F.pieceThickness s y = D.pieceThickness r x) (ht : F.pieceTail y = D.pieceTail x)
    (hh : F.pieceHead y = D.pieceHead x) :
    F.collapsedThickness A' B' s y = D.collapsedThickness A B r x := by
  classical
  have hsize : F.bigonSize A' = D.bigonSize A := by simp only [bigonSize, hlen]
  have hy0 : F.pieceThickness s y ≠ 0 := hy ▸ hx
  suffices hturn : F.bigonTurn A' B' y = D.bigonTurn A B x by
    simp only [collapsedThickness, hy, hturn]
  unfold bigonTurn
  rw [← (finCongr hsize.symm).sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  set j' : Fin (F.bigonSize A') := finCongr hsize.symm j
  have hval : (j' : ℕ) = j := rfl
  have hsign : F.bigonTurnSign A' j' = D.bigonTurnSign A j := by
    simp only [bigonTurnSign, hlen, hval]
  have hnext : ((j' + 1 : Fin _) : ℕ) = (j + 1 : Fin _) := by
    simp only [Fin.val_add, hval, hsize, Fin.val_one']
  have pts : F.bigonCycle A' B' j' = D.bigonCycle A B j ∧
      F.bigonCycle A' B' (j' + 1) = D.bigonCycle A B (j + 1) := by
    simp only [bigonCycle, hnext, hval]
    exact ⟨hpt j j.2, hpt _ (j + 1).2⟩
  have e := h.ends j
  have e' := h'.ends j'
  rw [pts.1, pts.2, hlen, hval] at e'
  have same : F.bigonPiece A' B' j' = y ↔ D.bigonPiece A B j = x := by
    have pj : D.pieceThickness r (D.bigonPiece A B j) ≠ 0 := by
      simp [h.thickness_bigonPiece hD hA hB j]
    have pj' : F.pieceThickness s (F.bigonPiece A' B' j') ≠ 0 := by
      simp [h'.thickness_bigonPiece hF hA' hB' j']
    have ends : F.pieceTail (F.bigonPiece A' B' j') = D.pieceTail (D.bigonPiece A B j) ∧
        F.pieceHead (F.bigonPiece A' B' j') = D.pieceHead (D.bigonPiece A B j) := by
      split_ifs at e e' <;> exact ⟨e'.1.trans e.1.symm, e'.2.trans e.2.symm⟩
    refine ⟨fun q => piece_eq_of_ends pj hx ?_ ?_, fun q => piece_eq_of_ends pj' hy0 ?_ ?_⟩
    · rw [← ends.1, q, ht]
    · rw [← ends.2, q, hh]
    · rw [ends.1, q, ht]
    · rw [ends.2, q, hh]
  simp only [hval] at same hsign ⊢
  rw [hsign]
  exact if_congr same rfl rfl

/-- The segments inside of the collapsed web are among those of the other. -/
theorem innerSegments_pieceWeb_subset
    (hin : innerSegments U (D.resolution r) ⊆ innerSegments U (F.resolution s)) :
    innerSegments U (D.pieceWeb (h.isThinning_collapsed hD hA hB)) ⊆
      innerSegments U (F.pieceWeb (h'.isThinning_collapsed hF hA' hB')) := by
  rintro _ ⟨i, hti, hhi, rfl⟩
  set x := D.supportAt (D.collapsedThickness A B r) i
  change D.pieceTail x ∈ U at hti
  change D.pieceHead x ∈ U at hhi
  have hx0 : D.collapsedThickness A B r x ≠ 0 := thickness_supportAt i
  have hx : D.pieceThickness r x ≠ 0 := fun q =>
    hx0 ((h.isThinning_collapsed hD hA hB).vanish x q)
  obtain ⟨a, ha, ha', ha''⟩ := ResolutionPieces.exists_segment D r x hx
  obtain ⟨b, -, -, hb⟩ := hin ⟨a, by rwa [ha], by rwa [ha'], rfl⟩
  obtain ⟨q₁, q₂, q₃⟩ : (D.resolution r).tail a = F.pieceTail (F.pieceAt s b) ∧
      (D.resolution r).head a = F.pieceHead (F.pieceAt s b) ∧
      (D.resolution r).thickness a = F.pieceThickness s (F.pieceAt s b) := by
    simp only [Prod.ext_iff] at hb
    exact ⟨Prod.ext hb.1.1 hb.1.2, Prod.ext hb.2.1.1 hb.2.1.2, hb.2.2⟩
  set y := F.pieceAt s b
  have hc := collapsedThickness_congr h h' hD hF hA hB hA' hB' hlen hpt hx
    (q₃.symm.trans ha'') (q₁.symm.trans ha) (q₂.symm.trans ha')
  obtain ⟨k, hk⟩ := exists_supportAt (g := F.collapsedThickness A' B' s) (x := y) (hc ▸ hx0)
  refine ⟨k, ?_, ?_, ?_⟩
  · show F.pieceTail _ ∈ U
    rw [hk, q₁.symm.trans ha]; exact hti
  · show F.pieceHead _ ∈ U
    rw [hk, q₂.symm.trans ha']; exact hhi
  · show (D.pieceTail x, D.pieceHead x, D.collapsedThickness A B r x) =
      (F.pieceTail _, F.pieceHead _, F.collapsedThickness A' B' s _)
    rw [hk, hc, q₁.symm.trans ha, q₂.symm.trans ha']

/-- **Equal resolutions inside give equal collapsed webs inside.** -/
theorem innerSegments_pieceWeb_congr
    (hin : innerSegments U (D.resolution r) = innerSegments U (F.resolution s)) :
    innerSegments U (D.pieceWeb (h.isThinning_collapsed hD hA hB)) =
      innerSegments U (F.pieceWeb (h'.isThinning_collapsed hF hA' hB')) := by
  have hsize : F.bigonSize A' = D.bigonSize A := by simp only [bigonSize, hlen]
  exact (innerSegments_pieceWeb_subset h h' hD hF hA hB hA' hB' hlen hpt hin.le).antisymm
    (innerSegments_pieceWeb_subset h' h hF hD hA' hB' hA hB (fun l => (hlen l).symm)
      (fun j hj => (hpt j (hsize ▸ hj)).symm) hin.ge)

omit h' hF hA' hB' hlen hpt

/-- **The segments leaving a convex set that has the cycle are kept.** -/
theorem outerSegments_pieceWeb (hcycle : ∀ j, D.bigonCycle A B j ∈ U) :
    outerSegments U (D.pieceWeb (h.isThinning_collapsed hD hA hB)) =
      outerSegments U (D.resolution r) := by
  classical
  ext ⟨p, q⟩
  constructor
  · rintro ⟨i, hi, he⟩
    have hx0 := thickness_supportAt (g := D.collapsedThickness A B r) i
    obtain ⟨a, ha, ha', -⟩ := ResolutionPieces.exists_segment D r _ fun e =>
      hx0 ((h.isThinning_collapsed hD hA hB).vanish _ e)
    exact ⟨a, by rw [ha, ha']; exact hi, by rw [ha, ha']; exact he⟩
  · rintro ⟨a, ha, he⟩
    set x := D.pieceAt r a
    change D.pieceTail x ∉ U ∨ D.pieceHead x ∉ U at ha
    have hzero : D.bigonTurn A B x = 0 := by
      refine Finset.sum_eq_zero fun j _ => if_neg fun q => ?_
      have e := h.ends j
      rw [q] at e
      split_ifs at e
      · exact ha.elim (fun hh => hh (e.1 ▸ hcycle _)) fun hh => hh (e.2 ▸ hcycle _)
      · exact ha.elim (fun hh => hh (e.1 ▸ hcycle _)) fun hh => hh (e.2 ▸ hcycle _)
    obtain ⟨k, hk⟩ := exists_supportAt (g := D.collapsedThickness A B r) (x := x) (by
      have := h.collapsedThickness_eq hD hA hB x
      have h0 := D.pieceThickness_pieceAt r a
      rw [hzero, add_zero] at this
      simp only [x] at this ⊢
      omega)
    refine ⟨k, ?_, ?_⟩
    · show D.pieceTail _ ∉ U ∨ D.pieceHead _ ∉ U
      rw [hk]; exact ha
    · show (p, q) = (D.pieceTail _, D.pieceHead _)
      rw [hk]; exact he

end FoamCat
