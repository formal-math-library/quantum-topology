/-
Coloured resolutions that agree inside or outside a disc.
-/
import Canon.Lemmas.FoamCategories.Reidemeister.JointPigments
import Canon.Lemmas.FloerLinks.Locality.InnerCopies

/-!
# Coloured resolutions that agree in a disc, or outside it

Two diagrams are the same in a disc, or outside it.  Coloured resolutions of them agree there as
soon as the pigments at the joints do.

* `FoamCat.isInnerCopy_of_joints`: **coloured resolutions that agree inside the disc.**
* `FoamCat.sameOuterColours_of_joints`: **coloured resolutions that agree outside it.**
-/

open GlFoam GlFoam.DrawnDiagram FloerLinks FloerLinks.Sweep FloerLinks.Locality

noncomputable section

namespace FoamCat

set_option maxSynthPendingDepth 3

variable {N m m' : ℕ} {D E : DrawnDiagram} {U : Set (ℝ × ℝ)} {v w : ℝ × ℝ → Fin N}

/-- At crossings with the same ends, choices and pigments at the ends the pieces have the same
pigments. -/
theorem jointPigments_congr {r : D.State} {r' : E.State} {c : Fin D.numCrossings}
    {c' : Fin E.numCrossings} (hnode : D.node c = E.node c') (hr : (r c : ℕ) = r' c')
    (h : ∀ k, k < 4 → v (D.node c k) = w (D.node c k)) (k : Fin 8) :
    jointPigments r v (.inr (c, k)) = jointPigments r' w (.inr (c', k)) := by
  classical
  rw [hnode] at h
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  unfold jointPigments pieceJoints
  simp only [Sum.elim_inr, hr, hnode]
  split_ifs <;> fin_cases k <;> simp [h0, h1, h2, h3]

/-- The pigments of a segment are those of a piece with its ends. -/
theorem colour_eq_pigments {x : Coloured N D} {i : Fin (D.resolution x.1).numEdges} {p : D.Piece}
    (hp : D.pieceThickness x.1 p ≠ 0) (ht : D.pieceTail p = (D.resolution x.1).tail i)
    (hh : D.pieceHead p = (D.resolution x.1).head i) : x.2.1 i = pigments x p := by
  obtain ⟨j, rfl⟩ := D.exists_pieceAt hp
  have ht' : (D.resolution x.1).tail j = (D.resolution x.1).tail i := ht
  have hh' : (D.resolution x.1).head j = (D.resolution x.1).head i := hh
  obtain rfl : j = i := (D.resolution x.1).eq_of_ends (by rw [ht', hh'])
  exact (D.pieceColour_pieceAt x.2.1 j).symm

/-- What holds at the ends of both segments of a crossing holds at its nodes. -/
theorem node_of_segments {P : ℝ × ℝ → Prop} {c : Fin D.numCrossings}
    (h : (P (D.tail (D.overEdge c)) ∧ P (D.head (D.overEdge c))) ∧
      P (D.tail (D.underEdge c)) ∧ P (D.head (D.underEdge c))) {k : Fin 8} (hk : k < 4) :
    P (D.node c k) := by
  obtain ⟨l, r⟩ : (P (D.tail (D.leftStrand c)) ∧ P (D.head (D.leftStrand c))) ∧
      P (D.tail (D.rightStrand c)) ∧ P (D.head (D.rightStrand c)) := by
    unfold DrawnDiagram.leftStrand DrawnDiagram.rightStrand
    split_ifs
    exacts [h, h.symm]
  match k, hk with
  | 0, _ => exact l.1
  | 1, _ => exact r.1
  | 2, _ => exact l.2
  | 3, _ => exact r.2

/-- The choices at crossings that correspond to each other inside. -/
theorem choice_eq_of_innerState {r : D.State} {r' : E.State}
    (hi : ∀ i, innerState D m r i = innerState E m' r' i) {c : Fin D.numCrossings}
    {c' : Fin E.numCrossings} (hc : m ≤ (c : ℕ)) (hcc : (c : ℕ) + m' = c' + m) :
    (r c : ℕ) = r' c' := by
  have hi := hi ((c : ℕ) - m)
  have hlt : m + ((c : ℕ) - m) < D.numCrossings := by omega
  have hlt' : m' + ((c : ℕ) - m) < E.numCrossings := by omega
  rw [innerState, innerState, dif_pos hlt, dif_pos hlt'] at hi
  have e₁ : (⟨m + ((c : ℕ) - m), hlt⟩ : Fin D.numCrossings) = c := Fin.ext (by simp; omega)
  have e₂ : (⟨m' + ((c : ℕ) - m), hlt'⟩ : Fin E.numCrossings) = c' := Fin.ext (by simp; omega)
  rwa [e₁, e₂] at hi

/-- **The pigments at the joints inside tell whether one coloured resolution is a copy of
another.** -/
theorem isInnerCopy_of_joints (hU : Convex ℝ U) (hint : (interior U).Nonempty)
    (hDu : D.IsUncoloured) (hEu : E.IsUncoloured) (h : SameInside D E U m m')
    (hD : FitsDisc D U m) (hE : FitsDisc E U m') {x : Coloured N D} {y : Coloured N E}
    (hx : pigments x = jointPigments x.1 v) (hy : pigments y = jointPigments y.1 w)
    (hi : ∀ i, innerState D m x.1 i = innerState E m' y.1 i)
    (hv : ∀ e, InDisc D U e → v (D.tail e) = w (D.tail e) ∧ v (D.head e) = w (D.head e)) :
    IsInnerCopy U m m' x y := by
  refine ⟨hi, fun i j hti hhi jt jh => ?_⟩
  have hne := D.pieceThickness_pieceAt x.1 i
  change D.pieceTail (D.pieceAt x.1 i) ∈ U at hti
  change D.pieceHead (D.pieceAt x.1 i) ∈ U at hhi
  suffices hs : ∃ b : E.Piece, E.pieceTail b = D.pieceTail (D.pieceAt x.1 i) ∧
      E.pieceHead b = D.pieceHead (D.pieceAt x.1 i) ∧ E.pieceThickness y.1 b ≠ 0 ∧
      jointPigments x.1 v (D.pieceAt x.1 i) = jointPigments y.1 w b by
    obtain ⟨b, bt, bh, hb, e⟩ := hs
    rw [colour_eq_pigments (x := x) hne rfl rfl, colour_eq_pigments (x := y) hb (bt.trans jt.symm)
      (bh.trans jh.symm), hx, hy, e]
  clear jt jh
  generalize D.pieceAt x.1 i = a at *
  rcases a with e | ⟨c, k⟩
  · have hplain := D.isPlain_of_present x.1 hne
    obtain ⟨e', he', ht, hh⟩ := exists_inDisc_of_sameInside h
      (show InDisc D U e from ⟨hti, hhi⟩)
    have hplain' := isPlain_of_sameInside hU hint h hE he' ht hplain
    refine ⟨.inl e', ht.symm, hh.symm, ?_, ?_⟩
    · simp [DrawnDiagram.pieceThickness, hplain', hEu e']
    · simp only [jointPigments, pieceJoints, Sum.elim_inl, if_pos hplain, if_pos hplain',
        Finset.image_singleton]
      rw [(hv e ⟨hti, hhi⟩).1, ht]
  · have hc : m ≤ (c : ℕ) := by
      by_contra hlt
      exact ((piece_leaves_iff hU hint hD c k).2 (not_le.1 hlt)).elim (· hti) (· hhi)
    obtain ⟨c', -, hcc, q₁, q₂, q₃, q₄⟩ := exists_crossing_of_sameInside h hc
    obtain ⟨hnode, -⟩ := node_congr q₁ q₂ q₃ q₄
    have hr := choice_eq_of_innerState hi hc hcc
    refine ⟨.inr (c', k), congrFun hnode.symm _, congrFun hnode.symm _, ?_,
      jointPigments_congr hnode hr (fun j hj => ?_) k⟩
    · rwa [pieceThickness_ladder hEu, ← hr, ← pieceThickness_ladder hDu]
    · exact node_of_segments (P := fun p => v p = w p) ((hD.2.2.2 c hc).imp (hv _) (hv _)) hj

/-- A segment that is not in the disc is one of the other diagram. -/
theorem exists_not_inDisc (h : AgreeOutside D E U m) {e : Fin D.numEdges} (he : ¬InDisc D U e) :
    ∃ e', ¬InDisc E U e' ∧ D.tail e = E.tail e' ∧ D.head e = E.head e' ∧
      (D.IsPlain e → E.IsPlain e') := by
  obtain ⟨-, -, -, -, -, hD, hE, hseg, hcross⟩ := h
  obtain ⟨e', he', q⟩ : (D.tail e, D.head e) ∈
      {x | ∃ e, ¬InDisc E U e ∧ x = (E.tail e, E.head e)} := hseg ▸ ⟨e, he, rfl⟩
  obtain ⟨ht, hh⟩ := Prod.mk.inj q
  refine ⟨e', he', ht, hh, fun hplain c' => ?_⟩
  by_cases hc' : (c' : ℕ) < m
  · obtain ⟨q₁, -, q₃, -⟩ := hcross ⟨c', lt_of_lt_of_le hc' hD.1⟩ c' rfl hc'
    exact ⟨fun q => (hplain _).1 (D.tail_injective (by rw [ht, ← q, q₁])),
      fun q => (hplain _).2 (D.tail_injective (by rw [ht, ← q, q₃]))⟩
  · obtain ⟨ho, hu⟩ := hE.2.2.2 c' (not_lt.1 hc')
    exact ⟨fun q => he' (q ▸ ho), fun q => he' (q ▸ hu)⟩

/-- **The pigments at the joints outside tell whether coloured resolutions agree there.** -/
theorem sameOuterColours_of_joints (h : AgreeOutside D E U m) {x : Coloured N D} {y : Coloured N E}
    (hx : pigments x = jointPigments x.1 v) (hy : pigments y = jointPigments y.1 w)
    (hi : SameOuter D E m x.1 y.1)
    (hv : ∀ e, ¬InDisc D U e → v (D.tail e) = w (D.tail e) ∧ v (D.head e) = w (D.head e)) :
    SameOuterColours U x.2.1 y.2.1 := by
  obtain ⟨hU, -, hint, hDu, hEu, hD, hE, -, hcross⟩ := id h
  intro i j hl jt jh
  have hne := D.pieceThickness_pieceAt x.1 i
  change D.pieceTail (D.pieceAt x.1 i) ∉ U ∨ D.pieceHead (D.pieceAt x.1 i) ∉ U at hl
  suffices hs : ∃ b : E.Piece, E.pieceTail b = D.pieceTail (D.pieceAt x.1 i) ∧
      E.pieceHead b = D.pieceHead (D.pieceAt x.1 i) ∧ E.pieceThickness y.1 b ≠ 0 ∧
      jointPigments x.1 v (D.pieceAt x.1 i) = jointPigments y.1 w b by
    obtain ⟨b, bt, bh, hb, e⟩ := hs
    rw [colour_eq_pigments (x := x) hne rfl rfl, colour_eq_pigments (x := y) hb (bt.trans jt.symm)
      (bh.trans jh.symm), hx, hy, e]
  clear jt jh
  generalize D.pieceAt x.1 i = a at *
  rcases a with e | ⟨c, k⟩
  · have he : ¬InDisc D U e := fun q => hl.elim (fun h => h q.1) fun h => h q.2
    obtain ⟨e', -, ht, hh, hp⟩ := exists_not_inDisc h he
    have hplain := D.isPlain_of_present x.1 hne
    refine ⟨.inl e', ht.symm, hh.symm, ?_, ?_⟩
    · simp [DrawnDiagram.pieceThickness, hp hplain, hEu e']
    · simp only [jointPigments, pieceJoints, Sum.elim_inl, if_pos hplain, if_pos (hp hplain),
        Finset.image_singleton]
      rw [(hv e he).1, ht]
  · have hc : (c : ℕ) < m := (piece_leaves_iff hU.convex hint hD c k).1 hl
    obtain ⟨c', hcc⟩ : ∃ c' : Fin E.numCrossings, (c : ℕ) = c' :=
      ⟨⟨c, lt_of_lt_of_le hc hE.1⟩, rfl⟩
    obtain ⟨q₁, q₂, q₃, q₄⟩ := hcross c c' hcc hc
    obtain ⟨hnode, -⟩ := node_congr q₁ q₂ q₃ q₄
    have hr : (x.1 c : ℕ) = y.1 c' := hi c c' hcc hc
    refine ⟨.inr (c', k), congrFun hnode.symm _, congrFun hnode.symm _, ?_,
      jointPigments_congr hnode hr (fun j hj => ?_) k⟩
    · rwa [pieceThickness_ladder hEu, ← hr, ← pieceThickness_ladder hDu]
    · exact node_of_segments (P := fun p => v p = w p)
        ((not_inDisc_of_outer hU.convex hint hD hc).imp (hv _) (hv _)) hj

end FoamCat

end
