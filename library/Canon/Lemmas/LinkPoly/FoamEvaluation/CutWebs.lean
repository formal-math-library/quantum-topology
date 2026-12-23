/-
The resolutions of a cut drawn diagram.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CutPieces
import Canon.Lemmas.LinkPoly.FoamEvaluation.WebSplit

/-!
# Cut resolutions

The cuts of the carriers cut every resolution, and the segments of the cut resolution are the bits
that the choice shows.  For strands of colour one, three of them meet only at the two ends of a
thick upright, where they turn alike in every diagram.

* `GlFoam.DrawnDiagram.cutResolution`: a resolution with its carriers cut.
* `GlFoam.DrawnDiagram.exists_bit_of_segment`, `GlFoam.DrawnDiagram.exists_segment_of_bit`: its
  segments.
* `GlFoam.DrawnDiagram.incidence`: the bits at an inner point.
* `GlFoam.DrawnDiagram.exists_incidence_of_three`, `GlFoam.DrawnDiagram.turnsLeft_arm`: the
  vertices.
-/

namespace GlFoam

namespace DrawnDiagram

variable (D : DrawnDiagram) (cuts : Fin D.numEdges → ℕ)

open Classical in
/-- The cuts read off the ends of the carriers. -/
noncomputable def endCuts (p q : ℝ × ℝ) : ℕ :=
  if h : ∃ e, D.pieceTail (D.carrier e) = p ∧ D.head e = q then cuts h.choose else 0

/-- A carrier is cut as its segment says. -/
theorem endCuts_carrier (e : Fin D.numEdges) :
    D.endCuts cuts (D.pieceTail (D.carrier e)) (D.pieceHead (D.carrier e)) = cuts e := by
  have h : ∃ e', D.pieceTail (D.carrier e') = D.pieceTail (D.carrier e) ∧
      D.head e' = D.pieceHead (D.carrier e) := ⟨e, rfl, (D.pieceHead_carrier e).symm⟩
  rw [endCuts, dif_pos h, D.head_injective (h.choose_spec.2.trans (D.pieceHead_carrier e))]

/-- What stops inside a ladder is not cut. -/
theorem endCuts_node (p : ℝ × ℝ) (c : Fin D.numCrossings) {k : Fin 8} (hk : 4 ≤ k) :
    D.endCuts cuts p (D.node c k) = 0 :=
  dif_neg fun ⟨e, _, h⟩ => (D.inner_ne_end c hk e).2 h.symm

/-- A piece inside a ladder is not cut. -/
theorem endCuts_inner (c : Fin D.numCrossings) (i : Fin 6) :
    D.endCuts cuts (D.pieceTail (.inr (c, Fin.castAdd 2 i)))
      (D.pieceHead (.inr (c, Fin.castAdd 2 i))) = 0 :=
  D.endCuts_node cuts _ c ((by decide :
    ∀ i : Fin 6, (4 : Fin 8) ≤ ladderTarget (Fin.castAdd 2 i)) i)

/-- A resolution with its carriers cut. -/
noncomputable abbrev cutResolution (r : D.State) : PlaneWeb :=
  (D.resolution r).split (D.endCuts cuts)

/-- The thickness of a bit in a resolution. -/
noncomputable def bitThickness (r : D.State) (b : D.Bit cuts) : ℕ :=
  D.pieceThickness r (D.bitPiece cuts b)

/-- The segments of a cut resolution are bits that show. -/
theorem exists_bit_of_segment (r : D.State) (j : Fin (D.cutResolution cuts r).numEdges) :
    ∃ b, D.bitThickness cuts r b ≠ 0 ∧ (D.cutResolution cuts r).tail j = D.bitTail cuts b ∧
      (D.cutResolution cuts r).head j = D.bitHead cuts b ∧
      (D.cutResolution cuts r).thickness j = D.bitThickness cuts r b := by
  set q := (D.resolution r).splitEquiv (D.endCuts cuts) j with hq
  have ht := D.pieceThickness_pieceAt r q.1
  have hx : D.IsPossible (D.pieceAt r q.1) := fun e he => D.isPlain_of_present r (he ▸ ht)
  have hlt : (q.2 : ℕ) <
      D.endCuts cuts (D.pieceTail (D.pieceAt r q.1)) (D.pieceHead (D.pieceAt r q.1)) + 1 := q.2.isLt
  rcases D.exists_carrier_or_inner hx with ⟨e, he⟩ | ⟨c, i, hi⟩
  · rw [← he, D.endCuts_carrier cuts] at hlt
    refine ⟨.inr ⟨e, ⟨q.2, hlt⟩⟩, ?_, ?_, ?_, ?_⟩
    · simpa [bitThickness, bitPiece, he] using ht
    · show cutPoint (D.endCuts cuts) (D.pieceTail (D.pieceAt r q.1))
        (D.pieceHead (D.pieceAt r q.1)) q.2 = _
      simp [cutPoint, bitTail, bitLow, bitPiece, ← he, D.endCuts_carrier cuts]
    · show cutPoint (D.endCuts cuts) (D.pieceTail (D.pieceAt r q.1))
        (D.pieceHead (D.pieceAt r q.1)) (q.2 + 1) = _
      simp [cutPoint, bitHead, bitHigh, bitPiece, ← he, D.endCuts_carrier cuts]
    · show D.pieceThickness r (D.pieceAt r q.1) = _
      simp [bitThickness, bitPiece, he]
  · rw [hi, D.endCuts_inner cuts] at hlt
    refine ⟨.inl (c, i), ?_, ?_, ?_, ?_⟩
    · simpa [bitThickness, bitPiece, ← hi] using ht
    · show cutPoint (D.endCuts cuts) (D.pieceTail (D.pieceAt r q.1))
        (D.pieceHead (D.pieceAt r q.1)) q.2 = _
      simp [cutPoint, bitTail, bitLow, bitPiece, hi, Nat.lt_one_iff.1 hlt]
    · show cutPoint (D.endCuts cuts) (D.pieceTail (D.pieceAt r q.1))
        (D.pieceHead (D.pieceAt r q.1)) (q.2 + 1) = _
      simp [cutPoint, bitHead, bitHigh, bitPiece, hi, Nat.lt_one_iff.1 hlt, D.endCuts_inner cuts]
    · show D.pieceThickness r (D.pieceAt r q.1) = _
      simp [bitThickness, bitPiece, hi]

/-- Every bit that shows is a segment of the cut resolution. -/
theorem exists_segment_of_bit (r : D.State) (b : D.Bit cuts) (hb : D.bitThickness cuts r b ≠ 0) :
    ∃ j, (D.cutResolution cuts r).tail j = D.bitTail cuts b ∧
      (D.cutResolution cuts r).head j = D.bitHead cuts b ∧
      (D.cutResolution cuts r).thickness j = D.bitThickness cuts r b := by
  obtain ⟨i, hi⟩ : ∃ i, D.pieceAt r i = D.bitPiece cuts b := by
    have hmem : D.pieceNumber (D.bitPiece cuts b) ∈ D.present r :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [Equiv.symm_apply_apply]⟩
    rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin (D.present r) rfl] at hmem
    obtain ⟨i, hi⟩ := hmem
    exact ⟨i, by rw [pieceAt, hi, Equiv.symm_apply_apply]⟩
  have mk : ∀ k : ℕ,
      k < D.endCuts cuts (D.pieceTail (D.pieceAt r i)) (D.pieceHead (D.pieceAt r i)) + 1 →
      ∃ j, (D.cutResolution cuts r).tail j = cutPoint (D.endCuts cuts)
          (D.pieceTail (D.bitPiece cuts b)) (D.pieceHead (D.bitPiece cuts b)) k ∧
        (D.cutResolution cuts r).head j = cutPoint (D.endCuts cuts)
          (D.pieceTail (D.bitPiece cuts b)) (D.pieceHead (D.bitPiece cuts b)) (k + 1) ∧
        (D.cutResolution cuts r).thickness j = D.bitThickness cuts r b := fun k hk => by
    obtain ⟨x, hx⟩ := ((D.resolution r).splitEquiv (D.endCuts cuts)).surjective ⟨i, ⟨k, hk⟩⟩
    refine ⟨x, ?_, ?_, ?_⟩
    · exact (congrArg (fun q : Σ e : Fin (D.resolution r).numEdges,
        Fin (D.endCuts cuts ((D.resolution r).tail e) ((D.resolution r).head e) + 1) =>
          cutPoint (D.endCuts cuts) ((D.resolution r).tail q.1) ((D.resolution r).head q.1) q.2)
        hx).trans (by rw [← hi]; rfl)
    · exact (congrArg (fun q : Σ e : Fin (D.resolution r).numEdges,
        Fin (D.endCuts cuts ((D.resolution r).tail e) ((D.resolution r).head e) + 1) =>
          cutPoint (D.endCuts cuts) ((D.resolution r).tail q.1) ((D.resolution r).head q.1)
            (q.2 + 1)) hx).trans (by rw [← hi]; rfl)
    · exact (congrArg (fun q : Σ e : Fin (D.resolution r).numEdges,
        Fin (D.endCuts cuts ((D.resolution r).tail e) ((D.resolution r).head e) + 1) =>
          (D.resolution r).thickness q.1) hx).trans (by rw [bitThickness, ← hi]; rfl)
  rcases b with ⟨c, k⟩ | ⟨e, k⟩
  · obtain ⟨j, h₁, h₂, h₃⟩ := mk 0 (Nat.succ_pos _)
    exact ⟨j, h₁.trans (by simp [bitTail, bitLow]),
      h₂.trans (by simp [cutPoint, bitHead, bitHigh, bitPiece, D.endCuts_inner cuts]), h₃⟩
  · obtain ⟨j, h₁, h₂, h₃⟩ := mk k (by
      have := k.isLt
      simp only [hi, bitPiece, Sum.elim_inr, D.endCuts_carrier cuts]
      exact this)
    exact ⟨j, h₁.trans (by simp [cutPoint, bitTail, bitLow, bitPiece, D.endCuts_carrier cuts]),
      h₂.trans (by simp [cutPoint, bitHead, bitHigh, bitPiece, D.endCuts_carrier cuts]), h₃⟩

/-- The bit before is different for different bits. -/
theorem cutPrev_injective : Function.Injective (D.cutPrev cuts) := by
  rintro ⟨e, k⟩ ⟨e', k'⟩ h
  have := k.isLt
  have := k'.isLt
  unfold cutPrev at h
  split_ifs at h with h0 h0' h0' <;> have he := congrArg Sigma.fst h <;>
    have hk := congrArg (fun b : D.CutBit cuts => (b.2 : ℕ)) h <;> simp at he hk <;>
    dsimp only at h0 h0'
  · obtain rfl := he
    exact cutBit_ext rfl (by simp [h0, h0'])
  · subst he
    omega
  · subst he
    omega
  · subst he
    exact cutBit_ext rfl (show (k : ℕ) = k' by omega)

/-- At most one bit begins at the end of a bit of a carrier. -/
theorem eq_of_srcSpot_eq_inr {b b' : D.Bit cuts} {t : D.CutBit cuts}
    (h : D.srcSpot cuts b = .inr t) (h' : D.srcSpot cuts b' = .inr t) : b = b' := by
  have key : ∀ b, D.srcSpot cuts b = .inr t → ∃ u, D.cutPrev cuts u = t ∧
      ((∃ c l, u = D.startBit cuts (c, l) ∧ b = .inl (c, bif l then 0 else 1)) ∨
        (¬ ∃ x, D.startBit cuts x = u) ∧ b = .inr u) := by
    rintro (⟨c, i⟩ | u) hu
    · fin_cases i <;> simp [srcSpot] at hu
      exacts [⟨_, hu, .inl ⟨c, true, rfl, rfl⟩⟩, ⟨_, hu, .inl ⟨c, false, rfl, rfl⟩⟩]
    · by_cases hs : ∃ x, D.startBit cuts x = u
      · obtain ⟨x, rfl⟩ := hs
        simp [D.srcSpot_startBit cuts] at hu
      · rw [D.srcSpot_of_not_start cuts hs] at hu
        exact ⟨u, Sum.inr_injective hu, .inr ⟨hs, rfl⟩⟩
  obtain ⟨u, hu, h₁⟩ := key b h
  obtain ⟨u', hu', h₂⟩ := key b' h'
  obtain rfl := D.cutPrev_injective cuts (hu.trans hu'.symm)
  rcases h₁ with ⟨c, l, rfl, rfl⟩ | ⟨hs, rfl⟩ <;> rcases h₂ with ⟨c', l', e, rfl⟩ | ⟨hs', rfl⟩
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (D.startBit_injective cuts e)
    rfl
  · exact absurd ⟨_, rfl⟩ hs'
  · exact absurd ⟨_, e.symm⟩ hs
  · rfl

/-- The bits at an inner point of a ladder. -/
noncomputable def incidence (c : Fin D.numCrossings) : Fin 4 → Fin 3 → D.Bit cuts :=
  ![![.inl (c, 0), .inl (c, 4), .inl (c, 2)], ![.inl (c, 1), .inl (c, 3), .inl (c, 4)],
    ![.inr (D.startBit cuts (c, true)), .inl (c, 3), .inl (c, 5)],
    ![.inr (D.startBit cuts (c, false)), .inl (c, 2), .inl (c, 5)]]

/-- Only these bits are at an inner point. -/
theorem exists_incidence {b : D.Bit cuts} {c : Fin D.numCrossings} {k : Fin 4}
    (h : D.srcSpot cuts b = .inl (c, k) ∨ D.tgtSpot cuts b = .inl (c, k)) :
    ∃ i, D.incidence cuts c k i = b := by
  rcases b with ⟨c', i⟩ | u
  · rcases h with h | h <;> fin_cases i <;> simp [srcSpot, tgtSpot] at h <;>
      obtain ⟨rfl, rfl⟩ := h <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩
  · rcases h with h | h
    · by_cases hs : ∃ x, D.startBit cuts x = u
      · obtain ⟨⟨c', l⟩, rfl⟩ := hs
        rw [D.srcSpot_startBit cuts] at h
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Sum.inl_injective h)
        cases l <;> exact ⟨0, rfl⟩
      · simp [D.srcSpot_of_not_start cuts hs] at h
    · simp [tgtSpot] at h

/-- With colours one, three bits that show meet only at the ends of a thick upright. -/
theorem exists_incidence_of_three (hD : ∀ e, D.colour e = 1) {r : D.State} {s : D.Spot cuts}
    (b : Fin 3 → D.Bit cuts) (hb : Function.Injective b)
    (hshow : ∀ i, D.bitThickness cuts r (b i) ≠ 0)
    (hat : ∀ i, D.srcSpot cuts (b i) = s ∨ D.tgtSpot cuts (b i) = s) :
    ∃ c k, (k = 0 ∨ k = 3) ∧ s = .inl (c, k) ∧
      ∃ σ : Fin 3 → Fin 3, Function.Injective σ ∧ ∀ i, b i = D.incidence cuts c k (σ i) := by
  rcases s with ⟨c, k⟩ | t
  · choose σ hσ using fun i => D.exists_incidence cuts (hat i)
    have hσi : Function.Injective σ := fun i j e => hb (by rw [← hσ i, ← hσ j, e])
    refine ⟨c, k, ?_, rfl, σ, hσi, fun i => (hσ i).symm⟩
    have hall : ∀ j, D.bitThickness cuts r (D.incidence cuts c k j) ≠ 0 := fun j => by
      obtain ⟨i, rfl⟩ := (Finite.injective_iff_surjective.1 hσi) j
      exact hσ i ▸ hshow i
    have hr : (r c : ℕ) ≤ 1 := by
      have h := (r c).isLt
      simp only [leftColour, rightColour, hD] at h
      omega
    obtain ⟨v, hv⟩ : ∃ v : ℕ, (r c : ℕ) = v := ⟨_, rfl⟩
    have hl : D.leftColour c = 1 := hD _
    have hrt : D.rightColour c = 1 := hD _
    obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    · exact .inl rfl
    · have h₁ := hall 1
      have h₂ := hall 2
      simp [incidence, bitThickness, bitPiece, pieceThickness, ladderLabel, rung, hl, hrt,
        hv] at h₁ h₂
      omega
    · have h₁ := hall 1
      have h₂ := hall 2
      simp [incidence, bitThickness, bitPiece, pieceThickness, ladderLabel, rung, hl, hrt,
        hv] at h₁ h₂
      omega
    · exact .inr rfl
  · classical
    obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i => decide (D.srcSpot cuts (b i) = .inr t)) (by simp)
    refine absurd (hb ?_) hij
    by_cases hi : D.srcSpot cuts (b i) = .inr t
    · exact D.eq_of_srcSpot_eq_inr cuts hi (by simpa [hi] using he)
    · have hj : ¬ D.srcSpot cuts (b j) = .inr t := fun hj => by simp [hi, hj] at he
      have key : ∀ {b : D.Bit cuts}, D.tgtSpot cuts b = .inr t → b = .inr t := by
        rintro (⟨c, l⟩ | u) hu
        · fin_cases l <;> simp [tgtSpot] at hu
        · exact congrArg Sum.inr (Sum.inr_injective hu)
      rw [key ((hat i).resolve_left hi), key ((hat j).resolve_left hj)]

open Classical in
/-- The other spot of a bit at a spot. -/
noncomputable def otherSpot (s : D.Spot cuts) (b : D.Bit cuts) : D.Spot cuts :=
  if D.srcSpot cuts b = s then D.tgtSpot cuts b else D.srcSpot cuts b

/-- The way along a bit from an inner point. -/
noncomputable def arm (c : Fin D.numCrossings) (k : Fin 4) (i : Fin 3) : ℝ × ℝ :=
  D.spotPoint cuts (D.otherSpot cuts (.inl (c, k)) (D.incidence cuts c k i)) -
    D.spotPoint cuts (.inl (c, k))

/-- At both ends of a thick upright the three bits turn left, in every diagram. -/
theorem turnsLeft_arm (c : Fin D.numCrossings) {k : Fin 4} (hk : k = 0 ∨ k = 3) :
    TurnsLeft (D.arm cuts c k 0) (D.arm cuts c k 1) (D.arm cuts c k 2) := by
  classical
  rcases hk with rfl | rfl
  · have e : D.arm cuts c 0 0 = D.node c 0 - D.node c 4 ∧
        D.arm cuts c 0 1 = D.node c 5 - D.node c 4 ∧
        D.arm cuts c 0 2 = D.node c 7 - D.node c 4 := by
      have h0 := D.spotPoint_srcSpot cuts (.inl (c, 0))
      refine ⟨?_, ?_, ?_⟩
      · simp [arm, incidence, otherSpot, srcSpot, spotPoint] at h0 ⊢
        rw [h0]
        simp [bitTail, bitLow, bitPiece, pieceTail, ladderSource]
      · simp [arm, incidence, otherSpot, srcSpot, spotPoint]
      · simp [arm, incidence, otherSpot, srcSpot, tgtSpot, spotPoint]
    rw [e.1, e.2.1, e.2.2]
    exact D.turnsLeft_node_four c
  · have e : D.arm cuts c 3 0 =
          ((cuts (D.strand (c, false)) : ℝ) + 1)⁻¹ • (D.node c 3 - D.node c 7) ∧
        D.arm cuts c 3 1 = D.node c 4 - D.node c 7 ∧
        D.arm cuts c 3 2 = D.node c 6 - D.node c 7 := by
      refine ⟨?_, ?_, ?_⟩
      · have hs := D.srcSpot_startBit cuts (c, false)
        simp [startBit] at hs
        simp [arm, incidence, otherSpot, hs, tgtSpot, spotPoint, bitHead,
          bitHigh, bitPiece, startBit, D.carrier_strand, pieceTail, pieceHead, ladderSource,
          ladderTarget, AffineMap.lineMap_apply_module']
      · simp [arm, incidence, otherSpot, srcSpot, spotPoint]
      · simp [arm, incidence, otherSpot, srcSpot, tgtSpot, spotPoint]
    rw [e.1, e.2.1, e.2.2, ← one_smul ℝ (D.node c 4 - D.node c 7),
      ← one_smul ℝ (D.node c 6 - D.node c 7),
      turnsLeft_smul_each (inv_pos.2 (by positivity)) one_pos one_pos]
    exact D.turnsLeft_node_seven c

end DrawnDiagram

end GlFoam
