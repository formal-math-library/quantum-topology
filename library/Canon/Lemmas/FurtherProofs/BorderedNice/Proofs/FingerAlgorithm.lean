/-
Unmarked faces become bigons and squares by fingers alone.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Algorithm
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.SideMarks

/-!
# Fingers alone make bigons and squares

The algorithm of Sarkar and Wang uses fingers, and a slide when a worst face with six darts is
closed up by a chain of squares.  The circle it slides over has a side without marked faces.  So if
every side of every beta line meets a marked face, which fingers arrange once and for all, then the
algorithm goes through with fingers, that is by isotopies of the beta circles.

## Main results

* `FurtherProofs.BorderedNice.not_returns`: no slide is needed.
* `FurtherProofs.BorderedNice.exists_half_le_two`: the algorithm.
-/

noncomputable section

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap Sutured.Nice

namespace FurtherProofs.BorderedNice

/-- If every side meets a marked face, no chain of far squares leads from one edge of a worst face
to the next one. -/
theorem not_returns {L : LineMap} {t : L.toMap.Dart} (ht : IsWorst L t) (hL : IsSided L.toMap) :
    ¬ Returns L t 1 2 := by
  rintro ⟨N, hs, he⟩
  have hd : (farMap L (L.distAcross t)).dist t = 0 :=
    Nat.le_zero.1 (Reach.dist_le (.marked (ht.not_isFar (.refl t))))
  obtain ⟨x, hx, hm⟩ := hL (L.toMap.sA (L.toMap.corner t 1))
  have hface : L.toMap.SameFace t (L.toMap.sA (L.toMap.corner t 1)) :=
    sameFace_sA_right.2 (sameFace_corner t 1)
  rcases IsChain.side_cases (M := farMap L (L.distAcross t)) (t := t) (j := 1) (N := N)
    (hd ▸ hs.isChain) he hx with rfl | rfl | h
  · exact ht.isBad.1 (hface.marked_iff.2 hm)
  · exact ht.isBad.1 ((sameFace_corner t 2).marked_iff.2 hm)
  · rw [hd] at h
    exact (isPassable_farMap.1 h).1 hm

/-- What the algorithm needs of a class of maps with fixed lines: it is closed under fingers of free
beta edges, all alpha lines are fixed, every face is reached from a marked one across free beta
edges, and across alpha edges, and each side of a beta line meets a marked face or has a free
edge. -/
structure IsFingerClass (P : LineMap → Prop) : Prop where
  /-- Fingers of free beta edges stay in the class. -/
  poke : ∀ {L : LineMap}, P L → ∀ {t a : L.toMap.Dart} (h : L.toMap.CanPush t fun _ : Fin 1 => a),
    L.toMap.SameFace t a → ¬ L.fixedB t → P (L.poke h)
  /-- Faces are reached across free beta edges. -/
  isCoveredAcross : ∀ {L}, P L → L.IsCoveredAcross
  /-- Faces are reached across alpha edges. -/
  isCovered_swap : ∀ {L}, P L → (swapMap L.toMap).IsCovered
  /-- All alpha lines are fixed. -/
  fixedA : ∀ {L}, P L → ∀ x, L.fixedA x
  /-- The two sides of a beta line are fixed together. -/
  fixedB_fB : ∀ {L}, P L → ∀ x, L.fixedB (L.toMap.fB x) ↔ L.fixedB x
  /-- The two ends of a beta edge are fixed together. -/
  fixedB_sB : ∀ {L}, P L → ∀ x, L.fixedB (L.toMap.sB x) ↔ L.fixedB x
  /-- The side of a fixed beta edge meets a marked face or has a free edge. -/
  side : ∀ {L}, P L → ∀ x, L.fixedB x → ∃ y ∈ L.toMap.side x, L.toMap.marked y ∨ ¬ L.fixedB y

variable {P : LineMap → Prop} (hP : IsFingerClass P) {L : LineMap}
include hP

/-- With a bad face some fingers lower the complexity, if every side meets a marked face. -/
theorem exists_complexity_lt (hL : P L) (hside : IsSided L.toMap) (hbad : ∃ x, L.toMap.IsBad x) :
    ∃ L', P L' ∧ IsSided L'.toMap ∧ L'.complexity < L.complexity := by
  classical
  have hcov := hP.isCoveredAcross hL
  have hA := hP.fixedA hL
  have hB := hP.fixedB_fB hL
  have hBs := hP.fixedB_sB hL
  have hA' : ∀ x, L.fixedA (L.toMap.fA x) ↔ L.fixedA x := fun x => iff_of_true (hA _) (hA x)
  have hfinger : ∀ {u}, IsWorst L u → HasFinger L u →
      ∃ L', P L' ∧ IsSided L'.toMap ∧ L'.complexity < L.complexity := fun hu ⟨I, hI⟩ => by
    suffices key : ∀ {M}, Relation.ReflTransGen BetaFinger L M → P M ∧ IsSided M.toMap from
      ⟨_, (key hI).1, (key hI).2, I.complexity_lt hu hcov hA' hB hBs⟩
    intro M hM
    induction hM with
    | refl => exact ⟨hL, hside⟩
    | tail _ s ih =>
      obtain ⟨h, hs, free, -⟩ := s
      exact ⟨hP.poke ih.1 h hs free, ih.2.poke h⟩
  have hend : ∀ {u}, IsWorst L u → EndsOutside L u 0 →
      ∃ L', P L' ∧ IsSided L'.toMap ∧ L'.complexity < L.complexity := fun {u} hu h₀ =>
    hfinger hu ((exists_finger_or_band hu h₀).resolve_right fun h => not_returns hu hside h.2)
  -- a worst face, left by a free edge
  obtain ⟨x, hx, hmax⟩ :=
    Set.exists_max_image {x | L.toMap.IsBad x} L.distAcross (Set.toFinite _) hbad
  obtain ⟨y, ⟨hy, hyd⟩, hmin⟩ :=
    Set.exists_min_image {y | L.toMap.IsBad y ∧ L.distAcross y = L.distAcross x}
      L.toMap.badness (Set.toFinite _) ⟨x, hx, rfl⟩
  obtain ⟨t, hyt, hc⟩ := LineMap.exists_cross hcov hA' hB hy.1
  obtain ⟨hfree, hd⟩ := hc.resolve_left fun hc => hc.1 (hA t)
  have htd : L.distAcross t = L.distAcross y := (LineMap.distAcross_congr hyt).symm
  have ht : IsWorst L t :=
    { isBad := hyt.isBad_iff.1 hy
      dist_le := fun z hz => by rw [htd, hyd]; exact hmax z hz
      badness_le := fun z hz hzd => by
        rw [hyt.badness_eq]
        exact hmin z ⟨hz, by rw [hzd, htd, hyd]⟩
      free := hfree
      dist_fB := hd.trans htd.symm }
  obtain ⟨j, hj, h⟩ := exists_outside ht (hP.isCovered_swap hL)
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · exact hend ht h
  by_cases hjn : j + 1 < L.toMap.half t
  · exact hfinger ht (hasFinger_of_middle ht hj0 hjn h)
  · obtain rfl : j = L.toMap.half t - 1 := by omega
    exact hend (ht.sB hBs) h.sB

/-- **Fingers alone leave only bigons and squares off the marked faces.** -/
theorem exists_half_le_two (hL : P L) :
    ∃ L', P L' ∧ ∀ x, ¬ L'.toMap.marked x → L'.toMap.half x ≤ 2 := by
  obtain ⟨L₀, hL₀, hside⟩ := exists_isSided hP.poke hP.isCovered_swap hP.side hL
  suffices key : ∀ c, ∀ L, P L → IsSided L.toMap → L.complexity = c →
      ∃ L', P L' ∧ ∀ x, ¬ L'.toMap.marked x → L'.toMap.half x ≤ 2 from key _ L₀ hL₀ hside rfl
  intro c
  induction c using WellFoundedLT.induction with
  | _ c ih =>
    intro L hL hside hc
    by_cases hbad : ∃ x, L.toMap.IsBad x
    · obtain ⟨L', hL', hside', hlt⟩ := exists_complexity_lt hP hL hside hbad
      exact ih _ (hc ▸ hlt) L' hL' hside' rfl
    · push Not at hbad
      exact ⟨L, hL, fun x hx => not_lt.1 fun hh => hbad x ⟨hx, hh⟩⟩

end FurtherProofs.BorderedNice
