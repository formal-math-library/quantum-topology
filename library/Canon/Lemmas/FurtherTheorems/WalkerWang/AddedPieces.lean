/-
The gaps between plaquette curves after one more curve is added.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.AddedCurve

/-!
# The gaps after a curve is added

When a closed path between plaquette curves is added to them, each gap that it crosses is divided in
two. All other gaps stay as they are.

## Main definitions

* `FurtherTheorems.WalkerWang.GapLoop.curves`: the curves together with the path.
* `FurtherTheorems.WalkerWang.GapLoop.firstPart`, `FurtherTheorems.WalkerWang.GapLoop.lastPart`: the parts
  of a gap.
-/

open CombinatorialMapB Equiv Function LatticeConjectures LatticeConjectures.PlaquetteCurves

namespace FurtherTheorems.WalkerWang

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} {L : PlaquetteCurves Γ P}

/-- Let each gap have a value at its start and one at its end, which agree at all gaps round an edge
but the one next to a flag `f`. Then the value beyond this gap is that next to the neighbour of
`f`. -/
theorem apply_otherCell {α : Type*} {lo hi : L.Gap → α}
    (h0 : ∀ d t, lo ⟨d, false, !t, 0⟩ = lo ⟨d, false, t, 0⟩)
    (hlast : ∀ d t, hi ⟨d, false, !t, Fin.last _⟩ = hi ⟨d, false, t, Fin.last _⟩)
    {φ : L.Flag → α} (hφ : ∀ x hx, φ (⟨x, hx⟩, true) = lo (gapAfter L x) ∧
      φ (⟨x, hx⟩, false) = hi (gapBefore L x)) :
    ∀ f : L.Flag, (∀ g : L.Gap, g.1 = f.1.1.1 → g.2.1 = false → g ≠ L.sidedGap (f.1.1, f.2) →
      lo g = hi g) → φ (L.otherCell f) =
        bif f.2 then hi (L.sidedGap (f.1.1, f.2)) else lo (L.sidedGap (f.1.1, f.2))
  | (⟨⟨d, false, t, i⟩, _⟩, true), h => by
    have hi' : (i : ℕ) < L.mid (Γ.edge d) t := i.isLt
    have hg : L.sidedGap (⟨d, false, t, i⟩, true) = ⟨d, false, t, i.succ⟩ := rfl
    simp only [otherCell, cond_true]
    rw [hg]
    by_cases h₁ : (i : ℕ) + 1 < L.mid (Γ.edge d) t
    · rw [dif_pos h₁, (hφ _ _).2]
      exact congrArg hi (gap_ext L rfl rfl)
    have hl : (⟨d, false, t, i.succ⟩ : L.Gap) = ⟨d, false, t, Fin.last _⟩ :=
      gap_ext L rfl (by simp; omega)
    rw [dif_neg h₁, hl, ← hlast]
    have hne : ∀ i, (⟨d, false, !t, i⟩ : L.Gap) ≠ ⟨d, false, t, Fin.last _⟩ := fun i e =>
      Bool.not_ne_self t (congrArg (fun g : L.Gap => g.2.2.1) e)
    rw [hg, hl] at h
    by_cases h₂ : 0 < L.mid (Γ.edge d) (!t)
    · rw [dif_pos h₂, (hφ _ _).1, ← h _ rfl rfl (hne _)]
      exact congrArg lo (gap_ext L rfl (by simp; omega))
    · have h₃ : (⟨d, false, !t, Fin.last _⟩ : L.Gap) = ⟨d, false, !t, 0⟩ :=
        gap_ext L rfl (by simp; omega)
      rw [dif_neg h₂, (hφ _ _).2, h₃, ← h _ rfl rfl (hne _), h0, h _ rfl rfl fun e => ?_]
      · rfl
      · have := congrArg (fun g : L.Gap => (g.2.2.2 : ℕ)) e
        simp at this
        omega
  | (⟨⟨d, false, t, i⟩, _⟩, false), h => by
    have hi' : (i : ℕ) < L.mid (Γ.edge d) t := i.isLt
    have hg : L.sidedGap (⟨d, false, t, i⟩, false) = ⟨d, false, t, i.castSucc⟩ := rfl
    simp only [otherCell, cond_false]
    rw [hg]
    by_cases h₁ : 0 < (i : ℕ)
    · rw [if_pos h₁, (hφ _ _).1]
      exact congrArg lo (gap_ext L rfl (by simp; omega))
    have hl : (⟨d, false, t, i.castSucc⟩ : L.Gap) = ⟨d, false, t, 0⟩ :=
      gap_ext L rfl (by simp; omega)
    rw [if_neg h₁, hl, ← h0]
    have hne : ∀ i, (⟨d, false, !t, i⟩ : L.Gap) ≠ ⟨d, false, t, 0⟩ := fun i e =>
      Bool.not_ne_self t (congrArg (fun g : L.Gap => g.2.2.1) e)
    rw [hg, hl] at h
    by_cases h₂ : 0 < L.mid (Γ.edge d) (!t)
    · rw [dif_pos h₂, (hφ _ _).2, h _ rfl rfl (hne _)]
      rfl
    · have h₃ : (⟨d, false, !t, 0⟩ : L.Gap) = ⟨d, false, !t, Fin.last _⟩ :=
        gap_ext L rfl (by simp; omega)
      rw [dif_neg h₂, (hφ _ _).1, h₃, h _ rfl rfl (hne _), hlast, ← h _ rfl rfl fun e => ?_]
      · exact congrArg lo (gap_ext L rfl (by simp; omega))
      · have := congrArg (fun g : L.Gap => (g.2.2.2 : ℕ)) e
        simp at this
        omega
  | (⟨⟨_, true, _, _⟩, h⟩, _), _ => nomatch h

namespace OrderedSystem

variable {Y Q : Type*} [Fintype Y] (S : OrderedSystem Γ Y Q)

open Classical in
/-- The gap between the points of a side that are below a height and the others. -/
noncomputable def cutGap (a : D × Bool × Bool) (m : ℤ) : (ofSystem S.numbered).Gap :=
  ⟨a.1, a.2.1, a.2.2, ⟨((S.onSide a).filter fun z => S.height z < m).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (S.card_onSide a.1 a.2.1 a.2.2).le)⟩⟩

variable {S}

/-- The gap after a point. -/
theorem gapAfter_point (y : Y) :
    gapAfter (ofSystem S.numbered) (S.point y) = S.cutGap (S.side y) (S.height y + 1) := by
  classical
  refine gap_ext _ rfl ?_
  change S.index y + 1 = ((S.onSide (S.side y)).filter fun z => S.height z < S.height y + 1).card
  rw [show ((S.onSide (S.side y)).filter fun z => S.height z < S.height y + 1) =
      insert y ((S.onSide (S.side y)).filter fun z => S.height z < S.height y) from ?_,
    Finset.card_insert_of_notMem (by simp)]
  · rfl
  · ext z
    simp only [Finset.mem_filter, Finset.mem_insert, mem_onSide, Int.lt_add_one_iff]
    refine ⟨fun hz => hz.2.eq_or_lt.imp (S.ext hz.1) fun h => ⟨hz.1, h⟩, ?_⟩
    rintro (rfl | hz)
    exacts [⟨rfl, le_rfl⟩, ⟨hz.1, hz.2.le⟩]

variable {a : D × Bool × Bool} {m : ℤ}

/-- Where there is no point, the gap does not change. -/
theorem cutGap_succ (h : ∀ z, S.side z = a → S.height z ≠ m) :
    S.cutGap a (m + 1) = S.cutGap a m := by
  classical
  refine gap_ext _ rfl (congrArg Finset.card (Finset.filter_congr fun z hz => ?_))
  have := h z (mem_onSide.1 hz)
  omega

/-- Below all points is the first gap. -/
theorem cutGap_zero (h : ∀ z, S.side z = a → m ≤ S.height z) :
    S.cutGap a m = ⟨a.1, a.2.1, a.2.2, 0⟩ := by
  classical
  refine gap_ext _ rfl (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun z hz => ?_))
  exact not_lt.2 (h z (mem_onSide.1 hz))

/-- Above all points is the last gap. -/
theorem cutGap_last (h : ∀ z, S.side z = a → S.height z < m) :
    S.cutGap a m = ⟨a.1, a.2.1, a.2.2, Fin.last _⟩ := by
  classical
  refine gap_ext _ rfl ?_
  change ((S.onSide a).filter fun z => S.height z < m).card = _
  rw [Finset.filter_true_of_mem fun z hz => h z (mem_onSide.1 hz)]
  exact S.card_onSide a.1 a.2.1 a.2.2

end OrderedSystem

namespace GapLoop

variable {n : ℕ} (c : GapLoop L n) (hL : ∀ p, ∀ x ∈ L.loop p, ∀ y ∈ L.loop p, x.2.1 = false →
    y.2.1 = false → Γ.edge x.1 = Γ.edge y.1 → x = y) (hc : (c.gap (Fin.last n)).2.1 = false)

/-- All curves, with the path as the last one. -/
noncomputable abbrev curves : PlaquetteCurves Γ (Option P) := ofSystem (c.system hL hc).numbered

/-- A point of the old curves or of the path as one of all curves. -/
noncomputable def point (y : Γ.SidePoint L.mid L.corner ⊕ Fin (n + 1) × Bool) :
    Γ.SidePoint (c.curves hL hc).mid (c.curves hL hc).corner :=
  (c.system hL hc).point y

/-- The same point from the other side. -/
theorem joinPoint_point (y : Γ.SidePoint L.mid L.corner ⊕ Fin (n + 1) × Bool) :
    joinPoint (c.point hL hc y) = c.point hL hc (join y) :=
  OrderedSystem.joinPoint_point (S := c.system hL hc) y

/-- The other end of a chord. -/
theorem chord_point (y : Γ.SidePoint L.mid L.corner ⊕ Fin (n + 1) × Bool) :
    (c.curves hL hc).chord (c.point hL hc y) = c.point hL hc (chord y) :=
  OrderedSystem.numberedChord_point (S := c.system hL hc) y

/-- The first part of a gap between the old curves. -/
noncomputable def firstPart (g : L.Gap) : (c.curves hL hc).Gap :=
  (c.system hL hc).cutGap (g.1, g.2.1, g.2.2.1) (2 * g.2.2.2 : ℕ)

/-- The last part of a gap between the old curves. -/
noncomputable def lastPart (g : L.Gap) : (c.curves hL hc).Gap :=
  (c.system hL hc).cutGap (g.1, g.2.1, g.2.2.1) (2 * g.2.2.2 + 1 : ℕ)

/-- The first part of the gap after an old point. -/
theorem firstPart_gapAfter (x : Γ.SidePoint L.mid L.corner) : c.firstPart hL hc (gapAfter L x) =
    gapAfter (c.curves hL hc) (c.point hL hc (Sum.inl x)) :=
  (congrArg ((c.system hL hc).cutGap _) (by
    change ((2 * (x.2.2.2 + 1 : ℕ) : ℕ) : ℤ) = ((2 * x.2.2.2 + 1 : ℕ) : ℤ) + 1
    push_cast
    ring)).trans (OrderedSystem.gapAfter_point (S := c.system hL hc) (Sum.inl x)).symm

/-- The first part of a gap that the path crosses. -/
theorem firstPart_place (k : Fin (n + 1) × Bool) : c.firstPart hL hc (c.place k) =
    gapBefore (c.curves hL hc) (c.point hL hc (Sum.inr k)) :=
  rfl

/-- The last part of a gap that the path crosses. -/
theorem lastPart_place (k : Fin (n + 1) × Bool) : c.lastPart hL hc (c.place k) =
    gapAfter (c.curves hL hc) (c.point hL hc (Sum.inr k)) :=
  (congrArg ((c.system hL hc).cutGap _) (Nat.cast_succ _)).trans
    (OrderedSystem.gapAfter_point (S := c.system hL hc) (Sum.inr k)).symm

/-- A gap that the path does not cross has one part. -/
theorem lastPart_eq_firstPart {g : L.Gap} (hg : ∀ k, c.place k ≠ g) :
    c.lastPart hL hc g = c.firstPart hL hc g := by
  refine (congrArg ((c.system hL hc).cutGap _) (Nat.cast_succ _)).trans
    (OrderedSystem.cutGap_succ fun z hz h => ?_)
  replace h : c.number z = 2 * g.2.2.2 := Int.ofNat_inj.1 h
  obtain x | k := z
  · change 2 * (x.2.2.2 : ℕ) + 1 = _ at h
    omega
  · refine hg k ?_
    change ((c.place k).1, (c.place k).2.1, (c.place k).2.2.1) = _ at hz
    change 2 * ((c.place k).2.2.2 : ℕ) = _ at h
    revert hz h
    generalize c.place k = g'
    obtain ⟨d, s, t, i⟩ := g
    obtain ⟨d', s', t', i'⟩ := g'
    intro hz h
    obtain ⟨rfl, rfl, rfl⟩ : d' = d ∧ s' = s ∧ t' = t := by simpa using hz
    exact gap_ext L rfl (by simpa using h)

/-- The first gap of a side. -/
theorem firstPart_zero (d : D) (s t : Bool) :
    c.firstPart hL hc ⟨d, s, t, 0⟩ = ⟨d, s, t, 0⟩ :=
  OrderedSystem.cutGap_zero fun _ _ => Int.natCast_nonneg _

/-- The last gap of a side. -/
theorem lastPart_last (d : D) (s t : Bool) :
    c.lastPart hL hc ⟨d, s, t, Fin.last _⟩ = ⟨d, s, t, Fin.last _⟩ :=
  OrderedSystem.cutGap_last fun z hz => by
    have h := (c.side_join z).2.2
    rw [show c.side z = (d, s, t) from hz] at h
    exact Int.ofNat_lt.2 (Nat.lt_succ_of_le h)

end GapLoop

end FurtherTheorems.WalkerWang
