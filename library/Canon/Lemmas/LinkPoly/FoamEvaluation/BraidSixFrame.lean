/-
The arcs of four crossings in a drawn braid closure.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidSixProgram
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidTriangles
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidWebColourings
import Canon.Lemmas.LinkPoly.FoamEvaluation.LocalWalkContraction

/-!
# The frame of the six-valent program in a braid closure

Neighbouring letters `a`, `a + 1`, `a`, `a + 1` of a braid word have the arcs of the six-valent
program between their crossings, and these arcs stay strictly between the rows of the first and
the last of the four.  So a history along the program keeps the colours at the levels outside.

* `GlFoam.BraidDrawing.isArcFrame_six`: the arcs.
* `GlFoam.BraidDrawing.levels_eq_of_history_six`: the levels outside.
-/

namespace GlFoam

namespace BraidSix

/-- An arc between the crossings runs forward at one position, to the next crossing that touches
this position. -/
theorem inner_forward : ∀ x ∈ inner, x.1 < (next x).1 ∧
    (position (next x).1).val + (next x).2.toNat = (position x.1).val + (!x.2).toNat ∧
    ∀ y, x.1 < y → y < (next x).1 → (position y).val ≠ (position x.1).val + (!x.2).toNat ∧
      (position y).val + 1 ≠ (position x.1).val + (!x.2).toNat := by
  decide +kernel

/-- The walks leave crossings along arcs between them and avoid the first two pieces of the first
crossing. -/
theorem walk_within : ∀ back, ∀ t ∈ (program back).flatMap ChainStep.walk,
    (t.crossing = 0 → 2 ≤ t.piece.val) ∧
      ∀ l, LocalStep.exitSide t.piece = some l → (t.crossing, l) ∈ inner := by
  decide +kernel

/-- Either program has five walks. -/
theorem length_program : ∀ back, (program back).length = 5 := by
  decide

end BraidSix

namespace BraidDrawing

variable {m : ℕ} {w : List (Fin (m - 1) × Bool)}

/-- The segments inside an arc that leads forward lie between the rows of its two crossings. -/
theorem exists_seg_of_lt_arcLength {d d' : Fin w.length} {l : Bool} (hlt : d < d')
    (ht : Braid.Touches w (bif l then lo w d else hi w d).1 d') :
    ∀ k < (diagram w).arcLength (d, l), ∃ j,
      (diagram w).succEdge^[k + 1] ((diagram w).strand (d, l)) =
          seg w j (bif l then lo w d else hi w d) ∧
        2 * d.1 < j.1 ∧ j.1 < 2 * d'.1 := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨rowBelow w d, ?_, by simp only [rowBelow]; omega, by
      simp only [rowBelow]; omega⟩
    refine (diagram w).follows_iff.1 ?_
    cases l
    · rw [show (diagram w).strand (d, false) = seg w (row w d) (lo w d) from rightStrand_eq w d,
        follows_seg_iff, next_row, shift_lo]
      rfl
    · rw [show (diagram w).strand (d, true) = seg w (row w d) (hi w d) from leftStrand_eq w d,
        follows_seg_iff, next_row, shift_hi]
      rfl
  | succ k ih =>
    intro hk
    obtain ⟨j, he, h₁, h₂⟩ := ih (by omega)
    have hp : (diagram w).IsPlain (seg w j (bif l then lo w d else hi w d)) :=
      he ▸ (diagram w).isPlain_iterate (by omega)
    have hs : (diagram w).succEdge^[k + 1 + 1] ((diagram w).strand (d, l)) =
        seg w (next w j) (bif l then lo w d else hi w d) := by
      rw [Function.iterate_succ_apply', he]
      exact (diagram w).follows_iff.1 (follows_of_isPlain w hp)
    have hn : (next w j).1 = j.1 + 1 := next_val w (by have := d'.isLt; omega)
    refine ⟨_, hs, by omega, ?_⟩
    by_contra hge
    have h := (diagram w).isPlain_iterate hk
    rw [hs, isPlain_seg_iff] at h
    exact h d' (by omega) ht

variable {c : Fin 4 → Fin w.length} {a p : ℕ} (hc : ∀ x, (c x : ℕ) = p + x)
  (ha : ∀ x, ((w.get (c x)).1 : ℕ) = a + BraidSix.position x)

include ha in
/-- The position at which an arc between the crossings runs. -/
theorem arcPosition_six (x : Fin 4 × Bool) :
    (bif x.2 then lo w (c x.1) else hi w (c x.1)).val =
      a + (BraidSix.position x.1).val + (!x.2).toNat := by
  obtain ⟨i, l⟩ := x
  cases l
  · simp only [cond_false, hi, ha]
    rfl
  · simp only [cond_true, lo, ha]
    rfl

include ha in
/-- The crossing where such an arc ends touches its position. -/
theorem touches_next_six {x : Fin 4 × Bool} (hx : x ∈ BraidSix.inner) :
    Braid.Touches w (bif x.2 then lo w (c x.1) else hi w (c x.1)).val
      (c (BraidSix.next x).1) := by
  have h := (BraidSix.inner_forward x hx).2.1
  rw [Braid.Touches, arcPosition_six ha x, ha]
  cases hl : (BraidSix.next x).2 <;> simp only [hl, Bool.toNat_false, Bool.toNat_true] at h <;>
    omega

include hc in
/-- Neighbouring letters are different. -/
theorem injective_six : Function.Injective c := fun x y e => Fin.ext (by
  have := congrArg Fin.val e
  rw [hc, hc] at this
  omega)

include hc ha in
/-- **The four crossings have the arcs of the six-valent program.** -/
theorem isArcFrame_six :
    (diagram w).IsArcFrame c BraidSix.next BraidSix.inner where
  uncoloured e := colour_diagram w e
  injective := injective_six hc
  arcEnd_eq x hx := by
    obtain ⟨hlt, hpos, hno⟩ := BraidSix.inner_forward x hx
    refine arcEnd_eq w (c' := c (BraidSix.next x).1) (l' := (BraidSix.next x).2) (Fin.ext ?_)
      ⟨touches_next_six ha hx, .inl ⟨?_, fun d hd hd' ht => ?_⟩⟩
    · rw [arcPosition_six ha x]
      cases hl : (BraidSix.next x).2 <;>
        simp only [hl, Bool.toNat_false, Bool.toNat_true] at hpos <;>
        simp only [cond_false, cond_true, lo, hi, ha] <;> omega
    · rw [Fin.lt_def, hc, hc]
      omega
    · rw [Fin.lt_def, hc] at hd hd'
      have := (BraidSix.next x).1.isLt
      obtain ⟨y, rfl⟩ : ∃ y, c y = d := ⟨⟨d.val - p, by omega⟩, Fin.ext (by
        rw [hc]
        dsimp only
        omega)⟩
      rw [hc] at hd hd'
      obtain ⟨h₁, h₂⟩ := hno y (by rw [Fin.lt_def]; omega) (by rw [Fin.lt_def]; omega)
      rw [Braid.Touches, arcPosition_six ha x, ha] at ht
      omega

include hc ha in
/-- A piece that starts at a level outside the four letters is in no walk of the program. -/
theorem notMem_six {back : Bool} {l : ℕ} (hl : l ≤ p ∨ p + 4 ≤ l) {x : (diagram w).Piece}
    {j : Fin (turn w)} {q : Fin m} (hj : j.1 = 2 * l) (hx : tailPt w x = .inl (j, q)) :
    ∀ s ∈ BraidSix.program back, ∀ u ∈ (diagram w).localWalk c s.walk, u.1 ≠ x := by
  intro s hs u hu e
  obtain ⟨t, ht, hu⟩ := List.mem_flatMap.1 hu
  obtain ⟨hfirst, hexit⟩ := BraidSix.walk_within back t
    (List.mem_flatMap.2 ⟨s, hs, ht⟩)
  obtain ⟨-, hu | hu⟩ := DrawnDiagram.mem_localBlock.1 hu
  · subst e
    rw [hu] at hx
    have hkey : tailPt w (.inr (c t.crossing, t.piece)) =
        ladderPt w (c t.crossing) (ladderSource t.piece) := rfl
    rw [hkey] at hx
    have hcx := hc t.crossing
    have := t.crossing.isLt
    revert hfirst hx
    generalize t.piece = k
    intro hfirst hx
    obtain ⟨h₁, h₂⟩ : j.1 = 2 * (c t.crossing).1 ∧ k.val < 2 := by
      fin_cases k <;> simp [ladderPt, ladderSource] at hx ⊢ <;> simp [← hx.1, row]
    have : t.crossing.val ≠ 0 := fun h0 => by have := hfirst (Fin.ext h0); omega
    omega
  · rw [e] at hu
    obtain ⟨b, hb, hz⟩ := DrawnDiagram.of_mem_localRun hu
    have hin := hexit b hb
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hz
    obtain ⟨j', he, h₁, h₂⟩ := exists_seg_of_lt_arcLength
      (d' := c (BraidSix.next (t.crossing, b)).1) (by
        have := (BraidSix.inner_forward _ hin).1
        rw [Fin.lt_def, hc, hc]
        omega)
      (touches_next_six ha hin) k (List.mem_range.1 hk)
    rw [he, tailPt_seg, Sum.inl.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, -⟩ := hx
    rw [hc] at h₁ h₂
    have := (BraidSix.next (t.crossing, b)).1.isLt
    omega

include hc ha in
/-- **A history along the program keeps the colours at the levels outside the four letters.** -/
theorem levels_eq_of_history_six {N : ℕ} {r r' : (diagram w).State} {g : (diagram w).Piece → ℕ}
    {back : Bool} {A : List (Fin N)} {κ : ℕ → (diagram w).Piece → Finset (Fin N)}
    {al be : Fin (w.length + 1) → Fin m → Fin N}
    (h : DrawnDiagram.IsPigmentHistory c g (BraidSix.program back) A κ)
    (h₀ : κ 0 = pieceColour w N r al) (h₅ : κ 5 = pieceColour w N r' be)
    (l : Fin (w.length + 1)) (hl : (l : ℕ) ≤ p ∨ p + 4 ≤ (l : ℕ)) : al l = be l := by
  funext q
  have hlt : 2 * l.1 < turn w := by have := l.isLt; simp only [turn]; omega
  obtain ⟨x, hx, hr, hr'⟩ : ∃ x, tailPt w x = .inl (⟨2 * l.1, hlt⟩, q) ∧
      (diagram w).pieceThickness r x ≠ 0 ∧ (diagram w).pieceThickness r' x ≠ 0 := by
    by_cases hp : (diagram w).IsPlain (seg w ⟨2 * l.1, hlt⟩ q)
    · exact ⟨_, tailPt_seg w _ q, (thickness_seg w r _).2 hp, (thickness_seg w r' _).2 hp⟩
    · obtain ⟨d, hd, rfl | rfl⟩ := (not_isPlain_seg_iff w _ q).1 hp
      · refine ⟨.inr (d, 1), by simp [tailPt, ladderPt, ladderSource, hd], ?_, ?_⟩ <;>
          (rw [thickness_ladder]; split_ifs <;> decide)
      · refine ⟨.inr (d, 0), by simp [tailPt, ladderPt, ladderSource, hd], ?_, ?_⟩ <;>
          (rw [thickness_ladder]; split_ifs <;> decide)
  have e := h.eq_of_notMem (notMem_six hc ha hl rfl hx) 5 (BraidSix.length_program back).ge
  rw [h₀, h₅, pieceColour_tail hx hr', pieceColour_tail hx hr] at e
  have hlev : levelIndex w ⟨2 * l.1, hlt⟩ = l :=
    Fin.ext (by have := l.isLt; simp only [levelIndex]; omega)
  simpa only [pointColour, hlev] using (Finset.singleton_injective e).symm

end BraidDrawing

end GlFoam
