/-
The regions into which the chords divide the hexagons.
-/
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.CutGaps

/-!
# Gaps inside a chord

As the chords of a hexagon do not cross, the gaps on one side of a chord form a union of regions.

## Main definitions

* `LatticeConjectures.IsInside`: being inside the chord at a point.

## Main results

* `LatticeConjectures.isInside_gapBefore`, `LatticeConjectures.isInside_gapAfter`: the gaps beside
  a point.
* `LatticeConjectures.isInside_gapNext`, `LatticeConjectures.isInside_cutTurn`: being inside a
  chord is constant along each region.
-/

namespace LatticeConjectures

open CombinatorialMapB

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P)

/-- The position of a gap round its hexagon, counted from a point of it, in the order of the
positions of the points. A gap comes before the point of its number. -/
def gapArc (x : Γ.SidePoint L.mid L.corner) (g : L.Gap) : ℕ ×ₗ (Bool ×ₗ ℕ) :=
  toLex ((if x.1 = g.1 then
      if toLex (x.2.1, (x.2.2.2 : ℕ)) < toLex (g.2.1, (g.2.2.2 : ℕ)) then 0 else 3
    else if Γ.rot x.1 = g.1 then 1 else 2 : ℕ), toLex (g.2.1, (g.2.2.2 : ℕ)))

/-- A gap is inside the chord at `x` when it is in the hexagon of `x` and lies between `x` and the
other end of the chord, counterclockwise from `x`. -/
def IsInside (x : Γ.SidePoint L.mid L.corner) (g : L.Gap) : Prop :=
  Γ.vert g.1 = Γ.vert x.1 ∧ g.2.2.1 = x.2.2.1 ∧ gapArc L x g ≤ arcPosition x (L.chord x)

/-- Two points of one hexagon with one position from a point are equal. -/
theorem eq_of_arcPosition_eq {x y z : Γ.SidePoint L.mid L.corner}
    (hy : Γ.vert y.1 = Γ.vert x.1) (hz : Γ.vert z.1 = Γ.vert x.1) (ht : y.2.2.1 = z.2.2.1)
    (h : arcPosition x y = arcPosition x z) : y = z := by
  have hΓ := L.trivalent
  obtain ⟨dx, cx, tx, ix⟩ := x
  obtain ⟨dy, cy, ty, iy⟩ := y
  obtain ⟨dz, cz, tz, iz⟩ := z
  dsimp only at ht hy hz
  subst ht
  simp only [arcPosition, legsPassed, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  obtain ⟨hl, hc, hi⟩ := h
  subst hc
  obtain rfl : dy = dz := by
    have h1 := hΓ.rot_ne dx
    have h2 := hΓ.rot_rot_ne dx
    have h3 := hΓ.rot_rot_ne_rot dx
    rcases hΓ.eq_or_eq_or_eq_of_vert_eq hy with e | e | e <;>
      rcases hΓ.eq_or_eq_or_eq_of_vert_eq hz with e' | e' | e' <;> subst e e' <;>
      first
      | rfl
      | (simp only [Ne.symm h1, Ne.symm h2, Ne.symm h3, ↓reduceIte, OfNat.one_ne_ofNat,
           OfNat.ofNat_ne_one] at hl
         try (split_ifs at hl <;> omega))
  rw [Fin.ext hi]

/-- The gap before another point of the hexagon has the position of that point. -/
theorem gapArc_gapBefore {x z : Γ.SidePoint L.mid L.corner} (ht : z.2.2.1 = x.2.2.1) (hne : z ≠ x) :
    gapArc L x (gapBefore L z) = arcPosition x z := by
  obtain ⟨dx, cx, tx, ix⟩ := x
  obtain ⟨dz, cz, tz, iz⟩ := z
  dsimp only at ht
  subst ht
  refine congrArg (fun n => toLex (n, toLex (cz, (iz : ℕ)))) ?_
  by_cases hd : dx = dz
  · subst hd
    rcases lt_trichotomy (toLex (cx, (ix : ℕ))) (toLex (cz, (iz : ℕ))) with h | h | h
    · simp [legsPassed, gapBefore, h, h.not_gt]
    · refine absurd ?_ hne
      simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      rw [Fin.ext h]
    · simp [legsPassed, gapBefore, h, h.not_gt]
  · simp only [legsPassed, gapBefore, hd, ↓reduceIte]
    exact if_congr Iff.rfl rfl rfl

/-- The gap before a point is inside a chord when the point is not its start and comes no later
than its end. -/
theorem isInside_gapBefore (x z : Γ.SidePoint L.mid L.corner) :
    IsInside L x (gapBefore L z) ↔ Γ.vert z.1 = Γ.vert x.1 ∧ z.2.2.1 = x.2.2.1 ∧
      z ≠ x ∧ arcPosition x z ≤ arcPosition x (L.chord x) := by
  refine and_congr_right fun hv => and_congr_right fun ht => ?_
  change z.2.2.1 = x.2.2.1 at ht
  by_cases hne : z = x
  · subst hne
    simp only [ne_eq, not_true, false_and, iff_false, not_le]
    have hyt := L.chord_sheet z
    have hy := L.chord_ne z
    revert hyt hy
    generalize L.chord z = y
    intro hyt hy
    obtain ⟨dx, cx, tx, ix⟩ := z
    obtain ⟨dy, cy, ty, iy⟩ := y
    dsimp only at hyt
    subst hyt
    simp only [gapArc, arcPosition, legsPassed, gapBefore, Fin.val_castSucc,
      lt_irrefl, if_true, if_false, Prod.Lex.toLex_lt_toLex]
    split_ifs with h₁ h₂ h₃ <;> first | exact Or.inl (by decide) | exact Or.inr ⟨rfl, h₂⟩
  · rw [gapArc_gapBefore L ht hne]
    simp [hne]

omit [Fintype D] [DecidableEq D] in
/-- A successor is at most a position exactly when the number is before it. -/
theorem succ_key_le_iff {a a' : ℕ} {c c' : Bool} {i i' : ℕ} :
    (toLex (a, toLex (c, i + 1)) : ℕ ×ₗ (Bool ×ₗ ℕ)) ≤ toLex (a', toLex (c', i')) ↔
      (toLex (a, toLex (c, i)) : ℕ ×ₗ (Bool ×ₗ ℕ)) < toLex (a', toLex (c', i')) := by
  rw [← not_lt, key_lt_iff, key_lt_iff]
  cases c <;> cases c' <;> simp <;> omega

/-- The gap after another point of the hexagon has the position after that of the point. -/
theorem gapArc_gapAfter {x z : Γ.SidePoint L.mid L.corner} (ht : z.2.2.1 = x.2.2.1) (hne : z ≠ x) :
    gapArc L x (gapAfter L z) = toLex (legsPassed x z, toLex (z.2.1, (z.2.2.2 : ℕ) + 1)) := by
  obtain ⟨dx, cx, tx, ix⟩ := x
  obtain ⟨dz, cz, tz, iz⟩ := z
  dsimp only at ht
  subst ht
  refine congrArg (fun n => toLex (n, toLex (cz, (iz : ℕ) + 1))) ?_
  by_cases hd : dx = dz
  · subst hd
    have key : toLex (cx, (ix : ℕ)) < toLex (cz, (iz : ℕ) + 1) ↔
        ¬ toLex (cz, (iz : ℕ)) < toLex (cx, (ix : ℕ)) := by
      simp only [Prod.Lex.toLex_lt_toLex, Bool.lt_iff]
      cases cx <;> cases cz <;> simp
    rcases em (toLex (cz, (iz : ℕ)) < toLex (cx, (ix : ℕ))) with h | h
    · simp [legsPassed, gapAfter, h, mt key.1 (not_not.2 h)]
    · simp [legsPassed, gapAfter, h, key.2 h]
  · simp only [legsPassed, gapAfter, hd, ↓reduceIte]
    exact if_congr Iff.rfl rfl rfl

/-- The gap after a point is inside a chord when the point is its start or comes before its
end. -/
theorem isInside_gapAfter (x z : Γ.SidePoint L.mid L.corner) :
    IsInside L x (gapAfter L z) ↔ Γ.vert z.1 = Γ.vert x.1 ∧ z.2.2.1 = x.2.2.1 ∧
      (z = x ∨ arcPosition x z < arcPosition x (L.chord x)) := by
  refine and_congr_right fun hv => and_congr_right fun ht => ?_
  change z.2.2.1 = x.2.2.1 at ht
  by_cases hne : z = x
  · subst hne
    simp only [true_or, iff_true]
    have hyt := L.chord_sheet z
    have hy := L.chord_ne z
    revert hyt hy
    generalize L.chord z = y
    intro hyt hy
    obtain ⟨dx, cx, tx, ix⟩ := z
    obtain ⟨dy, cy, ty, iy⟩ := y
    dsimp only at hyt
    subst hyt
    have h0 : gapArc L ⟨dx, cx, ty, ix⟩ (gapAfter L ⟨dx, cx, ty, ix⟩) =
        toLex (0, toLex (cx, (ix : ℕ) + 1)) :=
      congrArg (fun n => toLex (n, toLex (cx, (ix : ℕ) + 1)))
        (by simp [gapAfter, Prod.Lex.toLex_lt_toLex])
    rw [h0]
    refine succ_key_le_iff.2 ?_
    dsimp only [arcPosition, legsPassed]
    rw [key_lt_iff]
    split_ifs with h₁ h₂ <;> try omega
    subst h₁
    refine Or.inr ⟨rfl, ?_⟩
    rw [Prod.Lex.toLex_lt_toLex, Bool.lt_iff] at h₂
    have hne' : ¬(cx = cy ∧ (ix : ℕ) = iy) := by
      rintro ⟨rfl, e⟩
      exact hy (by rw [Fin.ext e])
    cases cx <;> cases cy <;> simp at h₂ hne' ⊢ <;> omega
  · rw [gapArc_gapAfter L ht hne]
    refine succ_key_le_iff.trans ?_
    simp [hne, arcPosition]

/-- The last gap of a side and the first of the next one are inside the same chords. -/
theorem isInside_firstOfNextSide (x : Γ.SidePoint L.mid L.corner) (d : D) (c t : Bool) :
    IsInside L x (firstOfNextSide L d c t) ↔ IsInside L x ⟨d, c, t, Fin.last _⟩ := by
  have hΓ := L.trivalent
  have hve : Γ.vert (firstOfNextSide L d c t).1 = Γ.vert d ∧
      (firstOfNextSide L d c t).2.2.1 = t := by
    cases c <;> simp [firstOfNextSide, Γ.vert_rot_apply]
  unfold IsInside
  rw [hve.1, hve.2]
  refine and_congr_right fun hv => and_congr_right fun ht => ?_
  change t = x.2.2.1 at ht
  have hyt := L.chord_sheet x
  have hyv := L.chord_vert x
  revert hyt hyv
  generalize L.chord x = y
  intro hyt hyv
  obtain ⟨dx, cx, tx, ix⟩ := x
  obtain ⟨dy, cy, ty, iy⟩ := y
  dsimp only at hyt ht hv hyv
  subst ht
  subst hyt
  rw [← not_lt, ← not_lt, not_iff_not]
  have hix := ix.isLt
  have hiy := iy.isLt
  have h1 := hΓ.rot_ne d
  have h2 := hΓ.rot_rot_ne d
  have h3 := hΓ.rot_rot_ne_rot d
  rcases hΓ.eq_or_eq_or_eq_of_vert_eq hv.symm with e | e | e <;>
    rcases hΓ.eq_or_eq_or_eq_of_vert_eq (hyv.trans hv.symm) with e' | e' | e' <;>
    subst e e' <;> cases c <;> cases cx <;> cases cy <;>
    simp [firstOfNextSide, gapArc, arcPosition, legsPassed, Bool.lt_iff,
      Prod.Lex.toLex_lt_toLex, h1, h2, h3, Ne.symm h1, Ne.symm h2, Ne.symm h3,
      hΓ.rot_rot_rot] at hix hiy ⊢ <;>
    grind

/-- As chords do not cross, being inside a chord is constant along each region. -/
theorem isInside_gapNext (x : Γ.SidePoint L.mid L.corner) (g : L.Gap) :
    IsInside L x (gapNext L g) ↔ IsInside L x g := by
  rcases eq_gapBefore_or_last L g with ⟨z, rfl⟩ | h
  · rw [gapNext_gapBefore, isInside_gapAfter, isInside_gapBefore, L.chord_vert, L.chord_sheet]
    refine and_congr_right fun hv => and_congr_right fun ht => ?_
    have hinj : z ≠ L.chord x → arcPosition x z ≠ arcPosition x (L.chord x) := fun hne h =>
      hne (eq_of_arcPosition_eq L hv (L.chord_vert x) (ht.trans (L.chord_sheet x).symm) h)
    by_cases hx : z = x
    · subst hx
      simp [L.chord_ne]
    by_cases hy : z = L.chord x
    · subst hy
      simp [L.chord_chord, L.chord_ne]
    constructor
    · rintro (h | h)
      · exact absurd (by rw [← h, L.chord_chord]) hy
      · refine ⟨hx, ?_⟩
        have hc : L.chord z ≠ x := fun e => hy (by rw [← e, L.chord_chord])
        have := L.noncrossing x (L.chord z) ((L.chord_vert z).trans hv)
          ((L.chord_sheet z).trans ht) hc h
        rw [L.chord_chord] at this
        exact this.le
    · rintro ⟨-, h⟩
      exact Or.inr (L.noncrossing x z hv ht hx (lt_of_le_of_ne h (hinj hy)))
  · obtain ⟨d, c, t, i⟩ := g
    dsimp only at h
    rw [h, gapNext_last, isInside_firstOfNextSide]

/-- Being inside a chord is constant along the cycles of the turn of the cut surface. -/
theorem isInside_cutTurn (x : Γ.SidePoint L.mid L.corner) (g : L.Gap) :
    IsInside L x (cutTurn L g) ↔ IsInside L x g := by
  rcases Bool.eq_false_or_eq_true g.2.2.1 with h | h
  · rw [cutTurn_of_top L h]
    conv_rhs => rw [← gapNext_gapPrev L g]
    rw [isInside_gapNext]
  · rw [cutTurn_of_bottom L h, isInside_gapNext]

end LatticeConjectures
