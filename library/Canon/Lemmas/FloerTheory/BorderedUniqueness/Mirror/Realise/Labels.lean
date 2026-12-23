/-
The curves of a realisable code.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realise.Charts

/-!
# The curves of a realisable code

Each α-circle, arc and β-circle of a realisable code has a class of ends, and two different
curves meet only at the crossings where they have neighbouring ends.

## Main definitions

* `FloerTheory.BorderedUniqueness.Realise.endsOf`: the ends of a curve.
* `FloerTheory.BorderedUniqueness.Realise.startEnd`: one end of each curve.
* `FloerTheory.BorderedUniqueness.Realise.codeCurve`: the curve as a map of the circle.

## Main results

* `FloerTheory.BorderedUniqueness.Realise.isCurveClass_endsOf`: the classes are curves.
* `FloerTheory.BorderedUniqueness.Realise.exists_crossing_of_mem`: where two curves meet.
-/

noncomputable section

open Set Function Equiv Metric Complex BorderedFloer BorderedFloer.CodeGluing HeegaardFloer

namespace FloerTheory.BorderedUniqueness.Realise

variable {m g : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}

/-- The curves of a code: α-circles, arcs and β-circles. -/
abbrev CodeCurve (g : ℕ) : Type :=
  (Fin g ⊕ Fin 2) ⊕ Fin (g + 1)

open Classical in
/-- The curve of an end. -/
def curveLabel (p₀ : Fin m) (low : Fin m → Fin g ⊕ Fin 2) (up : Fin m → Fin (g + 1))
    (d : Fin m × ZMod 4) : CodeCurve g :=
  if IsAlphaEnd p₀ d then Sum.inl (alphaLabel p₀ low d) else Sum.inr (up d.1)

/-- The ends of a curve. -/
def endsOf (p₀ : Fin m) (low : Fin m → Fin g ⊕ Fin 2) (up : Fin m → Fin (g + 1))
    (c : CodeCurve g) : Set (Fin m × ZMod 4) :=
  {d | curveLabel p₀ low up d = c}

theorem mem_endsOf_inl {d : Fin m × ZMod 4} {x : Fin g ⊕ Fin 2} :
    d ∈ endsOf p₀ low up (Sum.inl x) ↔ IsAlphaEnd p₀ d ∧ alphaLabel p₀ low d = x := by
  by_cases h : IsAlphaEnd p₀ d <;> simp [endsOf, curveLabel, h]

theorem mem_endsOf_inr {d : Fin m × ZMod 4} {j : Fin (g + 1)} :
    d ∈ endsOf p₀ low up (Sum.inr j) ↔ ¬IsAlphaEnd p₀ d ∧ up d.1 = j := by
  by_cases h : IsAlphaEnd p₀ d <;> simp [endsOf, curveLabel, h]

theorem curveLabel_add_two (d : Fin m × ZMod 4) :
    curveLabel p₀ low up (d.1, d.2 + 2) = curveLabel p₀ low up d := by
  obtain ⟨p, j⟩ := d
  rcases zmod_four_cases j with rfl | rfl | rfl | rfl <;>
    simp +decide [curveLabel, IsAlphaEnd, alphaLabel,
      show (2 : ZMod 4) + 2 = 0 from rfl, show (1 : ZMod 4) + 2 = 3 from rfl,
      show (3 : ZMod 4) + 2 = 1 from rfl]

theorem curveLabel_succ_ne (d : Fin m × ZMod 4) :
    curveLabel p₀ low up (d.1, d.2 + 1) ≠ curveLabel p₀ low up d := by
  obtain ⟨p, j⟩ := d
  rcases zmod_four_cases j with rfl | rfl | rfl | rfl <;> by_cases hp : p = p₀ <;>
    simp +decide [curveLabel, IsAlphaEnd, alphaLabel, hp, show (1 : ZMod 4) + 1 = 2 from rfl,
      show (2 : ZMod 4) + 1 = 3 from rfl, show (3 : ZMod 4) + 1 = 0 from rfl]

theorem curveLabel_edge (h : IsRealisableCode p₀ edge low up P) (d : Fin m × ZMod 4) :
    curveLabel p₀ low up (edge d) = curveLabel p₀ low up d := by
  by_cases hd : IsAlphaEnd p₀ d
  · simp [curveLabel, hd, h.isAlphaEnd_edge d hd, h.alphaLabel_edge d hd]
  · have hed : ¬IsAlphaEnd p₀ (edge d) := fun e => hd (h.edge_edge d ▸ h.isAlphaEnd_edge _ e)
    simp [curveLabel, hd, hed, h.up_edge d hd]

theorem edge_mem_endsOf (h : IsRealisableCode p₀ edge low up P) {c : CodeCurve g}
    {d : Fin m × ZMod 4} (hd : d ∈ endsOf p₀ low up c) : edge d ∈ endsOf p₀ low up c :=
  (curveLabel_edge h d).trans hd

theorem add_two_mem_endsOf {c : CodeCurve g} {d : Fin m × ZMod 4} (hd : d ∈ endsOf p₀ low up c) :
    (d.1, d.2 + 2) ∈ endsOf p₀ low up c :=
  (curveLabel_add_two d).trans hd

/-- **The ends of each curve make a curve.** -/
theorem isCurveClass_endsOf (h : IsRealisableCode p₀ edge low up P) (c : CodeCurve g) :
    IsCurveClass edge (endsOf p₀ low up c) where
  edge_mem _ := edge_mem_endsOf h
  add_two _ := add_two_mem_endsOf
  succ_notMem d hd hd' := curveLabel_succ_ne d (hd'.trans hd.symm)
  exists_next d hd e he := by
    rcases c with x | j
    · rw [mem_endsOf_inl] at hd he
      exact h.alpha_circle d e hd.1 he.1 (he.2.trans hd.2.symm)
    · rw [mem_endsOf_inr] at hd he
      exact h.beta_circle d e hd.1 he.1 (he.2.trans hd.2.symm)

/-- An end of each curve; for an arc the one with its number at the extra point. -/
def startEnd (h : IsRealisableCode p₀ edge low up P) : CodeCurve g → Fin m × ZMod 4
  | Sum.inl (Sum.inl i) => ((h.exists_low i).choose, 0)
  | Sum.inl (Sum.inr s) => (p₀, (s.val : ZMod 4))
  | Sum.inr j => ((h.exists_up j).choose, 1)

theorem startEnd_mem (h : IsRealisableCode p₀ edge low up P) :
    ∀ c, startEnd h c ∈ endsOf p₀ low up c
  | Sum.inl (Sum.inl i) => mem_endsOf_inl.2 ⟨Or.inr (Or.inl rfl), by
      simp [startEnd, alphaLabel, (h.exists_low i).choose_spec.1,
        (h.exists_low i).choose_spec.2]⟩
  | Sum.inl (Sum.inr s) => mem_endsOf_inl.2 ⟨Or.inl rfl, by
      fin_cases s <;> simp +decide [startEnd, alphaLabel]⟩
  | Sum.inr j => mem_endsOf_inr.2 ⟨by
      simp +decide [startEnd, IsAlphaEnd, (h.exists_up j).choose_spec.1],
      (h.exists_up j).choose_spec.2⟩

variable (he : Involutive edge) (σ : Perm (Fin m × ZMod 4))

/-- The curve as a map of the circle. -/
def codeCurve (h : IsRealisableCode p₀ edge low up P) (c : CodeCurve g) :
    Circle → (codeSquares he σ).Space :=
  (codeSquares he σ).circle ((startEnd h c, 0), 0)

variable {he σ}

theorem range_codeCurve (h : IsRealisableCode p₀ edge low up P) (c : CodeCurve g) :
    range (codeCurve he σ h c) = curveSet he σ (endsOf p₀ low up c) :=
  (isCurveClass_endsOf h c).range_circle (startEnd_mem h c)

theorem isStraightLine_codeCurve (h : IsRealisableCode p₀ edge low up P) (c : CodeCurve g) :
    (codeSquares he σ).IsStraightLine ((startEnd h c, 0), 0) :=
  (isCurveClass_endsOf h c).isStraightLine h.edge_ne (startEnd_mem h c)

theorem bigPt_zero (p : Fin m) (j : ZMod 4) :
    bigPt (facePerm edge he) σ (p, j) 0 = bigPt (facePerm edge he) σ (p, 0) 0 := by
  rw [← symm_zero]
  simpa using (symm_turn_mul (he := he) (σ := σ) p j (w := 0) le_rfl le_rfl (by simp)).symm

theorem bigPt_zero_injective :
    Injective fun p : Fin m => bigPt (facePerm edge he) σ (p, 0) 0 := fun p q e => by
  have e' : bigPt (facePerm edge he) σ (p, 0) ((0 : ℝ) : ℂ) =
      bigPt (facePerm edge he) σ (q, 0) ((0 : ℝ) : ℂ) := by simpa using e
  rcases (bigPt_real_eq (by norm_num) (by norm_num) e').2 with ⟨-, h⟩ | ⟨h, -⟩ | h
  · exact h
  · norm_num at h
  · exact congrArg Prod.fst h

/-- A crossing is on a curve when one of its ends there is. -/
theorem bigPt_zero_mem_curveSet {D : Set (Fin m × ZMod 4)} {d : Fin m × ZMod 4} (hd : d ∈ D) :
    bigPt (facePerm edge he) σ (d.1, 0) 0 ∈ curveSet he σ D := by
  rw [← bigPt_zero d.1 d.2]
  exact mem_iUnion₂.2 ⟨d, hd, 0, by norm_num, by simp⟩

/-- **Two curves meet only at crossings where they have neighbouring ends.** -/
theorem exists_crossing_of_mem (h : IsRealisableCode p₀ edge low up P) {c c' : CodeCurve g}
    (hne : c ≠ c') {x : (codeSquares he σ).Space}
    (hx : x ∈ curveSet he σ (endsOf p₀ low up c))
    (hx' : x ∈ curveSet he σ (endsOf p₀ low up c')) :
    ∃ d, d ∈ endsOf p₀ low up c ∧ (d.1, d.2 + 1) ∈ endsOf p₀ low up c' ∧
      x = bigPt (facePerm edge he) σ d 0 := by
  obtain ⟨d, hd, v, hv, rfl⟩ := mem_iUnion₂.1 hx
  obtain ⟨e, he', w, hw, hew⟩ := mem_iUnion₂.1 hx'
  obtain ⟨rfl, hcase⟩ := bigPt_real_eq hv hw hew.symm
  rcases hcase with ⟨rfl, hp⟩ | ⟨-, rfl | rfl⟩ | rfl
  · obtain ⟨p, j⟩ := d
    obtain ⟨q, k⟩ := e
    obtain rfl : p = q := hp
    simp only [ofReal_zero]
    rcases zmod_four_cases (k - j) with hk | hk | hk | hk <;> rw [sub_eq_iff_eq_add'] at hk <;>
      subst hk
    · rw [add_zero] at he'
      exact absurd (hd.symm.trans he') hne
    · exact ⟨(p, j), hd, he', rfl⟩
    · exact absurd ((curveLabel_add_two (p, j)).symm.trans he' ▸ hd.symm) hne
    · refine ⟨(p, j + 2), add_two_mem_endsOf hd, ?_, ?_⟩
      · rwa [add_assoc, show (2 : ZMod 4) + 1 = 3 from rfl]
      · rw [bigPt_zero p j, bigPt_zero p (j + 2)]
  · exact absurd (hd.symm.trans he') hne
  · exact absurd (hd.symm.trans ((curveLabel_edge h d).symm.trans he')) hne
  · exact absurd (hd.symm.trans he') hne

end FloerTheory.BorderedUniqueness.Realise

end
