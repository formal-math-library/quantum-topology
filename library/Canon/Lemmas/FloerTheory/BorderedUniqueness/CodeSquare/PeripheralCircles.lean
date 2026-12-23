/-
The circles of a bordered code closed by the peripheral circle.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.CodeSquare.PeripheralGluing
import Canon.Lemmas.FloerAnalysis.HAT.CodeDarts

/-!
# The circles of the closed code

Going straight on in the closed code follows the code, with two crossings of the peripheral circle
for each visit of the extra point.  So the circles of the closed code are whole.

## Main statements

* `FloerTheory.BorderedUniqueness.CodeSquare.isDartCode_close`: the closed code has whole circles.
-/

namespace FloerTheory.BorderedUniqueness.CodeSquare

open Finset Function HeegaardFloer FloerAnalysis.CodeDarts BorderedFloer BorderedFloer.CodeGluing
  BorderedFloer.CurvePairing

variable {m g : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}

/-- Going straight on in the closed code, by pieces. -/
def closeStraight (p₀ : Fin m) (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
    (w : CloseVertex p₀ × ZMod 4) : CloseVertex p₀ × ZMod 4 :=
  ((closeArc p₀ edge w).1, (closeArc p₀ edge w).2 + 2)

/-- The curves at the crossings of the closed code. -/
def closeCurve (p₀ : Fin m) (low : Fin m → Fin g ⊕ Fin 2) (up : Fin m → Fin (g + 1))
    (v : CloseVertex p₀) (s : Bool) :
    (Fin (g + 1) ⊕ Fin (0 + 1)) ⊕ ((Fin g ⊕ Fin 0) ⊕ Fin 2) :=
  if s then Sum.inl (Sum.map (fun p => up p.1) (fun q => Peripheral.up q.1) v)
  else Sum.inr (Sum.elim (fun p => Sum.map Sum.inl id (low p.1))
    (fun q => Sum.map Sum.inr Fin.rev (Peripheral.low q.1)) v)

/-- Equal circles are equal curves. -/
theorem closeCirc_eq_iff (v v' : CloseVertex p₀) (s : Bool) :
    closeCirc p₀ low up (closeVertex p₀ v, s) = closeCirc p₀ low up (closeVertex p₀ v', s) ↔
      closeCurve p₀ low up v s = closeCurve p₀ low up v' s := by
  cases s
  · rcases v with v | v <;> rcases v' with v' | v' <;> simp [closeCirc, closeCurve]
  · simp [closeCirc, closeCurve]

/-- An end of a loop code away from the extra point is on an α-curve when it is even. -/
theorem isAlphaEnd_iff {p : Fin m} (hp : p ≠ p₀) (k : ZMod 4) :
    IsAlphaEnd p₀ (p, k) ↔ endColour (p, k) = false := by
  simp only [IsAlphaEnd, hp, false_or, endColour, decide_eq_false_iff_not]
  exact (by decide : ∀ k : ZMod 4, (k = 0 ∨ k = 2) ↔ ¬(k = 1 ∨ k = 3)) k

/-- Going straight on keeps to a family. -/
theorem isAlphaEnd_straight (h : IsLoopCode p₀ edge low P) (d : Fin m × ZMod 4) :
    IsAlphaEnd p₀ ((edge d).1, (edge d).2 + 2) ↔ IsAlphaEnd p₀ d := by
  have e : IsAlphaEnd p₀ (edge d) ↔ IsAlphaEnd p₀ d :=
    ⟨fun q => h.edge_edge d ▸ h.isAlphaEnd_edge _ q, h.isAlphaEnd_edge d⟩
  refine Iff.trans (or_congr Iff.rfl ?_) e
  exact (by decide : ∀ k : ZMod 4, (k + 2 = 0 ∨ k + 2 = 2) ↔ (k = 0 ∨ k = 2)) (edge d).2

/-- Going straight on keeps to an α-curve. -/
theorem alphaLabel_straight (h : IsLoopCode p₀ edge low P) {d : Fin m × ZMod 4}
    (hd : IsAlphaEnd p₀ d) :
    alphaLabel p₀ low ((edge d).1, (edge d).2 + 2) = alphaLabel p₀ low d := by
  refine Eq.trans ?_ (h.alphaLabel_edge d hd)
  unfold alphaLabel
  split_ifs with hp hk hk' hk' <;> try rfl
  all_goals exfalso
  all_goals
    have key := (by decide : ∀ k : ZMod 4, (k + 2 = 0 ∨ k + 2 = 2) ↔ (k = 0 ∨ k = 2)) (edge d).2
    tauto

/-- The lower curve where an arc resumes. -/
theorem closeCurve_resume {c : Fin m × ZMod 4} (hc : IsAlphaEnd p₀ c) :
    closeCurve p₀ low up (resume p₀ c).1 false =
        Sum.inr (Sum.map Sum.inl id (alphaLabel p₀ low c)) ∧
      decide ((resume p₀ c).2 = 1 ∨ (resume p₀ c).2 = 3) = false := by
  obtain ⟨p, k⟩ := c
  by_cases hp : p = p₀
  · subst hp
    simp only [resume, dite_true, intoPeripheral, closeCurve, alphaLabel, if_true, Sum.elim_inr]
    refine ⟨?_, by decide⟩
    rcases (by decide : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k with
      rfl | rfl | rfl | rfl <;> rfl
  · simp only [resume, hp, dite_false, closeCurve, alphaLabel, if_false, Sum.elim_inl]
    exact ⟨rfl, (isAlphaEnd_iff hp k).1 hc⟩

/-- The arcs of the peripheral piece away from its extra point. -/
theorem peripheral_edge_spec : ∀ (q : Fin 5) (k : ZMod 4), q ≠ 0 →
    (Peripheral.edge (q, k)).1 ≠ 0 →
      decide ((Peripheral.edge (q, k)).2 = 1 ∨ (Peripheral.edge (q, k)).2 = 3) =
          decide (k = 1 ∨ k = 3) ∧
        (decide (k = 1 ∨ k = 3) = false →
          Peripheral.low (Peripheral.edge (q, k)).1 = Peripheral.low q) := by
  decide +kernel

/-- **An arc of the closed code joins ends of one family on one curve.** -/
theorem closeArc_curve (h : IsCircleCode p₀ edge low up P) (v : CloseVertex p₀) (k : ZMod 4) :
    decide ((closeArc p₀ edge (v, k)).2 = 1 ∨ (closeArc p₀ edge (v, k)).2 = 3) =
        decide (k = 1 ∨ k = 3) ∧
      closeCurve p₀ low up (closeArc p₀ edge (v, k)).1 (decide (k = 1 ∨ k = 3)) =
        closeCurve p₀ low up v (decide (k = 1 ∨ k = 3)) := by
  rcases v with p | q
  · show decide ((resume p₀ (edge (p.1, k))).2 = 1 ∨ (resume p₀ (edge (p.1, k))).2 = 3) = _ ∧ _
    by_cases hα : IsAlphaEnd p₀ (p.1, k)
    · have hk : decide (k = 1 ∨ k = 3) = false := (isAlphaEnd_iff p.2 k).1 hα
      obtain ⟨a, b⟩ := closeCurve_resume (low := low) (up := up) (h.isAlphaEnd_edge _ hα)
      rw [hk]
      refine ⟨b, a.trans ?_⟩
      rw [h.alphaLabel_edge _ hα]
      simp [alphaLabel, p.2, closeCurve]
    · have hk : decide (k = 1 ∨ k = 3) = true := by
        rcases Bool.eq_false_or_eq_true (decide (k = 1 ∨ k = 3)) with w | w
        · exact w
        · exact absurd ((isAlphaEnd_iff p.2 k).2 w) hα
      have hβ : ¬IsAlphaEnd p₀ (edge (p.1, k)) := fun w =>
        hα (by simpa [h.edge_edge] using h.isAlphaEnd_edge _ w)
      have hne : (edge (p.1, k)).1 ≠ p₀ := fun w => hβ (Or.inl w)
      have hcol : decide ((edge (p.1, k)).2 = 1 ∨ (edge (p.1, k)).2 = 3) = true := by
        rcases Bool.eq_false_or_eq_true
            (decide ((edge (p.1, k)).2 = 1 ∨ (edge (p.1, k)).2 = 3)) with w | w
        · exact w
        · exact absurd ((isAlphaEnd_iff hne _).2 w) hβ
      rw [hk]
      simp only [closeArc, resume, hne, dite_false, closeCurve, if_true, hcol, Sum.map_inl,
        h.up_edge _ hα, and_self]
  · by_cases hq : (Peripheral.edge (q.1, k)).1 = 0
    · obtain ⟨rfl, hq'⟩ := peripheral_edge_eq_zero q.1 k q.2 hq
      set i := (Peripheral.edge (q.1, 2)).2 with hi
      have hα : IsAlphaEnd p₀ (p₀, 1 - i) := Or.inl rfl
      obtain ⟨a, b⟩ := closeCurve_resume (low := low) (up := up) (h.isAlphaEnd_edge _ hα)
      obtain ⟨a', -⟩ := closeCurve_resume (low := low) (up := up) hα
      rw [h.alphaLabel_edge _ hα, ← a'] at a
      have e : (resume p₀ (p₀, 1 - i)).1 = Sum.inr q := by
        simp only [resume, dite_true, intoPeripheral, sub_sub_cancel]
        rw [show peripheralCrossing i = q from Subtype.ext hq'.symm]
      rw [e] at a
      rw [show decide ((2 : ZMod 4) = 1 ∨ (2 : ZMod 4) = 3) = false from by decide]
      simp only [closeArc, hq, dite_true, ← hi]
      exact ⟨b, a⟩
    · obtain ⟨a, b⟩ := peripheral_edge_spec q.1 k q.2 hq
      simp only [closeArc, hq, dite_false, a, closeCurve, true_and]
      cases hk : decide (k = 1 ∨ k = 3)
      · simp [b hk]
      · simp [Peripheral.up]

/-- Going straight on from where an arc resumes follows the code. -/
theorem exists_closeStraight_resume (n : ℕ) (c : Fin m × ZMod 4) :
    ∃ N, (closeStraight p₀ edge)^[N] (resume p₀ c) =
      resume p₀ ((fun x => ((edge x).1, (edge x).2 + 2))^[n] c) := by
  have one : ∀ c, ∃ N, (closeStraight p₀ edge)^[N] (resume p₀ c) =
      resume p₀ ((edge c).1, (edge c).2 + 2) := by
    intro c
    by_cases hp : (edge c).1 = p₀
    · refine ⟨2, ?_⟩
      have e : closeStraight p₀ edge (resume p₀ c) =
          (Sum.inr (peripheralCrossing (1 - (edge c).2)), 0) := by
        rw [closeStraight, closeArc_resume]
        simp [resume, hp, intoPeripheral, show (2 : ZMod 4) + 2 = 0 from by decide]
      have key : ∀ j : ZMod 4, Peripheral.edge (Peripheral.crossing (1 - j), 0) =
          (Peripheral.crossing (1 - (j + 2)), 0) ∧ Peripheral.crossing (1 - (j + 2)) ≠ 0 := by
        decide +kernel
      rw [iterate_succ_apply, iterate_one, e]
      simp [closeStraight, closeArc, (key _).1, (key _).2, resume, hp, intoPeripheral,
        peripheralCrossing]
    · refine ⟨1, ?_⟩
      rw [iterate_one, closeStraight, closeArc_resume]
      simp [resume, hp]
  induction n generalizing c with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨N₁, h₁⟩ := one c
    obtain ⟨N₂, h₂⟩ := ih ((edge c).1, (edge c).2 + 2)
    exact ⟨N₂ + N₁, by rw [iterate_add_apply, h₁, h₂, iterate_succ_apply]⟩

/-- Going straight on keeps to a curve. -/
theorem closeCurve_iterate (h : IsCircleCode p₀ edge low up P) (w : CloseVertex p₀ × ZMod 4) :
    ∀ N, decide (((closeStraight p₀ edge)^[N] w).2 = 1 ∨ ((closeStraight p₀ edge)^[N] w).2 = 3) =
        decide (w.2 = 1 ∨ w.2 = 3) ∧
      closeCurve p₀ low up ((closeStraight p₀ edge)^[N] w).1 (decide (w.2 = 1 ∨ w.2 = 3)) =
        closeCurve p₀ low up w.1 (decide (w.2 = 1 ∨ w.2 = 3)) := by
  intro N
  induction N with
  | zero => exact ⟨rfl, rfl⟩
  | succ N ih =>
    rw [iterate_succ_apply']
    obtain ⟨a, b⟩ := closeArc_curve h ((closeStraight p₀ edge)^[N] w).1
      ((closeStraight p₀ edge)^[N] w).2
    rw [ih.1] at a b
    refine ⟨?_, b.trans ih.2⟩
    rw [← a]
    exact (by decide : ∀ k : ZMod 4, decide (k + 2 = 1 ∨ k + 2 = 3) = decide (k = 1 ∨ k = 3)) _

/-- Going straight on reaches the crossings of a lower curve. -/
theorem exists_closeStraight_lower (h : IsCircleCode p₀ edge low up P) (v v' : CloseVertex p₀)
    (k : ZMod 4) (hk : decide (k = 1 ∨ k = 3) = false)
    (hv : closeCurve p₀ low up v' false = closeCurve p₀ low up v false) :
    ∃ N, ((closeStraight p₀ edge)^[N] (v, k)).1 = v' := by
  set S := fun x : Fin m × ZMod 4 => ((edge x).1, (edge x).2 + 2) with hS
  -- where an arc resumes first
  obtain ⟨N₀, c, hcα, hc⟩ : ∃ N₀ c, IsAlphaEnd p₀ c ∧
      (closeStraight p₀ edge)^[N₀] (v, k) = resume p₀ c := by
    rcases v with p | q
    · exact ⟨0, (p.1, k), (isAlphaEnd_iff p.2 k).2 hk, by simp [resume, p.2]⟩
    · have key : ∀ (q : Fin 5) (k : ZMod 4), q ≠ 0 → decide (k = 1 ∨ k = 3) = false →
          (k = 2 ∧ ∃ i, q = Peripheral.crossing i) ∨
            (k = 0 ∧ ∃ i, Peripheral.edge (q, k) = (Peripheral.crossing i, 0) ∧
              Peripheral.crossing i ≠ 0) := by decide +kernel
      rcases key q.1 k q.2 hk with ⟨rfl, i, hi⟩ | ⟨rfl, i, hi, hi'⟩
      · refine ⟨0, (p₀, 1 - i), Or.inl rfl, ?_⟩
        simp [resume, intoPeripheral, show peripheralCrossing i = q from Subtype.ext hi.symm]
      · refine ⟨1, (p₀, 1 - i), Or.inl rfl, ?_⟩
        simp [closeStraight, closeArc, hi, hi', resume, intoPeripheral, peripheralCrossing]
  have hcurve : closeCurve p₀ low up (resume p₀ c).1 false = closeCurve p₀ low up v' false := by
    have e := (closeCurve_iterate (low := low) (up := up) h (v, k) N₀).2
    rw [hc, hk] at e
    exact e.trans hv.symm
  rw [(closeCurve_resume hcα).1] at hcurve
  suffices ∃ N, ((closeStraight p₀ edge)^[N] (resume p₀ c)).1 = v' by
    obtain ⟨N, hN⟩ := this
    exact ⟨N + N₀, by rw [iterate_add_apply, hc, hN]⟩
  have iterα : ∀ n, IsAlphaEnd p₀ (S^[n] c) ∧
      alphaLabel p₀ low (S^[n] c) = alphaLabel p₀ low c := fun n => by
    induction n with
    | zero => exact ⟨hcα, rfl⟩
    | succ n ih =>
      rw [iterate_succ_apply']
      exact ⟨(isAlphaEnd_straight h.toIsLoopCode _).2 ih.1,
        (alphaLabel_straight h.toIsLoopCode ih.1).trans ih.2⟩
  have reach : ∀ d, IsAlphaEnd p₀ d → alphaLabel p₀ low d = alphaLabel p₀ low c →
      ∃ n, (S^[n] c).1 = d.1 := fun d hd hl =>
    h.exists_straight c d (iff_of_true hcα hd) (fun _ => hl) (fun w => absurd hcα w)
  have minj : Injective (Sum.map (Sum.inl : Fin g → Fin g ⊕ Fin 0) (id : Fin 2 → Fin 2)) :=
    Sum.map_injective.2 ⟨Sum.inl_injective, injective_id⟩
  rcases v' with p | q
  · obtain ⟨n, hn⟩ := reach (p.1, 0) (Or.inr (Or.inl rfl))
      (by simpa [alphaLabel, p.2] using (minj (Sum.inr_injective hcurve)).symm)
    obtain ⟨N, hN⟩ := exists_closeStraight_resume (p₀ := p₀) (edge := edge) n c
    exact ⟨N, by rw [hN, resume, dif_neg (fun w => p.2 (hn.symm.trans w))]
                 exact congrArg Sum.inl (Subtype.ext hn)⟩
  · obtain ⟨i, rfl⟩ : ∃ i, peripheralCrossing i = q :=
      ⟨Peripheral.endOf q.1, Subtype.ext
        ((by decide : ∀ q : Fin 5, q ≠ 0 → Peripheral.crossing (Peripheral.endOf q) = q) q.1 q.2)⟩
    have hl : alphaLabel p₀ low c = alphaLabel p₀ low (p₀, 1 - i) := by
      refine minj (Sum.inr_injective (hcurve.trans ?_))
      rw [← (closeCurve_resume (low := low) (up := up) (Or.inl rfl : IsAlphaEnd p₀ (p₀, 1 - i))).1]
      simp [resume, intoPeripheral]
    obtain ⟨n, hn⟩ := reach (p₀, 1 - i) (Or.inl rfl) hl.symm
    have hn' : S^[n] c = (p₀, (S^[n] c).2) := Prod.ext hn rfl
    obtain ⟨N, hN⟩ := exists_closeStraight_resume (p₀ := p₀) (edge := edge) n c
    by_cases hj : (S^[n] c).2 = 1 - i
    · refine ⟨N, ?_⟩
      rw [hN, show ((fun x => ((edge x).1, (edge x).2 + 2))^[n] c) = (p₀, 1 - i) from hj ▸ hn']
      simp [resume, intoPeripheral]
    -- otherwise the crossing is passed just before the next visit of the extra point
    have hpar : (S^[n] c).2 = 3 - i := by
      have e := (iterα n).2.trans hl
      rw [hn'] at e
      simp only [alphaLabel, if_true, Sum.inr.injEq] at e
      exact (by decide : ∀ a i : ZMod 4, ((if a = 0 ∨ a = 2 then 0 else 1 : Fin 2) =
        if 1 - i = 0 ∨ 1 - i = 2 then 0 else 1) → a ≠ 1 - i → a = 3 - i) _ _ e hj
    rw [hpar] at hn'
    have hinj : Injective S := fun a b hab => by
      simp only [hS, Prod.ext_iff, add_left_inj] at hab
      rw [← h.edge_edge a, ← h.edge_edge b, show edge a = edge b from Prod.ext hab.1 hab.2]
    obtain ⟨r, hr, hper⟩ : ∃ r, 0 < r ∧ S^[r] (p₀, 3 - i) = (p₀, 3 - i) :=
      ⟨_, minimalPeriod_pos_of_mem_periodicPts (hinj.mem_periodicPts _),
        isPeriodicPt_minimalPeriod S _⟩
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [iterate_succ_apply'] at hper
    obtain ⟨N', hN'⟩ := exists_closeStraight_resume (p₀ := p₀) (edge := edge) r (p₀, 3 - i)
    have ew : edge (S^[r] (p₀, 3 - i)) = (p₀, 3 - i - 2) := by
      obtain ⟨a, b⟩ := Prod.ext_iff.1 hper
      exact Prod.ext a (eq_sub_of_add_eq b)
    refine ⟨1 + (N' + N), ?_⟩
    rw [iterate_add_apply, iterate_add_apply, hN,
      show ((fun x => ((edge x).1, (edge x).2 + 2))^[n] c) = (p₀, 3 - i) from hn', hN', iterate_one]
    rw [closeStraight, closeArc_resume, ← hS, ew]
    simp [resume, intoPeripheral, show 1 - (3 - i - 2) = i by ring]

/-- Going straight on reaches the crossings of an upper curve. -/
theorem exists_closeStraight_upper (h : IsCircleCode p₀ edge low up P) (v v' : CloseVertex p₀)
    (k : ZMod 4) (hk : decide (k = 1 ∨ k = 3) = true)
    (hv : closeCurve p₀ low up v' true = closeCurve p₀ low up v true) :
    ∃ N, ((closeStraight p₀ edge)^[N] (v, k)).1 = v' := by
  simp only [closeCurve, if_true, Sum.inl.injEq] at hv
  rcases v with p | q <;> rcases v' with p' | q' <;> simp at hv
  · have hα : ¬IsAlphaEnd p₀ (p.1, k) := fun w => by
      have := (isAlphaEnd_iff p.2 k).1 w
      rw [show endColour (p.1, k) = decide (k = 1 ∨ k = 3) from rfl, hk] at this
      exact Bool.noConfusion this
    have hα' : ¬IsAlphaEnd p₀ (p'.1, k) := fun w => hα ((isAlphaEnd_iff p.2 k).2
      ((isAlphaEnd_iff p'.2 k).1 w))
    obtain ⟨n, hn⟩ := h.exists_straight (p.1, k) (p'.1, k) (iff_of_false hα hα')
      (fun w => absurd w hα) fun _ => hv
    obtain ⟨N, hN⟩ := exists_closeStraight_resume (p₀ := p₀) (edge := edge) n (p.1, k)
    rw [show resume p₀ (p.1, k) = (Sum.inl p, k) from dif_neg p.2] at hN
    exact ⟨N, by rw [hN, resume, dif_neg (fun w => p'.2 (hn.symm.trans w))]
                 exact congrArg Sum.inl (Subtype.ext hn)⟩
  · have step : ∀ i : ZMod 4, ∀ N : ℕ,
        (closeStraight p₀ edge)^[N] (Sum.inr (peripheralCrossing i), k) =
          (Sum.inr (peripheralCrossing (if k = 1 then i + N else i - N)), k) := by
      intro i N
      induction N with
      | zero => simp
      | succ N ih =>
        have key : ∀ i k : ZMod 4, decide (k = 1 ∨ k = 3) = true →
            Peripheral.edge (Peripheral.crossing i, k) =
                (Peripheral.crossing (if k = 1 then i + 1 else i - 1), k + 2) ∧
              Peripheral.crossing (if k = 1 then i + 1 else i - 1) ≠ 0 := by decide +kernel
        rw [iterate_succ_apply', ih]
        simp only [closeStraight, closeArc, peripheralCrossing, (key _ k hk).1, (key _ k hk).2,
          dite_false, Nat.cast_add, Nat.cast_one]
        refine Prod.ext (congrArg Sum.inr (Subtype.ext (congrArg Peripheral.crossing ?_))) ?_
        · split_ifs <;> ring
        · exact (by decide : ∀ k : ZMod 4, k + 2 + 2 = k) k
    have hq : ∀ q : {q : Fin 5 // q ≠ 0}, peripheralCrossing (Peripheral.endOf q.1) = q :=
      fun q => Subtype.ext
        ((by decide : ∀ q : Fin 5, q ≠ 0 → Peripheral.crossing (Peripheral.endOf q) = q) q.1 q.2)
    have key : ∀ i j k : ZMod 4, ∃ N : Fin 4,
        (if k = 1 then i + (N.val : ZMod 4) else i - (N.val : ZMod 4)) = j := by decide
    obtain ⟨N, hN⟩ := key (Peripheral.endOf q.1) (Peripheral.endOf q'.1) k
    refine ⟨N, ?_⟩
    rw [← hq q, step, hN, hq]

/-- **The closed code has whole circles.** -/
theorem isDartCode_close (h : IsCircleCode p₀ edge low up P) :
    IsDartCode (closeEdge p₀ edge) (closeCirc p₀ low up) := by
  have conj : ∀ N (w : CloseVertex p₀ × ZMod 4),
      (fun e => ((closeEdge p₀ edge e).1, (closeEdge p₀ edge e).2 + 2))^[N]
          (closeVertex p₀ w.1, w.2) =
        (closeVertex p₀ ((closeStraight p₀ edge)^[N] w).1, ((closeStraight p₀ edge)^[N] w).2) := by
    intro N w
    induction N with
    | zero => rfl
    | succ N ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ih]
      simp [closeEdge, closeStraight]
  refine ⟨(isGluedCode_close (up := up) h.toIsLoopCode).edge_edge, fun d e => ?_, fun d => ?_,
    fun d => ?_, fun d q hq => ?_⟩
  all_goals obtain ⟨r, k⟩ := d
  all_goals obtain ⟨v, rfl⟩ := (closeVertex p₀).surjective r
  · refine (closeArc_spec h.toIsLoopCode (v, k)).2 ?_
    simp only [closeEdge, Equiv.symm_apply_apply, Prod.ext_iff, Prod.map_fst, Prod.map_snd,
      id_eq, EmbeddingLike.apply_eq_iff_eq] at e
    exact Prod.ext e.1 e.2
  · simpa [closeEdge, endColour] using (closeArc_curve h v k).1
  · have := (closeCirc_eq_iff (low := low) (up := up) _ _ _).2 (closeArc_curve h v k).2
    simpa [closeEdge, endColour] using this
  · obtain ⟨v', rfl⟩ := (closeVertex p₀).surjective q
    have hv := (closeCirc_eq_iff (low := low) (up := up) v' v _).1 hq
    obtain ⟨N, hN⟩ : ∃ N, ((closeStraight p₀ edge)^[N] (v, k)).1 = v' := by
      cases hk : decide (k = 1 ∨ k = 3)
      · exact exists_closeStraight_lower h v v' k hk (by simpa [endColour, hk] using hv)
      · exact exists_closeStraight_upper h v v' k hk (by simpa [endColour, hk] using hv)
    exact ⟨N, by rw [conj N (v, k), hN]⟩

end FloerTheory.BorderedUniqueness.CodeSquare
