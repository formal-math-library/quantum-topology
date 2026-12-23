/-
The faces of a bordered code closed by the peripheral circle.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Squares
import Canon.Lemmas.BorderedFloer.CodeGluing.Admissible
import Canon.Lemmas.FloerTheory.BorderedUniqueness.CodeSquare.PeripheralCircles
import Canon.Lemmas.FloerTheory.BorderedUniqueness.CodeSquare.Tile

/-!
# The closed code is nice

Every unmarked face of the peripheral piece is a triangle that the gluing joins to a face of the
code.  So a function of the faces of the closed code that jumps across no arc of one family comes
from such a function of the code, and the connected complements of the code make it zero.

## Main statements

* `FloerTheory.BorderedUniqueness.CodeSquare.isNiceClosedCode_close`: the closed code is nice.
-/

namespace FloerTheory.BorderedUniqueness.CodeSquare

open Finset Function HeegaardFloer FloerAnalysis.CodeDarts BorderedFloer BorderedFloer.CodeGluing
  BorderedFloer.CurvePairing

variable {m g : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}

/-- A function of the corners of the closed code on those of the code: at the extra point that of
the triangle beyond it. -/
noncomputable def restrictCode (p₀ : Fin m)
    (f : Fin (Fintype.card (CloseVertex p₀)) × ZMod 4 → ℤ) (d : Fin m × ZMod 4) : ℤ :=
  if h : d.1 = p₀ then f (closeVertex p₀ (Sum.inr (peripheralCrossing (-d.2))), 1)
  else f (closeVertex p₀ (Sum.inl ⟨d.1, h⟩), d.2)

/-- The corners of a triangle of the peripheral piece. -/
theorem peripheral_triangle : ∀ j : ZMod 4,
    faceNext Peripheral.edge (0, j) = (Peripheral.crossing j, 1) ∧
      faceNext Peripheral.edge (Peripheral.crossing j, 1) = (Peripheral.crossing (j + 1), 2) ∧
        faceNext Peripheral.edge (Peripheral.crossing (j + 1), 2) = (0, j) := by
  decide +kernel

/-- The value on the triangle beyond the extra point. -/
theorem apply_triangle (h : IsLoopCode p₀ edge low P)
    {f : Fin (Fintype.card (CloseVertex p₀)) × ZMod 4 → ℤ}
    (hf : ∀ d, f (faceNext (closeEdge p₀ edge) d) = f d) (j : ZMod 4) :
    f (closeVertex p₀ (Sum.inr (peripheralCrossing (j + 1))), 2) =
      f (closeVertex p₀ (Sum.inr (peripheralCrossing j)), 1) := by
  have H := isGluedCode_close (up := fun _ => (0 : Fin (g + 1))) h
  rw [← hf (closeVertex p₀ (Sum.inr (peripheralCrossing j)), 1)]
  exact congrArg f (H.symm.faceNext_left (peripheralCrossing j) (peripheralCrossing (j + 1))
    (peripheral_triangle j).2.1).symm

/-- The restriction is constant on the faces of the code. -/
theorem restrictCode_faceNext (h : IsLoopCode p₀ edge low P)
    {f : Fin (Fintype.card (CloseVertex p₀)) × ZMod 4 → ℤ}
    (hf : ∀ d, f (faceNext (closeEdge p₀ edge) d) = f d) (d : Fin m × ZMod 4) :
    restrictCode p₀ f (faceNext edge d) = restrictCode p₀ f d := by
  have H := isGluedCode_close (up := fun _ => (0 : Fin (g + 1))) h
  obtain ⟨⟨q, k'⟩, hq⟩ : ∃ c, faceNext edge d = c := ⟨_, rfl⟩
  obtain ⟨p, k⟩ := d
  rw [hq]
  by_cases hp : p = p₀
  · subst hp
    have e := apply_triangle h hf (-k)
    by_cases hq' : q = p
    · subst hq'
      simp only [restrictCode, dite_true]
      rw [← e, ← hf (closeVertex q (Sum.inr (peripheralCrossing (-k + 1))), 2)]
      have he : edge (q, k) = (q, k' + 1) := edge_eq_of_faceNext_eq hq
      refine congrArg f ?_
      have hP : Peripheral.edge ((peripheralCrossing (-k + 1)).1, 2) = (0, 1 - k) := by
        have := peripheral_edge_edge (0, 1 - k)
        rw [peripheral_edge_zero] at this
        rwa [show -k + 1 = 1 - k by ring]
      simp [faceNext, closeEdge, closeArc, hP, show 1 - (1 - k) = k by ring, he, resume,
        intoPeripheral, show 1 - (k' + 1) = -k' by ring, show (2 : ZMod 4) - 1 = 1 by decide]
    · simp only [restrictCode, dite_true, hq', dite_false]
      rw [← e, ← hf (closeVertex p (Sum.inr (peripheralCrossing (-k + 1))), 2)]
      refine congrArg f (H.symm.faceNext_left_right (peripheralCrossing (-k + 1)) ⟨q, hq'⟩
        (j := -k) (peripheral_triangle (-k)).2.2 ?_).symm
      rwa [neg_neg]
  by_cases hq' : q = p₀
  · subst hq'
    simp only [restrictCode, hp, dite_true, dite_false]
    rw [← hf (closeVertex q (Sum.inl ⟨p, hp⟩), k),
      H.faceNext_left_right ⟨p, hp⟩ (peripheralCrossing (-k')) hq (peripheral_triangle (-k')).1]
  · simp only [restrictCode, hp, hq', dite_false]
    rw [← hf (closeVertex p₀ (Sum.inl ⟨p, hp⟩), k), H.faceNext_left ⟨p, hp⟩ ⟨q, hq'⟩ hq]

/-- The restriction is zero at the base point. -/
theorem restrictCode_marked (h : IsLoopCode p₀ edge low P)
    {f : Fin (Fintype.card (CloseVertex p₀)) × ZMod 4 → ℤ}
    (hP : ∀ d ∈ closeMarked p₀ edge P, f d = 0) {d : Fin m × ZMod 4} (hd : d ∈ P) :
    restrictCode p₀ f d = 0 := by
  have H := isGluedCode_close (up := fun _ => (0 : Fin (g + 1))) h
  obtain ⟨p, k⟩ := d
  unfold restrictCode
  split_ifs with hp
  · refine hP _ ((H.mem_right _ _).2 (Or.inr ⟨-k, ?_, ?_⟩))
    · have key : ∀ j : ZMod 4,
          ((0 : Fin 5), j) ∈ faceOf Peripheral.edge (Peripheral.crossing j, 1) := by decide +kernel
      exact key (-k)
    · have e : p = p₀ := hp
      rwa [neg_neg, ← e]
  · exact hP _ ((H.mem_left _ _).2 (Or.inl hd))

/-- The peripheral corners beside the circle. -/
theorem peripheral_marked : ∀ (q : Fin 5) (k : ZMod 4), q ≠ 0 →
    (q, k) ∈ Peripheral.marked ∨
      (k = 1 ∧ ∃ j, q = Peripheral.crossing j) ∨ (k = 2 ∧ ∃ j, q = Peripheral.crossing (j + 1)) := by
  decide +kernel

/-- **A function of faces of the closed code without jumps along one family is zero.** -/
theorem eq_zero_of_no_jump (h : IsCircleCode p₀ edge low up P) (s : Bool)
    (f : Fin (Fintype.card (CloseVertex p₀)) × ZMod 4 → ℤ)
    (hf : ∀ d, f (faceNext (closeEdge p₀ edge) d) = f d)
    (hP : ∀ d ∈ closeMarked p₀ edge P, f d = 0)
    (he : ∀ d, endColour d = s → f (closeEdge p₀ edge d) = f d) : f = 0 := by
  have H := isGluedCode_close (up := up) h.toIsLoopCode
  have jumpFree : ∀ d, endColour d = s → f (d.1, d.2 - 1) = f d := fun d hd =>
    (apply_edge H.edge_edge hf d).symm.trans (he d hd)
  have hg := restrictCode_faceNext h.toIsLoopCode hf
  have hgP := fun d hd => restrictCode_marked h.toIsLoopCode hP (d := d) hd
  have hr : ∀ d : Fin m × ZMod 4, d.1 ≠ p₀ → endColour d = s →
      restrictCode p₀ f (edge d) = restrictCode p₀ f d := fun d hd hs => by
    rw [apply_edge h.edge_edge hg]
    simp only [restrictCode, hd, dite_false]
    exact jumpFree (closeVertex p₀ (Sum.inl ⟨d.1, hd⟩), d.2) hs
  have h0 : restrictCode p₀ f = 0 := by
    cases s
    · refine h.beta_complement _ hg hgP fun d hd => ?_
      by_cases hp : d.1 = p₀
      · rw [apply_edge h.edge_edge hg]
        simp only [restrictCode, hp, dite_true]
        have hj := jumpFree (closeVertex p₀ (Sum.inr (peripheralCrossing (-d.2 + 1))), 2)
          (by simp [endColour]; decide)
        rw [apply_triangle h.toIsLoopCode hf (-d.2)] at hj
        rw [show -(d.2 - 1) = -d.2 + 1 by ring]
        rw [show (2 : ZMod 4) - 1 = 1 by decide] at hj
        exact hj
      · exact hr d hp ((isAlphaEnd_iff hp d.2).1 hd)
    · refine h.alpha_complement _ hg hgP fun d hd => hr d (fun w => hd (Or.inl w)) ?_
      rcases Bool.eq_false_or_eq_true (endColour d) with w | w
      · exact w
      · exact absurd ((isAlphaEnd_iff (fun q => hd (Or.inl q)) d.2).2 w) hd
  funext ⟨r, k⟩
  obtain ⟨p | q, rfl⟩ := (closeVertex p₀).surjective r
  · have := congrFun h0 (p.1, k)
    simpa [restrictCode, p.2] using this
  · have one : ∀ j, f (closeVertex p₀ (Sum.inr (peripheralCrossing j)), 1) = 0 := fun j => by
      have := congrFun h0 (p₀, -j)
      simpa [restrictCode] using this
    rcases peripheral_marked q.1 k q.2 with hm | ⟨rfl, j, hj⟩ | ⟨rfl, j, hj⟩
    · exact hP _ ((H.mem_right q k).2 (Or.inl hm))
    · rw [show q = peripheralCrossing j from Subtype.ext hj]
      exact one j
    · rw [show q = peripheralCrossing (j + 1) from Subtype.ext hj,
        apply_triangle h.toIsLoopCode hf j]
      exact one j

/-- **The code closed by the peripheral circle is nice.** -/
theorem isNiceClosedCode_close (h : IsCircleCode p₀ edge low up P) :
    IsNiceClosedCode (closeEdge p₀ edge) (closeCirc p₀ low up) (closeMarked p₀ edge P) := by
  have hd := isDartCode_close h
  have H := isGluedCode_close (up := up) h.toIsLoopCode
  have hP := H.faceNext_mem h.toIsLoopCode Peripheral.isLoopCode
  have hnice := H.hasBigonSquareFaces h.toIsLoopCode Peripheral.isLoopCode
  refine ⟨hd, hnice, ?_, eq_zero_of_no_jump h⟩
  classical
  have key : ∀ (s : Bool) (Q : Fin (Fintype.card (CloseVertex p₀)) × ZMod 4 → Prop),
      (∀ d ∈ closeMarked p₀ edge P, Q d) → (∀ d, Q d → Q (faceNext (closeEdge p₀ edge) d)) →
      (∀ d, endColour d = s → (Q (d.1, d.2 - 1) ↔ Q d)) → ∀ d, Q d := by
    intro s Q hQP hQ hQs d
    set f := faceNext (closeEdge p₀ edge)
    have it : ∀ n e, Q e → Q (f^[n] e) := fun n => by
      induction n with
      | zero => exact fun _ he => he
      | succ n ih => exact fun e he => by rw [iterate_succ_apply]; exact ih _ (hQ e he)
    have back : ∀ e, Q (f e) → Q e := fun e he => by
      obtain ⟨N, hN, hN'⟩ : ∃ N, 0 < N ∧ IsPeriodicPt f N e :=
        ⟨_, minimalPeriod_pos_of_mem_periodicPts ((faceNext_injective H.edge_edge).mem_periodicPts e),
          isPeriodicPt_minimalPeriod f e⟩
      obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      have := it N _ he
      rwa [← iterate_succ_apply, hN'.eq] at this
    let φ : Fin (Fintype.card (CloseVertex p₀)) × ZMod 4 → ℤ := fun e => if Q e then 0 else 1
    have hφ : ∀ e, φ (f e) = φ e := fun e => if_congr ⟨back e, hQ e⟩ rfl rfl
    have h0 := eq_zero_of_no_jump h s φ hφ (fun e he => if_pos (hQP e he)) fun e he => by
      rw [apply_edge H.edge_edge hφ]
      exact if_congr (hQs e he) rfl rfl
    by_contra hQd
    simpa [φ, hQd] using congrFun h0 d
  have hsame : ∀ Q : Fin (Fintype.card (CloseVertex p₀)) × ZMod 4 → Prop,
      (∀ d, Q d → Q (acrossUpper d)) →
        ∀ d, endColour d = true → (Q (d.1, d.2 - 1) ↔ Q d) := by
    intro Q hQ d hd
    obtain ⟨p, k⟩ := d
    have hk : (k - 1 = 0 ∨ k - 1 = 2) ∧ ¬(k = 0 ∨ k = 2) :=
      (by decide : ∀ k : ZMod 4, decide (k = 1 ∨ k = 3) = true →
        (k - 1 = 0 ∨ k - 1 = 2) ∧ ¬(k = 0 ∨ k = 2)) k hd
    constructor <;> intro q <;> have := hQ _ q <;>
      simpa [acrossUpper, hk.1, hk.2] using this
  have hsame' : ∀ Q : Fin (Fintype.card (CloseVertex p₀)) × ZMod 4 → Prop,
      (∀ d, Q d → Q (acrossLower d)) →
        ∀ d, endColour d = false → (Q (d.1, d.2 - 1) ↔ Q d) := by
    intro Q hQ d hd
    obtain ⟨p, k⟩ := d
    have hk : ¬(k - 1 = 0 ∨ k - 1 = 2) ∧ (k = 0 ∨ k = 2) :=
      (by decide : ∀ k : ZMod 4, decide (k = 1 ∨ k = 3) = false →
        ¬(k - 1 = 0 ∨ k - 1 = 2) ∧ (k = 0 ∨ k = 2)) k hd
    constructor <;> intro q <;> have := hQ _ q <;>
      simpa [acrossLower, hk.1, hk.2] using this
  exact isAdmissibleCode_of_connected H.edge_edge
    (fun d => by
      have e := hd.colour_edge d
      have key : ∀ a b : ZMod 4, decide (a = 1 ∨ a = 3) = decide (b = 1 ∨ b = 3) →
          ((a = 0 ∨ a = 2) ↔ (b = 0 ∨ b = 2)) := by decide
      exact key _ _ e)
    hP hnice (fun Q a b c => key true Q a b (hsame Q c)) fun Q a b c => key false Q a b (hsame' Q c)

end FloerTheory.BorderedUniqueness.CodeSquare
