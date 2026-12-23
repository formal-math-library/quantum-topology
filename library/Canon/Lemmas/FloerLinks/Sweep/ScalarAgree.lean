/-
Steps make the scalars of all resolutions agree.
-/
import Canon.Lemmas.FloerLinks.Sweep.DotSlide
import Canon.Lemmas.FloerLinks.RootValue.Monochrome

/-!
# The scalars of the resolutions agree

A function of the resolutions that takes one value at the two ends of every step that is not zero
takes the value of the oriented resolution at all resolutions that have colourings, when every
crossing of every resolution has a colouring whose left strand changes its pigment there.  On the
closure of a braid word, two pigments given by the parity of the position are such a colouring.

* `FloerLinks.Sweep.eq_orientedState_of_steps`: the value of the oriented resolution.
-/

open GlFoam GlFoam.DrawnDiagram

noncomputable section

namespace FloerLinks.Sweep

set_option maxSynthPendingDepth 3

variable {N : ℕ} {D : DrawnDiagram}

/-- **One value at all resolutions.**  A function that keeps its value along every step that is
not zero is constant, if at each crossing of each resolution some colouring changes the pigment of
the left strand. -/
theorem eq_orientedState_of_steps (hD : D.IsUncoloured) {α : Type*} {z : D.State → α}
    (hz : ∀ c (x y : Coloured N D), stepEntries N D c x y ≠ 0 → z x.1 = z y.1)
    (hw : ∀ r c, ∃ x : Coloured N D, x.1 = r ∧ slideWeight c x ≠ 0) (r : D.State) :
    z r = z (RootValue.orientedState D) := by
  induction h : ∑ c, (r c : ℕ) using Nat.strong_induction_on generalizing r with
  | _ n ih =>
    subst h
    by_cases h0 : ∀ c, (r c : ℕ) = 0
    · rw [show r = RootValue.orientedState D from funext fun c => Fin.ext (h0 c)]
    push Not at h0
    obtain ⟨c, hc⟩ := h0
    obtain ⟨x, rfl, hx⟩ := hw r c
    have hle := choice_le_one hD x.1 c
    obtain ⟨y, hy, hstep⟩ : ∃ y : Coloured N D, z y.1 = z x.1 ∧
        (D.IsStepAt c x.1 y.1 ∨ D.IsStepAt c y.1 x.1) := by
      by_cases hs : (x.1 c : ℕ) = sourceChoice D c
      · obtain ⟨y, hy⟩ := (exists_step_from_iff hD).2 ⟨hs, hx⟩
        exact ⟨y, (hz c x y hy).symm, .inl ((stepEntries_ne_zero_iff hD).1 hy).1⟩
      · obtain ⟨y, hy⟩ := (exists_step_to_iff hD).2 ⟨hs, hx⟩
        exact ⟨y, hz c y x hy, .inr ((stepEntries_ne_zero_iff hD).1 hy).1⟩
    have hoff : ∀ e, e ≠ c → y.1 e = x.1 e := fun e he => by
      rcases hstep with h | h
      · exact h.1 e he
      · exact (h.1 e he).symm
    have hyc : (y.1 c : ℕ) = 0 := by
      rcases hstep with h | h <;> rcases choices_of_step hD h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    refine hy.symm.trans (ih _ ?_ y.1 rfl)
    refine Finset.sum_lt_sum (fun e _ => ?_) ⟨c, Finset.mem_univ c, by omega⟩
    rcases eq_or_ne e c with rfl | he
    · omega
    · rw [hoff e he]

end FloerLinks.Sweep
