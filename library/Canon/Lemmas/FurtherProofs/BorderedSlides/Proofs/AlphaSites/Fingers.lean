/-
Two fingers that make a gate.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.AlphaSites.Gate

/-!
# Two fingers make a gate

A beta edge is pushed across an alpha edge, and then the tip of the finger is pushed on across an
old alpha edge.  Between the two edges the inside of the finger is a square, and its tip is a bigon.

## Main results

* `FurtherProofs.BorderedSlides.hasTip_of_fingers`.
-/

noncomputable section

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap Sutured.Nice

namespace FurtherProofs.BorderedSlides

attribute [local implicit_reducible] SquareMap.push

variable {M : SquareMap} {s a y : M.Dart} (h₁ : M.CanPush s fun _ : Fin 1 => a) {k : Bool}
  (h₂ : (poked h₁).CanPush (tipDart h₁ k false) fun _ : Fin 1 => .inl y)

/-- The inside of the first finger is off the edge that the second one crosses. -/
theorem not_alphaEnd_tipDart (e : Bool) :
    ¬ ∃ q, alphaEnd (M := poked h₁) (fun _ : Fin 1 => .inl y) q = tipDart h₁ e true := by
  have h : ∀ x : M.Dart, (poked h₁).sA (.inl x) ≠ tipDart h₁ e true ∧
      (poked h₁).sA (.inl x) ≠ .inr (0, e, false, true) := fun x => by
    by_cases hx : ∃ q, alphaEnd (fun _ : Fin 1 => a) q = x
    · obtain ⟨⟨i, e', f⟩, rfl⟩ := hx
      rw [push_sA_alphaEnd h₁]
      constructor <;> exact fun h' => Bool.false_ne_true
        (congrArg (fun z : Fin 1 × Bool × Bool × Bool => z.2.2.2) (Sum.inr_injective h'))
    · rw [push_sA_inl h₁ hx]
      exact ⟨Sum.inl_ne_inr, Sum.inl_ne_inr⟩
  rintro ⟨⟨i, _ | _, _ | _⟩, hq⟩
  · exact Sum.inl_ne_inr hq
  · exact Sum.inl_ne_inr hq
  · exact (h y).1 hq
  · refine (h y).2 ?_
    have := congrArg (poked h₁).fA hq
    rwa [show (poked h₁).fA (alphaEnd (M := poked h₁) (fun _ : Fin 1 => .inl y) (i, true, true)) =
      (poked h₁).sA (.inl y) from (poked h₁).fA_fA _] at this

/-- The edge of the square goes on to the second crossed edge. -/
theorem sB_of_fingers :
    (poked h₂).sB (.inl (tipDart h₁ k true)) = .inr (0, true, false, true) :=
  push_sB_betaEnd h₂ true true

/-- **Two fingers make a square with a bigon beyond it.** -/
theorem hasTip_of_fingers : HasTip (poked h₂) (.inl (tipDart h₁ k true)) := by
  have hA : (poked h₂).sA (.inl (tipDart h₁ k true)) = .inl (tipDart h₁ (!k) true) :=
    push_sA_inl h₂ (not_alphaEnd_tipDart h₁ k)
  have hB : ∀ e, (poked h₂).sB (.inl (betaEnd (M := poked h₁) (tipDart h₁ k false) (e, true))) =
      .inr (0, e, false, true) := fun e => push_sB_betaEnd h₂ e true
  have h1 := sB_of_fingers h₁ h₂
  have h2 : (poked h₂).sB (.inl (tipDart h₁ (!k) true)) = .inr (0, false, false, true) := by
    rw [← hB false]
    congr 2
  refine ⟨?_, ?_, ?_⟩
  · rw [hA, h1, h2]
    rfl
  · rw [h1]
    exact sB_tipDart h₂ true true
  · rw [h1]
    intro h'
    simpa using Sum.inr_injective h'

/-- No old dart is in the square or in the bigon. -/
theorem inl_inl_notMem_gate (x : M.Dart) :
    .inl (.inl x) ∉ gate (poked h₂) (.inl (tipDart h₁ k true)) := by
  have h := sB_of_fingers h₁ h₂
  rintro (h' | h' | h' | h' | h' | h')
  · exact Sum.inl_ne_inr (Sum.inl_injective h')
  · rw [push_sA_inl h₂ (not_alphaEnd_tipDart h₁ k)] at h'
    exact Sum.inl_ne_inr (Sum.inl_injective h')
  all_goals
    rw [h] at h'
    exact Sum.inl_ne_inr h'

/-- The face before the gate is that behind the first finger. -/
theorem sB_fA_of_fingers :
    (poked h₂).sB ((poked h₂).fA (.inl (tipDart h₁ k true))) =
      .inl (.inl (betaEnd s (k, true))) := by
  have h : ¬ ∃ q, betaEnd (M := poked h₁) (tipDart h₁ k false) q = .inr (0, k, false, true) := by
    have key : ∀ q, ∃ e k', betaEnd (M := poked h₁) (tipDart h₁ k false) q = tipDart h₁ e k' := by
      rintro ⟨_ | _, _ | _⟩
      exacts [⟨_, _, sB_tipDart h₁ k false⟩,
        ⟨_, _, congrArg (poked h₁).fB (sB_tipDart h₁ k false)⟩, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩]
    rintro ⟨q, hq⟩
    obtain ⟨e, k', h'⟩ := key q
    exact Bool.false_ne_true (congrArg (fun z : Fin 1 × Bool × Bool × Bool => z.2.2.1)
      (Sum.inr_injective (hq.symm.trans h')))
  exact (push_sB_inl h₂ h).trans (congrArg Sum.inl (push_sB_zero h₁ k true))

end FurtherProofs.BorderedSlides
