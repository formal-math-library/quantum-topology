/-
The mirrored code of a realisable code.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Code
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realise.Code

/-!
# The mirrored code is realisable

Renaming the ends carries the curves, the circuits and the complements of a code to those of its
mirror, so the mirror of a realisable code is realisable.

## Main results

* `FloerTheory.BorderedUniqueness.Mirror.isRealisableCode_exchange`: the mirrored code.
-/

namespace FloerTheory.BorderedUniqueness.Mirror

open BorderedFloer BorderedFloer.LoopExchange BorderedFloer.CodeGluing HeegaardFloer Function

variable {m g : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}

/-- A renamed end turned half round is the renamed end turned half round. -/
theorem exchangeEnd_half_turn (d : Fin m × ZMod 4) :
    exchangeEnd p₀ (d.1, d.2 + 2) = ((exchangeEnd p₀ d).1, (exchangeEnd p₀ d).2 + 2) := by
  refine Prod.ext rfl ?_
  show -(d.2 + 2) + quarter p₀ d.1 = -d.2 + quarter p₀ d.1 + 2
  have key : ∀ a b : ZMod 4, -(a + 2) + b = -a + b + 2 := by decide
  exact key _ _

/-- Going straight along the mirrored code is going straight along the code, renamed. -/
theorem iterate_straight_exchange (k : ℕ) (d : Fin m × ZMod 4) :
    (fun x => ((exchangeEdge p₀ edge x).1, (exchangeEdge p₀ edge x).2 + 2))^[k]
        (exchangeEnd p₀ d) =
      exchangeEnd p₀ ((fun x => ((edge x).1, (edge x).2 + 2))^[k] d) :=
  (Semiconj.iterate_right (f := exchangeEnd p₀) (fun x => by
    show exchangeEnd p₀ ((edge x).1, (edge x).2 + 2) = ((exchangeEdge p₀ edge _).1, _)
    rw [exchangeEdge_exchangeEnd, exchangeEnd_half_turn]) k d).symm

/-- The circuit after a corner, seen in the mirrored code. -/
theorem faceNext_exchangeCorner (hedge : ∀ d, edge (edge d) = d) (d : Fin m × ZMod 4) :
    faceNext (exchangeEdge p₀ edge) (exchangeCorner p₀ (faceNext edge d)) =
      exchangeCorner p₀ d := by
  rw [exchangeEdge, exchangeCorner, faceNext_turn, faceNext_mirrorEdge hedge]
  rfl

/-- A property of corners that passes along faces is across an arc the same at both sides of its
end. -/
theorem iff_across (hedge : ∀ d, edge (edge d) = d) {R : Fin m × ZMod 4 → Prop}
    (hface : ∀ d, R (faceNext edge d) ↔ R d) (d : Fin m × ZMod 4) :
    (R (edge d) ↔ R d) ↔ (R (d.1, d.2 - 1) ↔ R d) := by
  rw [← hface (edge d), faceNext, hedge]

/-- **A property of corners of the mirrored code read on the code.** -/
theorem forall_of_exchange (hedge : ∀ d, edge (edge d) = d) {K : Fin m × ZMod 4 → Prop}
    (hK : ∀ d, K (exchangeEnd p₀ d) ↔ K d)
    (h : ∀ R : Fin m × ZMod 4 → Prop, (∀ d ∈ P, R d) → (∀ d, R (faceNext edge d) ↔ R d) →
      (∀ d, K d → (R (edge d) ↔ R d)) → ∀ d, R d)
    (R : Fin m × ZMod 4 → Prop) (hP : ∀ d ∈ P.image (exchangeCorner p₀), R d)
    (hface : ∀ d, R (faceNext (exchangeEdge p₀ edge) d) ↔ R d)
    (hcross : ∀ d, K d → (R (exchangeEdge p₀ edge d) ↔ R d)) (d : Fin m × ZMod 4) : R d := by
  have hface' : ∀ c, R (exchangeCorner p₀ (faceNext edge c)) ↔ R (exchangeCorner p₀ c) := fun c =>
    ((hface _).symm.trans (iff_of_eq (congrArg R (faceNext_exchangeCorner hedge c))))
  have key := h (fun c => R (exchangeCorner p₀ c))
    (fun c hc => hP _ (Finset.mem_image_of_mem _ hc)) hface' fun c hc => ?_
  · have := key (exchangeCorner p₀ d)
    rwa [exchangeCorner_exchangeCorner] at this
  · have h' := (iff_across (exchangeEdge_involutive hedge) hface _).1
      (hcross (exchangeEnd p₀ c) ((hK c).2 hc))
    have e₁ : exchangeCorner p₀ c =
        ((exchangeEnd p₀ c).1, (exchangeEnd p₀ c).2 - 1) := by
      refine Prod.ext rfl ?_
      show -c.2 - 1 + quarter p₀ c.1 = -c.2 + quarter p₀ c.1 - 1
      ring
    have e₂ : exchangeCorner p₀ (c.1, c.2 - 1) = exchangeEnd p₀ c := by
      refine Prod.ext rfl ?_
      show -(c.2 - 1) - 1 + quarter p₀ c.1 = -c.2 + quarter p₀ c.1
      ring
    refine (iff_across (R := fun c => R (exchangeCorner p₀ c)) hedge hface' c).2 ?_
    show R (exchangeCorner p₀ (c.1, c.2 - 1)) ↔ R (exchangeCorner p₀ c)
    rw [e₁, e₂]
    exact h'.symm

/-- **The mirrored code of a realisable code is realisable.** -/
theorem isRealisableCode_exchange (h : IsRealisableCode p₀ edge low up P) :
    IsRealisableCode p₀ (exchangeEdge p₀ edge) (exchangeLow low) up
      (P.image (exchangeCorner p₀)) where
  toIsLoopCode := isLoopCode_exchange h.toIsLoopCode
  up_edge := up_exchangeEdge h.up_edge
  alpha_circle d e hd he hde := by
    obtain ⟨c, rfl⟩ : ∃ c, exchangeEnd p₀ c = d := ⟨_, exchangeEnd_exchangeEnd p₀ d⟩
    obtain ⟨c', rfl⟩ : ∃ c', exchangeEnd p₀ c' = e := ⟨_, exchangeEnd_exchangeEnd p₀ e⟩
    rw [alphaLabel_exchangeEnd, alphaLabel_exchangeEnd] at hde
    obtain ⟨k, hk⟩ := h.alpha_circle c c' ((isAlphaEnd_exchangeEnd c).1 hd)
      ((isAlphaEnd_exchangeEnd c').1 he) (Injective.sumMap injective_id Fin.rev_injective hde)
    exact ⟨k, by rw [iterate_straight_exchange]; exact hk⟩
  beta_circle d e hd he hde := by
    obtain ⟨c, rfl⟩ : ∃ c, exchangeEnd p₀ c = d := ⟨_, exchangeEnd_exchangeEnd p₀ d⟩
    obtain ⟨c', rfl⟩ : ∃ c', exchangeEnd p₀ c' = e := ⟨_, exchangeEnd_exchangeEnd p₀ e⟩
    obtain ⟨k, hk⟩ := h.beta_circle c c' (mt (isAlphaEnd_exchangeEnd c).2 hd)
      (mt (isAlphaEnd_exchangeEnd c').2 he) hde
    exact ⟨k, by rw [iterate_straight_exchange]; exact hk⟩
  exists_low i := by
    obtain ⟨p, hp, hi⟩ := h.exists_low i
    exact ⟨p, hp, by simp [exchangeLow, hi]⟩
  exists_up := h.exists_up
  alpha_complement R := forall_of_exchange h.edge_edge
    (K := fun d => ¬IsAlphaEnd p₀ d) (fun d => not_congr (isAlphaEnd_exchangeEnd d))
    h.alpha_complement R
  beta_complement R := forall_of_exchange h.edge_edge
    (K := IsAlphaEnd p₀) isAlphaEnd_exchangeEnd h.beta_complement R
  genus_eq := by
    have e : (P.image (exchangeCorner p₀)).image (faceOf (exchangeEdge p₀ edge)) =
        (P.image (faceOf edge)).image (Finset.image (exchangeCorner p₀)) := by
      rw [Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun d _ => faceOf_exchange h.edge_edge d
    rw [faces_exchange h.edge_edge, e,
      Finset.card_image_of_injective _ (Finset.image_injective (exchangeCorner_injective p₀)),
      Finset.card_image_of_injective _ (Finset.image_injective (exchangeCorner_injective p₀))]
    exact h.genus_eq

end FloerTheory.BorderedUniqueness.Mirror
