/-
The capped mirrored code of a realisable code.
-/
import Canon.Lemmas.FloerTheory.DiagonalPiece.Circles
import Canon.Lemmas.FloerTheory.DiagonalPiece.Complements
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.RealisableExchange

/-!
# The capped mirrored code is realisable

The diagonal piece adds eight crossings, one α-circle, one β-circle and six faces, and keeps the
circuits at the base point, so the reflected and capped code of a realisable code is realisable;
with the mirrored code this gives the left piece that turns hat complexes into morphisms.

## Main results

* `FloerTheory.BorderedUniqueness.Mirror.isRealisableCode_capped`: the reflected and capped code.
* `FloerTheory.BorderedUniqueness.Mirror.isRealisableCode_cappedExchange`: that of the mirrored
  code.
-/

namespace FloerTheory.BorderedUniqueness.Mirror

open BorderedFloer BorderedFloer.LoopExchange BorderedFloer.CodeGluing HeegaardFloer
  FloerTheory.DiagonalPiece

variable {m g : ℕ} {p₀ : Fin m} {edge₀ : Fin m × ZMod 4 → Fin m × ZMod 4}
  {P₀ : Finset (Fin m × ZMod 4)} {low₀ : Fin m → Fin g ⊕ Fin 2} {up₀ : Fin m → Fin (g + 1)}

/-- **The reflected and capped code of a realisable code is realisable.** -/
theorem isRealisableCode_capped (h : IsRealisableCode p₀ edge₀ low₀ up₀ P₀) :
    IsRealisableCode (oldPoint p₀) (edge p₀ edge₀) (low up₀) (DiagonalPiece.up low₀)
      (marked p₀ P₀) where
  toIsLoopCode := isLoopCode h.toIsLoopCode h.up_edge
  up_edge := DiagonalPiece.up_edge h.toIsLoopCode
  alpha_circle := DiagonalPiece.alpha_circle h.toIsLoopCode h.beta_circle
  beta_circle := DiagonalPiece.beta_circle h.toIsLoopCode h.alpha_circle
  exists_low i := by
    obtain ⟨p, hp, hi⟩ := h.exists_up i
    exact ⟨oldPoint p, fun e => hp (oldPoint_injective e), by simp [low, oldPoint, hi]⟩
  exists_up j := by
    obtain ⟨i | s, rfl⟩ := circleIndex.surjective j
    · obtain ⟨p, hp, hi⟩ := h.exists_low i
      exact ⟨oldPoint p, fun e => hp (oldPoint_injective e),
        by simp [DiagonalPiece.up, oldPoint, hi]⟩
    · obtain ⟨q, hq⟩ : ∃ q : CurvePairing.Path, loopOfSide q.1.1 = s := by
        revert s
        decide
      exact ⟨newPoint q, (oldPoint_ne_newPoint _ _).symm,
        by simp [DiagonalPiece.up, newPoint, hq]⟩
  alpha_complement := DiagonalPiece.alpha_complement h.toIsLoopCode h.beta_complement
  beta_complement := DiagonalPiece.beta_complement h.toIsLoopCode h.alpha_complement
  genus_eq := by
    rw [card_faces h.toIsLoopCode, card_marked_faces h.toIsLoopCode]
    linarith [h.genus_eq]

/-- **The capped mirrored code of a realisable code is realisable.** -/
theorem isRealisableCode_cappedExchange (h : IsRealisableCode p₀ edge₀ low₀ up₀ P₀) :
    IsRealisableCode (oldPoint p₀) (edge p₀ (exchangeEdge p₀ edge₀)) (low up₀)
      (DiagonalPiece.up (exchangeLow low₀)) (marked p₀ (P₀.image (exchangeCorner p₀))) :=
  isRealisableCode_capped (isRealisableCode_exchange h)

end FloerTheory.BorderedUniqueness.Mirror
