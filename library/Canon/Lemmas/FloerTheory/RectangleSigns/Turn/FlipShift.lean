/-
The sign of the half turn at ends turned through whole turns.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DiscHalfTurn

/-!
# The half turn and whole turns of the ends

Whole turns across the strip are read backwards by the half turn, and a system of orientations is
invariant under them.  So the sign of the half turn between two ends is that between the ends
turned alike.

## Main results

* `FloerTheory.RectangleSigns.flipField_turnPotential`: the turned potential read backwards.
* `FloerTheory.RectangleSigns.flipSign_shiftEnd`: **one sign**.
-/

open Set SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open FarFloer.Signs (flipField flipOut flipBack isGeneric_neg isPotential_flip flipChange)
open FloerAnalysis.StripTurn (turn turn_apply)
open HeegaardFloer (StripBorder)

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ}

/-- A rotation by whole turns read backwards. -/
theorem endRotation_turn (k : ℤ) (q : ℝ × ℝ) :
    TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) (turn q).1 =
      TR.endRotation (shiftEnd (-k) (0 : Fin d → ℝ)) q.1 := by
  rw [turn_apply, endRotation_one_sub k 0 q.1, ← shiftEnd_neg_neg, neg_zero]
  refine ContinuousLinearMap.ext fun v => funext fun i => ?_
  simp [TR.endRotation_apply]

/-- A turned section read backwards. -/
theorem flipBack_turnSection (k : ℤ) (f : ℝ × ℝ → Fin d → ℂ) :
    flipBack d (turnSection k f) = turnSection (-k) (flipBack d f) := by
  funext q
  show TR.endRotation (shiftEnd (-k) (0 : Fin d → ℝ)) (turn q).1 (f (turn q)) =
    TR.endRotation (shiftEnd (- -k) (0 : Fin d → ℝ)) q.1 (f (turn q))
  rw [endRotation_turn]

/-- **The turned potential read backwards.** -/
theorem flipField_turnPotential (k : ℤ) (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    flipField (turnPotential k S) = turnPotential (-k) (flipField S) := by
  funext q
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [flipField, turnPotential, endRotation_turn, neg_apply, add_apply,
    ContinuousLinearMap.comp_apply, map_neg, neg_neg, neg_add_rev]
  rw [add_comm]
  refine congrArg _ (funext fun i => ?_)
  simp only [diagI, CR.diagTerm_apply, shiftEnd, Pi.neg_apply, Pi.zero_apply]
  split_ifs <;> push_cast <;> ring

/-- A turned border read backwards. -/
theorem transport_turnSection_flip (k : ℤ) (f : StripBorder d) :
    (f.transport (turnSection k) (turnSection (-k))).transport (flipOut d) (flipBack d) =
      (f.transport (flipOut d) (flipBack d)).transport (turnSection (-k)) (turnSection k) := by
  obtain ⟨m, n, ψ, Q, A⟩ := f
  refine congrArg₂ (fun a b => (⟨m, n, a, b, A⟩ : StripBorder d)) (funext fun j => ?_)
    (funext fun u => congrArg Q ?_)
  · show flipOut d (turnSection k (ψ j)) = turnSection (-k) (flipOut d (ψ j))
    simp [flipOut, flipBack_turnSection]
  · show turnSection (-k) (flipBack d u) = flipBack d (turnSection k u)
    rw [flipBack_turnSection]

variable {s : (Fin d → ℝ) → (Fin d → ℝ) →
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}

/-- **One sign of the half turn** between two ends and the ends turned alike. -/
theorem flipSign_shiftEnd (hs : IsSignSystem s) {e e' : Fin d → ℝ} (he : IsGeneric e)
    (he' : IsGeneric e') {c : ℤ} (m : ℤ)
    (h : ∀ S g, IsPotential e e' S → IsModelFraming g S →
      s (-e') (-e) (flipField S) (g.transport (flipOut d) (flipBack d)) = c * s e e' S g) :
    ∀ S g, IsPotential (shiftEnd m e) (shiftEnd m e') S → IsModelFraming g S →
      s (-shiftEnd m e') (-shiftEnd m e) (flipField S) (g.transport (flipOut d) (flipBack d)) =
        c * s (shiftEnd m e) (shiftEnd m e') S g := by
  intro S g hS hg
  have hm := isGeneric_shiftEnd m he
  have hm' := isGeneric_shiftEnd m he'
  have hS₀ : IsPotential e e' (turnPotential (-m) S) := by
    simpa [shiftEnd_add, shiftEnd_zero] using hS.turn (-m)
  have hg₀ := hg.turn hm hm' hS (-m)
  have hgT : IsModelFraming (g.transport (flipOut d) (flipBack d)) (flipField S) :=
    (flipChange d).isFraming
      ⟨((stripModel d).realises _ _ _ hm hm' hS).isLinearMap,
        fun u hu => ((stripModel d).realises _ _ _ hm hm' hS).mapsTo ⟨u, hu⟩,
        fun u hu => FarFloer.Signs.modelOperator_flip hu⟩ hg
  have e₁ := hs.turn _ _ hm hm' S g (-m) hS hg
  have e₂ := hs.turn _ _ (isGeneric_neg hm') (isGeneric_neg hm) _ _ m (isPotential_flip hS) hgT
  simp only [shiftEnd_add, neg_add_cancel, shiftEnd_zero, neg_neg] at e₁ hg₀
  have key := h _ _ hS₀ hg₀
  rw [flipField_turnPotential, neg_neg, show g.transport (turnSection (-m)) (turnSection m) =
    g.transport (turnSection (-m)) (turnSection (- -m)) by rw [neg_neg],
    transport_turnSection_flip, neg_neg] at key
  have ha : ∀ p : Fin d → ℝ, shiftEnd m (-shiftEnd m p) = -p := fun p => by
    rw [← shiftEnd_neg_neg, shiftEnd_add, add_neg_cancel, shiftEnd_zero]
  rw [ha, ha] at e₂
  rw [← e₂, key, e₁]

end FloerTheory.RectangleSigns

end
