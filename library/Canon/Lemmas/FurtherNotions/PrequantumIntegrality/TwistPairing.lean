/-
The pairing of Atiyah and Bott with the velocity of a twist.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Pairing

/-!
# The pairing with the velocity of a twist

Conjugation of the values on the first handle by a one-parameter group that commutes with their
commutator is a flow on the representations of the surface group.  The pairing of Atiyah and Bott
with its velocity depends only on the variation of the commutator.

## Main result

* `FurtherNotions.PrequantumIntegrality.atiyahBottPairing_twist`
-/

open FurtherTheory.Faithful Goldman QuantumRep.SUn
open scoped Real commutatorElement

namespace FurtherNotions.PrequantumIntegrality

variable {g n : ℕ} {d : ZMod n} {ρ : IrreducibleRep g n d}

/-- **The pairing with the velocity of a twist** along the boundary of the first handle. -/
theorem atiyahBottPairing_twist (hg : 0 < g) (c c' : ρ.tangentCocycles) (X : skewTraceFree n)
    (h0 : ∀ k, cocycleValue c' (FreeGroup.of (⟨0, hg⟩, k)) =
      X - adjointAction ρ (FreeGroup.of (⟨0, hg⟩, k)) X)
    (h : ∀ x : Fin g × Fin 2, x.1 ≠ ⟨0, hg⟩ → cocycleValue c' (FreeGroup.of x) = 0) :
    atiyahBottPairing c c' = -(1 / (8 * π ^ 2)) * skewTraceForm n
      (leftTranslated (adjointAction ρ) (cocycleValue c) ⁅handleA ⟨0, hg⟩, handleB ⟨0, hg⟩⁆) X := by
  have hB := skewTraceForm_adjointAction (ρ := ρ)
  have hu := cocycleValue_mul c
  have hinv : ∀ x, leftTranslated (adjointAction ρ) (cocycleValue c) x⁻¹ =
      -adjointAction ρ x (leftTranslated (adjointAction ρ) (cocycleValue c) x) := fun x => by
    have e := leftTranslated_mul hu x x⁻¹
    rw [mul_inv_cancel, inv_inv, leftTranslated, cocycle_one hu, map_zero] at e
    exact eq_neg_of_add_eq_zero_right e.symm
  rw [atiyahBottPairing_eq_handleSum, handleSum_cup hB hu (cocycleValue_mul c'), neg_mul, ← mul_neg]
  congr 1
  rw [Finset.sum_eq_single ⟨0, hg⟩ (fun i _ hi => ?_) (by simp)]
  · have ha : cocycleValue c' (handleA ⟨0, hg⟩) = _ := h0 0
    have hb : cocycleValue c' (handleB ⟨0, hg⟩) = _ := h0 1
    change _ = X - adjointAction ρ (handleA ⟨0, hg⟩) X at ha
    change _ = X - adjointAction ρ (handleB ⟨0, hg⟩) X at hb
    rw [ha, hb]
    simp only [commutatorPrefix_zero, one_mul]
    generalize handleA (⟨0, hg⟩ : Fin g) = a
    generalize handleB (⟨0, hg⟩ : Fin g) = b
    set l := leftTranslated (adjointAction ρ) (cocycleValue c) with hl
    have hmul : ∀ x y, l (x * y) = adjointAction ρ y⁻¹ (l x) + l y := leftTranslated_mul hu
    have e1 : l ⁅a, b⁆ = adjointAction ρ b (l (a * b * a⁻¹) - l b) := by
      rw [commutatorElement_def, hmul, inv_inv, hinv, map_sub, sub_eq_add_neg]
    have e2 : l (a * b * a⁻¹) = adjointAction ρ a (adjointAction ρ b⁻¹ (l a) + l b - l a) := by
      rw [hmul, inv_inv, hinv, hmul, map_sub, sub_eq_add_neg]
    have f1 := hB b (l (a * b * a⁻¹) - l b) X
    have f2 := hB a (adjointAction ρ b⁻¹ (l a) + l b - l a) X
    have f3 := apply_left_eq hB b⁻¹ (l a) X
    have f4 : l 1 = 0 := by rw [hl, leftTranslated, cocycle_one hu, map_zero]
    rw [← e1] at f1
    rw [← e2] at f2
    rw [inv_inv] at f3
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply] at f1 f2 ⊢
    rw [f4, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]
    linear_combination f1 + f2 + f3
  · have ha : cocycleValue c' (handleA i) = 0 := h (i, 0) hi
    have hb : cocycleValue c' (handleB i) = 0 := h (i, 1) hi
    rw [ha, hb, map_zero, map_zero, add_zero]

end FurtherNotions.PrequantumIntegrality
