/-
The step foams of the switch relation.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickRelationsSwitchFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickStepWeights
import Canon.Lemmas.LinkPoly.FoamEvaluation.FoamWeightsCongr

/-!
# The step foams of the switch relation

The foams of a step at a brick with the powers of the product of all variables on the membrane
join the families that differ by a step, with one weight for all powers.

* `GlFoam.Brick.powerDecoration`: the decoration.
* `GlFoam.Brick.hasStepFoams`: every step has such foams.
* `GlFoam.Brick.hasDualFamilies_switch_window`: the switch relation on dual families.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

namespace Brick

open Finsupp (single)
open MvPolynomial (X)
open FoamBetween

variable {N : ℕ} {H H' : ℤ × ℤ →₀ ℤ} {p : ℤ × ℤ} {m : ℕ}

/-- The decoration by the power `t` of the product of all variables. -/
noncomputable def powerDecoration (m t : ℕ) : MvPolynomial.symmetricSubalgebra (Fin m) ℤ :=
  ⟨∏ k, X k ^ t, fun e => by
    simp only [map_prod, map_pow, MvPolynomial.rename_X]
    exact Equiv.prod_comp e fun k => (X k : MvPolynomial (Fin m) ℤ) ^ t⟩

/-- The decoration is homogeneous, of degree `m t`. -/
theorem isHomogeneous_powerDecoration (m t : ℕ) :
    (powerDecoration m t).1.IsHomogeneous (m * t) ∧
      (powerDecoration m t).1.totalDegree = m * t := by
  have h : (powerDecoration m t).1.IsHomogeneous (m * t) := by
    have := MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset (Fin m))
      (fun k => (X k : MvPolynomial (Fin m) ℤ) ^ t) (fun _ => t)
      fun k _ => by simpa using (MvPolynomial.isHomogeneous_X ℤ k).pow t
    simpa [powerDecoration] using this
  refine ⟨h, h.totalDegree ?_⟩
  simp only [powerDecoration]
  exact Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero t (MvPolynomial.X_ne_zero (R := ℤ) k)

section Core

variable {P : Fin 6 → ℝ × ℝ} {C : ℝ × ℝ} {ε : ℤ} (h : IsPolygonStep (web H) (web H') m P C)
  (hP : ∀ g u v, (web (g + single p ε)).netFlow u v = (web g).netFlow u v + polygonTurns P u v)
  (hε : ε ≠ 0) (b : HeightFamily H N) (a : HeightFamily H' N)

include hP hε in
/-- At a step the colour matrices of all decorations have one weight. -/
theorem exists_uniform_weight (hrev : P = hexPoint p ∨ P = hexPoint p ∘ Fin.rev)
    (hcard : (Finset.univ.filter fun x => a.1 x p ≠ b.1 x p).card = m)
    (hx : ∀ x, a.1 x = b.1 x + single p (if a.1 x p ≠ b.1 x p then ε else 0))
    (hf : IsFillable (Γ := web H) (familyColouring H b.1)) :
    ∃ w, (∀ t, colourMatrix N (FoamBetween.polygonStep h (powerDecoration m t))
        (familyColouring H b.1) (familyColouring H' a.1) = w * stepPower p b.1 a.1 t) ∧
      w ^ 2 * webSquare (Γ := web H) (familyColouring H b.1) =
        stepSquare p b.1 a.1 * webSquare (Γ := web H') (familyColouring H' a.1) := by
  set D₀ := powerDecoration m 0
  obtain ⟨c, hb, ha, -⟩ := exists_step h D₀ hP b a hcard hx
  refine ⟨transferWeight (FoamBetween.polygonStep h D₀) c, fun t => ?_, ?_⟩
  · obtain ⟨c', hb', ha', hM⟩ := exists_step h (powerDecoration m t) hP b a hcard hx
    have hbt : (FoamBetween.polygonStep h (powerDecoration m t)).bottomPigments c =
        familyColouring H b.1 := hb
    have hat : (FoamBetween.polygonStep h (powerDecoration m t)).topPigments c =
        familyColouring H' a.1 := ha
    obtain rfl : c' = c :=
      h.colouring_ext (powerDecoration m t) (hb'.trans hbt.symm) (ha'.trans hat.symm)
    rw [hM, algebraMap_stepNumerator_prod _ t rfl hcard, mul_comm,
      transferWeight_congr (W := FoamBetween.polygonStep h D₀)
        (W' := FoamBetween.polygonStep h (powerDecoration m t)) rfl c' (hb.symm ▸ hf)]
  · rw [← squareWeight_step h D₀ hP hε b a hrev c hb ha, ← hb, ← ha]
    exact transferWeight_sq (FoamBetween.polygonStep h D₀) c (hb.symm ▸ hf)

end Core

/-- **Every step of a brick has its foams.** -/
theorem hasStepFoams (N : ℕ) : HasStepFoams N := by
  intro H H' p m hm e
  rcases e with rfl | e
  · refine ⟨fun t => brickRaise H p hm (powerDecoration m t),
      fun t => (isHomogeneous_brick hm _ (isHomogeneous_powerDecoration m t).1).1,
      fun b a hs => exists_colouring_brickRaise hm _ b a (isStep_of_or hm rfl b a hs),
      fun t b a hs => colourMatrix_brickRaise_eq_zero hm _ b a fun h => hs (Or.inl h),
      fun b a hs hb _ => ?_, fun t b a hs hb ha => ?_⟩
    · have hs' := isStep_of_or hm rfl b a hs
      exact exists_uniform_weight (isPolygonStep_raise H p hm)
        (fun g u v => (netFlow_add_single g p u v).1) one_ne_zero b a (Or.inl rfl)
        (card_moved_raise b a hs') (isStep_iff.1.1 hs') hb
    · rw [degree_brickRaise hm _ b a (isStep_of_or hm rfl b a hs) hb ha,
        (isHomogeneous_powerDecoration m t).2, Nat.cast_mul]
      ring
  · obtain rfl : H' = H + single p (-(m : ℤ)) := by
      rw [e, add_assoc, ← Finsupp.single_add, add_neg_cancel, Finsupp.single_zero, add_zero]
    have hdown : ∀ (b : HeightFamily H N) (a : HeightFamily (H + single p (-(m : ℤ))) N),
        (IsStep p b.1 a.1 ∨ IsStep p a.1 b.1) → IsStep p a.1 b.1 := fun b a hs =>
      isStep_of_or hm e a b hs.symm
    refine ⟨fun t => brickLower H p hm (powerDecoration m t),
      fun t => (isHomogeneous_brick hm _ (isHomogeneous_powerDecoration m t).1).2,
      fun b a hs => exists_colouring_brickLower hm _ b a (hdown b a hs),
      fun t b a hs => colourMatrix_brickLower_eq_zero hm _ b a fun h => hs (Or.inr h),
      fun b a hs hb _ => ?_, fun t b a hs hb ha => ?_⟩
    · have hs' := hdown b a hs
      exact exists_uniform_weight (isPolygonStep_lower H p hm)
        (fun g u v => (netFlow_add_single g p u v).2) (by decide) b a (Or.inr rfl)
        (card_moved_lower b a hs') (isStep_iff.2.1 hs') hb
    · rw [degree_brickLower hm _ b a (hdown b a hs) hb ha,
        (isHomogeneous_powerDecoration m t).2, Nat.cast_mul]
      ring

/-- **The switch relation on dual families.** -/
theorem hasDualFamilies_switch_window (hb : IsBounded N H) (hw : IsSwitchWindow N H p)
    (hlow : H (lowerRight p) < H p → H (lowerLeft p) - H p < N →
      HasDualFamilies N (web (H + single p (-1))))
    (hQ : HasDualFamilies N (web H)) :
    HasDualFamilies N (web (H + single p 1)) :=
  hasDualFamilies_switch (hasStepFoams N) hb hw hlow hQ

end Brick

end GlFoam
