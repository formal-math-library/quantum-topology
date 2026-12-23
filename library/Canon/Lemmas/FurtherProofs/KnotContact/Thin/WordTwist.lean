/-
The twist of a word in blocks is that of its braid if the letters are crossings.
-/
import Canon.Lemmas.NgDGA.Markov
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.CordSigns
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.TurnParts

/-!
# Twists of words

If the letters of a word are crossings after a change of the signs of the cords, then the word is
the twist of its braid, read backwards.

## Main results

* `KnotContact.Thin.signTwist_mul_prod`: the twist of a word.
* `KnotContact.Thin.StepCounts.halfTurn_signTwist`: the half turns after a change of signs.
-/

noncomputable section

namespace NgDGA

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] [Fintype ι]

theorem baseChange_signTwist (s : OffDiag ι → ℤˣ) :
    Twist.baseChange R (signTwist ℤ s) = signTwist R s := by
  refine Twist.ext ?_ ?_ ?_
  · ext p
    simp [signTwist, Twist.baseChange]
  all_goals simp [signTwist, Twist.baseChange, Matrix.map_one]

theorem baseChange_swapTwist {p q : ι} (h : p ≠ q) :
    Twist.baseChange R (swapTwist ℤ h) = swapTwist R h := by
  refine Twist.ext ?_ ?_ ?_
  · ext x
    simp only [swapTwist, Twist.baseChange, MonoidHom.coe_mk, OneHom.coe_mk, Function.comp_apply,
      FreeAlgebra.lift_ι_apply, swapVal]
    split_ifs <;> simp
  all_goals
    simp only [swapTwist, Twist.baseChange, MonoidHom.coe_mk, OneHom.coe_mk, swapMat_map,
      FreeAlgebra.lift_ι_apply]

/-- Changes of signs commute with scalings of the strands. -/
theorem scaleTwist_mul_signTwist (s : OffDiag ι → ℤˣ) (v : ι → Rˣ) :
    scaleTwist v * signTwist R s = signTwist R s * scaleTwist v := by
  refine Twist.ext ?_ ?_ ?_
  · ext p
    simp [signTwist, scaleTwist]
  · simp [Twist.mul_L, signTwist, scaleTwist, Matrix.diagonal_map]
  · simp [Twist.mul_R', signTwist, scaleTwist, Matrix.diagonal_map]

end NgDGA

namespace KnotContact.Thin

open Braid NgDGA

variable {n : ℕ}

/-- The crossing of a letter is the twist of its braid. -/
theorem swapTwist_outer {R : Type*} [CommRing R] (g : Fin (n - 1) × Bool) :
    swapTwist R (outer_ne_inner g) =
      (braidTwist R n (BraidGroup.mk n (FreeGroup.mk [g])) : Twist R (Fin n)) := by
  rcases g with ⟨k, _ | _⟩
  · have h : FreeGroup.mk [(k, false)] = (FreeGroup.of k)⁻¹ := rfl
    rw [h, map_inv, BraidGroup.mk_of, braidTwist_σ_inv]
    rfl
  · have h : FreeGroup.mk [(k, true)] = FreeGroup.of k := rfl
    rw [h, BraidGroup.mk_of, braidTwist_σ]
    rfl

theorem baseChange_braidTwist (R : Type*) [CommRing R] (β : BraidGroup n) :
    Twist.baseChange R (braidTwist ℤ n β : Twist ℤ (Fin n)) = braidTwist R n β := by
  have : (Units.map (Twist.baseChange R)).comp (braidTwist ℤ n) = braidTwist R n := by
    refine BraidGroup.hom_ext fun i => Units.ext ?_
    rw [MonoidHom.comp_apply, Units.coe_map, braidTwist_σ, braidTwist_σ]
    exact baseChange_swapTwist _
  exact congrArg Units.val (DFunLike.congr_fun this β)

/-- If the letters are crossings after a change of the signs of the cords, a word is the twist of
its braid, read backwards. -/
theorem signTwist_mul_prod (s : OffDiag (Fin n) → ℤˣ) (w : List (Fin (n - 1) × Bool))
    (f : ℕ → Fin (n - 1) × Bool → Twist ℤ (Fin n)) (hf : ∀ i < w.length, ∀ g,
      signTwist ℤ s * f i g * signTwist ℤ s = swapTwist ℤ (outer_ne_inner g)) :
    signTwist ℤ s * (w.mapIdx f).reverse.prod * signTwist ℤ s =
      (braidTwist ℤ n (BraidGroup.mk n (FreeGroup.mk w.reverse)) : Twist ℤ (Fin n)) := by
  induction w generalizing f with
  | nil =>
    have h : (FreeGroup.mk [] : FreeGroup (Fin (n - 1))) = 1 := rfl
    simp [signTwist_mul_signTwist, h]
  | cons g w ih =>
    have h1 := ih (fun i => f (i + 1)) fun i hi => hf (i + 1) (by simpa using hi)
    have h2 := hf 0 (by simp) g
    rw [swapTwist_outer] at h2
    rw [List.mapIdx_cons, List.reverse_cons, List.prod_append, List.prod_singleton,
      List.reverse_cons, ← FreeGroup.mul_mk, map_mul, map_mul, Units.val_mul, ← h1, ← h2]
    simp only [mul_assoc]
    rw [← mul_assoc (signTwist ℤ s) (signTwist ℤ s), signTwist_mul_signTwist, one_mul]

/-- If the parts of a half turn are those of Ng after a change of the signs, so is the half turn. -/
theorem StepCounts.halfTurn_signTwist {R : Type*} [CommRing R] {D : StepCounts n} {b : Bool}
    {s : OffDiag (Fin n) → ℤˣ} {ε : ℤˣ}
    (hA : (D.turn b).mA.map (signTwist ℤ s).φ = (ε : ℤ) • (braidWeight (1 : ℤ) 0 0 1 n).mA)
    (hH : (D.turn b).mH.map (signTwist ℤ s).φ = (ε : ℤ) • (braidWeight (1 : ℤ) 0 0 1 n).mH)
    (u v : R) :
    (D.halfTurn b u v).map (signTwist R s).φ = (ε : ℤ) • (braidWeight u v 0 0 n).mA := by
  have h1 : ∀ x, (signTwist R s).φ (FreeAlgebra.lift ℤ (FreeAlgebra.ι R) x) =
      FreeAlgebra.lift ℤ (FreeAlgebra.ι R) ((signTwist ℤ s).φ x) := fun x => by
    induction x using FreeAlgebra.induction with
    | grade0 r => simp
    | grade1 p => simp [signTwist]
    | mul a b ha hb => simp only [map_mul, ha, hb]
    | add a b ha hb => simp only [map_add, ha, hb]
  rw [D.halfTurn_eq]
  ext i j
  have h2 := congrFun (congrFun hA i) j
  have h3 := congrFun (congrFun hH i) j
  rw [Matrix.map_apply] at h2 h3
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, map_add, map_smul, h1, h2, h3]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases lt_trichotomy i j with h | rfl | h
  all_goals simp [Weight.mA, Weight.mH, braidWeight, weighted, Algebra.algebraMap_eq_smul_one,
    add_smul, *, ne_of_lt, ne_of_gt, not_lt_of_gt, add_comm, Algebra.smul_def (R := ℤ)]

end KnotContact.Thin
