/-
Circles of families of arcs as cycles of permutations.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ArcSystems
import Canon.Lemmas.Perm.CycleCount
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.Ring.NegOnePow

/-!
# Circles and cycles

The circles of a family of arcs are counted by the cycles of a permutation of their classes, and
the parity of the number of cycles is the sign of the permutation.

* `GlFoam.arcCircleCount_eq_card_cycles`: circles as cycles of the permutation of their classes.
* `GlFoam.even_card_cycles_add_card_iff`: the parity of the number of cycles is the sign.
-/

namespace GlFoam

open Equiv

/-- The circles of a family of arcs are the cycles of a permutation of `B`, if each arc is sent to
`B` so that arcs that follow each other go to one cycle, each arc is joined to a chosen arc over
its image, and the chosen arcs over a point and over the next one are joined. -/
theorem arcCircleCount_eq_card_cycles {V E B : Type*} (s t : E → V) (π : E → B) (τ : Perm B)
    (sec : B → E) (hπ : ∀ e e', t e = s e' → τ.SameCycle (π e) (π e'))
    (hsec : ∀ e, Relation.EqvGen (fun e e' => t e = s e') e (sec (π e)))
    (hleft : ∀ b, π (sec b) = b)
    (hstep : ∀ b, Relation.EqvGen (fun e e' => t e = s e') (sec b) (sec (τ b))) :
    arcCircleCount s t = Nat.card (Quotient (Perm.SameCycle.setoid τ)) := by
  refine Nat.card_congr
    { toFun := Quot.lift (fun e => Quotient.mk _ (π e)) fun e e' h => Quotient.sound (hπ e e' h)
      invFun := Quotient.lift (fun b => Quot.mk _ (sec b)) fun b b' h =>
        Quot.eqvGen_sound (Perm.SameCycle.rel_of_forall_rel_apply
          (r := fun u v => Relation.EqvGen (fun e e' => t e = s e') (sec u) (sec v))
          ⟨fun _ => .refl _, fun h => h.symm _ _, fun h h' => h.trans _ _ _ h'⟩ hstep h)
      left_inv := fun q => Quot.inductionOn q fun e => (Quot.eqvGen_sound (hsec e)).symm
      right_inv := fun q => Quotient.inductionOn q fun b => congrArg _ (hleft b) }

/-- The number of cycles and the number of points are even together exactly for even
permutations. -/
theorem even_card_cycles_add_card_iff {α : Type*} [Fintype α] [DecidableEq α] (f : Perm α) :
    Even (Nat.card (Quotient (Perm.SameCycle.setoid f)) + Fintype.card α) ↔ Perm.sign f = 1 := by
  induction f using Perm.swap_induction_on with
  | one =>
    rw [Perm.card_cycles_one, Nat.card_eq_fintype_card, Perm.sign_one]
    exact iff_of_true (Even.add_self _) rfl
  | swap_mul g x y hxy ih =>
    have hflip : Perm.sign (swap x y * g) = 1 ↔ ¬ Perm.sign g = 1 := by
      rw [Perm.sign_mul, Perm.sign_swap hxy]
      rcases Int.units_eq_one_or (Perm.sign g) with h | h <;> simp [h]
    rw [hflip, ← ih]
    by_cases h : g.SameCycle x y
    · rw [Perm.card_cycles_swap_mul_of_sameCycle g h hxy, add_right_comm, Nat.even_add_one]
    · rw [← Perm.card_cycles_swap_mul_of_not_sameCycle g h, add_right_comm, Nat.even_add_one,
        not_not]

end GlFoam
