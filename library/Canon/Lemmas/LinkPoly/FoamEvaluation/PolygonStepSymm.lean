/-
A polygon step read backwards.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.PolygonStepData
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Polygon steps backwards

* `GlFoam.IsPolygonStep.symm`: a step read backwards is a step round the reversed polygon.
-/

namespace GlFoam

variable {n : ℕ} [NeZero n]

/-- Reversing the numbering turns a step forwards into a step backwards. -/
theorem rev_add_one_add_one (j : Fin n) : (j + 1).rev + 1 = j.rev := by
  rw [Fin.rev_add, sub_add_cancel]

/-- A convex polygon taken the other way round is convex, with the other sense. -/
theorem IsConvexFan.rev {P : Fin n → ℝ × ℝ} {C : ℝ × ℝ} {σ : ℝ} (h : IsConvexFan P C σ) :
    IsConvexFan (P ∘ Fin.rev) C (-σ) := by
  refine ⟨fun j => ?_, fun j k => ?_, h.injective.comp Fin.rev_injective⟩
  · have := h.turn (j + 1).rev
    rw [rev_add_one_add_one] at this
    simp only [Function.comp_apply, det2] at this ⊢
    linarith
  · have := h.side (j + 1).rev k.rev
    rw [rev_add_one_add_one] at this
    simp only [Function.comp_apply, det2, Prod.fst_sub, Prod.snd_sub] at this ⊢
    linarith

/-- The segments of the union of two webs in the other order. -/
theorem union_swap (Γ Γ' : PlaneWeb) (x : Fin Γ'.numEdges ⊕ Fin Γ.numEdges) :
    unionTail Γ' Γ x = unionTail Γ Γ' x.swap ∧ unionHead Γ' Γ x = unionHead Γ Γ' x.swap := by
  rcases x with i | i <;> exact ⟨rfl, rfl⟩

open Classical in
/-- A flow round a closed cycle taken back is one round the reversed cycle. -/
theorem flow_rev {Γ Γ' : PlaneWeb} {m : ℕ} {P : Fin n → ℝ × ℝ}
    (h : ∀ p q, Γ'.netFlow p q = Γ.netFlow p q + (m : ℤ) *
      (((Finset.univ.filter fun j => P j = p ∧ P (j + 1) = q).card : ℤ) -
        (Finset.univ.filter fun j => P j = q ∧ P (j + 1) = p).card)) (p q : ℝ × ℝ) :
    Γ.netFlow p q = Γ'.netFlow p q + (m : ℤ) *
      (((Finset.univ.filter fun j => (P ∘ Fin.rev) j = p ∧ (P ∘ Fin.rev) (j + 1) = q).card : ℤ) -
        (Finset.univ.filter fun j =>
          (P ∘ Fin.rev) j = q ∧ (P ∘ Fin.rev) (j + 1) = p).card) := by
  have e : ∀ a b, (Finset.univ.filter fun j =>
      (P ∘ Fin.rev) j = a ∧ (P ∘ Fin.rev) (j + 1) = b).card =
        (Finset.univ.filter fun j => P j = b ∧ P (j + 1) = a).card := fun a b => by
    refine Finset.card_equiv ((Equiv.addRight (1 : Fin n)).trans Fin.revPerm) fun j => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Equiv.trans_apply, Equiv.coe_addRight, Fin.revPerm_apply, rev_add_one_add_one j]
    exact and_comm
  rw [e p q, e q p, h p q]
  ring

omit [NeZero n] in
/-- As many segments of the two webs leave a point in either order. -/
theorem valence_swap {Γ Γ' : PlaneWeb}
    (h : ∀ p, Set.ncard {q | ∃ x, (unionTail Γ Γ' x = p ∧ unionHead Γ Γ' x = q) ∨
      (unionTail Γ Γ' x = q ∧ unionHead Γ Γ' x = p)} ≤ 3) (p : ℝ × ℝ) :
    Set.ncard {q | ∃ x, (unionTail Γ' Γ x = p ∧ unionHead Γ' Γ x = q) ∨
      (unionTail Γ' Γ x = q ∧ unionHead Γ' Γ x = p)} ≤ 3 := by
  refine le_trans (le_of_eq (congrArg Set.ncard ?_)) (h p)
  ext q
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x.swap, by rwa [(union_swap Γ Γ' x).1, (union_swap Γ Γ' x).2] at hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x.swap, by rwa [(union_swap Γ Γ' _).1, (union_swap Γ Γ' _).2, Sum.swap_swap]⟩

/-- A polygon step read backwards is a polygon step round the reversed polygon. -/
theorem IsPolygonStep.symm {Γ Γ' : PlaneWeb} {m : ℕ} {P : Fin n → ℝ × ℝ} {C : ℝ × ℝ}
    (h : IsPolygonStep Γ Γ' m P C) : IsPolygonStep Γ' Γ m (P ∘ Fin.rev) C := by
  have hr : Set.range (P ∘ Fin.rev) = Set.range P := Fin.rev_surjective.range_comp P
  refine ⟨h.pos, ?_, flow_rev h.step, fun x y => ?_, fun x => ?_, valence_swap h.valence⟩
  · obtain ⟨σ, hσ⟩ := h.convex
    exact ⟨-σ, hσ.rev⟩
  · rw [(union_swap Γ Γ' x).1, (union_swap Γ Γ' x).2, (union_swap Γ Γ' y).1,
      (union_swap Γ Γ' y).2]
    exact h.meet x.swap y.swap
  · rw [(union_swap Γ Γ' x).1, (union_swap Γ Γ' x).2, hr]
    refine (h.polygon x.swap).imp_left fun ⟨j, hj⟩ => ⟨(j + 1).rev, ?_⟩
    have h1 : ((j + 1).rev + 1).rev = j := by rw [rev_add_one_add_one, Fin.rev_rev]
    rw [hj, Function.comp_apply, Function.comp_apply, h1, Fin.rev_rev, Set.pair_comm]

end GlFoam
