/-
Closed diagrams of positively Markov equivalent braids differ by transverse moves.
-/
import Canon.Diagram.TransverseMove
import Canon.Lemmas.Khovanov.Transverse.WordReduction

/-!
# Positive Markov moves give transverse Reidemeister moves

Conjugations and positive stabilisations of a braid, with the relations of the braid group between
its words, change the closed diagram by relabellings and transverse Reidemeister moves.

## Main results

* `Braid.PositiveMarkovEquiv.reflTransGen_closureDiagram`: the sequence of moves.
-/

open Diagram

namespace Braid

/-- **Positive Markov moves are transverse Reidemeister moves.**  The closed diagrams of words of
two braids that differ by conjugations and positive stabilisations are joined by a finite sequence
of relabellings and transverse Reidemeister moves. -/
theorem PositiveMarkovEquiv.reflTransGen_closureDiagram {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
    {w' : List (Fin (m - 1) × Bool)}
    (h : PositiveMarkovEquiv ⟨n, BraidGroup.mk n (FreeGroup.mk w)⟩
      ⟨m, BraidGroup.mk m (FreeGroup.mk w')⟩) :
    Relation.ReflTransGen (fun X Y : Σ D : PD, D.Orientation =>
        PD.IsoCarrying X.1 Y.1 X.2.out Y.2.out ∨ PD.IsTransverseReidemeisterMove X Y)
      ⟨closureDiagram w, closureOrientation w⟩ ⟨closureDiagram w', closureOrientation w'⟩ := by
  set S := {τ | PD.IsTransverseForm τ}
  have hF := fun (X Y : Σ D : PD, D.Orientation) (_ : X.1.IsPlanar) (_ : Y.1.IsPlanar) =>
    PD.OrientedReidemeisterEquivalent.quot_mk_eq_of_step (X := X) (Y := Y) (S := S)
  have h2 : ∀ b : Bool, Sum.inr (Sum.inl (true, b)) ∈ S := fun _ => rfl
  have h3 : Sum.inr (Sum.inr (true, true, true)) ∈ S := fun _ => rfl
  refine PD.OrientedReidemeisterEquivalent.of_quot_mk_eq (eq_of_positiveMarkovEquiv (fun n w =>
      Quot.mk (PD.OrientedReidemeisterEquivalent S) ⟨closureDiagram w, closureOrientation w⟩)
    (fun _ => apply_closure_cons hF) (fun _ => apply_closure_cancel hF h2)
    (fun _ => apply_closure_swap hF) (fun p v k l hkl => ?_) (fun p v k hk => ?_) h w w' rfl rfl)
  · refine apply_closure_eq_of_mk_eq hF h2 h3 ?_
    have hl : ∀ (i : Fin (p - 1)) (b : Bool), BraidGroup.mk p (FreeGroup.mk [(i, b)]) =
        if b then BraidGroup.σ i else (BraidGroup.σ i)⁻¹ := fun i b => by
      cases b
      · exact (congrArg _ (FreeGroup.inv_mk (L := [(i, true)])).symm).trans (map_inv _ _)
      · rfl
    have ht : ∀ a b c : Fin (p - 1) × Bool, BraidGroup.mk p (FreeGroup.mk (v ++ [a, b, c])) =
        BraidGroup.mk p (FreeGroup.mk v) * (BraidGroup.mk p (FreeGroup.mk [a]) *
          (BraidGroup.mk p (FreeGroup.mk [b]) * BraidGroup.mk p (FreeGroup.mk [c]))) :=
      fun a b c => by simp only [← map_mul, FreeGroup.mul_mk, List.cons_append, List.nil_append]
    rw [ht, ht]
    simp only [hl, if_true, Bool.false_eq_true, if_false]
    refine congrArg _ (eq_inv_mul_iff_mul_eq.2 ?_)
    rw [← mul_assoc, ← mul_assoc, mul_inv_eq_iff_eq_mul, BraidGroup.σ_braid hkl]
  · exact (hF _ _ (isPlanar_closureDiagram _) (isPlanar_closureDiagram _)
      (.inr ⟨.inl (true, false), Bool.false_ne_true, Stabilise.isOrientedMove v k true hk⟩)).symm

end Braid
