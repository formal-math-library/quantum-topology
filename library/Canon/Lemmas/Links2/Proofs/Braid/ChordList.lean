import Canon.Lemmas.ChordDiagram.OfSingularBraid
import Canon.Lemmas.Links2.Proofs.Braid.SingularWord
import Canon.Lemmas.Links2.Proofs.ChordDiagram.Horizontal
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.ClosedUp

/-!
# Chords and crossings in place of double points

For a word of a singular braid the proofs list the chords between the strands that meet at its
double points, and they put crossings with given signs in place of the double points.  The product
of the chords is the official chord diagram of the singular braid, which names the strands by their
top ends, where the list names them by their bottom ends.  The official desingularization is the
alternating sum over all choices of the signs.

## Main results

* `Published2.Links.Braid.chordDiagram_singularBraid`
* `Published2.Links.Braid.desingularize_singularBraid`
-/

noncomputable section

namespace Published2.Links.Braid

open _root_.Braid (SingularBraidMonoid)
open _root_.ChordDiagram (HorizontalAlgebra)
open _root_.Braid.SingularBraidMonoid (chordDiagram desingularize ofBraid)
open Published2.Links.ChordDiagram (horizontalEquiv horizontalEquiv_chord)

variable (R : Type*) [CommRing R] {m : ℕ}

/-- Permuting the strands permutes the ends of the chords in a product. -/
private theorem permute_prod_chord (σ : Equiv.Perm (Fin m)) (f : Fin m → Fin m)
    (u : List (Fin m × Fin m)) :
    HorizontalAlgebra.permute R σ
        (horizontalEquiv R m (u.map fun p => Canon.chord (f p.1) (f p.2)).prod) =
      horizontalEquiv R m (u.map fun p => Canon.chord (σ (f p.1)) (σ (f p.2))).prod := by
  rw [map_list_prod, map_list_prod, map_list_prod, List.map_map, List.map_map, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun p _ => ?_)
  simp only [Function.comp_apply]
  by_cases h : f p.1 = f p.2
  · simp [h]
  · rw [horizontalEquiv_chord R h, HorizontalAlgebra.permute_chord,
      horizontalEquiv_chord R fun e => h (σ.injective e)]

/-- **The chords of a singular braid.**  The official chord diagram of a singular braid is the
product of the chords listed for a word of it, the strand with bottom end `s` renamed by its top
end. -/
theorem chordDiagram_singularBraid (w : Canon.SingularWord m) :
    chordDiagram R m (singularBraid w) = horizontalEquiv R m
      (w.chordList.map fun p => Canon.chord (w.permutation p.1) (w.permutation p.2)).prod := by
  induction w with
  | nil => simp [Canon.SingularWord.chordList]
  | cons l w ih =>
    have hl : SingularBraidMonoid.toPerm m (singularLetter l) =
        Equiv.swap (Canon.BraidGroup.left l.1) (Canon.BraidGroup.right l.1) := by
      simpa [Canon.SingularWord.permutation] using toPerm_singularBraid [l]
    have hp : ∀ s, Canon.SingularWord.permutation (l :: w) s =
        SingularBraidMonoid.toPerm m (singularLetter l)
          (Canon.SingularWord.permutation w s) := fun s => by
      rw [hl]
      rfl
    rw [singularBraid_cons, SingularBraidMonoid.chordDiagram_mul, ih, permute_prod_chord]
    simp only [← hp]
    obtain ⟨i, _ | _ | _⟩ := l
    · rw [Canon.SingularWord.chordList, List.map_cons, List.prod_cons, map_mul]
      refine congrArg (· * _) ?_
      rw [hp, hp, hl, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right, Canon.chord_comm]
      exact (SingularBraidMonoid.chordDiagram_τ R i).trans (horizontalEquiv_chord R _).symm
    · exact (congrArg (· * _) (SingularBraidMonoid.chordDiagram_ofBraid R _)).trans (one_mul _)
    · exact (congrArg (· * _) (SingularBraidMonoid.chordDiagram_ofBraid R _)).trans (one_mul _)

/-- **The desingularization of a singular braid** is the sum, over all ways to put crossings in
place of the double points of a word of it, of the braids that arise, each with the product of the
signs of the new crossings. -/
theorem desingularize_singularBraid (w : Canon.SingularWord m) {d : ℕ} (hd : w.doublePoints = d) :
    desingularize R m (singularBraid w) = ∑ s : Fin d → Bool, (∏ k, if s k then 1 else -1 : R) •
      MonoidAlgebra.of R _ ((Bridge.Braid.groupEquiv m).symm (Canon.BraidGroup.ofWord
        (w.switched fun k => if h : k < d then s ⟨k, h⟩ else true))) := by
  have hB : ∀ (i : Fin (m - 1)) (b : Bool) (v : Canon.BraidWord m),
      MonoidAlgebra.of R _ ((Bridge.Braid.groupEquiv m).symm (Canon.BraidGroup.ofWord
        ((i, b) :: v))) =
        MonoidAlgebra.of R _ (if b then _root_.Braid.BraidGroup.σ i
          else (_root_.Braid.BraidGroup.σ i)⁻¹) *
        MonoidAlgebra.of R _ ((Bridge.Braid.groupEquiv m).symm (Canon.BraidGroup.ofWord v)) := by
    intro i b v
    rw [← map_mul]
    refine congrArg _ ((Bridge.Braid.groupEquiv m).symm_apply_eq.2 ?_)
    rw [Canon.BraidGroup.ofWord_cons, map_mul, MulEquiv.apply_symm_apply]
    cases b
    · exact congrArg (· * _) ((map_inv _ _).trans (congrArg _ (Bridge.Braid.groupEquiv_σ i))).symm
    · exact congrArg (· * _) (Bridge.Braid.groupEquiv_σ i).symm
  induction w generalizing d with
  | nil =>
    obtain rfl : d = 0 := hd.symm
    simp [Canon.SingularWord.switched, MonoidAlgebra.one_def]
  | cons l w ih =>
    rw [singularBraid_cons, map_mul]
    obtain ⟨i, _ | b⟩ := l
    · obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨Canon.SingularWord.doublePoints w, by
        simpa [Canon.SingularWord.doublePoints] using hd.symm⟩
      have hw : ∀ b s, Canon.SingularWord.switched ((i, none) :: w) (fun k =>
          if h : k < d + 1 then (Fin.cons b s : Fin (d + 1) → Bool) ⟨k, h⟩ else true) =
          (i, b) :: Canon.SingularWord.switched w fun k =>
            if h : k < d then s ⟨k, h⟩ else true := by
        intro b s
        refine congrArg (fun f => (i, b) :: Canon.SingularWord.switched w f) (funext fun k => ?_)
        by_cases hk : k < d
        · rw [dif_pos hk]
          exact dif_pos (Nat.succ_lt_succ hk)
        · rw [dif_neg hk]
          exact dif_neg fun h => hk (Nat.lt_of_succ_lt_succ h)
      rw [ih (d := d) (by simpa [Canon.SingularWord.doublePoints] using hd),
        ← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [Fin.consEquiv_apply, hw, hB, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have h : desingularize R m (singularLetter (i, none)) =
          MonoidAlgebra.of R _ (_root_.Braid.BraidGroup.σ i) -
            MonoidAlgebra.of R _ (_root_.Braid.BraidGroup.σ i)⁻¹ :=
        SingularBraidMonoid.desingularize_τ R i
      simp only [h, if_true, Bool.false_eq_true, if_false, one_mul, neg_one_mul, neg_smul,
        Finset.sum_neg_distrib, ← mul_smul_comm, ← Finset.mul_sum]
      rw [sub_mul, mul_neg, sub_eq_add_neg]
    · rw [ih (d := d) (by simpa [Canon.SingularWord.doublePoints] using hd), Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Canon.SingularWord.switched, hB, mul_smul_comm]
      cases b <;> simp [singularLetter]

end Published2.Links.Braid

end
