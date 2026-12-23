/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Kontsevich.Invariance.WordIntegrable
import Canon.Lemmas.Analysis.GuardedProduct

/-!
# A majorant for all forms with the singularities of a picture

The form of two edges of the picture of a Morse knot is bounded by a constant times the weights
of the edges and, for the two edges at a critical point, by the constant over the distance to the
critical level.  The product of these bounds over the letters of a word whose chord diagram has no
isolated chord is integrable over the decreasing sequences of heights: every pole has a guard.
So this product is a majorant for all families of forms that satisfy the bound with one constant.

## Main definitions and results

* `Kontsevich.Invariance.Picture.letterBound`: the bound of the form of a pair of edges.
* `Kontsevich.Invariance.Picture.IsMorseLike.integrableOn_prod_letterBound`: the product of the
  bounds is integrable.
-/

open MeasureTheory Set PowerSingularity

noncomputable section

namespace Kontsevich.Invariance.Picture

variable {M : Picture}

open Classical in
/-- The bound of the form of the pair `q` of edges at the height `t`: zero unless `t` is a height of
both edges, and there `C` times the weights of the two edges plus, for the two edges at a critical
point, `C` over the distance of `t` to the critical level. -/
def letterBound (M : Picture) (C : ℝ) (q : Fin M.c × Fin M.c) (t : ℝ) : ℝ :=
  if M.Alive q.1 t ∧ M.Alive q.2 t then
    C * (M.edgeWeight q.1 t + M.edgeWeight q.2 t)
      + (if q.2 = finRotate M.c q.1 then C / |t - M.tipLevel q.1| else 0)
      + (if q.1 = finRotate M.c q.2 then C / |t - M.tipLevel q.2| else 0)
  else 0

/-- **The product of the bounds is integrable.**  In the picture of a Morse knot let `w` be a word
of pairs of different edges whose chord diagram has no isolated chord.  Then the product of the
bounds of its letters is integrable over the strictly decreasing sequences of heights. -/
theorem IsMorseLike.integrableOn_prod_letterBound (h : M.IsMorseLike) {m : ℕ}
    (w : Fin m → Fin M.c × Fin M.c) (hw : ∀ j, (w j).1 ≠ (w j).2)
    (hD : ¬ (wordDiagram M.up w).HasIsolatedChord) {C : ℝ} (hC : 0 ≤ C) :
    IntegrableOn (fun τ => ∏ j, M.letterBound C (w j) (τ j)) {τ : Fin m → ℝ | StrictAnti τ} := by
  classical
  -- the poles: the feet of the letters on the first edge of a critical point
  let ed : Fin m × Bool → Fin M.c := fun p => bif p.2 then (w p.1).2 else (w p.1).1
  let ot : Fin m × Bool → Fin M.c := fun p => bif p.2 then (w p.1).1 else (w p.1).2
  let P := {p : Fin m × Bool // ot p = finRotate M.c (ed p)}
  have hpair : ∀ p : P, w p.1.1 = (ed p.1, finRotate M.c (ed p.1)) ∨
      w p.1.1 = (finRotate M.c (ed p.1), ed p.1) := by
    rintro ⟨⟨j, b⟩, hp⟩
    cases b
    · exact Or.inl (Prod.ext rfl hp)
    · exact Or.inr (Prod.ext hp rfl)
  choose g hg using fun p : P =>
    exists_guard_of_not_hasIsolatedChord M.up w hw hD (ed p.1) p.1.1 (h.up_succ _) (hpair p)
  obtain ⟨A, B, hAB⟩ : ∃ A B, ∀ i : Fin m,
      {t | M.Alive (w i).1 t ∧ M.Alive (w i).2 t} ⊆ Ioo A B := by
    refine ⟨-∑ e, |M.lo e|, ∑ e, |M.hi e|, fun i t ht => ?_⟩
    have h1 := Finset.single_le_sum (f := fun e => |M.lo e|) (fun e _ => abs_nonneg _)
      (Finset.mem_univ (w i).1)
    have h2 := Finset.single_le_sum (f := fun e => |M.hi e|) (fun e _ => abs_nonneg _)
      (Finset.mem_univ (w i).1)
    exact ⟨by linarith [neg_abs_le (M.lo (w i).1), ht.1.1],
      by linarith [le_abs_self (M.hi (w i).1), ht.1.2]⟩
  have key := integrableOn_prod_poleBound (fun i => (M.isOpen_alive (w i).1 (w i).2).measurableSet)
    hAB (fun i => ![M.lo (w i).1, M.hi (w i).1, M.lo (w i).2, M.hi (w i).2])
    (fun p : P => p.1.1) g (fun p => M.tipLevel (ed p.1)) hC (measurableSet_strictAnti m) ?_ ?_
  · refine key.congr_fun (fun τ _ => Finset.prod_congr rfl fun j _ => ?_)
      (measurableSet_strictAnti m)
    have hpole : ∑ p : P with p.1.1 = j, C / |τ j - M.tipLevel (ed p.1)| =
        (if (w j).2 = finRotate M.c (w j).1 then C / |τ j - M.tipLevel (w j).1| else 0) +
          (if (w j).1 = finRotate M.c (w j).2 then C / |τ j - M.tipLevel (w j).2| else 0) := by
      rw [Finset.sum_filter, ← Finset.sum_subtype (Finset.univ.filter fun p : Fin m × Bool =>
        ot p = finRotate M.c (ed p)) (by simp)
        (fun p => if p.1 = j then C / |τ j - M.tipLevel (ed p)| else 0), Finset.sum_filter,
        Fintype.sum_prod_type, Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
      simp [ed, ot, add_comm]
    by_cases hal : M.Alive (w j).1 (τ j) ∧ M.Alive (w j).2 (τ j)
    · rw [poleBound, indicator_of_mem (mem_ofPred_eq ▸ hal), letterBound, if_pos hal,
        edgeWeight_eq_rpow hal.1, edgeWeight_eq_rpow hal.2, hpole, Fin.sum_univ_four]
      simp only [Matrix.cons_val]
      ring
    · rw [poleBound, indicator_of_notMem (mem_ofPred_eq ▸ hal), letterBound, if_neg hal]
  · intro p τ hτ hal
    obtain ⟨hij, hfoot, -⟩ := hg p
    obtain ⟨g', hg1, hgal⟩ : ∃ g', (g' = ed p.1 ∨ g' = finRotate M.c (ed p.1)) ∧
        M.Alive g' (τ (g p)) := by
      rcases hfoot with h1 | h1 | h1 | h1
      · exact ⟨_, Or.inl h1, (hal (g p)).1⟩
      · exact ⟨_, Or.inl h1, (hal (g p)).2⟩
      · exact ⟨_, Or.inr h1, (hal (g p)).1⟩
      · exact ⟨_, Or.inr h1, (hal (g p)).2⟩
    exact h.abs_sub_tipLevel_le_of_guard hτ hij hg1 hgal
  · intro p q hq
    obtain ⟨-, hfoot, hnot⟩ := hg p
    have hq' := hpair q
    rw [show q.1.1 = g p from hq] at hq'
    exact (h.tipLevel_ne_of_foot hq' hfoot hnot).symm

end Kontsevich.Invariance.Picture

end
