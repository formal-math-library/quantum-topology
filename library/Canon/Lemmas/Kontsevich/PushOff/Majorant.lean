/-
A majorant for all forms with the singularities of the picture of a Morse string link.
-/
import Canon.Lemmas.Analysis.GuardedProduct
import Canon.Lemmas.Kontsevich.Milnor.WordIntegrable

/-!
# A majorant for the forms of a string picture

The form of two edges of the picture of a Morse string link is bounded by a constant times the
weights of the edges and, for the two edges at a critical point, times the inverse distance to the
critical level. The product of these bounds over the letters of a guarded word is integrable over
the decreasing sequences of heights. So this product is a majorant for all families of forms that
satisfy the bound with one constant.

## Main results

* `Kontsevich.PushOff.letterBound`: the bound of the form of a pair of edges.
* `Kontsevich.PushOff.integrableOn_prod_letterBound`: the product of the bounds is integrable.
-/

noncomputable section

namespace Kontsevich.PushOff

open Milnor Milnor.StringPicture MeasureTheory Set Invariance PowerSingularity

variable {m d : ℕ} {M : StringPicture m} {h C : ℝ} {p : Fin m → ℂ}

/-- The bound of the form of the pair `q` of edges at the height `t`: zero unless `t` is a height of
both edges, and there `C` times the weights of the two edges plus, if the second edge follows the
first one at a critical point, `C` over the distance to the critical level. The pair is taken in
increasing order: in the other order the two edges at a critical point do not get the last term. -/
def letterBound (M : StringPicture m) (C : ℝ) (q : Fin M.c × Fin M.c) : ℝ → ℝ :=
  {t | M.Alive q.1 t ∧ M.Alive q.2 t}.indicator fun t =>
    C * (M.edgeWeight q.1 t + M.edgeWeight q.2 t) + C * M.tipWeight q.1 q.2 t

/-- **The product of the bounds is integrable.** -/
theorem integrableOn_prod_letterBound (hM : M.IsMorseLike h p) (hC : 0 ≤ C)
    (w : Fin d → Fin M.c × Fin M.c) (hg : M.IsGuarded w) :
    IntegrableOn (fun τ => ∏ j, letterBound M C (w j) (τ j)) {τ : Fin d → ℝ | StrictAnti τ} := by
  classical
  let P := {j : Fin d // M.IsTip (w j).1 ∧ (w j).2 = M.next (w j).1}
  choose g hg' using fun p : P => hg (w p.1).1 p.1 p.2.1 (Prod.ext rfl p.2.2)
  obtain ⟨A, B, hAB⟩ : ∃ A B, ∀ i : Fin d,
      {t | M.Alive (w i).1 t ∧ M.Alive (w i).2 t} ⊆ Ioo A B := by
    refine ⟨-∑ e, |M.lo e|, ∑ e, |M.hi e|, fun i t ht => ?_⟩
    have h1 := Finset.single_le_sum (f := fun e => |M.lo e|) (fun e _ => abs_nonneg _)
      (Finset.mem_univ (w i).1)
    have h2 := Finset.single_le_sum (f := fun e => |M.hi e|) (fun e _ => abs_nonneg _)
      (Finset.mem_univ (w i).1)
    exact ⟨by linarith [neg_abs_le (M.lo (w i).1), ht.1.1],
      by linarith [le_abs_self (M.hi (w i).1), ht.1.2]⟩
  have key := integrableOn_prod_poleBound
    (fun i => (Picture.isOpen_alive M.toPicture (w i).1 (w i).2).measurableSet)
    hAB (fun i => ![M.lo (w i).1, M.hi (w i).1, M.lo (w i).2, M.hi (w i).2])
    (fun p : P => p.1) g (fun p => M.tipLevel (w p.1).1) hC (measurableSet_strictAnti d) ?_ ?_
  · refine key.congr_fun (fun τ _ => Finset.prod_congr rfl fun j _ => ?_)
      (measurableSet_strictAnti d)
    have hpole : ∑ p : P with p.1 = j, C / |τ j - M.tipLevel (w p.1).1| =
        C * M.tipWeight (w j).1 (w j).2 (τ j) := by
      unfold tipWeight
      split_ifs with hT
      · rw [Finset.sum_eq_single (⟨j, hT⟩ : P) (fun q hq hne => absurd (Subtype.ext
          (Finset.mem_filter.1 hq).2) hne) (by simp), div_eq_mul_inv]
      · rw [mul_zero]
        exact Finset.sum_eq_zero fun q hq => absurd ((Finset.mem_filter.1 hq).2 ▸ q.2) hT
    by_cases hal : M.Alive (w j).1 (τ j) ∧ M.Alive (w j).2 (τ j)
    · have hal' : τ j ∈ {t | M.Alive (w j).1 t ∧ M.Alive (w j).2 t} := hal
      rw [poleBound, indicator_of_mem hal', letterBound, indicator_of_mem hal',
        Picture.edgeWeight_eq_rpow hal.1, Picture.edgeWeight_eq_rpow hal.2, hpole,
        Fin.sum_univ_four]
      simp only [Matrix.cons_val]
      ring
    · have hal' : τ j ∉ {t | M.Alive (w j).1 t ∧ M.Alive (w j).2 t} := hal
      rw [poleBound, indicator_of_notMem hal', letterBound, indicator_of_notMem hal']
  · intro p τ hτ hal
    obtain ⟨hij, hfoot, -⟩ := hg' p
    obtain ⟨g', hg1, hgal⟩ : ∃ g', (g' = (w p.1).1 ∨ g' = M.next (w p.1).1) ∧
        M.Alive g' (τ (g p)) := by
      rcases hfoot with h1 | h1 | h1 | h1
      · exact ⟨_, Or.inl h1, (hal (g p)).1⟩
      · exact ⟨_, Or.inl h1, (hal (g p)).2⟩
      · exact ⟨_, Or.inr h1, (hal (g p)).1⟩
      · exact ⟨_, Or.inr h1, (hal (g p)).2⟩
    exact hM.abs_sub_tipLevel_le_of_guard hτ p.2.1 hij hg1 hgal
  · intro p q hq
    obtain ⟨-, hfoot, hnot⟩ := hg' p
    have hq2 : w (g p) = ((w q.1).1, M.next (w q.1).1) := by
      rw [← hq]
      exact Prod.ext rfl q.2.2
    exact (hM.tipLevel_ne_of_foot p.2.1 q.2.1 hq2 hfoot hnot).symm

end Kontsevich.PushOff

end
