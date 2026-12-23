/-
Integrability of the kernel of the move of a mark.
-/
import Canon.Lemmas.Kontsevich.Milnor.Hierarchy.MoveKernel
import Canon.Lemmas.Kontsevich.Milnor.Hierarchy.ConfigMeasurable
import Canon.Lemmas.Kontsevich.Milnor.Hierarchy.WordProduct

/-!
# The kernel of the move of a mark is integrable

On a string picture that is cut off near the ends of its edges, the kernel of the move of a mark
(`StringPicture.moveKernel`) is an integrable function of the height of the chord that the mark
passes and of the heights of the other chords: it is the product of the form of the chord, which
is integrable on the line, of the integrand of the rest of the word, which is integrable on the
space of all heights, and of a bounded measurable function, a combination of values of the
functional on classes of configurations (`StringPicture.integrable_moveKernel`).
-/

open MeasureTheory

noncomputable section

namespace Kontsevich

namespace Milnor

open Invariance Jacobi Jacobi.Forest

namespace StringPicture

variable {m d n : ℕ} (N : StringPicture m)

/-- The value of a linear functional on the class of a configuration in which one mark and a new
mark stand at the same height `s` is a measurable function of `s` and of the heights of the
chords. -/
theorem measurable_apply_cfgClass_insertNth (ℓ : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ)
    (w : Fin d → Fin N.c × Fin N.c) (μ : Fin n → Fin N.c × ℝ) (a : Fin n) (e f : Fin N.c)
    (p : Fin (n + 1)) :
    Measurable fun x : ℝ × (Fin d → ℝ) =>
      ℓ (N.cfgClass w x.2 (Fin.insertNth p (f, x.1) (Function.update μ a (e, x.1)))) := by
  have hfam : ∀ s : ℝ,
      (Fin.insertNth p (f, s) (Function.update μ a (e, s)) : Fin (n + 1) → Fin N.c × ℝ) =
        fun i => ((Fin.insertNth p f (Function.update (fun c => (μ c).1) a e) :
            Fin (n + 1) → Fin N.c) i,
          (Fin.insertNth p s (Function.update (fun c => (μ c).2) a s) :
            Fin (n + 1) → ℝ) i) := by
    intro s
    funext i
    obtain rfl | ⟨c, rfl⟩ := Fin.eq_self_or_eq_succAbove p i
    · simp
    · by_cases hc : c = a
      · subst hc
        simp
      · simp [Function.update_of_ne hc]
  have hH : Measurable fun x : ℝ × (Fin d → ℝ) =>
      (x.2, (Fin.insertNth p x.1 (Function.update (fun c => (μ c).2) a x.1) :
        Fin (n + 1) → ℝ)) := by
    refine measurable_snd.prodMk (measurable_pi_iff.2 fun i => ?_)
    obtain rfl | ⟨c, rfl⟩ := Fin.eq_self_or_eq_succAbove p i
    · simpa using measurable_fst
    · by_cases hc : c = a
      · subst hc
        simpa using measurable_fst
      · simp [Function.update_of_ne hc]
  have h := (N.measurable_apply_cfgClass ℓ w
    (Fin.insertNth p f (Function.update (fun c => (μ c).1) a e))).comp hH
  simp only [hfam]
  exact h

open Classical in
/-- On a string picture that is cut off near the ends of its edges, the kernel of the move of a
mark is an integrable function of the height of the chord that the mark passes and of the
heights of the other chords. -/
theorem integrable_moveKernel (hN : N.IsCutOff)
    (ℓ : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ) (μ : Fin n → Fin N.c × ℝ) (a : Fin n)
    (e : Fin N.c) (t' t : ℝ) (q : Fin N.c × Fin N.c) (w' : Fin d → Fin N.c × Fin N.c) :
    Integrable fun p : ℝ × (Fin d → ℝ) => N.moveKernel ℓ μ a e t' t q p.1 w' p.2 := by
  unfold moveKernel
  by_cases hq : q.1 < q.2 ∧ ∀ j, (w' j).1 < (w' j).2
  · simp only [if_pos hq]
    obtain ⟨C, hC⟩ := N.exists_norm_apply_cfgClass_le ℓ d (n + 1)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC w' (fun _ => 0) fun _ => (e, 0))
    have hdir : ‖N.dir e‖ = 1 := by
      unfold dir
      split_ifs <;> simp
    have hG : Integrable fun p : ℝ × (Fin d → ℝ) =>
        (if N.Alive q.1 p.1 ∧ N.Alive q.2 p.1 then N.form q p.1 else 0) *
          N.wordIntegrand w' p.2 :=
      Integrable.mul_prod (hN.integrable_form q.1 q.2 hq.1.ne)
        (N.integrable_wordIntegrand hN.integrable_form fun j => (hq.2 j).ne)
    refine Integrable.mul_bdd (c := ∑ _β : Bool, (C + C)) (hG.const_mul _) ?_
      (Filter.Eventually.of_forall fun p => (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun β _ => ?_))
    · refine (Finset.measurable_sum _ fun β _ => ?_).aestronglyMeasurable
      by_cases hβ : (bif β then q.2 else q.1) = e
      · simp only [hβ, true_and]
        refine Measurable.ite ((measurableSet_lt measurable_const measurable_fst).inter
          (measurableSet_lt measurable_fst measurable_const)) ?_ measurable_const
        exact ((N.measurable_apply_cfgClass_insertNth ℓ w' μ a e _ _).sub
          (N.measurable_apply_cfgClass_insertNth ℓ w' μ a e _ _)).const_mul _
      · simp only [hβ, false_and, if_false]
        exact measurable_const
    · split_ifs
      · rw [norm_mul, norm_neg, hdir, one_mul]
        exact (norm_sub_le _ _).trans (add_le_add (hC _ _ _) (hC _ _ _))
      · rw [norm_zero]
        exact add_nonneg hC0 hC0
  · simp only [if_neg hq]
    exact integrable_zero _ _ _

end StringPicture

end Milnor

end Kontsevich

end
