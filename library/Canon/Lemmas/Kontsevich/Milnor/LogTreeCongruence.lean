import Canon.Lemmas.Kontsevich.Milnor.LogTreeAssembly
import Canon.Lemmas.RingTheory.GradedCompletionLogCongr
import Canon.Lemmas.Jacobi.Forest.StackForest

/-!
# Congruence of the tree parts of two string links

The terms of two integrals without framing are congruent modulo cycles up to a degree exactly
when the terms of the logarithms of the integrals with the zero framing are.

## Main results

* `Kontsevich.forall_component_log_sub_mem_cyclePart_iff`: integrals and logarithms.
-/

noncomputable section

namespace Kontsevich

open Jacobi TangleSpace stringLinkIntegral

variable {m : ℕ}

/-- On the strands the span of the diagrams with a cycle absorbs the product on the right. -/
theorem cyclePart_mul_mem {x : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)}
    (hx : x ∈ cyclePart ℂ (fun _ : Fin m => SiteKind.interval))
    (y : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) :
    x * y ∈ cyclePart ℂ (fun _ : Fin m => SiteKind.interval) := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨D, hD, rfl⟩ := hz
    induction y using TangleSpace.induction_on with
    | h0 => rw [mul_zero]; exact Submodule.zero_mem _
    | hof E =>
      change stack ℂ _ (fun _ => Or.inl rfl) (of ℂ _ D) (of ℂ _ E) ∈ _
      rw [stack_of_of]
      exact Submodule.subset_span
        ⟨_, (Diagram.isReadingMap_sum_inl D.graph E.graph).hasCycle hD, rfl⟩
    | hadd a b ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | hsmul c a ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

/-- The terms of the integrals without framing of two tangles are congruent modulo cycles up to
degree `k` exactly when those of the logarithms of their integrals with the zero framing are. -/
theorem forall_component_log_sub_mem_cyclePart_iff (T T' : TangleB m 0) {k : ℕ} :
    (∀ d ≤ k, GradedCompletion.component _ d (GradedCompletion.log (stringLinkIntegral T 0)) -
        GradedCompletion.component _ d (GradedCompletion.log (stringLinkIntegral T' 0)) ∈
          cyclePart ℂ (fun _ : Fin m => SiteKind.interval)) ↔
      ∀ d ≤ k, unframedTerm T d - unframedTerm T' d ∈
        cyclePart ℂ (fun _ : Fin m => SiteKind.interval) := by
  rw [GradedCompletion.forall_component_log_sub_mem_iff (fun y _ hx => mul_mem_cyclePart y hx)
    (fun y _ hx => cyclePart_mul_mem hx y) ((component_stringLinkIntegral T 0 0).trans
      (term_zero T 0)) ((component_stringLinkIntegral T' 0 0).trans (term_zero T' 0))]
  refine forall₂_congr fun d _ => ?_
  rw [component_stringLinkIntegral, component_stringLinkIntegral]
  have h1 := term_zero_sub_unframedTerm_mem_cyclePart T d
  have h2 := term_zero_sub_unframedTerm_mem_cyclePart T' d
  have e : term T 0 d - term T' 0 d = (unframedTerm T d - unframedTerm T' d) +
      ((term T 0 d - unframedTerm T d) - (term T' 0 d - unframedTerm T' d)) := by abel
  rw [e, Submodule.add_mem_iff_left _ (Submodule.sub_mem _ h1 h2)]

end Kontsevich

end
