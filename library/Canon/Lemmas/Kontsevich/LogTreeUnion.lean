/-
The logarithm of the Kontsevich integral of a string link for disjoint union has the same first tree
part as the logarithm for stacking.
-/
import Canon.Lemmas.FurtherTheory.LogTreeStableRange
import Canon.Lemmas.Kontsevich.LogTreePart

/-!
# The tree part of the logarithm for disjoint union

The logarithm of the Kontsevich integral of a string link is taken for stacking, and brought to the
diagrams with coloured legs afterwards.  One can also bring the integral there first and take the
logarithm for disjoint union.

## Main results

* `FurtherNotions.BracketedIntegral.isLogTreePart_component_log`: both have the same first tree part
  that is not zero, and the same tree parts below twice its degree.
-/

open Jacobi Jacobi.TangleSpace Kontsevich StrandChord
open GradedCompletion

namespace FurtherNotions.BracketedIntegral

variable {Φ : CompletedChordAlgebra ℂ (Fin 3)} {m : ℕ} {T : FramedParenthesizedTangleB m 0}

/-- **The logarithm for disjoint union has the same first tree part.** Let the symmetrization of the
series `z` be the Kontsevich integral `Z(T)`, up to diagrams with a cycle, and let `log Z(T)` have
no tree part in the positive degrees below `k`. Then in the positive degrees below `2 * k` the
logarithm of `z` for disjoint union represents the tree parts of `log Z(T)`. -/
theorem isLogTreePart_component_log (hΦ : IsAssociator ℂ Φ) (hG : IsGroupLike Φ)
    {z : GradedCompletion (degreePart ℂ (fun _ : Fin m => SiteKind.asterisk))}
    (hz0 : component _ 0 z = 1)
    (hz : ∀ n, symmetrization ℂ (List.finRange m) _ _ (List.nodup_finRange m)
        (fun _ _ => ⟨rfl, rfl⟩) (fun t ht => absurd (List.mem_finRange t) ht) (component _ n z) -
      component _ n (parenthesizedIntegral hΦ hG T) ∈ cyclePart ℂ _)
    {k : ℕ} (hk : ∀ n, 0 < n → n < k → IsLogTreePart hΦ hG T n 0) {d : ℕ} (h0 : 0 < d)
    (hd : d < 2 * k) : IsLogTreePart hΦ hG T d (component _ d (log z)) := by
  set G := parenthesizedIntegral hΦ hG T with hGdef
  obtain ⟨h₁, h₂⟩ := (eq_stringLinkIntegralLog_iff hΦ hG (T := T)).1 rfl
  have hG0 : component _ 0 G = 1 := by rw [hGdef, ← h₂, component_zero_exp]
  have hlow : ∀ n, 0 < n → n < k → component _ n G ∈ cyclePart ℂ _ := fun n => by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn hnk
      have h := FurtherTheory.LogTree.component_log_sub_mem_of_lt_two_mul
        (fun y _ hx => mul_mem_cyclePart y hx) (fun y _ hx => cyclePart_mul_mem hx y) hG0
        (fun j hj hjn => ih j hjn hj (hjn.trans hnk)) hn (by omega : n < 2 * n)
      have h' : component _ n (log G) ∈ cyclePart ℂ _ :=
        treeReduction_eq_zero_iff.1 (hk n hn hnk).symm
      simpa using Submodule.sub_mem _ h' h
  exact (isLogTreePart_iff hΦ hG).2 ⟨_, h₁, h₂,
    FurtherTheory.LogTree.symmEquiv_component_log_sub_mem_of_lt_two_mul hG0 hlow hz0 hz h0 hd⟩

end FurtherNotions.BracketedIntegral
