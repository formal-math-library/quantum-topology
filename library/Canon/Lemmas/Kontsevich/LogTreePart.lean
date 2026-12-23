import Canon.Kontsevich.LogTreePart
import Canon.Lemmas.Kontsevich.Bracketed.StringLinkIntegralLog
import Canon.Lemmas.Kontsevich.TreeReduction

/-!
# Representatives of the tree part of the logarithm

## Main results

* `FurtherNotions.BracketedIntegral.isLogTreePart_iff`: the tree part of the logarithm of the Kontsevich
  integral, without the inverse of the symmetrization map and without the logarithm.
-/

open Jacobi Jacobi.TangleSpace Kontsevich StrandChord
open GradedCompletion

namespace FurtherNotions.BracketedIntegral

variable {K : Type*} [Field K] [CharZero K] {Φ : CompletedChordAlgebra K (Fin 3)} {m n : ℕ}
  {T : FramedParenthesizedTangleB m 0} {b : TangleSpace K (fun _ : Fin m => SiteKind.asterisk)}

/-- **Representatives of the tree part.** An element `b` represents the tree part of degree `n` of
`log Z(T)` if and only if its symmetrization is the term of degree `n` of a series `C` of connected
diagrams with `exp C = Z(T)`, up to diagrams with a cycle. -/
theorem isLogTreePart_iff (hΦ : IsAssociator K Φ) (hG : IsGroupLike Φ) :
    IsLogTreePart hΦ hG T n b ↔
      ∃ C : GradedCompletion (degreePart K (fun _ : Fin m => SiteKind.interval)),
        (∀ d, component _ d C ∈ FurtherTheory.connectedPart K _) ∧
        exp C = parenthesizedIntegral hΦ hG T ∧
        symmetrization K (List.finRange m) _ _ (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
            (fun t ht => absurd (List.mem_finRange t) ht) b - component _ n C ∈ cyclePart K _ := by
  have key (y : TangleSpace K fun _ : Fin m => SiteKind.interval) :
      b - (Forest.strandSymm K m).symm y ∈ cyclePart K _ ↔
        Forest.strandSymm K m b - y ∈ cyclePart K _ := by
    rw [← strandSymm_symm_mem_cyclePart_iff, map_sub, LinearEquiv.symm_apply_apply]
  rw [IsLogTreePart, treeReduction_eq_mkQ, Submodule.mkQ_apply, Submodule.Quotient.eq, key]
  constructor
  · intro hb
    obtain ⟨h₁, h₂⟩ := (eq_stringLinkIntegralLog_iff hΦ hG (T := T)).1 rfl
    exact ⟨_, h₁, h₂, hb⟩
  · rintro ⟨C, h₁, h₂, hb⟩
    rwa [← (eq_stringLinkIntegralLog_iff hΦ hG (T := T)).2 ⟨h₁, h₂⟩]

end FurtherNotions.BracketedIntegral
