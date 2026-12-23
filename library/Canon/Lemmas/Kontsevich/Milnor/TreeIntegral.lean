import Canon.Kontsevich.IntegralTreePart
import Canon.Lemmas.Links3.Jacobi.SymmetrizationEquiv

/-!
# The Kontsevich integral of a string link modulo diagrams with a cycle

In every degree the elements `b` with `Kontsevich.IsIntegralTreePart T n b` are one class modulo the
diagrams with a cycle. So they are the representatives of one series, which is the image of the
Kontsevich integral of the string link under the inverse of the symmetrization map and the
projection.

## Main results

* `Kontsevich.existsUnique_isIntegralTreePart_iff`: there is exactly one such series.
-/

open Jacobi TangleSpace

namespace Kontsevich

/-- **The tree-reduced Kontsevich integral of a string link is one series.** There is exactly one
series `z` of classes modulo the diagrams with a cycle whose terms are represented by the elements
`b` with `IsIntegralTreePart T n b` and by no others. Its term of degree `n` is the class of the
element `b` that the symmetrization map carries to the term of degree `n` of the integral. -/
theorem existsUnique_isIntegralTreePart_iff {m : ℕ} (T : TangleB m 0) :
    ∃! z : ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.asterisk) ⧸
        cyclePart ℂ (fun _ : Fin m => SiteKind.asterisk),
      ∀ n b, (IsIntegralTreePart T n b ↔ Submodule.Quotient.mk b = z n) ∧
        (symmetrization ℂ (List.finRange m) (fun _ : Fin m => SiteKind.asterisk)
            (fun _ : Fin m => SiteKind.interval) (List.nodup_finRange m)
            (fun _ _ => ⟨rfl, rfl⟩) (fun t ht => absurd (List.mem_finRange t) ht) b =
          GradedCompletion.component _ n (stringLinkIntegral T 0) →
            Submodule.Quotient.mk b = z n) := by
  have hχ := Published3.symmetrization_bijective (k := ℂ) (List.nodup_finRange m)
    (κ := fun _ => SiteKind.asterisk) (κ' := fun _ => SiteKind.interval) (fun _ _ => ⟨rfl, rfl⟩)
    (fun t ht => absurd (List.mem_finRange t) ht) (fun _ => nofun)
  choose c hc using fun n => hχ.2 (GradedCompletion.component _ n (stringLinkIntegral T 0))
  have hd (n : ℕ) : c n ∈ degreePart ℂ (fun _ : Fin m => SiteKind.asterisk) n :=
    mem_degreePart_of_map_mem _ (Published3.symmetrization_mem_degreePart _ _ _) hχ.1
      (hc n ▸ GradedCompletion.component_mem _ _)
  refine ⟨fun n => Submodule.Quotient.mk (c n), fun n b => ⟨?_, ?_⟩, fun z hz => funext fun n => ?_⟩
  · rw [Submodule.Quotient.eq]
    refine ⟨fun ⟨b', _, h, hb⟩ => ?_, fun h => ⟨c n, hd n, hc n, h⟩⟩
    rwa [hχ.1 (h.trans (hc n).symm)] at hb
  · exact fun h => congrArg _ (hχ.1 (h.trans (hc n).symm))
  · exact ((hz n (c n)).2 (hc n)).symm

end Kontsevich
