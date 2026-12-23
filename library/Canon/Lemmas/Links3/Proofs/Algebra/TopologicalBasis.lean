import Canon.Hadic.Basic
import Canon.Other.Proofs.Algebra.TopologicalBasis

/-!
# Topological bases of modules over formal power series

Some proofs say in one sentence that a combination of a family converges: outside a finite set the
coefficients are divisible by `ℏ ^ N`, and the sum over this set is right modulo `ℏ ^ N`. The
official notion asks for coefficients that tend to zero and for an unordered sum. The topological
bases are the same.

## Main result

* `Published3.Links.TopologicalBasis.isTopologicalBasis_iff`
-/

open PowerSeries

namespace Published3.Links.TopologicalBasis

variable {k : Type*} [CommRing k] {M : Type*} [AddCommGroup M] [Module k⟦X⟧ M] {ι : Type*}

/-- The two conditions on the coefficients `c` of an element `x` agree. -/
theorem isZeroConvergent_and_hasSum_iff (b : ι → M) (c : ι → k⟦X⟧) (x : M) :
    (Hadic.IsZeroConvergent k c ∧ Hadic.HasSum k (fun i => c i • b i) x) ↔
      ∀ N : ℕ, ∃ s : Finset ι, (∀ σ ∉ s, (X : k⟦X⟧) ^ N ∣ c σ) ∧
        ∃ y : M, x - ∑ σ ∈ s, c σ • b σ = (X : k⟦X⟧) ^ N • y := by
  classical
  constructor
  · rintro ⟨hc, hx⟩ N
    obtain ⟨F, hF⟩ := hx N
    refine ⟨F ∪ (hc N).toFinset, fun σ hσ => ?_, hF _ Finset.subset_union_left⟩
    rw [Finset.mem_union, Set.Finite.mem_toFinset, not_or] at hσ
    exact not_not.1 hσ.2
  · refine fun h => ⟨fun n => ?_, fun n => ?_⟩ <;> obtain ⟨s, hs, y, hy⟩ := h n
    · exact s.finite_toSet.subset fun σ hσ => by_contra fun h' => hσ (hs σ h')
    · refine ⟨s, fun G hG => ?_⟩
      choose! z hz using hs
      refine ⟨y - ∑ σ ∈ G \ s, z σ • b σ, ?_⟩
      rw [← Finset.sum_sdiff hG, smul_sub, ← hy, Finset.smul_sum, ← sub_sub, sub_right_comm]
      refine congrArg _ (Finset.sum_congr rfl fun σ hσ => ?_)
      rw [smul_smul, ← hz σ (Finset.mem_sdiff.1 hσ).2]

/-- **Topological bases.** The two notions of a topological basis agree. -/
theorem isTopologicalBasis_iff (b : ι → M) :
    Canon.IsTopologicalBasis (k := k) b ↔ Hadic.IsTopologicalBasis k b := by
  constructor <;> rintro ⟨h, h'⟩ <;> refine ⟨h, fun x => ?_⟩ <;>
    simpa only [isZeroConvergent_and_hasSum_iff] using h' x

end Published3.Links.TopologicalBasis
