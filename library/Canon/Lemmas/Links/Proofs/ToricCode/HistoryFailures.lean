import Canon.Lemmas.Links.Proofs.ToricCode.SpacetimeLattice
import Canon.Lemmas.ToricCode.MinWeight
import Canon.Published.ToricCode.MinimumWeightDecoder
import Canon.ToricCode.NoisyMemory.Proofs.LatticeBridge

/-!
# The error histories on which minimum-weight decoding fails

`TorusChain.failures L T` is the set of the error histories of the toric code, with `T` noisy rounds
of measurements, on which decoding by a history with the least number of links fails. These are the
histories on which recovery fails in the sense of `Published.ToricCode.HistoryRecoveryFails`, for a
rule that answers with a chain of minimal weight.

## Main definition

* `Published.Links.HistoryFailures.historyChainEquiv`: the sets of edges of the history graph are
  the chains of links of the space-time lattice.

## Main result

* `Published.Links.HistoryFailures.exists_mem_failures_iff`: the two notions agree.
-/

open EdgeTrail TorusChain Published.ToricCode
open ToricCode (nestEquiv nestEquiv_add mem_boundaries_iff)
open Published.Links.SpacetimeLattice (historyEquiv boundary_comp_historyEquiv)

namespace Published.Links.HistoryFailures

variable {L T : ℕ} [NeZero L]

variable (L T) in
/-- The sets of edges of the history graph of the torus, as chains of links of the space-time
lattice. -/
def historyChainEquiv :
    Finset (History L T) ≃ ((spacetimeLattice (torusLattice L) T).I₁ → ZMod 2) where
  toFun E := chain E ∘ (historyEquiv L T).symm
  invFun c := support (c ∘ historyEquiv L T)
  left_inv E := by
    simp only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id, support_chain]
  right_inv c := by
    simp only [chain_support, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]

/-- A history has the same boundary on the two graphs. -/
theorem linkBoundary_historyChainEquiv (E : Finset (History L T)) :
    linkBoundary (spacetimeLattice (torusLattice L) T) (historyChainEquiv L T E) =
      boundary (histSrc src) (histTgt tgt) (chain E) := by
  rw [← boundary_comp_historyEquiv]
  congr 1
  funext l
  simp [historyChainEquiv]

/-- The weight of a history is its number of links, if every link has the weight `1`. -/
theorem sum_historyChainEquiv (E : Finset (History L T)) :
    ∑ l with historyChainEquiv L T E l = 1,
      (1 : (spacetimeLattice (torusLattice L) T).I₁ → ℝ) l = (E.card : ℝ) := by
  have h : Finset.univ.filter (historyChainEquiv L T E · = 1) =
      E.map (historyEquiv L T).toEmbedding := by
    ext l
    simp [historyChainEquiv, chain]
  rw [h]
  simp

/-- **The failures of minimum-weight decoding.** There is a rule `m` that answers to every possible
set of detection events with a chain of minimal weight, each link having the weight `1`, such that
`TorusChain.failures L T` consists of the histories on which recovery with the rule `m` fails in the
sense of `Published.ToricCode.HistoryRecoveryFails`. Every chain of links of the space-time lattice
is such a history, by the bijection `historyChainEquiv`. -/
theorem exists_mem_failures_iff (L T : ℕ) [NeZero L] :
    ∃ m : ((ZMod L × ZMod L) × Fin (T + 1) → ZMod 2) →
        (spacetimeLattice (torusLattice L) T).I₁ → ZMod 2,
      (∀ c, IsMinimalChain (spacetimeLattice (torusLattice L) T) 1 (linkBoundary _ c)
        (m (linkBoundary _ c))) ∧
      ∀ E, E ∈ failures L T ↔ HistoryRecoveryFails L m (historyChainEquiv L T E) := by
  refine ⟨fun d ↦ historyChainEquiv L T (minChain (histSrc src) (histTgt tgt) d), fun c ↦ ?_,
    fun E ↦ ?_⟩
  · obtain ⟨E, rfl⟩ := (historyChainEquiv L T).surjective c
    rw [linkBoundary_historyChainEquiv]
    refine ⟨(linkBoundary_historyChainEquiv _).trans (minChain_spec E).1, fun c' hc' ↦ ?_⟩
    obtain ⟨S, rfl⟩ := (historyChainEquiv L T).surjective c'
    rw [sum_historyChainEquiv, sum_historyChainEquiv]
    exact Nat.cast_le.2 ((minChain_spec E).2 S ((linkBoundary_historyChainEquiv S).symm.trans hc'))
  · have hadd : ∀ c c' : (spacetimeLattice (torusLattice L) T).I₁ → ZMod 2,
        timeProjection (c + c') = timeProjection c + timeProjection c' := fun c c' ↦
      funext fun e ↦ Finset.sum_add_distrib
    have hproj : ∀ E : Finset (History L T),
        nestEquiv L (timeProjection (historyChainEquiv L T E)) = proj (chain E) := fun E ↦ rfl
    rw [HistoryRecoveryFails, linkBoundary_historyChainEquiv, mem_boundaries_iff, hadd,
      nestEquiv_add, hproj, hproj, failures, Finset.mem_filter, and_iff_right (Finset.mem_univ E)]

end Published.Links.HistoryFailures
