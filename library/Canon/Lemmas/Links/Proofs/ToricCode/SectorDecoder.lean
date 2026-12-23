/-
The minimum-weight decoder of one sector of the toric code memory.
-/
import Canon.Lemmas.Links.Proofs.ToricCode.MinimalChain
import Canon.Lemmas.Links.Proofs.ToricCode.MinimumWeightDecoder

/-!
# Minimum-weight decoding on one lattice of the toric code

The record of `L` noisy rounds of measurement of the checks at the sites of the square lattice on the
torus, and of a final faultless round, is answered by the projection of an error history with the least
number of errors among those that have the detection events of the record as boundary. There may be
several such corrections. The function `ToricCode.sectorDecoder` of the proofs chooses one of them.

## Main results

* `Published.Links.SectorDecoder.isMinimumWeightCorrection_iff`: its answer is a minimum-weight
  correction in the published sense if there is one.
* `Published.Links.SectorDecoder.eq_zero`: its answer is trivial if there is none.
-/

open EdgeTrail Published.ToricCode TorusChain ToricCode

namespace Published.Links.SectorDecoder

open DetectionEvents MinimumWeightDecoder

variable {L : ℕ} [NeZero L] {a : ℝ} {r : Fin L → Site L → ZMod 2} {rf : Site L → ZMod 2}

/-- If a record has a minimum-weight correction, then its detection events are a boundary. -/
theorem exists_boundary_eq {x : (torusLattice L).I₁ → ZMod 2}
    (h : IsMinimumWeightCorrection (Q := torusLattice L) a a (r, rf) x) :
    ∃ z, boundary (histSrc src) (histTgt tgt) z = detect r rf := by
  obtain ⟨c, ⟨hc, -⟩, -⟩ := h
  refine ⟨c ∘ (historyEquiv (siteLink L) (.refl (Site L)) L).symm, ?_⟩
  rw [detect_eq, ← hc]
  funext x
  refine (linkBoundary_comp (ends_historyEquiv (T := L) ends_siteLink) _ x).symm.trans ?_
  rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

/-- If the detection events are a boundary, then the answer is a minimum-weight correction. -/
theorem isMinimumWeightCorrection (ha : 0 ≤ a)
    (h : ∃ z, boundary (histSrc src) (histTgt tgt) z = detect r rf) :
    IsMinimumWeightCorrection (Q := torusLattice L) a a (r, rf)
      ((nestEquiv L).symm (sectorDecoder L r rf)) := by
  obtain ⟨z, hz⟩ := h
  refine ⟨_, ?_, funext (timeProjection_comp_historyEquiv (φ := siteLink L) (ψ := .refl _) _)⟩
  rw [weight_eq, ← detect_eq, ← hz]
  exact isMinimalChain_minChain (ends_historyEquiv (T := L) ends_siteLink) ha z

/-- **The decoder of one sector** `ToricCode.sectorDecoder` agrees with the published notion
`Published.ToricCode.IsMinimumWeightCorrection` on the square lattice on the torus: its answer to a record
of `L` noisy rounds and a final one is a minimum-weight correction, whenever the record has one. Here the
error of a qubit and a wrong measurement have the same weight `a ≥ 0`. -/
theorem isMinimumWeightCorrection_iff (ha : 0 ≤ a) :
    IsMinimumWeightCorrection (Q := torusLattice L) a a (r, rf)
        ((nestEquiv L).symm (sectorDecoder L r rf)) ↔
      ∃ x, IsMinimumWeightCorrection (Q := torusLattice L) a a (r, rf) x :=
  ⟨fun h => ⟨_, h⟩, fun ⟨_, h⟩ => isMinimumWeightCorrection ha (exists_boundary_eq h)⟩

/-- The answer of `ToricCode.sectorDecoder` to a record without a minimum-weight correction is trivial. -/
theorem eq_zero (ha : 0 ≤ a)
    (h : ¬ ∃ x, IsMinimumWeightCorrection (Q := torusLattice L) a a (r, rf) x) :
    sectorDecoder L r rf = 0 := by
  rw [sectorDecoder, (MinimalChain.minChain_eq_empty
    fun h' => h ⟨_, isMinimumWeightCorrection ha h'⟩).2]
  exact funext fun e => Finset.sum_eq_zero fun k _ => if_neg (Finset.notMem_empty _)

end Published.Links.SectorDecoder
