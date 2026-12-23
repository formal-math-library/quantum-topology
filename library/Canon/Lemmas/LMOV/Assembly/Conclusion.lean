/-
Integral BPS numbers of a link from the root bounds.
-/
import Canon.Lemmas.LMOV.Assembly.InverseTransition
import Canon.Lemmas.LMOV.Assembly.LinkValues

/-!
# The BPS numbers of a link are integers

Given the bounds of the cumulants at the roots of unity, the criterion applies to `z² P_B`: its
symmetries and its denominators come from the values of the word of the link, and no prime is a
denominator as the values lie in the valuation rings at the primes.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main result

* `LMOV.Assembly.exists_intCast_isBPSNumbers_of_hasRootBounds`;
* `LMOV.Assembly.exists_families`: the three families exist and are unique.
-/

noncomputable section

namespace LMOV.Assembly

open Homfly Criterion
open scoped Manifold

variable {k : ℕ}

/-- The genus variable lies in the ring of the values. -/
theorem genusVariable_mem_intDenomRing : genusVariable ∈ intDenomRing := by
  have h : genusVariable = mono (0, 1) - mono (0, -1) := by simp [genusVariable, mono]
  rw [h]
  exact sub_mem (mono_mem _) (mono_mem _)

/-- **Integrality from the root bounds.** -/
theorem exists_intCast_isBPSNumbers_of_hasRootBounds (hk : 0 < k)
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    {W f P : (Fin k → YoungDiagram) → AQField} (hW : IsColouredHomfly L W)
    (hb : HasRootBounds W) (hWf : IsFreeEnergyFamily W f) (hfP : IsBPSFamily f P)
    {B : Fin k → YoungDiagram} (hB : B ≠ fun _ => ⊥) :
    ∃ N : ℕ × ℤ →₀ ℤ, IsBPSNumbers (P B) (N.mapRange Int.cast Int.cast_zero) := by
  obtain ⟨Q, hQ, hcl, hwr, hshape⟩ := exists_word_isShapeValue hW
  obtain ⟨τ, hτa, hτq⟩ := exists_ringHom_neg
  have hσ := map_partitionFunction_of_neg_inv hk hQ hcl hwr hshape SymColour.flipQ_a
    SymColour.flipQ_q
  have hτ := map_partitionFunction_of_neg hk hQ hcl hwr hshape hτa hτq
  have hWR : ∀ A, W A ∈ intDenomRing := mem_intDenomRing_of_isShapeValue hshape
  obtain ⟨h1, h2⟩ := map_bps_mul_sq hWf hfP SymColour.flipQ_a SymColour.flipQ_q hτa hτq hσ hτ hB
  have hden : P B * genusVariable ^ 2 ∈ intDenomRing :=
    mem_intDenomRing_of_forall_primeRing
      (exists_natCast_mul_bps_mem hWf hfP (symmetryFactor_mul_partitionFunction_mem hWR) hB)
      fun l _ => mul_mem
        (bps_mem_primeRing l hfP
          (freeEnergy_mem_primeRing l hWf fun A => intDenomRing_le_primeRing l (hWR A)) hB)
        (pow_mem (intDenomRing_le_primeRing l genusVariable_mem_intDenomRing) 2)
  refine exists_intCast_isBPSNumbers hτa hτq ?_ ?_ h1 h2 (mem_intDenomRing_iff.1 hden)
    fun m hm => isRegular_bps hWf hfP hb hB hm
  · rw [RingHom.comp_apply, hτa, SymColour.flipQ_a]
  · rw [RingHom.comp_apply, hτq, map_neg, SymColour.flipQ_q, neg_neg]

/-- A link has exactly one family of each of the three kinds. -/
theorem exists_families (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) :
    ∃ W f P : (Fin k → YoungDiagram) → AQField,
      IsColouredHomfly L W ∧ IsFreeEnergyFamily W f ∧ IsBPSFamily f P ∧
      ∀ W' f' P', IsColouredHomfly L W' → IsFreeEnergyFamily W' f' → IsBPSFamily f' P' →
        W' = W ∧ f' = f ∧ P' = P := by
  obtain ⟨m, word, lab, -, -, -, -, hW⟩ := Cable.exists_isColouredHomfly_colouredValue L
  obtain ⟨f, hf, huf⟩ := existsUnique_isFreeEnergyFamily (isColouredHomfly_empty hW)
  obtain ⟨P, hP, huP⟩ := existsUnique_isBPSFamily f
  refine ⟨_, f, P, hW, hf, hP, fun W' f' P' hW' hf' hP' => ?_⟩
  obtain rfl := isColouredHomfly_eq hW' hW
  obtain rfl := huf f' hf'
  exact ⟨rfl, rfl, huP P' hP'⟩

end LMOV.Assembly
