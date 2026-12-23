/-
The y-ified Rouquier complex under braid relations.
-/
import Canon.Lemmas.Soergel.Yified.XIdentification

/-!
# The y-ified Rouquier complex under braid relations

Words of one braid have homotopy equivalent Rouquier complexes, and obstruction theory extends the
equivalence to all y-ifications of the two complexes.
-/

noncomputable section

open Soergel BimoduleComplex

namespace FurtherTheory

variable {k : Type} [CommRing k] {n : ℕ}

/-- **Braid relations.**  Every y-ification of the Rouquier complex of a word is homotopy
equivalent to every y-ification, for the same permutation, of that of another word of the braid. -/
theorem yification_homotopyEquivalent_of_mk_eq {w w' : List (Fin (n - 1) × Bool)}
    (h : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.BraidGroup.mk n (FreeGroup.mk w'))
    {σ : Equiv.Perm (Fin n)} (A : Yification (rouquierEH k n w) σ)
    (B : Yification (rouquierEH k n w') σ) : A.HomotopyEquivalent B := by
  classical
  have hw := htpyEquiv_rouquierBraid_mk k n w
  have hw' : HtpyEquiv (rouquierBraid k n (Braid.BraidGroup.mk n (FreeGroup.mk w)))
      (rouquierEH k n w') := h ▸ htpyEquiv_rouquierBraid_mk k n w'
  obtain ⟨e⟩ := hw.symm.trans hw'
  have hM := isHomBounded_rouquierEH (k := k) w
  have hN := isHomBounded_rouquierEH (k := k) w'
  obtain ⟨D, hD, hDA⟩ := Yification.exists_isYLift hM A
  obtain ⟨E, hE, hEB⟩ := Yification.exists_isYLift hN B
  obtain ⟨F, hF, G, hG, H, hH, H', hH', -, hFD, hGE, hGF, hFG⟩ :=
    exists_yHtpyEquiv hM hN (negHomTrivial_of_htpyEquiv _ hw hw')
      (negHomTrivial_of_htpyEquiv _ hw' hw) (negHomTrivial_of_htpyEquiv _ hw hw)
      (negHomTrivial_of_htpyEquiv _ hw' hw') e hD hE
  refine ⟨F.1, G.1, H.1, H'.1, Yification.isLinearMap_of_mem_yMaps hF,
    Yification.isLinearMap_of_mem_yMaps hG, Yification.isLinearMap_of_mem_yMaps hH,
    Yification.isLinearMap_of_mem_yMaps hH', ?_, ?_, ?_, ?_⟩
  · rw [← hDA, ← hEB]; exact congrArg Prod.fst hFD
  · rw [← hDA, ← hEB]; exact congrArg Prod.fst hGE
  · rw [← hDA]; exact congrArg Prod.fst hGF
  · rw [← hEB]; exact congrArg Prod.fst hFG

end FurtherTheory

end
