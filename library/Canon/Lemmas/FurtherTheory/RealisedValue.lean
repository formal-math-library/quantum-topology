/-
Lagrangian classes with given linking matrix and a value of the LMO invariant.
-/
import Canon.Lemmas.FurtherTheory.RealisedLinking
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ReadsLinking
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ValueClasses

/-!
# Values of classes presented in the cube

A tangle without circles is its own surgery presentation, so a Lagrangian cobordism that it
presents has a value of the LMO invariant, for any bracketing of its ends.  Every admissible
matrix is the linking matrix of such a cobordism.

## Main results

* `FiniteTypeFoundations.IsPresentedClass.exists_isLMOValue`.
* `FiniteTypeFoundations.exists_hasLinking_isLMOValue`.
-/

open Matrix StrandChord

noncomputable section

namespace FiniteTypeFoundations

variable {g f : ℕ} {Φ : CompletedChordAlgebra ℚ (Fin 3)}

/-- **A Lagrangian class presented by a tangle without circles has a value.** -/
theorem IsPresentedClass.exists_isLMOValue (hA : IsAssociator ℚ Φ) (hΦ : IsGroupLike Φ)
    {S : FramedTangleB (g + f) 0} {c : LagrangianClass g f} (hS : IsPresentedClass S c.1)
    {w v : NonAssocWord Unit} (hw : w.length = g) (hv : v.length = f) :
    ∃ z : TsA ℚ g f, IsLMOValue Φ w v c.1 z := by
  obtain ⟨T, M, hST, hTM, hMc⟩ := hS
  obtain ⟨N, hNc, hN⟩ := c.2
  have hM := hN.of_equivalent (Cobordism.equivalent_of_mk_eq (hNc.trans hMc.symm))
  have hc := hST.isHomologyCube
  have hLk : IsCircleLinkingMatrix S (0 : Matrix (Fin 0) (Fin 0) ℤ) :=
    ⟨1, one_pos, fun _ _ i => i.elim0⟩
  obtain ⟨D, hD, htop, hbot⟩ := QTangleDecomposition.exists_presents_boundary hST w v hw hv
  obtain ⟨u, hu⟩ := exists_value_presentation hΦ (readsLinking hA hΦ) hM hc hTM hST hLk
    (IsSymm.ext fun i => i.elim0) hD (by simp)
  exact ⟨_, ⟨hA, hΦ, hw, hv, c.2⟩, M, u, ⟨_, TKernel.tGenus_mem_topSubstantial
      (TKernel.isGaussianAlong_claspSeries hA hΦ) g⟩, hMc,
    ⟨T, hTM, hc, 0, S, 0, D, ⟨hc, hST⟩, hLk, hD, htop, hbot, hu⟩, rfl, rfl⟩

/-- **Every admissible matrix is the linking matrix of a class with a value.** -/
theorem exists_hasLinking_isLMOValue (hA : IsAssociator ℚ Φ) (hΦ : IsGroupLike Φ)
    {w v : NonAssocWord Unit} (hw : w.length = g) (hv : v.length = f)
    (A : Matrix (Fin g) (Fin f) ℤ) {B : Matrix (Fin f) (Fin f) ℤ} (hB : B.IsSymm) :
    ∃ (c : LagrangianClass g f) (z : TsA ℚ g f),
      c.HasLinking (fromBlocks 0 A Aᵀ B) ∧ IsLMOValue Φ w v c.1 z := by
  obtain ⟨S, c, hS, hc⟩ := exists_isPresentedClass_hasLinking A hB
  obtain ⟨z, hz⟩ := hS.exists_isLMOValue hA hΦ hw hv
  exact ⟨c, z, hc, hz⟩

end FiniteTypeFoundations

end
