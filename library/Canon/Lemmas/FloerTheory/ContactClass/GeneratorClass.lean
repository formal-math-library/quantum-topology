/-
The class of a generator with no differential at multiplicity zero.
-/
import Canon.HeegaardFloer.ContactClass

/-!
# The class of a generator without differential

In the hat complex of any coefficients a generator out of which nothing is counted at multiplicity
zero is a cycle, so it has exactly one class.

## Main results

* `FloerTheory.ContactClass.existsUnique_isGeneratorClass_of_coefficient`: the class of such a
  generator.
-/

open HeegaardFloer FloerAnalysis
open scoped Polynomial

noncomputable section

namespace FloerTheory.ContactClass

variable {R : Type*} [CommRing R] {G : Type*}

/-- On the one level of the hat flavour `U` is zero. -/
private theorem lowerLevel_hat (v : G × Flavour.hat.levels →₀ R) :
    lowerLevel R G Flavour.hat.levels v = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single p r =>
    obtain ⟨x, i, hi⟩ := p
    obtain rfl : i = 0 := hi
    have : (-1 : ℤ) ∉ Flavour.hat.levels := by
      change ¬ ((-1 : ℤ) = 0)
      norm_num
    simp [lowerLevel, this]

/-- A generator that goes nowhere at multiplicity zero has one class in the hat homology. -/
theorem existsUnique_isGeneratorClass_of_coefficient {c : G → G → ℤ → R} (x : G)
    (h : ∀ y, c x y 0 = 0) : ∃! e, IsGeneratorClass (c := c) x e := by
  refine existsUnique_of_exists_of_unique ⟨_, fun P => ?_, rfl⟩
    fun e e' ⟨_, he⟩ ⟨_, he'⟩ => he.symm.trans he'
  have hU : (lowerLevel R G Flavour.hat.levels) = 0 := LinearMap.ext lowerLevel_hat
  rw [← Module.AEval.of_aeval_smul, LinearEquiv.symm_apply_apply, hU,
    ← Polynomial.coeff_zero_eq_aeval_zero']
  change levelDifferential c Flavour.hat.levels
    (P.coeff 0 • Finsupp.single (x, (⟨0, rfl⟩ : Flavour.hat.levels)) (1 : R)) = 0
  rw [map_smul]
  suffices hd : levelDifferential c Flavour.hat.levels
      (Finsupp.single (x, (⟨0, rfl⟩ : Flavour.hat.levels)) 1) = 0 by
    rw [hd, smul_zero]
  rw [levelDifferential, Finsupp.linearCombination_single, one_smul]
  refine finsum_eq_zero_of_forall_eq_zero fun q => ?_
  have hq : ((q.2 : Flavour.hat.levels) : ℤ) = 0 := q.2.2
  simp only [hq, sub_zero, h q.1, Finsupp.single_zero]

end FloerTheory.ContactClass

end
