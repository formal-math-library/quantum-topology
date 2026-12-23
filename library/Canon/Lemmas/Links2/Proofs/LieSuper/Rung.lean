import Canon.Lemmas.LieSuper.Ladder.Defs
import Canon.Lemmas.Links2.LieSuper.SplitCasimir

/-!
# The rung operator is the split Casimir operator

The proofs on ladders in a metrized Lie superalgebra `g` add one rung to a ladder by an operator on
`g ⊗ g`, written in a homogeneous basis.  It is the official split Casimir operator of the adjoint
action on both factors.

## Main results

* `Published2.Links.Rung.rung_eq_splitCasimir`
-/

open LieSuperalgebraB Published2.LieSuper

namespace Published2.Links.Rung

variable {K L ι : Type*} [Field K] [AddCommGroup L] [Module K L] [Fintype ι] [DecidableEq ι]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- The right dual basis of the proofs is Mathlib's left dual basis for the form with exchanged
arguments. -/
theorem flip_dualBasis_eq_dualVec (hB : g.IsMetrized B) (b : Module.Basis ι K L) :
    B.flip.dualBasis hB.nondegenerate.flip b = dualVec B b :=
  (LinearMap.BilinForm.dualBasis_eq_iff _ _ _).2 fun i j =>
    form_basis_dualVec (hB.isUnit_det_toMatrix b) j i

/-- **The rung operator is the split Casimir operator.**  For a metrized Lie superalgebra of finite
dimension the rung operator in any homogeneous basis is the official split Casimir operator on
`g ⊗ g` for the adjoint action on both factors. -/
theorem rung_eq_splitCasimir [FiniteDimensional K L] (hB : g.IsMetrized B)
    (b : g.HomogeneousBasis ι) :
    g.rung B b = splitCasimir hB g.isCompl g.bracket g.bracket := by
  have hd := flip_dualBasis_eq_dualVec hB b.basis
  rw [splitCasimir_eq_sum (b := ⟨B.flip.dualBasis hB.nondegenerate.flip b.basis, b.degree,
    fun i => hd ▸ dualVec_mem_part hB b (hB.isUnit_det_toMatrix b.basis) i⟩)]
  simp only [LinearMap.BilinForm.dualBasis_dualBasis_flip, hd]
  rfl

end Published2.Links.Rung
