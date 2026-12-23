import Canon.Other.Proofs.Lemmas.FiniteType.KZ.Tangential
import Canon.Published2.TangentialSolution

/-!
# Solutions at a tangential base point

The proofs about the Knizhnik-Zamolodchikov equation use the solutions of an equation with a simple
pole that are asymptotic to `t ^ C` at the pole. They are the official solutions at a tangential
base point.

## Main result

* `Published2.Links.KZ.isTangentialSolution_iff`: the two notions agree.
-/

open Set Filter Topology

namespace Published2.Links.KZ

/-- In every complex Banach algebra, for every residue `C` and every regular part `R`, the solutions
of the proof with a simple pole are the official solutions at the tangential base point. -/
theorem isTangentialSolution_iff {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] (C : 𝔸)
    (R : ℝ → 𝔸) (b : ℝ) (G : ℝ → 𝔸) :
    TangentialSolution.IsTangentialSolution C R b G ↔
      Canon.NilpotentODE.IsTangentialSolution C R G b := by
  have h1 : ∀ t : ℝ, (t⁻¹ • C + R t : 𝔸) = Canon.NilpotentODE.poleCoeff C R t := fun t => by
    rw [Canon.NilpotentODE.poleCoeff, ← Complex.ofReal_inv, Complex.coe_smul]
  have h2 : ∀ t : ℝ, NormedSpace.exp (-Real.log t • C) = Canon.NilpotentODE.logExp (-C) t :=
    fun t => by rw [Canon.NilpotentODE.logExp, Complex.coe_smul, smul_neg, neg_smul]
  simp only [TangentialSolution.IsTangentialSolution, Canon.NilpotentODE.IsTangentialSolution,
    Canon.NilpotentODE.IsSolutionOn, h1, h2]

end Published2.Links.KZ
