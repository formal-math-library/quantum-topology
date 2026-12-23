import Canon.Lemmas.Crystal.Global.FormLattice
import Canon.Lemmas.Crystal.Loop.Output
import Canon.Lemmas.Links3.Proofs.Crystal.KashiwaraHalf
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Base
import Canon.Published3.QuantumCrystal.LatticePart

/-!
# The parts of `L(∞)` in the weight spaces

The proofs about the crystal `B(∞)` take for the part of weight `ν` of the crystal lattice the span
of the vectors `f̃_{i₁} ⋯ f̃_{iₖ} 1` of weight `ν`.  This is the intersection of the lattice with
the weight space.

## Main results

* `Published3.Links.LatticePart.map_latticePart`: the two parts agree.
-/

noncomputable section

open QuantumGroup

namespace Published3.Links.LatticePart

variable {I : Type*} (C : CartanDatum I)

/-- The part of weight `ν` of the official lattice is spanned by the monomials of weight `ν`. -/
theorem latticePart_eq (ν : I →₀ ℕ) :
    QuantumCrystal.latticePart C ν = LusztigAlgebraB.latticePart C ν :=
  le_antisymm
    (fun _ hx => (IntegrableModule.RootForm.loopOutput C).mem_latticePart_of_mem hx.1 hx.2)
    fun _ hx => ⟨LusztigAlgebraB.latticePart_le_crystalLattice C ν hx,
      LusztigAlgebraB.mem_weightSpace_of_mem_latticePart hx⟩

/-- **The parts of the crystal lattice.** The isomorphism from the algebra presented by the quantum
Serre relations to Lusztig's algebra `f` takes the span of the vectors `f̃_{i₁} ⋯ f̃_{iₖ} 1` of
weight `ν` onto the part of `L(∞)` in the weight space `f_ν`. -/
theorem map_latticePart (ν : I →₀ ℕ) :
    (Canon.NegativeHalf.latticePart C.toOther ν).map
        ((LusztigAlgebraB.ofOther C).toLinearMap.restrictScalars Canon.regularAtZero) =
      QuantumCrystal.latticePart C ν := by
  rw [latticePart_eq, Canon.NegativeHalf.latticePart, Submodule.map_span,
    LusztigAlgebraB.latticePart]
  refine congrArg (Submodule.span Canon.regularAtZero) (Set.ext fun y => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, (KashiwaraHalf.ofOther_foldr_one C w).symm⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, ⟨w, hw, rfl⟩, KashiwaraHalf.ofOther_foldr_one C w⟩

end Published3.Links.LatticePart
