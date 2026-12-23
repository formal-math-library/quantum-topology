/-
Torsion generators of a pair of families in the other order.
-/
import Canon.Lemmas.FloerAnalysis.ISO.DualDisk
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerChange.Proofs.CyclicCounts
import Canon.Lemmas.FurtherProofs.FloerNaturality.Proofs.GuardedProduct

/-!
# Torsion generators and the order of the families

The discs of a pair of families in the other order are the conjugate discs, so the torsion
generators are the same.

## Main results

* `FurtherProofs.FloerNaturality.swapGenerator_mem_torsionGenerators_iff`: the generators.
-/

open HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {i j : Fin N}

/-- Torsion generators of the pair in the other order. -/
theorem swapGenerator_mem_torsionGenerators_iff (m : Fin D.k) (hij : i ≠ j)
    {x : D.Generator i j} :
    swapGenerator x ∈ torsionGenerators D m j i ↔ x ∈ torsionGenerators D m i j := by
  have key : ∀ {a b : Fin N} (_ : a ≠ b) {x : D.Generator a b}, x ∈ torsionGenerators D m a b →
      swapGenerator x ∈ torsionGenerators D m b a := fun {a b} hab x hx φ μ n hμ hn =>
    hx (Duality.classEquiv φ) μ n
      ((Duality.hasClassMaslovIndex_classEquiv_iff
        (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p') (D.isCurveFamily_curve b)
        (D.isCurveFamily_curve a) (D.transverse b a hab.symm) φ μ).2 hμ)
      ((Duality.hasClassMultiplicity_classEquiv_iff φ n).2 hn)
  exact ⟨fun h => key hij.symm h, fun h => key hij h⟩

end FurtherProofs.FloerNaturality
