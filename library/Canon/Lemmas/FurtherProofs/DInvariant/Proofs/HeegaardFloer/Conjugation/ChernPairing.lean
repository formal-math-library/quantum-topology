import Canon.EulerStructure.VectorFieldClass
import Canon.Lemmas.EulerStructure.ConjBoundaryless
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Admissibility of the conjugate diagram

When the two handlebodies and the two families of circles change places the class of a periodic
domain changes sign, and so does the first Chern class when a `Spin^c` structure is replaced by
its conjugate.  So the pairing `⟨c₁(s), H(φ)⟩` is kept, and the conjugate diagram is admissible
for the conjugate structure when the diagram is for the structure.
-/

open scoped Manifold ContDiff

open Set Manifold Module

noncomputable section

namespace FurtherProofs.DInvariant.HeegaardFloer

namespace Conjugation

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace.MetrizableSpace M] {s : Manifold.VectorFieldClass (𝓡 3) M}

omit [T2Space M] [CompactSpace M] in
/-- Without boundary the conjugate of the conjugate of a structure is the structure. -/
theorem conj_conj_class (s : Manifold.VectorFieldClass (𝓡 3) M) :
    SmoothEulerStructure.conj (SmoothEulerStructure.conj s) = s := by
  induction s using Quotient.inductionOn with
  | h u =>
    refine (congrArg SmoothEulerStructure.conj
      (SmoothEulerStructure.conj_mk_eq_mk_neg u.2)).trans
      ((SmoothEulerStructure.conj_mk_eq_mk_neg u.2.neg).trans ?_)
    simp only [neg_neg]
    rfl

end Conjugation

end FurtherProofs.DInvariant.HeegaardFloer
