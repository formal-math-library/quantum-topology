import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Matrices
import Canon.Lemmas.Links2.Proofs.LocalCoefficients.Cycles
import Canon.Published2.LocalCoefficients.BoundaryMatrix

/-!
# Boundary matrices with coefficients in a local system

In the proof that the one-loop torsion is invariant, a local system of modules `R ^ r` gives a
matrix for the boundary of the simplices of a triangulated space. It is the official boundary
matrix, for the standard basis of `R ^ r` over every vertex.

## Main results

* `Published2.Links.LocalCoefficients.boundaryMatrix_eq`
-/

noncomputable section

universe u v

namespace Published2.Links.LocalCoefficients

variable {R : Type v} [CommRing R] {r : ℕ} {X : Type u} [TopologicalSpace X]
  (ℒ : SpineCalculus.Singular.LocalSystem R (Fin r → R) X) (T : TriangulationB X)

/-- **Boundary matrices.**  For every triangulation and every local system of modules `R ^ r`, the
matrix `LocalSystem.boundaryMatrix` of the proofs is the official one for the standard bases. -/
theorem boundaryMatrix_eq (n : ℕ) :
    ℒ.boundaryMatrix T n = Published2.LocalCoefficients.boundaryMatrix (system ℒ) T
      (fun _ => Pi.basisFun R (Fin r)) n := by
  classical
  ext ⟨p, i⟩ ⟨q, j⟩
  have h := simplicialChainEquiv_simplexBdry ℒ T n (Finsupp.single q (Pi.single j 1))
  rw [simplicialChainEquiv_single] at h
  rw [SpineCalculus.Singular.LocalSystem.boundaryMatrix, SpineCalculus.Singular.chainMatrix_apply]
  refine (congrFun (DFunLike.congr_fun h p) i).trans ?_
  rw [← Pi.basisFun_apply R (Fin r) j]
  refine Eq.trans ?_ (Pi.basisFun_repr (R := R) (η := Fin r) _ _).symm
  congr!

end Published2.Links.LocalCoefficients
