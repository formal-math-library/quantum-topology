import Canon.Lemmas.Links2.Proofs.Subfactor.TraceConjugation
import Canon.Other.Proofs.Lemmas.Subfactor.PopaClassification.TowerReflection
import Canon.Published2.AntiunitaryTranspose

/-!
# Transposes of operators on the Hilbert space of the trace

On the standard form `L²(M)` of a finite von Neumann algebra with conjugation `J` the map
`S ↦ J S* J` is the transposition of bounded operators by `J`.

## Main results

* `Published2.Links.Subfactor.conjStarAlgEquiv_conjStar`
-/

open Canon FiniteVonNeumannAlgebra

universe u

namespace Published2.Links.Subfactor

variable (M : Type u) [CStarAlgebra M] [FiniteVonNeumannAlgebra M]

/-- The isomorphism of the Hilbert spaces `L²(M)` carries the map `S ↦ J S* J` to the transposition
by the conjugation. -/
theorem conjStarAlgEquiv_conjStar (S : L2 M →L[ℂ] L2 M) :
    (l2Equiv M).conjStarAlgEquiv (conjStar S) =
      (antiunitaryTranspose (traceState M).conjugation ((l2Equiv M).conjStarAlgEquiv S)).unop := by
  have hJ : ∀ ξ, (traceState M).conjugation.symm (l2Equiv M ξ) = l2Equiv M (conjL2 ξ) := fun ξ => by
    rw [LinearIsometryEquiv.symm_apply_eq, ← l2Equiv_conjL2, conjL2_conjL2]
  ext η
  obtain ⟨ξ, rfl⟩ := (l2Equiv M).surjective η
  show l2Equiv M (conjL2 (star S (conjL2 ((l2Equiv M).symm (l2Equiv M ξ))))) =
    (traceState M).conjugation (star ((l2Equiv M).conjStarAlgEquiv S)
      ((traceState M).conjugation.symm (l2Equiv M ξ)))
  rw [hJ, ← map_star, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply, l2Equiv_conjL2]

end Published2.Links.Subfactor
