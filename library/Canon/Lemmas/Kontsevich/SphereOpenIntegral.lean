/-
The integral among open diagrams of the unknot and of the knots of the 3-sphere.
-/
import Canon.Lemmas.Jacobi.CompletedSymmetrization
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Kontsevich.Wheels.Formula
import Canon.Lemmas.SkeinStructure.Interface.OpenIntegral
import Canon.Lemmas.StatementNotions.LoopExpansion.AnyPosition

/-!
# The open integral of the unknot and of knots of the sphere

The Kontsevich integral among open diagrams is defined for knots of `ℝ³`.  Every knot of the
3-sphere is isotopic to one of them, and all of these have the same integral.

## Main results

* `Kontsevich.existsUnique_openIntegral_toSphere`: knots of the sphere.
* `Kontsevich.openIntegral_eq_wheelsElement`: the unknot goes to the wheels element.
-/

open scoped Manifold
open Metric Jacobi

namespace Kontsevich

/-- **The integral of a knot of the 3-sphere**: all knots of `ℝ³` that are isotopic to it in the
sphere have the same integral among open diagrams, and there is such a knot. -/
theorem existsUnique_openIntegral_toSphere
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃! Z, ∃ k : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB k.toSphere ∧ openIntegral k = Z := by
  obtain ⟨k, hk⟩ := K.exists_isotopic_toSphere
  refine ⟨_, ⟨k, hk, rfl⟩, ?_⟩
  rintro _ ⟨k', hk', rfl⟩
  exact openIntegral_congr (Knot.Link.isotopic_of_isotopic_toSphere_both hk' hk)

/-- **The integral of the unknot is the wheels element.** -/
theorem openIntegral_eq_wheelsElement
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : K.IsotopicB Knot.unknot) : openIntegral K = wheelsElement ℂ := by
  obtain ⟨K', h, hK'⟩ := K.exists_isotopic_isMorse
  rw [openIntegral_congr h]
  exact (completedSymmetrization_bijective ℂ).1
    ((SkeinStructure.completedSymmetrization_openIntegral K' hK').trans
      (ofCompletedChordSpace_finalFramedIntegral_eq_wheels K' hK' (h.symm.trans hK)))

end Kontsevich
