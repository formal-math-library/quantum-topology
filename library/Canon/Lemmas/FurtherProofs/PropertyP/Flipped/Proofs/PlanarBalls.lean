/-
Spheres bound balls in open sets that are homeomorphic to suitable subsets of space.
-/
import Canon.Bridge.Proofs.Sutured.PieceBridge.Taut
import Canon.Lemmas.Manifold3.IrreducibleSubset

/-!
# Balls in open subsets of space

An open subset of space whose complement is connected and not compact is irreducible.  So smooth
spheres bound balls in every open set of a 3-manifold that is homeomorphic to such a subset.

## Main results

* `FurtherProofs.PropertyP.spheresBoundBalls_of_homeomorph`
-/

open Set Topology Canon
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- Smooth spheres bound balls in an open set that is homeomorphic to an open subset of space whose
complement is connected and not compact. -/
theorem spheresBoundBalls_of_homeomorph (o : Manifold.Orientation (𝓡 3) N) {O : Set N}
    (hO : IsOpen O) {V : Set (ℂ × ℝ)} (hV : IsOpen V) (hK : IsPreconnected Vᶜ)
    (hK' : ¬ IsCompact Vᶜ) (e : O ≃ₜ V) : Chartwise.SpheresBoundBalls O := by
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  let L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ := .ofFinrankEq (by simp)
  let U : TopologicalSpace.Opens N := ⟨O, hO⟩
  have h : Manifold3.IsIrreducible U :=
    Manifold3.forall_bicollar_exists_ball_of_homeomorph (N := U) e.symm
      (Manifold3.forall_bicollar_exists_ball_subtype hV hK hK'
        (isIrreducible_euclideanSpace.of_homeomorph L.toHomeomorph).toManifold3)
  exact Chartwise.spheresBoundBalls_of_isIrreducible o.toOther U (h.toOther (.ofOther
    (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      manifoldInterior_eq_univ_of_chartedSpace)))

end FurtherProofs.PropertyP
