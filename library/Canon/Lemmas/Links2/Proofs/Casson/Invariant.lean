/-
Casson invariants of the proofs and the official ones.
-/
import Canon.Bridge.Proofs.Casson.Transfer
import Canon.Other.Proofs.Lemmas.Manifold.Casson.FirstCoefficient

/-!
# Casson invariants

The proofs attach an integer to an oriented integral homology sphere given as one object, the
official notion to a space with an orientation and the fact that it is a homology sphere.  Both
kinds of functions correspond to each other one to one.  The proofs ask for invariance under
homeomorphisms and for the change under every surgery with coefficient `1 / n`, the official notion
for invariance under diffeomorphisms and for the change between consecutive coefficients.  Both
single out the same function.

## Main definition

* `Published2.Links.CassonInvariant.functionEquiv`: the correspondence between the two kinds of
  functions.

## Main results

* `Published2.Links.CassonInvariant.isCassonInvariant_iff`: a function is a Casson invariant in the
  proofs exactly when the corresponding function is an official one.
* `Published2.Links.CassonInvariant.isCassonInvariant_symm_iff`: the same from the official side.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.CassonInvariant

/-- Integer-valued functions of the oriented integral homology spheres of the proofs correspond to
those of the official ones: a function is evaluated at the same space with the same orientation. -/
def functionEquiv : (Canon.OrientedHomologySphere → ℤ) ≃
    (∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M],
      Manifold.Orientation (𝓡 3) M → Manifold3.IsIntegralHomologySphere (𝓡 3) M → ℤ) where
  toFun := Casson.toOurs
  invFun := Casson.ofOurs
  left_inv f := funext fun M => by
    obtain ⟨⟨M, o⟩, h⟩ := M
    show f _ = f _
    congr
  right_inv lam := by
    funext M _ _ _ _ o hM
    show lam M _ _ = lam M o hM
    congr

/-- A function of the homology spheres of the proofs is a Casson invariant there exactly when the
corresponding function of the official ones is an official Casson invariant. -/
theorem isCassonInvariant_iff {f : Canon.OrientedHomologySphere → ℤ} :
    Canon.IsCassonInvariant f ↔ Casson.IsCassonInvariant (functionEquiv f) := by
  refine ⟨Casson.isCassonInvariant_toOurs, fun h => ?_⟩
  obtain ⟨g, hg, -⟩ := Canon.existsUnique_isCassonInvariant
  rwa [functionEquiv.injective (h.eq_toOurs hg)]

/-- A function of the official homology spheres is an official Casson invariant exactly when the
corresponding function of those of the proofs is a Casson invariant there. -/
theorem isCassonInvariant_symm_iff
    {lam : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M],
      Manifold.Orientation (𝓡 3) M → Manifold3.IsIntegralHomologySphere (𝓡 3) M → ℤ} :
    Canon.IsCassonInvariant (functionEquiv.symm lam) ↔ Casson.IsCassonInvariant lam := by
  rw [isCassonInvariant_iff, Equiv.apply_symm_apply]

end Published2.Links.CassonInvariant
