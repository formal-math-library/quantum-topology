import Canon.Lemmas.FiniteGauge.HolonomyCount
import Canon.Lemmas.FiniteTypeFoundations.Regluing.Homology

/-!
# Regluing a homology sphere by a map trivial on homology

A map of a path connected space which acts trivially on the first integral homology does not
change the transports of loops with values in a commutative group.  So a homology sphere, reglued
along a connected surface by such a map, is a homology sphere.

## Main results

* `FurtherTheory.sameLoops_comap_of_homology`: the transports of loops;
* `FurtherTheory.isIntegralHomologySphere_of_isOrientedRegluing`: the regluing.
-/

open CategoryTheory AlgebraicTopology Set
open FiniteTypeFoundations.Regluing
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

/-- A map which acts trivially on the first homology of a path connected space fixes the
commutative transports of loops. -/
theorem sameLoops_comap_of_homology {E : Type} [TopologicalSpace E] [PathConnectedSpace E]
    (f : C(E, E)) (hf : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f) = 𝟙 _)
    {G : Type*} [CommGroup G] (τ : PathTransport E G) : SameLoops (τ.comap f) τ := fun x p => by
  let φ : ModuleCat.of ℤ (ULift.{0} ℤ) ≃ₗ[ℤ] ℤ := ULift.moduleEquiv
  let δ : Path (f x) x := PathConnectedSpace.somePath _ _
  let a : FundamentalGroup E x := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)
  have h := (Hurewicz.loopClass_fundamentalGroupMulEquivOfPath φ δ
    (Additive.ofMul (FundamentalGroup.map f x a))).trans
    ((Hurewicz.loopClass_map φ f x (Additive.ofMul a)).symm.trans (by rw [hf]))
  have h' : (τ.toFun (δ.symm.trans ((p.map f.continuous).trans δ)))⁻¹ = (τ.toFun p)⁻¹ :=
    congrArg (Abelianization.lift (τ.holonomyHom x)) ((Hurewicz.loopClass_eq_iff φ x _ _).1 h)
  rw [τ.map_trans, τ.map_trans, τ.toFun_symm, mul_comm (τ.toFun (p.map _)),
    inv_mul_cancel_left] at h'
  exact inv_injective h'

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]
  {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N} {H₁ H₂ : Set M}

/-- A homology sphere, reglued along a connected surface by a homeomorphism which acts trivially
on the first homology of the surface, is a homology sphere. -/
theorem isIntegralHomologySphere_of_isOrientedRegluing [T2Space N]
    [PathConnectedSpace ↥(H₁ ∩ H₂)] {f : C(↥(H₁ ∩ H₂), ↥(H₁ ∩ H₂))}
    (h : Manifold3.IsOrientedRegluing oM H₁ H₂ f oN)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hf : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f) = 𝟙 _) :
    Manifold3.IsIntegralHomologySphere (𝓡 3) N := by
  have := hM.2.1
  have := hM.2.2.1
  obtain ⟨hs, hψ, j₁, j₂, hj⟩ := isOrientedRegluing_iff.1 h
  exact IsRegluingData.isIntegralHomologySphere (ψ := hψ.homeomorph) hj hs hM
    fun τ => sameLoops_comap_of_homology f hf τ

end FurtherTheory
