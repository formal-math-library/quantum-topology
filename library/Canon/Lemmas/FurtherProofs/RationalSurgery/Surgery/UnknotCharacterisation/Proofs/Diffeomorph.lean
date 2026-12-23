/-
Orientation-preserving homeomorphisms of closed 3-manifolds and diffeomorphisms.
-/
import Canon.Lemmas.BordismPresentation.ModularFunctor.HomeomorphPreservesAt
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior
import Canon.Lemmas.Manifold3.OrientedSurgeryDiffeomorph
import Canon.Lemmas.Manifold3.SurgeryHomology
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Manifold.HomotopicOrientation
import Canon.Lemmas.FurtherProofs.RationalSurgery.Topology.ThreeManifold.SmoothUniqueness.Proofs
import Canon.Manifold.OrientedDiffeomorphic

/-!
# From homeomorphisms to diffeomorphisms

In dimension three a homeomorphism of compact manifolds is homotopic to a diffeomorphism; homotopic
homeomorphisms of closed connected oriented manifolds preserve orientation alike.  So the
manifolds of oriented surgeries related by an orientation-preserving homeomorphism are related by
an orientation-preserving diffeomorphism.

## Main results

* `Manifold3.diffeomorphic_of_homeomorphPreserves`
* `Knot.diffeomorphic_of_surgery_homeomorphPreserves`
-/

noncomputable section

open Metric
open scoped Manifold ContDiff

attribute [local instance 50] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 instIsManifoldMinSmoothnessOfNatWithTopENat
  instIsManifoldMinSmoothnessOfNatWithTopENat_1

namespace FurtherProofs.RationalSurgery.Manifold3

open FurtherProofs.RationalSurgery

/-- Closed connected oriented smooth 3-manifolds related by an orientation-preserving
homeomorphism are related by an orientation-preserving diffeomorphism. -/
theorem diffeomorphic_of_homeomorphPreserves
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [PreconnectedSpace M]
    {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) M}
    {o' : Manifold.Orientation (𝓡 3) N} {h : M ≃ₜ N} (hh : o.HomeomorphPreserves o' h) :
    o.Diffeomorphic o' := by
  obtain ⟨Φ, -, hΦ⟩ := SmoothUniqueness.exists_diffeomorph_eqOn_homotopic h isClosed_empty
    (Set.empty_subset _)
  exact ⟨Φ, (BordismPresentation.ModularFunctor.preserves_iff_homeomorphPreserves Φ).2
    (hh.of_homotopic (m := 2) one_le_two hΦ.symm)⟩

end FurtherProofs.RationalSurgery.Manifold3

namespace FurtherProofs.RationalSurgery.Knot

open _root_.Knot

/-- An oriented surgery on a link of the sphere has a closed oriented connected copy, related to
it by an orientation-preserving diffeomorphism. -/
theorem exists_closedOrientedManifold_copy_of_surgery
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Tube K} {p q : Fin 1 → ℤ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T p q oM) :
    ∃ M₀ : BordismB.ClosedOrientedManifold 3, PathConnectedSpace M₀.carrier ∧
      ∃ φ : M₀.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, M₀.orientation.Preserves oM φ := by
  have hcop : ∀ i : Fin 1, IsCoprime (p i) (q i) := fun i => by
    obtain ⟨-, -, -, -, r, s, -, -, -, -, -, -, hdet, -⟩ := hM
    exact ⟨s i, -r i, by linear_combination hdet i⟩
  obtain ⟨M₀, h₀⟩ := Manifold3.exists_closed_isOrientedDehnSurgery
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      orientation := Manifold.sphereOrientation 3 } T hM.2.1 (p := p) (q := q) hcop
  exact ⟨M₀, h₀.pathConnectedSpace_of_sphere, h₀.exists_diffeomorph hM⟩

/-- Oriented surgeries on knots of the sphere that are related by an orientation-preserving
homeomorphism are related by an orientation-preserving diffeomorphism. -/
theorem diffeomorphic_of_surgery_homeomorphPreserves
    {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {T : Tube K} {T' : Tube K'} {p q p' q' : Fin 1 → ℤ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T p q oM)
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}
    (hN : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T' p' q' oN)
    {f : M ≃ₜ N} (hf : oM.HomeomorphPreserves oN f) :
    oM.Diffeomorphic oN := by
  obtain ⟨M₀, hc, α, hα⟩ := exists_closedOrientedManifold_copy_of_surgery hM
  obtain ⟨N₀, -, β, hβ⟩ := exists_closedOrientedManifold_copy_of_surgery hN
  have ha : M₀.orientation.HomeomorphPreserves oM α.toHomeomorph :=
    (BordismPresentation.ModularFunctor.preserves_iff_homeomorphPreserves α).1 hα
  have hb : oN.HomeomorphPreserves N₀.orientation β.symm.toHomeomorph :=
    (BordismPresentation.ModularFunctor.preserves_iff_homeomorphPreserves β.symm).1
      hβ.diffeomorph_symm
  have h₀ := (ha.trans_of_isInteriorPoint hf fun _ _ => BoundarylessManifold.isInteriorPoint)
    |>.trans_of_isInteriorPoint hb fun _ _ => BoundarylessManifold.isInteriorPoint
  obtain ⟨g, hg⟩ := Manifold3.diffeomorphic_of_homeomorphPreserves h₀
  exact ⟨(α.symm.trans g).trans β,
    (hα.diffeomorph_symm.diffeomorph_trans hg).diffeomorph_trans hβ⟩

end FurtherProofs.RationalSurgery.Knot
