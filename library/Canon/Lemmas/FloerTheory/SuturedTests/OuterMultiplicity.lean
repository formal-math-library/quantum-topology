/-
Classes of disks have no multiplicity in the outer regions.
-/
import Canon.Lemmas.FloerAnalysis.Stab.DiscAvoidance
import Canon.Lemmas.Sutured.CappedDiagram.ClassTransfer
import Canon.Lemmas.Sutured.Decomposition.CountedDomains

/-!
# Multiplicities in the outer regions

The disks are in the symmetric product of the interior of the surface, so each has a compact set
of points and misses a point of every region that reaches the boundary.  Hence the counted
classes are exactly those of Maslov index one, and every class from a generator to itself is
periodic.

## Main results

* `FarFloer.Sutured.hasClassMultiplicity_iff_of_mem_outerRegions`.
* `FarFloer.Sutured.isCounted_iff`.
-/

open scoped Manifold ContDiff
open Set Sutured HeegaardFloer FloerAnalysis

noncomputable section

namespace FarFloer.Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface]

/-- In a region that reaches the boundary every class of disks has multiplicity zero and no
other. -/
theorem hasClassMultiplicity_iff_of_mem_outerRegions {x y : D.SymProduct}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y) {p : D.Surface}
    (hp : p ∈ D.outerRegions) (n : ℤ) :
    HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) p φ n ↔
      n = 0 := by
  have : T2Space D.Surface := D.t2Space_surface
  obtain ⟨F, hF⟩ := FloerAnalysis.exists_isDomain φ
  suffices F p = 0 by exact (hF p (D.outerRegions_subset_offCurves hp) n).trans (by rw [this])
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep φ
  obtain ⟨L, hL, hLu⟩ := D.exists_compact_points u
  obtain ⟨q, hq, hqL⟩ := not_subset.1 fun h => (D.mem_outerRegions_iff_not_isCompact hp.1).1 hp
    (hL.of_isClosed_subset isClosed_closure (closure_minimal h hL.isClosed))
  have hU : (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper)ᶜ =
      FloerAnalysis.offCurves (range ∘ D.lower) (range ∘ D.upper) := rfl
  rw [hU] at hq
  rw [← hF.eq_of_mem_connectedComponentIn D.isCurveFamily_lower.isClosed_range
    D.isCurveFamily_upper.isClosed_range (D.outerRegions_subset_offCurves hp) hq]
  exact ((hF q (connectedComponentIn_subset _ _ hq) 0).1
    (Stab.hasClassMultiplicity_zero_of_notMem_points hu fun z hz => hqL (hLu z q hz))).symm

/-- A class is counted exactly when one is its one Maslov index: the condition on the outer
regions holds for every class. -/
theorem isCounted_iff {x y : D.Generator}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y) :
    D.IsCounted x y φ ↔
      ∀ μ : ℤ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
        φ μ ↔ μ = 1 :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ hp n => hasClassMultiplicity_iff_of_mem_outerRegions φ hp n⟩⟩

end FarFloer.Sutured
