import Canon.Lemmas.FloerAnalysis.SpinClass.TupleTransition
import Canon.Lemmas.Links3.Proofs.Heegaard.TwoChain
import Canon.Other.Proofs.Floer.Heegaard.Domain

/-!
# Domains and periodic domains of a system of curves

Some proofs use domains and periodic domains on their own systems of curves
`Canon.Floer.Heegaard.CurveSystem`, with their own chains of regions. Along the homomorphism
`Published3.Links.HeegaardChain.chainHom` of the chains they are the official ones, if the curves
cross transversally.

## Main results

* `Published3.Links.HeegaardDomains.isPeriodicDomain_iff`: the periodic domains are the same.
* `Published3.Links.HeegaardDomains.isBasepointFreeDomain_iff`: the domains from one generator to
  another that avoid the basepoints are the same.
-/

open Set Function FloerAnalysis Published3.HeegaardDiagram
open Canon.Floer.Heegaard hiding IsPositiveChart
open Published3.Links.HeegaardChain
open scoped Manifold ContDiff

namespace Published3.Links.HeegaardDomains

variable {S : Type*} {m k : ℕ} {H : CurveSystem S m k}

/-- The points of a generator lie on different curves. -/
theorem point_injective (hα : Pairwise (Disjoint on H.alpha)) (x : H.Generator) :
    Injective x.point := fun i j hij => by
  obtain ⟨σ, hσ⟩ := x.exists_perm
  by_contra hne
  exact disjoint_left.1 (hα hne) (hσ i).1 (hij ▸ (hσ j).1)

/-- The points of a generator are crossings. -/
theorem indicator_eq_zero (x : H.Generator) {p : S} (hp : p ∉ H.crossings) : x.indicator p = 0 := by
  refine if_neg fun ⟨i, hi⟩ => hp ?_
  obtain ⟨σ, hσ⟩ := x.exists_perm
  exact hi ▸ ⟨mem_iUnion_of_mem i (hσ i).1, mem_iUnion_of_mem (σ i) (hσ i).2⟩

variable [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {o : Canon.ManifoldOrientation (𝓡 2) S}

/-- The boundary vanishes away from the crossings. -/
theorem alphaBoundary_eq_zero (φ : TwoChain H.alpha H.beta) {p : S} (hp : p ∉ H.crossings) :
    φ.alphaBoundary (Manifold.Orientation.ofOther o) p = 0 :=
  φ.alphaBoundary_of_not_isCrossing fun h => hp (mem_intersectionPoints_of_isCrossing h)

/-- **Periodic domains.** On a transverse system of curves the periodic domains of the proofs are
the official ones. -/
theorem isPeriodicDomain_iff (hH : H.IsTransverse o) (φ : TwoChain H.alpha H.beta) :
    H.IsPeriodicDomain o (chainHom H φ) ↔ φ.IsPeriodicDomain H.base := by
  rw [φ.isPeriodicDomain_iff_alphaBoundary (o := Manifold.Orientation.ofOther o) fun p hp =>
    ⟨_, isCrossingChart_discChart (hH p hp).some, isPositiveChart_discChart (hH p hp).some⟩]
  refine and_congr ⟨fun h p => ?_, fun h p _ => ?_⟩ (forall_congr' fun i => by rw [mult_chainHom])
  · by_cases hp : p ∈ H.crossings
    · rw [← alphaVertexBoundary_chainHom hH, h p hp]
    · exact alphaBoundary_eq_zero φ hp
  · rw [alphaVertexBoundary_chainHom hH, h p]

/-- **Domains.** On a transverse system of curves with disjoint `α`-curves, the domains of the
proofs from a generator `x` to a generator `y` that avoid the basepoints are the official ones. -/
theorem isBasepointFreeDomain_iff (hH : H.IsTransverse o) (hα : Pairwise (Disjoint on H.alpha))
    (x y : H.Generator) (φ : TwoChain H.alpha H.beta) :
    H.IsBasepointFreeDomain o x y (chainHom H φ) ↔
      φ ∈ domains (Manifold.Orientation.ofOther o) H.alpha H.beta H.base
        (SymmetricProductSpace.mk x.point) (SymmetricProductSpace.mk y.point) := by
  classical
  have hcount : ∀ (x : H.Generator) (p : S), ((SymmetricProductSpace.points
      (SymmetricProductSpace.mk x.point)).count p : ℤ) = x.indicator p := fun x p => by
    rw [SpinClass.count_points_mk (point_injective hα x), CurveSystem.Generator.indicator]
  have hboundary : (∀ p ∈ H.crossings,
      H.alphaVertexBoundary o (chainHom H φ) p = y.indicator p - x.indicator p) ↔
      ∀ p, φ.alphaBoundary (Manifold.Orientation.ofOther o) p =
        ((SymmetricProductSpace.points (SymmetricProductSpace.mk y.point)).count p : ℤ) -
          (SymmetricProductSpace.points (SymmetricProductSpace.mk x.point)).count p := by
    refine ⟨fun h p => ?_, fun h p _ => ?_⟩
    · rw [hcount, hcount]
      by_cases hp : p ∈ H.crossings
      · rw [← alphaVertexBoundary_chainHom hH, h p hp]
      · rw [alphaBoundary_eq_zero φ hp, indicator_eq_zero x hp, indicator_eq_zero y hp, sub_zero]
    · rw [alphaVertexBoundary_chainHom hH, h p, hcount, hcount]
  have hbase : (∀ i, H.mult (chainHom H φ) (H.base i) = 0) ↔ ∀ i, φ.multiplicity (H.base i) = 0 :=
    forall_congr' fun i => by rw [mult_chainHom]
  exact ⟨fun h => ⟨hboundary.1 h.1, hbase.1 h.2⟩, fun h => ⟨hboundary.2 h.1, hbase.2 h.2⟩⟩

end Published3.Links.HeegaardDomains
