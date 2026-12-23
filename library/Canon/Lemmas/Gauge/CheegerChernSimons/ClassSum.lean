/-
The Cheeger–Chern–Simons class of the image of a fundamental cycle as a sum of integrals.
-/
import Canon.Lemmas.FurtherNotions.ComplexVolume.TransportEdges

/-!
# Sums of integrals for the Cheeger–Chern–Simons class

The value of the Cheeger–Chern–Simons class on a relative cycle is the sum of the integrals over any
filling of the bar resolution. The image of a fundamental cycle of a three-manifold under a path
transport with values in a subgroup on the boundary is a relative cycle.

## Main results

* `Gauge.IsCheegerChernSimonsClass.apply_ofChain`: the value by any filling.
* `Gauge.relativeGroupChains.d_mk_edges`: the relative cycle of a fundamental cycle.
-/

open Finsupp Matrix AlgebraicTopology
open scoped Manifold ContDiff Matrix.Norms.L2Operator Real

noncomputable section

namespace Gauge

/-- The value of the class on a relative cycle is the sum of the integrals over every filling. -/
theorem IsCheegerChernSimonsClass.apply_ofChain {n : ℕ}
    {c : relativeGroupHomology (Ptolemy.unipotentSubgroup n) 3 →+
      ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2)} (hc : IsCheegerChernSimonsClass c)
    {S : ∀ k, (Fin k → SpecialLinearGroup (Fin n) ℂ) → MatrixChain n k} (hS : IsBarFilling S)
    {z : (Fin 3 → SpecialLinearGroup (Fin n) ℂ) →₀ ℤ}
    (hz : (relativeGroupChains (Ptolemy.unipotentSubgroup n)).d 3 2
      (relativeGroupChains.mk _ 3 z) = 0) :
    c (relativeGroupHomology.ofChain _ 3 z) =
      QuotientAddGroup.mk (z.sum fun g m => m * (S 3 g).integral) := by
  obtain ⟨S', hS', hc⟩ := hc
  obtain ⟨Φ, hΦ, hv⟩ := hS.exists_barValue
  obtain ⟨Φ', hΦ', hv'⟩ := hS'.exists_barValue
  rw [hc z hz, hv z hz, hv' z hz]
  rw [relativeGroupChains.d_mk, relativeGroupChains.mk_eq_zero_iff] at hz
  exact hΦ'.barValue_eq hΦ hz

/-- The image of a fundamental cycle under a transport with values in `H` on the boundary is a cycle
modulo `H`. -/
theorem relativeGroupChains.d_mk_edges {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {G : Type} [Group G]
    {H : Subgroup G} {τ : PathTransport M G}
    (hτ : ∀ {x y : M} (γ : Path x y), (∀ t, γ t ∈ (𝓡∂ 3).boundary M) → τ.toFun γ ∈ H)
    {o : Manifold.Orientation (𝓡∂ 3) M} {z : singularChain M 3}
    (hz : Manifold.IsFundamentalCycle o z) :
    (relativeGroupChains H).d 3 2 (relativeGroupChains.mk H 3
      (z.mapDomain fun s i => τ.edgeValue s i.castSucc i.succ)) = 0 := by
  classical
  refine (relativeGroupChains.d_mk _ _).trans ((relativeGroupChains.mk_eq_zero_iff _ _).2 ?_)
  rw [show (fun s i => τ.edgeValue s i.castSucc i.succ) = τ.edges 3 from rfl,
    PathTransport.barBoundary_mapDomain_edges]
  intro g hg i
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (mapDomain_support hg)
  exact hτ _ fun t => (mem_singularChainsIn_iff _).1 hz.2.1 s hs _

end Gauge

end
