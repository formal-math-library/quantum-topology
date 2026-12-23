/-
The value of the Cheeger–Chern–Simons class on the edges of a fundamental cycle.
-/
import Canon.Lemmas.Covering.TransportCochain
import Canon.Lemmas.FurtherNotions.ComplexVolume.IntegralValue
import Canon.Lemmas.FurtherNotions.ComplexVolume.UniqueClass

/-!
# The class of a manifold in relative group homology

A path transport sends singular simplices to the tuples of its values on their edges, and singular
chains to inhomogeneous chains of the group. For a transport on a three-manifold with holonomy
conjugate to `ρ` and with values in the unitriangular group on paths of the boundary, the
Cheeger–Chern–Simons class of the image of a fundamental cycle is the value of a flat connection
with holonomy `ρ`.

## Main definitions and results

* `PathTransport.edges`: the tuple of edges of a simplex.
* `PathTransport.barBoundary_mapDomain_edges`: the boundary.
* `Gauge.IsCheegerChernSimonsClass.isFlatConnectionValue`: the value of the class.
-/

open Finsupp SingularSubdivision Matrix AlgebraicTopology CategoryTheory Simplicial
open scoped Manifold ContDiff Matrix.Norms.L2Operator Real

set_option maxSynthPendingDepth 3

noncomputable section

universe u

namespace PathTransport

open SingularSimplex

variable {X : Type u} [TopologicalSpace X] {G : Type} [Group G] (τ : PathTransport X G) {k : ℕ}

/-- The transports along the edges `01`, `12`, … of a singular simplex. -/
def edges (k : ℕ) (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌) (i : Fin k) : G :=
  τ.edgeValue s i.castSucc i.succ

/-- The products of the first edges are the transports from the first vertex. -/
theorem partialProd_edges (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌) (i : Fin (k + 1)) :
    Fin.partialProd (τ.edges k s) i = τ.edgeValue s 0 i := by
  induction i using Fin.induction with
  | zero => rw [Fin.partialProd_zero, edgeValue_self]
  | succ j hj => rw [Fin.partialProd_succ, hj, edges, edgeValue_mul]

/-- A tuple is determined by its partial products. -/
theorem partialProd_injective :
    Function.Injective (Fin.partialProd : (Fin k → G) → Fin (k + 1) → G) :=
  fun g h e => funext fun i =>
    (Fin.partialProd_right_inv g i).symm.trans (e ▸ Fin.partialProd_right_inv h i)

/-- The edges of the first face. -/
theorem edges_δ_zero (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋k + 1⦌) :
    τ.edges k ((TopCat.toSSet.obj (TopCat.of X)).δ 0 s) = Fin.tail (τ.edges (k + 1) s) :=
  funext fun _ => (τ.edgeValue_δ s 0 _ _).trans rfl

/-- The edges of the other faces. -/
theorem edges_δ_succ (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋k + 1⦌) (j : Fin (k + 1)) :
    τ.edges k ((TopCat.toSSet.obj (TopCat.of X)).δ j.succ s) =
      Fin.contractNth j (· * ·) (τ.edges (k + 1) s) := by
  refine partialProd_injective (funext fun i => ?_)
  rw [Fin.partialProd_contractNth, Function.comp_apply, partialProd_edges, partialProd_edges,
    edgeValue_δ, Fin.succ_succAbove_zero]

/-- **The edges of a boundary** are the boundary of the edges. -/
theorem barBoundary_mapDomain_edges (z : singularChain X (k + 1)) :
    Gauge.barBoundary G k (mapDomain (τ.edges (k + 1)) z) =
      mapDomain (τ.edges k) (singularChainBoundary X (k + 1) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [mapDomain_add, map_add, map_add, mapDomain_add, ha, hb]
  | single s m =>
    rw [mapDomain_single, Gauge.barBoundary_single, singularChainBoundary_single_succ,
      mapDomain_finsetSum]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [mapDomain_smul, mapDomain_single, edges_δ_zero, edges_δ_succ, Fin.val_zero, pow_zero,
      one_smul, Fin.val_succ]

/-- The transports of the ends of a path of the universal cover differ by that of its image. -/
theorem onClass_mul_map [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (hX : SemilocallySimplyConnected X) {x₀ : X} {z w : UniversalCover X x₀} (γ : Path z w)
    (hpr : Continuous (UniversalCover.proj : UniversalCover X x₀ → X)) :
    τ.onClass z.2 * τ.toFun (γ.map hpr) = τ.onClass w.2 := by
  have h := (UniversalCover.isCoveringMap_proj (x₀ := x₀) hX).monodromy_mk_eq_of_lift (γ.map hpr)
    ⟨z, rfl⟩ γ.continuous (fun _ => rfl) γ.source
  rw [γ.target] at h
  have h' := (UniversalCover.monodromy_proj hX z.2 (Path.Homotopic.Quotient.mk (γ.map hpr))).symm
  exact (τ.onClass_trans z.2 (Path.Homotopic.Quotient.mk (γ.map hpr))).symm.trans
    (congrArg (fun v : UniversalCover X x₀ => τ.onClass v.2) (h'.trans h))

/-- The transport along an edge of a simplex with a lift to the universal cover. -/
theorem onClass_mul_edgeValue [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (hX : SemilocallySimplyConnected X) {x₀ : X} (σ : C(Splx k, UniversalCover X x₀))
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌) (hs : ∀ t, (σ t).proj = toMap s t)
    (i j : Fin (k + 1)) :
    τ.onClass (σ (stdSimplex.vertex i)).2 * τ.edgeValue s i j =
      τ.onClass (σ (stdSimplex.vertex j)).2 := by
  have hpr := (UniversalCover.isCoveringMap_proj (x₀ := x₀) hX).continuous
  obtain rfl : s = ofMap ((⟨UniversalCover.proj, hpr⟩ : C(UniversalCover X x₀, X)).comp σ) := by
    rw [← ofMap_toMap s]
    exact congrArg ofMap (ContinuousMap.ext fun t => (hs t).symm)
  exact τ.onClass_mul_map hX ((stdVertexPath i j).map σ.continuous) hpr

end PathTransport

namespace Gauge

open Ptolemy Ptolemy.CosetChains

variable {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
  {x₀ : M} {n : ℕ}

/-- **The value of the class.** For a path transport on a three-manifold with holonomy conjugate to
`ρ` and unitriangular values in the boundary, the class of the edges of a fundamental cycle has as
value the integral of a flat connection with holonomy `ρ`. -/
theorem IsCheegerChernSimonsClass.isFlatConnectionValue
    {c : relativeGroupHomology (unipotentSubgroup n) 3 →+
      ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2)} (hc : IsCheegerChernSimonsClass c)
    (o : Manifold.Orientation (𝓡∂ 3) M)
    (ρ : FundamentalGroup M x₀ →* SpecialLinearGroup (Fin n) ℂ)
    {τ : PathTransport M (SpecialLinearGroup (Fin n) ℂ)}
    (hτN : ∀ {x y : M} (γ : Path x y), (∀ t, γ t ∈ (𝓡∂ 3).boundary M) →
      τ.toFun γ ∈ unipotentSubgroup n) {a : SpecialLinearGroup (Fin n) ℂ}
    (hτρ : ∀ γ : Path x₀ x₀, τ.toFun γ =
      a * ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ.symm)) * a⁻¹)
    {z : singularChain M 3} (hz : Manifold.IsFundamentalCycle o z) :
    IsFlatConnectionValue o ρ
      (c (relativeGroupHomology.ofChain _ 3 (mapDomain (τ.edges 3) z))) := by
  classical
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  have hX := ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 3) M
  obtain ⟨S, hS, hcS⟩ := hc
  obtain ⟨Φ, hΦ, hv⟩ := hS.exists_barValue
  have hrel : (relativeGroupChains (unipotentSubgroup n)).d 3 2
      (relativeGroupChains.mk _ 3 (mapDomain (τ.edges 3) z)) = 0 := by
    rw [relativeGroupChains.d_mk, relativeGroupChains.mk_eq_zero_iff,
      PathTransport.barBoundary_mapDomain_edges]
    intro g hg i
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (mapDomain_support hg)
    exact hτN _ fun t => (mem_singularChainsIn_iff _).1 hz.2.1 s hs _
  rw [hcS _ hrel, hv _ hrel]
  choose s hs using fun σ : C(Splx 3, M) => UniversalCover.exists_lift_stdSimplex (x₀ := x₀) hX σ
  have hτp : ∀ p : FundamentalGroup M x₀,
      τ.onClass (FundamentalGroup.toPath p⁻¹) = a * ρ p * a⁻¹ := fun p => by
    obtain ⟨q, rfl⟩ : ∃ q, q⁻¹ = p := ⟨p⁻¹, inv_inv p⟩
    rw [inv_inv]
    induction q using Quotient.inductionOn with | _ γ => exact hτρ γ
  have key := isFlatConnectionValue_tuples o ρ (fun z => a⁻¹ * τ.onClass z.2)
    (fun p z => by
      show a⁻¹ * τ.onClass ((FundamentalGroup.toPath p⁻¹).trans z.2) = _
      rw [τ.onClass_trans, hτp]
      group)
    (fun x y c γ hγ => by
      show ((a⁻¹ * τ.onClass (c.trans _) : SpecialLinearGroup (Fin n) ℂ) :
        SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) = _
      rw [τ.onClass_trans, ← mul_assoc]
      exact QuotientGroup.mk_mul_of_mem _ (hτN γ hγ)) hΦ z hz s hs
  have e : ∀ y : singularChain M 3, barValue Φ (mapDomain (τ.edges 3) y) =
      value n (linearCombination ℤ (fun σ => Φ 3 fun i => a⁻¹ * τ.onClass (s σ (vertices 3 i)).2)
        (schainEquiv M 3 y)) := fun y => by
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [mapDomain_add, map_add, hx, hy, map_add, map_add, map_add]
    | single σ m =>
      have h1 : schainEquiv M 3 (single σ m) = single (SingularSimplex.toMap σ) m := by
        rw [schainEquiv, chainEquiv, Finsupp.domLCongr_single]
        rfl
      have h2 : (fun i => a⁻¹ * τ.onClass (s (SingularSimplex.toMap σ) (vertices 3 i)).2) =
          (a⁻¹ * τ.onClass (s (SingularSimplex.toMap σ) (vertices 3 0)).2) •
            Fin.partialProd (τ.edges 3 σ) := funext fun i => by
        rw [Pi.smul_apply, τ.partialProd_edges, smul_eq_mul, mul_assoc]
        exact congrArg (a⁻¹ * ·)
          (τ.onClass_mul_edgeValue hX (s (SingularSimplex.toMap σ)) σ (hs _) 0 i).symm
      rw [mapDomain_single, barValue_single, h1, linearCombination_single, map_zsmul, h2]
      exact congrArg (m • ·)
        ((congrArg (value n) (hΦ.smul 3 _ _)).trans (value_smul n _ _)).symm
  rw [e]
  exact key

end Gauge

end
