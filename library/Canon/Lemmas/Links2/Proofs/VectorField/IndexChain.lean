import Canon.Bridge.Proofs.Manifold.SingularChain
import Canon.Lemmas.Links2.Proofs.VectorField.FieldIndex
import Canon.Lemmas.Links2.VectorField.IndexManifold
import Canon.Lemmas.Manifold.SphereBall
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldIndices
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldInvariantAssembly
import Canon.Published2.VectorField.IndexChain

/-!
# The index chain of a vector field

The proofs about vector fields on three-manifolds use chains of the indices at the zeros, and
1-chains which such chains bound.  They are the official index chains and Euler chains.

## Main results

* `Published2.Links.VectorField.hasFieldIndices_iff`: the chains of the indices agree.
* `Published2.Links.VectorField.isAdmissibleField_iff`: the 1-chains agree.
-/

open AlgebraicTopology Canon CategoryTheory Opposite Set Simplicial Topology
open scoped Manifold ContDiff

namespace Published2.Links.VectorField

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {X : ∀ x : M, TangentSpace (𝓡 3) x}

/-- The index of a continuous vector field on a three-manifold at an isolated zero can be read in
every local parametrisation, by the index of the proofs. -/
theorem fieldIndex_pullVector (hX : Continuous fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M))
    {f : EuclideanSpace ℝ (Fin 3) → M} {x : EuclideanSpace ℝ (Fin 3)}
    (hf : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x) (h0 : ∀ᶠ p in 𝓝[≠] f x, X p ≠ 0) :
    FieldDegree.fieldIndex (pullVector f X) x = Published2.VectorField.index (𝓡 3) X (f x) := by
  obtain ⟨Φ, hx, he⟩ := id hf
  have hU := Φ.open_source.mem_nhds hx
  have hi : ∀ q ∈ Φ.source, f q = f x → q = x := fun q hq h =>
    Φ.injOn hq hx ((he hq).symm.trans (h.trans (he hx)))
  have h1 : ∀ᶠ q in 𝓝[≠] x, X (f q) ≠ 0 := by
    rw [eventually_nhdsWithin_iff] at h0 ⊢
    filter_upwards [hf.contMDiffAt.continuousAt.eventually h0, hU] with q hq hqU hqx
    exact hq fun h => hqx (hi q hqU h)
  rw [fieldIndex_eq_index]
  · exact Published2.VectorField.index_mpullback hf (by simp) X
  · filter_upwards [hU] with q hq
    exact continuousAt_pullVector ⟨Φ, hq, he⟩ hX
  · filter_upwards [h1, nhdsWithin_le_nhds hU] with q hq hqU h
    have h2 := differential_pullVector (s := X) ⟨Φ, hqU, he⟩
    rw [h, map_zero] at h2
    exact hq h2.symm

/-- **The chain of the indices.**  For a continuous vector field on a three-manifold the chains of
indices in the proofs are the official index chain. -/
theorem hasFieldIndices_iff (hX : Continuous fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M))
    {d : singularChains M 0} :
    HasFieldIndices X d ↔
      Published2.VectorField.IsIndexChain (𝓡 3) X ((otherChainEquiv M 0).symm d) := by
  have hindex (hfin : {p | X p = 0}.Finite) {f : EuclideanSpace ℝ (Fin 3) → M} {x}
      (hf : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x) :
      FieldDegree.fieldIndex (pullVector f X) x = Published2.VectorField.index (𝓡 3) X (f x) := by
    have := ChartedSpace.t1Space (EuclideanSpace ℝ (Fin 3)) M
    refine fieldIndex_pullVector hX hf (eventually_nhdsWithin_iff.2 ?_)
    filter_upwards [(hfin.subset (sdiff_subset (t := {f x}))).isClosed.isOpen_compl.mem_nhds
      fun h => h.2 rfl] with p hp hpx h
    exact hp ⟨h, hpx⟩
  have hsum (P : Finset M) (n : M → ℤ) : (otherChainEquiv M 0).symm
      (∑ p ∈ P, n p • Hurewicz.pointChain p) = ∑ p ∈ P, Finsupp.single
        ((TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋0⦌)).symm (.const _ p)) (n p) := by
    rw [AddEquiv.symm_apply_eq, map_sum]
    exact Finset.sum_congr rfl fun p _ => (otherChainEquiv_single_ofMap (.const _ p) (n p)).symm
  constructor
  · rintro ⟨P, n, hP, rfl, hn⟩
    have hfin : {p | X p = 0}.Finite := P.finite_toSet.subset fun p hp => (hP p).1 hp
    have hPfin : hfin.toFinset = P := Finset.ext fun p => by simp [hP]
    refine ⟨hX, fun p _ => BoundarylessManifold.isInteriorPoint, hfin, ?_⟩
    rw [hsum, hPfin]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hf := Manifold.isLocalDiffeomorphAt_chart_symm (IsManifold.chart_mem_maximalAtlas
      (I := 𝓡 3) (n := ∞) p) (mem_chart_target (EuclideanSpace ℝ (Fin 3)) p)
    have hp' := (chartAt (EuclideanSpace ℝ (Fin 3)) p).left_inv (mem_chart_source _ p)
    rw [← hn p hp _ _ hf hp', hindex hfin hf, hp']
  · rintro ⟨-, -, hfin, hd⟩
    refine ⟨hfin.toFinset, Published2.VectorField.index (𝓡 3) X, by simp, ?_, ?_⟩
    · exact (otherChainEquiv M 0).symm.injective (hd.trans (hsum _ _).symm)
    · rintro _ - f x hf rfl
      exact hindex hfin hf

/-- **Euler chains.**  A field and a chain are admissible for a set in the proofs, with the chains
of indices there, exactly when the chain is an official Euler chain of the field outside the set. -/
theorem isAdmissibleField_iff {A : Set M} {η : singularChains M 1} :
    IsAdmissibleField A HasFieldIndices X η ↔
      Published2.VectorField.IsEulerChain (𝓡 3) A X ((otherChainEquiv M 1).symm η) := by
  have h1 : singularChainBoundary M 1 ((otherChainEquiv M 1).symm η) =
      (otherChainEquiv M 0).symm (singularBoundary M 0 η) := (otherChainEquiv_symm_boundary η).symm
  rw [Published2.VectorField.IsEulerChain, h1, otherChainEquiv_symm_mem_iff, IsAdmissibleField]
  refine ⟨fun ⟨hX, hA, hη, hi⟩ => ⟨hA, hη, (hasFieldIndices_iff hX).1 hi⟩,
    fun ⟨hA, hη, hi⟩ => ⟨hi.1, hA, hη, (hasFieldIndices_iff hi.1).2 hi⟩⟩

end Published2.Links.VectorField
