/-
Integral singular chains: the two descriptions of relative cycles and relative boundaries.
-/
import Canon.AlgebraicTopology.SingularChain
import Canon.Published2.SingularHomology.RelativeCycles
import Canon.Lemmas.Manifold.SphereFundamentalCycleUnique

/-!
# Relative cycles with integer coefficients

With integer coefficients the chains of a subspace, the relative cycles and the relative
boundaries of `Canon.Published2.SingularHomology.RelativeCycles` are those of the finitely
supported integer functions on singular simplices used in the rest of the library.

## Main results

* `Published2.SingularHomology.mem_relativeCycles_int`: the relative cycles.
* `Published2.SingularHomology.mem_relativeBoundaries_int`: the relative boundaries are the chains
  homologous to zero relative to the subspace.
* `Published2.SingularHomology.sub_mem_relativeBoundaries_int`: two chains are homologous relative
  to the subspace when they differ by a relative boundary.
-/

universe u

noncomputable section

namespace Published2.SingularHomology

open CategoryTheory Simplicial Opposite AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]

/-- The boundary of integral singular chains is the differential of the singular complex. -/
theorem d_int (n : ℕ) :
    (((TopCat.singularChainComplexOver ℤ).obj (TopCat.of X)).d (n + 1) n).hom =
      singularChainBoundary X (n + 1) := by
  have h : ((TopCat.singularChainComplexOver ℤ).obj (TopCat.of X)).d (n + 1) n =
      AlternatingFaceMapComplex.objD
        (TopCat.toSSet.obj (TopCat.of X) ⋙ TopCat.freeModuleFunctor ℤ) n :=
    ChainComplex.of_d
      (fun n => (TopCat.toSSet.obj (TopCat.of X) ⋙ TopCat.freeModuleFunctor ℤ) _⦋n⦌)
      (AlternatingFaceMapComplex.objD
        (TopCat.toSSet.obj (TopCat.of X) ⋙ TopCat.freeModuleFunctor ℤ)) n
  exact (congrArg ModuleCat.Hom.hom h).trans (ModuleCat.hom_sum _ _)

/-- The integral chains of a subspace. -/
theorem subspaceChains_int (A : Set X) (n : ℕ) :
    subspaceChains ℤ A n = singularChainsIn X A n :=
  rfl

/-- An integral chain is a relative cycle when its boundary is a chain of the subspace. -/
theorem mem_relativeCycles_int {A : Set X} {n : ℕ} {z : singularChain X n} :
    z ∈ relativeCycles ℤ A n ↔ singularChainBoundary X n z ∈ singularChainsIn X A (n - 1) := by
  cases n with
  | zero =>
    refine iff_of_true ?_ (Submodule.zero_mem _)
    have h : ((TopCat.singularChainComplexOver ℤ).obj (TopCat.of X)).d 0 0 = 0 :=
      HomologicalComplex.shape _ _ _ (by simp)
    exact (congrArg (fun f => f.hom z ∈ subspaceChains ℤ A 0) h).mpr (Submodule.zero_mem _)
  | succ n => exact iff_of_eq (congrArg (fun f => f z ∈ singularChainsIn X A n) (d_int n))

/-- The integral relative boundaries. -/
theorem relativeBoundaries_int (A : Set X) (n : ℕ) :
    (relativeBoundaries ℤ A n : Submodule ℤ (singularChain X n)) =
      LinearMap.range (singularChainBoundary X (n + 1)) ⊔ singularChainsIn X A n :=
  congrArg (fun f : singularChain X (n + 1) →ₗ[ℤ] singularChain X n =>
    LinearMap.range f ⊔ singularChainsIn X A n) (d_int n)

/-- An integral chain is a relative boundary when it is homologous to zero relative to the
subspace. -/
theorem mem_relativeBoundaries_int {A : Set X} {n : ℕ} {z : singularChain X n} :
    z ∈ relativeBoundaries ℤ A n ↔ HomologousRel A z 0 := by
  have h : z ∈ relativeBoundaries ℤ A n ↔
      z ∈ LinearMap.range (singularChainBoundary X (n + 1)) ⊔ singularChainsIn X A n :=
    iff_of_eq (congrArg (z ∈ ·) (relativeBoundaries_int A n))
  rw [h, Submodule.mem_sup]
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, u, hu, rfl⟩
    exact ⟨-w, -u, Submodule.neg_mem _ hu, by rw [map_neg]; abel⟩
  · rintro ⟨w, u, hu, hw⟩
    exact ⟨_, ⟨-w, rfl⟩, -u, Submodule.neg_mem _ hu, by rw [map_neg, hw]; abel⟩

/-- Two integral chains are homologous relative to a subspace when they differ by a relative
boundary. -/
theorem sub_mem_relativeBoundaries_int {A : Set X} {n : ℕ} {z z' : singularChain X n} :
    z - z' ∈ relativeBoundaries ℤ A n ↔ HomologousRel A z z' := by
  rw [mem_relativeBoundaries_int]
  refine ⟨fun h => h.of_sub.symm, fun h => ?_⟩
  have h1 := h.add (HomologousRel.refl A (-z'))
  rwa [add_neg_cancel, ← sub_eq_add_neg] at h1

end Published2.SingularHomology

end
