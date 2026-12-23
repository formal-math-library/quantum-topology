/-
Poincaré duality, in pairing form, on the open subsets of an oriented manifold.
-/
import Canon.Lemmas.Duality.OpenInduction
import Canon.Lemmas.Duality.Oriented.DualityDirected
import Canon.Lemmas.Duality.Oriented.MayerVietorisDuality
import Canon.Lemmas.FurtherProofs.RationalSurgery.Duality.Oriented.ConvexChartDuality

/-!
# Poincaré duality on the open subsets of an oriented manifold

Let `M` be a Hausdorff manifold of dimension `n ≠ 0` with an orientation `O` on chains
(`AlgebraicTopology.IsOrientation`).  Poincaré duality in pairing form
(`AlgebraicTopology.Oriented.IsPoincareDualityOn`) holds on every open subset of `M`, in
particular on `M` itself: the cup pairing identifies the rational cohomology with the dual of the
rational cohomology with compact support of the complementary degree (Hatcher, Theorem 3.35, for
rational coefficients and in the form of a pairing).

The proof is the induction over the open sets of a manifold
(`IsOpen.induction_of_charts`): duality holds on the empty set and on the open subsets of
chart domains with convex image (`AlgebraicTopology.Oriented.isPoincareDualityOn_of_convex_chart`),
it passes to unions of two open sets (`AlgebraicTopology.Oriented.IsPoincareDualityOn.union`) and
to directed unions (`AlgebraicTopology.Oriented.IsPoincareDualityOn.sUnion`).

## Main results

* `AlgebraicTopology.Oriented.isPoincareDualityOn_of_isOpen`: duality on an open subset.
* `AlgebraicTopology.Oriented.isPoincareDualityOn_univ`: duality on the manifold.
-/

open Set

noncomputable section

namespace FurtherProofs.RationalSurgery.AlgebraicTopology

open _root_.AlgebraicTopology

namespace Oriented

open _root_.AlgebraicTopology.Oriented

/-- A cochain with compact support in the empty set is zero. -/
theorem eq_zero_of_mem_compactSupportCochains_empty {M : Type} [TopologicalSpace M] {q : ℕ}
    {φ : singularCochain M ℚ q}
    (hφ : φ ∈ compactSupportCochains (∅ : Set M) q) : φ = 0 := by
  obtain ⟨K, -, hK, hφK⟩ := hφ
  rw [subset_empty_iff.1 hK, compl_empty] at hφK
  exact isVanishingOn_univ_iff.1 hφK

variable {M : Type} [TopologicalSpace M] [T2Space M] {n : ℕ} {O : singularChain M n → M → Prop}

/-- Poincaré duality in pairing form holds on the empty set: both cohomologies vanish. -/
theorem isPoincareDualityOn_empty (hO : IsOrientation O) :
    IsPoincareDualityOn O (∅ : Set M) where
  mem_coboundariesOn {j} ψ _ _ := by
    cases j with
    | zero => exact mem_coboundariesOn_zero.2 (isVanishingOn_empty ψ)
    | succ i => exact mem_coboundariesOn_succ.2 ⟨0, isVanishingOn_empty _⟩
  exists_cupPairing_eq {j q} hjq l _ := by
    refine ⟨0, Submodule.zero_mem _, fun φ hφ => ?_⟩
    rw [cupPairing_eq_zero_of_mem_coboundariesOn hO isOpen_empty hjq (Submodule.zero_mem _) hφ,
      eq_zero_of_mem_compactSupportCochains_empty hφ.1, map_zero]
  compactSupportCocycles_le q _ φ hφ := by
    rw [eq_zero_of_mem_compactSupportCochains_empty hφ.1]
    exact Submodule.zero_mem _

/-- **Poincaré duality on an open subset of an oriented manifold.**  Let `M` be a Hausdorff
manifold of dimension `n ≠ 0` with an orientation `O`.  On every open subset `U` of `M`, the cup
pairing identifies the rational cohomology of `U` with the dual of the rational cohomology with
compact support of `U` in the complementary degree, and the cohomology with compact support
vanishes above the dimension. -/
theorem isPoincareDualityOn_of_isOpen (hO : IsOrientation O) (hn : n ≠ 0) {U : Set M}
    (hU : IsOpen U) : IsPoincareDualityOn O U :=
  IsOpen.induction_of_charts (𝒜 := univ) (P := IsPoincareDualityOn O)
    (fun x => (hO x).imp fun _ he => ⟨mem_univ _, he.1⟩) (isPoincareDualityOn_empty hO)
    (fun _ _ _ hU hUe hUc => isPoincareDualityOn_of_convex_chart hO hn hU hUe hUc)
    (fun _ _ hU hV dU dV dI => dU.union hO hU hV dV dI)
    (fun _ hne hdir hopen h => IsPoincareDualityOn.sUnion hO hne hdir hopen h) hU

/-- **Poincaré duality on an oriented manifold**, in pairing form: for a Hausdorff manifold `M`
of dimension `n ≠ 0` with an orientation `O`, not necessarily compact, the cup pairing identifies
the rational cohomology of `M` with the dual of the rational cohomology with compact support in
the complementary degree. -/
theorem isPoincareDualityOn_univ (hO : IsOrientation O) (hn : n ≠ 0) :
    IsPoincareDualityOn O (univ : Set M) :=
  isPoincareDualityOn_of_isOpen hO hn isOpen_univ

end Oriented

end FurtherProofs.RationalSurgery.AlgebraicTopology
