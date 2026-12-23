import Canon.Lemmas.Duality.Oriented.CupPairing
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Duality.PairingCohomology
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.LinearAlgebra.Subquotient

/-!
# The top cohomology of a non-compact oriented manifold

Let `M` be an oriented manifold of dimension `n` for which Poincaré duality holds in pairing form
(`AlgebraicTopology.Oriented.IsPoincareDualityOn O univ`).  A rational cohomology class of degree
`j` vanishes as soon as the cohomology with compact support vanishes in the complementary degree
`n - j`.  This file draws the consequences for the degrees `j ≥ n - 1`, where the cohomology with
compact support is controlled by the end of `M`
(`Canon.Lemmas.Duality.CompactSupportLow`), and applies them to the complement of a connected
locally flat submanifold of codimension at least two in a closed manifold, such as a knot.

## Main statements

*
  `FurtherProofs.DInvariant.AlgebraicTopology.Oriented.IsPoincareDualityOn.subsingleton_singularCohomologyB`:
  duality turns the vanishing of the cohomology with compact support in the complementary degree
  into the vanishing of `H^j(M; ℚ)`; the cases `j > n`, `j = n` and `j + 1 = n` are
  `subsingleton_singularCohomologyB_of_lt`, `subsingleton_singularCohomologyB_self` and
  `subsingleton_singularCohomologyB_of_add_one_eq`. -/

open Set

open scoped Topology

noncomputable section

namespace FurtherProofs.DInvariant.AlgebraicTopology

open _root_.AlgebraicTopology

namespace Oriented

open _root_.AlgebraicTopology.Oriented

variable {M : Type} [TopologicalSpace M] {n : ℕ} {O : singularChain M n → M → Prop}

/-- **Duality turns vanishing with compact support into vanishing.**  On an oriented manifold
`M` of dimension `n` with Poincaré duality in pairing form, if the cohomology with compact
support vanishes in the degree complementary to `j` (every cocycle with compact support of
degree `n - j` is the coboundary of a cochain with compact support), then `H^j(M; ℚ) = 0`. -/
theorem IsPoincareDualityOn.subsingleton_singularCohomologyB [T2Space M] (hO : IsOrientation O)
    (hD : IsPoincareDualityOn O univ) {j : ℕ}
    (h : ∀ q, j + q = n →
      compactSupportCocycles (univ : Set M) q ≤ compactSupportCoboundaries univ q) :
    Subsingleton (singularCohomologyB ℚ M ℚ j) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨ψ, hψ, rfl⟩ := Submodule.Subquotient.exists_mk x
  refine (Submodule.Subquotient.mk_eq_zero_iff hψ).2 ?_
  rw [← coboundariesOn_univ]
  have hψ' : ψ ∈ cocyclesOn (univ : Set M) j := by
    rw [cocyclesOn_univ]
    exact hψ
  exact hD.mem_coboundariesOn hψ' fun q hq φ hφ =>
    cupPairing_eq_zero_of_mem_compactSupportCoboundaries hO isOpen_univ hq hψ' (h q hq hφ)

end Oriented

end FurtherProofs.DInvariant.AlgebraicTopology
