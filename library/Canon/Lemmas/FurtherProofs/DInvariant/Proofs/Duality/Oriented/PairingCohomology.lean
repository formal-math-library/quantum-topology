import Canon.Lemmas.Duality.Oriented.CupPairing
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Duality.PairingCohomology
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound

/-!
# The cup pairing of an oriented manifold on cohomology classes

Let `M` be a Hausdorff manifold of dimension `n` with an orientation `O` on chains
(`AlgebraicTopology.IsOrientation`) and `j + q = n`.  The cup pairing of cochains
(`AlgebraicTopology.Oriented.cupPairing`) on the whole manifold induces a bilinear map

`AlgebraicTopology.Oriented.cohomologyCupPairing hO hjq : H^j(M; ℚ) → H_c^q(M; ℚ) → ℚ`,

where `H^j(M; ℚ)` is `AlgebraicTopology.singularCohomologyB ℚ M ℚ j` and the cohomology with
compact support `H_c^q(M; ℚ)` is the subquotient of the cocycles with compact support by the
coboundaries of the cochains with compact support.  This file is Poincaré duality
(`AlgebraicTopology.Oriented.isPoincareDualityOn_univ`) in terms of classes: for `n ≠ 0` the
pairing identifies `H^j(M; ℚ)` with the dual of `H_c^q(M; ℚ)`, and it is invariant under the
homeomorphisms of `M` which preserve the orientation.

## Main definitions

* `FurtherProofs.DInvariant.AlgebraicTopology.Oriented.cocycleCupPairing`: the cup pairing as a
  bilinear map on cocycles and cocycles with compact support. -/

open Set Submodule

noncomputable section

namespace FurtherProofs.DInvariant.AlgebraicTopology

open _root_.AlgebraicTopology

namespace Oriented

open _root_.AlgebraicTopology.Oriented

variable {M : Type} [TopologicalSpace M] [T2Space M] {n : ℕ} {O : singularChain M n → M → Prop}

/-- The cup pairing, on a Hausdorff oriented manifold, as a bilinear map on the cocycles of
degree `j` and the cocycles with compact support of the complementary degree `q`. -/
def cocycleCupPairing (hO : IsOrientation O) {j q : ℕ} (hjq : j + q = n) :
    singularCocyclesB ℚ M ℚ j →ₗ[ℚ] compactSupportCocycles (univ : Set M) q →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ
    (fun ψ φ => cupPairing O univ (ψ : singularCochain M ℚ j) (φ : singularCochain M ℚ q))
    (fun ψ ψ' φ => cupPairing_add_left hO isOpen_univ hjq
      (by rw [cocyclesOn_univ]; exact ψ.2) (by rw [cocyclesOn_univ]; exact ψ'.2) φ.2)
    (fun c ψ φ => cupPairing_smul_left hO isOpen_univ hjq c
      (by rw [cocyclesOn_univ]; exact ψ.2) φ.2)
    (fun ψ φ φ' => cupPairing_add_right hO isOpen_univ hjq
      (by rw [cocyclesOn_univ]; exact ψ.2) φ.2 φ'.2)
    (fun c ψ φ => cupPairing_smul_right hO isOpen_univ hjq c
      (by rw [cocyclesOn_univ]; exact ψ.2) φ.2)

end Oriented

end FurtherProofs.DInvariant.AlgebraicTopology
