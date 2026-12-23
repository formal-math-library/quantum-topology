import Canon.Knot.Basic
import Canon.Lemmas.Knot.GaussLinking

/-!
# The Gauss linking integral of two components of a link in `ℝ³`

For a link `L` in `ℝ³ = EuclideanSpace ℝ (Fin 3)` and two of its components `i`, `j`, the real
number `Knot.linkingIntegral (L i) (L j)` is the Gauss linking integral of the two parametrized
circles (`4π` times their linking number when `i ≠ j`).  This file transports the facts on plain
curves to links:

* `FurtherProofs.DInvariant.Knot.Link.exists_int_linkingIntegral`: for `i ≠ j` the integral is an
  integer multiple of `4π`;
* `FurtherProofs.DInvariant.Knot.Link.linkingIntegral_symm`,
  `FurtherProofs.DInvariant.Knot.Link.linkingIntegral_reindex`,
  `FurtherProofs.DInvariant.Knot.Link.linkingIntegral_sublink`,
  `FurtherProofs.DInvariant.Knot.Link.linkingIntegral_reorient`,
  `FurtherProofs.DInvariant.Knot.Link.linkingIntegral_reverse`,
  `FurtherProofs.DInvariant.Knot.Link.linkingIntegral_mirror`: exchange of the two components,
  relabelling, sublinks, reversal of components, mirror image; -/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.Knot

open _root_.Knot

namespace Link

variable {n : ℕ}

/-! ### Isotopy invariance -/

/-! ### Integrality -/

/-- The Gauss linking integral of two distinct components of a link in `ℝ³` is an integer
multiple of `4π`. -/
theorem exists_int_linkingIntegral
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) {i j : Fin n}
    (hij : i ≠ j) : ∃ k : ℤ, linkingIntegral (L i) (L j) = 4 * Real.pi * k :=
  Knot.exists_int_linkingIntegral ((L.contDiff i).of_le ENat.LEInfty.out)
    ((L.contDiff j).of_le ENat.LEInfty.out) (L.periodic i) (L.periodic j)
    fun _ _ h => hij (L.injective h).1

/-! ### Exchange of the components, relabelling, sublinks -/

/-- The Gauss linking integral of two distinct components of a link in `ℝ³` does not depend on
their order. -/
theorem linkingIntegral_symm
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) {i j : Fin n}
    (hij : i ≠ j) : linkingIntegral (L i) (L j) = linkingIntegral (L j) (L i) :=
  Knot.linkingIntegral_symm ((L.contDiff i).of_le ENat.LEInfty.out)
    ((L.contDiff j).of_le ENat.LEInfty.out) fun _ _ h => hij (L.injective h).1

/-! ### Reversal of components -/

/-- Reversing the orientation of some components of a link in `ℝ³` multiplies the Gauss linking
integral of two components by `-1` for each of the two that is reversed. -/
theorem linkingIntegral_reorient
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (ε : Fin n → Bool)
    (i j : Fin n) :
    linkingIntegral (L.reorient ε i) (L.reorient ε j) =
      (bif ε i then -1 else 1) * (bif ε j then -1 else 1) * linkingIntegral (L i) (L j) :=
  linkingIntegral_comp_cond (L.periodic i) (L.periodic j) (ε i) (ε j)

end Link

end FurtherProofs.DInvariant.Knot

end
