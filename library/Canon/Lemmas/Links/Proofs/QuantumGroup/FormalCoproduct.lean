/-
The coproduct of the quantum group over power series in the square root of `h`.
-/
import Canon.Bridge.Proofs.QuantumGroup.Formal.Hopf
import Canon.Lemmas.Links.Proofs.QuantumGroup.CartanDatum

/-!
# The coproduct of the `h`-adic quantum group

The quantum group `U_√h` of a simple Lie algebra, over power series in `√h`, is constructed twice:
as the member `QuantumGroup.UhB k C (X / 2)` of a family of `h`-adic quantum groups and as the first
of the completed tensor powers `Canon.FormalQuantumGroup.RootPower`. The coproduct of the one takes
values in its completed tensor square, that of the other in the second of the completed tensor
powers. Isomorphisms of algebras that keep the generators carry one coproduct to the other.

## Main results

* `Published.Links.FormalCoproduct.exists_algEquiv_rootComul`: the two coproducts agree.
-/

open PowerSeries Canon.FormalQuantumGroup QuantumGroup Bridge.UhFormal
open Published.Links.CartanDatum

namespace Published.Links.FormalCoproduct

/-- **The coproduct of `U_√h`.** For a simple Cartan datum over a field of characteristic zero,
`Canon.FormalQuantumGroup.IsStandardData.rootComul` is the coproduct `QuantumGroup.UhB.comul` at the
parameter `X / 2`, where `X = √h`. There are isomorphisms of algebras over `k⟦X⟧`,

* `φ` from `U_√h` to the first completed power, which keeps the generators `E i`, `F i` and `H i`,
* `ψ` from the completed tensor square of `U_√h` to the second completed power, which takes `x ⊗ y`
  to the product of `φ x` in the first factor and `φ y` in the second one,

and `ψ` takes the coproduct of `x` to the coproduct of `φ x`. -/
theorem exists_algEquiv_rootComul {I k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
    {D : Canon.CartanDatum I} {d : I → kˣ} {w : List I} (h : IsStandardData D d w) :
    let C := cartanDatumEquiv.symm D
    let t := UhSqrt.parameter k
    ∃ (φ : UhB k C t ≃ₐ[k⟦X⟧] RootPower D.a d 1)
      (ψ : Hadic.completedTensor k (UhB k C t) (UhB k C t) ≃ₐ[k⟦X⟧] RootPower D.a d 2),
      (∀ i, φ (UhB.E k C t i) = rootLeg D.a d 0 (E D.a d i)) ∧
      (∀ i, φ (UhB.F k C t i) = rootLeg D.a d 0 (F D.a d i)) ∧
      (∀ i, φ (UhB.H k C t i) = rootLeg D.a d 0 (H D.a d i)) ∧
      (∀ x y, ψ (Hadic.tmul k x y) =
        rootPlace D.a d (singleLeg 0) (φ x) * rootPlace D.a d (singleLeg 1) (φ y)) ∧
      ∀ x, ψ (UhB.comul k C t x) = h.rootComul (φ x) := by
  obtain rfl : d = scaling k (cartanDatumEquiv.symm D) :=
    funext fun i => Units.ext (h.coe_scaling i)
  exact ⟨single k _, square k _, legHom_E 0, legHom_F 0, legHom_H 0,
    fun x y => (square_tmul x y).trans
      (congrArg₂ (· * ·) (placeLeg_single 0 x).symm (placeLeg_single 1 y).symm),
    square_comul (C := cartanDatumEquiv.symm D) h⟩

end Published.Links.FormalCoproduct
