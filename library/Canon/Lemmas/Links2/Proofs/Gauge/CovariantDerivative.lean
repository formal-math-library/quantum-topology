import Canon.Gauge.TwistedCohomology
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.CoordinateFrame

/-!
# The covariant exterior derivative in coordinates

The proofs on the Kapustin–Witten equations write the covariant exterior derivative of a one-form on
`ℝ⁴` in coordinates, `D_μ Φ_ν - D_ν Φ_μ`. These are the components of the official covariant
exterior derivative.

## Main statement

* `Published2.Links.Gauge.coordDiff_eq`
-/

open scoped Manifold Topology
open KapustinWitten KapustinWitten.StatementNotions

namespace Published2.Links.Gauge

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- Let `B` be a connection and `η` a one-form on `ℝ⁴` that is differentiable at `z`, let `A z μ` be
the components of `B` at `z` and `Φ w μ` those of `η` at the points `w` near `z`. Then the covariant
exterior derivative of `Φ` in coordinates, in the sense of the proofs, consists of the components at
`z` of the official covariant exterior derivative of `η`. -/
theorem coordDiff_eq (B : _root_.Gauge.Connection 𝓘(ℝ, Coord) Coord G)
    (η : Coord → Coord [⋀^Fin 1]→L[ℝ] 𝔸) {A Φ : Coord → Fin 4 → 𝔸} {z : Coord}
    (hη : DifferentiableAt ℝ η z) (hA : ∀ μ, A z μ = B.toFun z ![Pi.single μ 1])
    (hΦ : ∀ᶠ w in 𝓝 z, ∀ μ, Φ w μ = η w ![Pi.single μ 1]) (μ ν : Fin 4) :
    coordDiff A Φ μ ν z = B.covariantExtDeriv η z ![Pi.single μ 1, Pi.single ν 1] := by
  have hd : ∀ κ l, frameDeriv coordFrame κ (fun w => Φ w l) z =
      fderiv ℝ (fun w => η w ![Pi.single l 1]) z (Pi.single κ 1) := fun κ l => by
    rw [frameDeriv_coordFrame, Filter.EventuallyEq.fderiv_eq (hΦ.mono fun w hw => hw l)]
  have hw := Manifold.wedgeOne_apply_one (I := 𝓘(ℝ, Coord)) (_root_.Gauge.commutator 𝔸) B.toFun η z
    (Pi.single μ 1) (Pi.single ν 1)
  refine Eq.trans ?_ (congrArg₂ (· + ·)
    (Manifold.extDeriv_oneForm_apply hη (Pi.single μ 1) (Pi.single ν 1)) hw).symm
  simp only [coordDiff, covDeriv, hd, hA, hΦ.self_of_nhds]
  exact add_sub_add_comm _ _ _ _

end Published2.Links.Gauge
