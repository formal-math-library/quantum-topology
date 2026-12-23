import Canon.Lemmas.Manifold3.DehnSurgery
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surgery.UnknotSolidTorus
import Canon.Lemmas.Surgery.SolidTorusLensSpace

/-!
# Surgery on the unknot along a twisted tube

The `k` times twisted tube `Knot.SphereTube.tube k` of the great circle of `S³` has the same
exterior and boundary torus as the standard tube, the same meridian `μ`, and the parallel
`λ + k μ`, where `λ` is the parallel of the standard tube. So the slope `p μ + q (λ + k μ)` of
coefficient `p/q` in the twisted tube is the slope of coefficient `(p + k q)/q` in the standard
tube: the surgery coefficient depends on the tube in which it is measured.

* `FurtherProofs.DInvariant.Surgery.Unknot.isDehnSurgery_tube_iff_isDehnFilling`: the surgeries
  with coefficient `p/q` in the `k` times twisted tube are the Dehn fillings of the solid torus
  along the curve `u ↦ (uᵠ, u^(p + k q))`.
*
  `FurtherProofs.DInvariant.Surgery.Unknot.nonempty_fundamentalGroup_mulEquiv_of_isDehnSurgery_tube`:
  the fundamental group of the result is cyclic of order `|p + k q|`. -/

open Metric

namespace FurtherProofs.DInvariant.Surgery.Unknot

open _root_.Surgery.Unknot

variable {W : Type*} [TopologicalSpace W]

/-- The spaces obtained from the 3-sphere by Dehn surgery on the great circle with coefficient
`p/q`, measured in the `k` times twisted tube, are the Dehn fillings of the solid torus `D² × S¹`
along the curve `u ↦ (uᵠ, u^(p + k q))` of its boundary torus. -/
theorem isDehnSurgery_tube_iff_isDehnFilling (k p q : ℤ) :
    Manifold3.IsDehnSurgery (Knot.SphereTube.tube k) (fun _ => p) (fun _ => q) W ↔
      Manifold3.IsDehnFilling (closedBall (0 : ℂ) 1 × Circle)
        (fun _ : Fin 1 => {x | ‖(x.1 : ℂ)‖ = 1})
        (fun _ u => (⟨((u ^ q : Circle) : ℂ),
          mem_closedBall_zero_iff.2 (u ^ q).norm_coe.le⟩, u ^ (p + k * q))) W := by
  rw [Manifold3.isDehnSurgery_iff]
  exact isDehnFilling_exterior_tube_iff k p q _ (fun _ _ => rfl) W

/-- The fundamental group of a space obtained from the 3-sphere by the surgery on the great
circle with coefficient `p/q`, measured in the `k` times twisted tube, is cyclic of order
`|p + k q|`, infinite cyclic for `p + k q = 0`, at every base point. -/
theorem nonempty_fundamentalGroup_mulEquiv_of_isDehnSurgery_tube {k p q : ℤ}
    (h : Manifold3.IsDehnSurgery (Knot.SphereTube.tube k) (fun _ => p) (fun _ => q) W) (x : W) :
    Nonempty (FundamentalGroup W x ≃* Multiplicative (ZMod (p + k * q).natAbs)) :=
  (pathConnectedSpace_and_nonempty_fundamentalGroup_mulEquiv_of_isDehnFilling
    ((isDehnSurgery_tube_iff_isDehnFilling k p q).1 h)).2 x

end FurtherProofs.DInvariant.Surgery.Unknot
