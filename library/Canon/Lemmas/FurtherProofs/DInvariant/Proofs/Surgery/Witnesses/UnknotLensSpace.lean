import Canon.Lemmas.Manifold3.DehnSurgeryUnique
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surgery.Witnesses.UnknotSolidTorus
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.Surgery.SolidTorusLensSpace

/-!
# Surgery on the unknot and lens spaces

The unknot of `S³` is the great circle `x₂ = x₃ = 0` with its standard tube `Knot.SphereTube.tube
0`. Its exterior is a solid torus, and the surgery with coefficient `p/q` is the filling of this
solid torus along the curve `u ↦ (u ^ q, u ^ p)` of its boundary
(`FurtherProofs.DInvariant.Surgery.Unknot.isDehnSurgery_tube_zero_iff`). On the other hand the
lens space `L(p, q)` is the solid torus filled along `u ↦ (u ^ (-q), u ^ p)`
(`Surgery.Unknot.isDehnFilling_solidTorus_lensSpace`), and the fillings of the solid torus along
these curves are known (`Canon.Lemmas.Surgery.SolidTorusLensSpace`).

* `FurtherProofs.DInvariant.Surgery.Unknot.isDehnSurgery_tube_zero_lensSpace_neg`,
  `FurtherProofs.DInvariant.Surgery.Unknot.isDehnSurgery_tube_zero_lensSpace`: for `p ≥ 1` and `q`
  coprime to `p`, the surgery on the unknot with coefficient `p/q` gives `L(p, -q)`, which is
  homeomorphic to `L(p, q)`.
* `FurtherProofs.DInvariant.Surgery.Unknot.isDehnSurgery_tube_zero_lensSpace_iff`: the spaces
  obtained by this surgery are exactly the spaces homeomorphic to `L(p, q)`. -/

universe u

open Metric Real

namespace FurtherProofs.DInvariant.Surgery.Unknot

open _root_.Surgery.Unknot

/-- The surgery on the 3-sphere along the standard tube of the great circle with coefficient
`p/q`, for `p ≥ 1` and `q` coprime to `p`, gives the lens space `L(p, -q)`. -/
theorem isDehnSurgery_tube_zero_lensSpace_neg (p : ℕ) (hp : 0 < p) (q : ℤ)
    (hpq : IsCoprime (p : ℤ) q) :
    Manifold3.IsDehnSurgery (Knot.SphereTube.tube 0) (fun _ => (p : ℤ)) (fun _ => q)
      (Manifold3.LensSpace p (-q)) := by
  refine (isDehnSurgery_tube_zero_iff (p : ℤ) q _).2 ?_
  have h := isDehnFilling_solidTorus_lensSpace p hp (-q) hpq.neg_right
  simp only [neg_neg] at h
  exact h

/-- The surgery on the 3-sphere along the standard tube of the great circle with coefficient
`p/q`, for `p ≥ 1` and `q` coprime to `p`, gives the lens space `L(p, q)`: it gives `L(p, -q)`,
and the conjugation of the second coordinate is a homeomorphism of `L(p, -q)` onto `L(p, q)`. -/
theorem isDehnSurgery_tube_zero_lensSpace (p : ℕ) (hp : 0 < p) (q : ℤ)
    (hpq : IsCoprime (p : ℤ) q) :
    Manifold3.IsDehnSurgery (Knot.SphereTube.tube 0) (fun _ => (p : ℤ)) (fun _ => q)
      (Manifold3.LensSpace p q) := by
  obtain ⟨e, -⟩ := Manifold3.ComplexSphere.exists_homeomorph_of_modEq_neg
    (f := Manifold3.LensSpace.mk p (-q)) (g := Manifold3.LensSpace.mk p q)
    isQuotientMap_quotient_mk' isQuotientMap_quotient_mk' (Circle.exp_two_pi_div_pow_self p)
    (fun _ _ => Quotient.eq (r := Manifold3.lensSetoid p (-q)))
    (fun _ _ => Quotient.eq (r := Manifold3.lensSetoid p q)) (by rw [neg_neg])
  exact (isDehnSurgery_tube_zero_lensSpace_neg p hp q hpq).of_homeomorph e

variable {W : Type u} [TopologicalSpace W]

/-- The spaces obtained from the 3-sphere by the surgery along the standard tube of the great
circle with coefficient `p/q`, for `p ≥ 1` and `q` coprime to `p`, are the spaces homeomorphic
to the lens space `L(p, q)`. -/
theorem isDehnSurgery_tube_zero_lensSpace_iff (p : ℕ) (hp : 0 < p) (q : ℤ)
    (hpq : IsCoprime (p : ℤ) q) :
    Manifold3.IsDehnSurgery (Knot.SphereTube.tube 0) (fun _ => (p : ℤ)) (fun _ => q) W ↔
      Nonempty (Manifold3.LensSpace p q ≃ₜ W) :=
  ⟨fun h => (isDehnSurgery_tube_zero_lensSpace p hp q hpq).nonempty_homeomorph h,
    fun ⟨e⟩ => (isDehnSurgery_tube_zero_lensSpace p hp q hpq).of_homeomorph e⟩

/-- A space obtained from the 3-sphere by the surgery along the standard tube of the great circle
with coefficient `p/q` is path connected, and its fundamental group is cyclic of order `|p|`,
infinite cyclic for `p = 0`, at every base point. -/
theorem pathConnectedSpace_and_nonempty_fundamentalGroup_mulEquiv {p q : ℤ}
    (h : Manifold3.IsDehnSurgery (Knot.SphereTube.tube 0) (fun _ => p) (fun _ => q) W) :
    PathConnectedSpace W ∧
      ∀ x : W, Nonempty (FundamentalGroup W x ≃* Multiplicative (ZMod p.natAbs)) :=
  pathConnectedSpace_and_nonempty_fundamentalGroup_mulEquiv_of_isDehnFilling
    ((isDehnSurgery_tube_zero_iff p q W).1 h)

/-- The first integral homology group of a space obtained from the 3-sphere by the surgery along
the standard tube of the great circle with coefficient `p/q` is cyclic of order `|p|`, infinite
cyclic for `p = 0`. The homology is the singular homology of Mathlib with coefficients in a
module `B₀` isomorphic to `ℤ`. -/
theorem nonempty_homologyOne_linearEquiv_of_isDehnSurgery {p q : ℤ}
    (h : Manifold3.IsDehnSurgery (Knot.SphereTube.tube 0) (fun _ => p) (fun _ => q) W)
    {B₀ : ModuleCat.{u} ℤ} (ψ : B₀ ≃ₗ[ℤ] ℤ) :
    Nonempty ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj B₀).obj
      (TopCat.of W)) ≃ₗ[ℤ] ZMod p.natAbs) := by
  obtain ⟨hW, hπ⟩ := pathConnectedSpace_and_nonempty_fundamentalGroup_mulEquiv h
  obtain ⟨x⟩ : Nonempty W := inferInstance
  obtain ⟨e⟩ := hπ x
  exact ⟨(Hurewicz.homologyOneEquivOfMulEquiv ψ x e).trans (TensorProduct.lid ℤ (ZMod p.natAbs))⟩

end FurtherProofs.DInvariant.Surgery.Unknot
