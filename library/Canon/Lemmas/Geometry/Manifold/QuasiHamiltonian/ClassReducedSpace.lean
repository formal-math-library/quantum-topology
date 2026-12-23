/-
The reduced space at a conjugacy class.
-/
import Canon.Geometry.Manifold.QuasiHamiltonian.Constructions
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.ClassPreimage

/-!
# Reduction at a conjugacy class

For an equivariant continuous map to a compact group, reduction at a conjugacy class by the whole
group and reduction at a member of the class by its centraliser give the same space.

## Main results

* `LieGroup.exists_homeomorph_classReducedSpace`: the homeomorphism.
-/

namespace LieGroup

/-- **The reduced space at a conjugacy class is the reduced space at a member**: the inclusion of
the level set `Φ⁻¹(μ)` in the preimage of the class of `μ` is a homeomorphism of the quotients by
the centraliser of `μ` and by the whole group. -/
theorem exists_homeomorph_classReducedSpace {G M : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [TopologicalSpace M] [MulAction G M]
    [ContinuousSMul G M] {Φ : M → G} (hΦ : Continuous Φ)
    (heq : ∀ (g : G) (x : M), Φ (g • x) = g * Φ x * g⁻¹) (μ : G) :
    ∃ e : reducedSpace Φ μ ≃ₜ classReducedSpace Φ μ, ∀ z : {x : M // Φ x = μ},
      e (Quotient.mk _ z) = Quotient.mk _ ⟨z.1, z.2.symm ▸ IsConj.refl μ⟩ :=
  exists_homeomorph_classPreimage hΦ heq μ

end LieGroup
