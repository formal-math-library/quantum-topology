/-
The quotient of hyperbolic space by a group of isometries acting freely and properly
discontinuously.
-/
import Canon.Hyperbolic.QuotientManifold
import Canon.Lemmas.Hyperbolic.HalfSpaceModelProper
import Canon.Lemmas.Hyperbolic.ManifoldStructure
import Canon.Lemmas.Topology.ProperlyDiscontinuous
import Canon.Lemmas.Geometry.GX.Developing
import Canon.Lemmas.Topology.IsometricCovering
import Mathlib.Topology.Covering.Quotient

/-!
# Quotients of hyperbolic space by groups acting freely and properly discontinuously

Let `Γ` be a group of isometries of the upper half-space `Uⁿ⁺¹` with its hyperbolic distance.
If `Γ` acts freely and every closed ball meets only finitely many of its translates, the
projection onto the quotient `N_Γ` is a covering map with `Γ` as its group of covering
transformations, the quotient is a Hausdorff space with a countable basis, and the local
inverses of the projection are the charts of a hyperbolic structure on `N_Γ`.

## Main definitions and results

* `Hyperbolic.QuotientManifold.isQuotientCoveringMap_mk`: the projection is a quotient covering
  map.
* `Hyperbolic.QuotientManifold.manifoldStructure`: the hyperbolic structure of `N_Γ`.
* `Hyperbolic.QuotientManifold.mem_atlas_manifoldStructure`: the local inverses of the
  projection are charts of it.
-/

open Metric Set Topology

noncomputable section

namespace Hyperbolic.QuotientManifold

variable {n : ℕ} {Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)}

/-- If the group `Γ` acts freely and every closed ball meets only finitely many of its
translates, the projection from hyperbolic space onto the quotient `N_Γ` is a covering map, the
quotient by the group `Γ` of its covering transformations. -/
theorem isQuotientCoveringMap_mk (hfree : ∀ γ ∈ Γ, ∀ x : HalfSpaceModel n, γ x = x → γ = 1)
    (hpd : ∀ (c : HalfSpaceModel n) (r : ℝ),
      {γ : HalfSpaceModel n ≃ᵢ HalfSpaceModel n |
        γ ∈ Γ ∧ (γ '' closedBall c r ∩ closedBall c r).Nonempty}.Finite) :
    IsQuotientCoveringMap (mk Γ) Γ := by
  have : IsIsometricSMul Γ (HalfSpaceModel n) := ⟨fun g => g.1.isometry⟩
  have hfin : ∀ (c : HalfSpaceModel n) (r : ℝ),
      {g : Γ | ((fun p => g • p) '' closedBall c r ∩ closedBall c r).Nonempty}.Finite :=
    fun c r => ((hpd c r).preimage Subtype.val_injective.injOn).subset fun g hg => ⟨g.2, hg⟩
  have : ProperlyDiscontinuousSMul Γ (HalfSpaceModel n) :=
    properlyDiscontinuousSMul_of_finite_closedBall hfin
  have : IsCancelSMul Γ (HalfSpaceModel n) :=
    isCancelSMul_iff_eq_one_of_smul_eq.2 fun g p h => Subtype.ext (hfree g g.2 p h)
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := Γ)
    (E := HalfSpaceModel n)

/-- The hyperbolic structure of the quotient `N_Γ` of hyperbolic space by a group `Γ` that acts
freely and properly discontinuously: its charts are the charts compatible with the local
inverses of the projection, and the quotient is a Hausdorff space with a countable basis. -/
def manifoldStructure (hfree : ∀ γ ∈ Γ, ∀ x : HalfSpaceModel n, γ x = x → γ = 1)
    (hpd : ∀ (c : HalfSpaceModel n) (r : ℝ),
      {γ : HalfSpaceModel n ≃ᵢ HalfSpaceModel n |
        γ ∈ Γ ∧ (γ '' closedBall c r ∩ closedBall c r).Nonempty}.Finite) :
    ManifoldStructure (n + 1) (QuotientManifold Γ) where
  toStructure := GX.Structure.ofDeveloping (isQuotientCoveringMap_mk hfree hpd)
    (Homeomorph.refl (HalfSpaceModel n)).isLocalHomeomorph Γ.subtype fun _ _ => rfl
  t2Space :=
    have : IsIsometricSMul Γ (HalfSpaceModel n) := ⟨fun g => g.1.isometry⟩
    (isQuotientCoveringMap_mk hfree hpd).t2Space_of_isIsometricSMul
  secondCountableTopology := (isQuotientCoveringMap_mk hfree hpd).secondCountableTopology

/-- A local inverse of the projection onto the quotient `N_Γ` is a chart of its hyperbolic
structure. -/
theorem mem_atlas_manifoldStructure (hfree : ∀ γ ∈ Γ, ∀ x : HalfSpaceModel n, γ x = x → γ = 1)
    (hpd : ∀ (c : HalfSpaceModel n) (r : ℝ),
      {γ : HalfSpaceModel n ≃ᵢ HalfSpaceModel n |
        γ ∈ Γ ∧ (γ '' closedBall c r ∩ closedBall c r).Nonempty}.Finite)
    {φ : OpenPartialHomeomorph (QuotientManifold Γ) (HalfSpaceModel n)}
    (hφ : ∀ y ∈ φ.source, mk Γ (φ y) = y) : φ ∈ (manifoldStructure hfree hpd).atlas := by
  refine GX.Structure.developingCharts_subset_atlas_ofDeveloping
    (isQuotientCoveringMap_mk hfree hpd) (Homeomorph.refl (HalfSpaceModel n)).isLocalHomeomorph
    Γ.subtype (fun _ _ => rfl)
    ⟨φ.symm, OpenPartialHomeomorph.refl _, fun x hx => ?_, fun _ _ => rfl, ?_⟩
  · have h := hφ (φ.symm x) (φ.map_target hx)
    rw [φ.right_inv hx] at h
    exact h.symm
  · rw [OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.trans_refl]

end Hyperbolic.QuotientManifold

end
