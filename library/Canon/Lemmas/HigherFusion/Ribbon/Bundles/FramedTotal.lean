import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Stratified
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.TangentLifts
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.TotalIsomorphisms

/-!
# The total space of a constructible bundle of solidly framed manifolds

The constructible bundles of solidly framed manifolds with walls have the total spaces of the
bundles without their framings.

## Main results

* `HigherFusion.ConstructibleBundle.eq_of_isProperMap`: the topology.
* `HigherFusion.ConstructibleBundle.isWeaklyConstructible_projection`: the projection.
* `HigherFusion.ConstructibleBundle.Chain.laws_iff_exists_homeomorph`: the isomorphisms.
-/

open Topology

noncomputable section

namespace HigherFusion.ConstructibleBundle

open ParameterSpace (cube)
open Region (face lower)

variable {P : ParameterSpace} {n q : ℕ}

/-- There is only one topology of the total space for which the unzips map properly to it. -/
theorem eq_of_isProperMap {X : ConstructibleBundle P n} {τ : TopologicalSpace X.shape.TotalSpace}
    (h : ∀ j, @IsProperMap (X.shape.unzip j).space X.shape.TotalSpace _ τ WalledBundle.toTotal) :
    τ = WalledBundle.instTopologicalSpaceTotalSpace :=
  WalledBundle.eq_of_isProperMap h

/-- The projection of the total space to the simplex is a fibre bundle over every stratum. -/
theorem isWeaklyConstructible_projection [FiniteDimensional ℝ P.Vec] (X : ConstructibleBundle P n) :
    X.shape.projection.IsWeaklyConstructible :=
  X.shape.isWeaklyConstructible_projection

/-- The isomorphisms of solidly framed bundles are homeomorphisms of their total spaces over the
parameters and the simplex that lift to framed maps of the unzips. -/
theorem Chain.laws_iff_exists_homeomorph {bundle : Fin (q + 1) → ConstructibleBundle P n}
    {iso : ∀ (a b : Fin (q + 1)) (j : Fin (n + 1)),
      (P.prod (cube j)).Points ((bundle a).unzip j).dim → Fin ((bundle b).unzip j).dim → ℝ}
    {isoFrame : ∀ (a _ : Fin (q + 1)) (j : Fin (n + 1)),
      (P.prod (cube j)).Points ((bundle a).unzip j).dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ}
    (hf : ∀ (a b : Fin (q + 1)) (j : Fin (n + 1)), ((bundle a).unzip j).IsFramedMap
      ((bundle b).unzip j) id (overCube P j) (iso a b j) (isoFrame a b j)) :
    ((∀ a j, ∀ w ∈ ((bundle a).unzip j).space, iso a a j w = w.1) ∧
      (∀ a b c j, ∀ w ∈ ((bundle a).unzip j).space, iso b c j (iso a b j w, w.2) = iso a c j w) ∧
        ∀ a b (i j : Fin (n + 1)) (h : i ≤ j), ∀ w ∈ ((bundle a).unzip j).space, w.2.2 ∈ face i j →
          (bundle b).link i j h (iso a b j w, w.2) =
            iso a b i ((bundle a).link i j h w, w.2.1, lower h w.2.2)) ↔
      ∃ φ : ∀ a b, (bundle a).shape.TotalSpace ≃ₜ (bundle b).shape.TotalSpace,
        (∀ a z, φ a a z = z) ∧ (∀ a b c z, φ b c (φ a b z) = φ a c z) ∧
          ∀ a b z, φ a b z = WalledBundle.totalMap (fun j => ((hf a b j).isLinkMap
            ((bundle a).isManifold j) ((bundle b).isManifold j)).toIsSmoothMap) z ∧
              WalledBundle.base (φ a b z) = WalledBundle.base z :=
  WalledBundle.Chain.laws_iff_exists_homeomorph (bundle := fun a => (bundle a).shape) _

end HigherFusion.ConstructibleBundle

end
