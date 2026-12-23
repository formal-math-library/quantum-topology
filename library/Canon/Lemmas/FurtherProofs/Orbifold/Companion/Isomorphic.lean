/-
Isomorphisms of bundles over an orbifold which are gauge transformations near a closed set.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Basic

/-!
# Isomorphisms of related bundles

Bundles which are the same near a closed set may be isomorphic by a gauge transformation there.  In
general a bundle which is locally isomorphic to another one is glued from parts of it, up to signs
of the gluing functions.  If there are no signs, it is a twist of the other one.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.AreIsomorphicAlong F C F' F''`: the bundles `F'` and
  `F''` are isomorphic by a gauge transformation of `F` near `C`.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTwist F' F s u`: the bundle `F'` is a twist of `F`.
-/

open scoped Manifold Quaternion Topology
open Set Filter
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T T' T'' : MetricFrame I M 4}

/-- The bundles `F'` and `F''` are isomorphic, and near `C`, where both are `F`, the isomorphism is
a gauge transformation of `F`. -/
def AreIsomorphicAlong (F : QuaternionBundle T) (C : Set M) (F' : QuaternionBundle T')
    (F'' : QuaternionBundle T'') : Prop :=
  ∃ (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (b : M → FormSpace) (g : M → ℍ[ℝ]),
    F'.IsBundleMap F'' (.refl M) U (fun _ => 1) b ∧
      ∀ᶠ x in 𝓝ˢ C, (F.IsSmoothAt g x ∧ ‖g x‖ = 1) ∧ ∀ q, U x q = (g x)⁻¹ * q * g x

/-- Over the open sets `s i` the bundle `F'` is isomorphic to `F` by conjugation with the functions
`u i`, whose ratios are smooth sections of `F`. -/
structure IsTwist (F' : QuaternionBundle T') (F : QuaternionBundle T) {ι : Type*} (s : ι → Set M)
    (u : ι → M → ℍ[ℝ]) : Prop where
  isOpen (i : ι) : IsOpen (s i)
  exists_mem (x : M) : ∃ i, x ∈ s i
  norm_eq (i : ι) (x : M) : ‖u i x‖ = 1
  isSmoothAt {i j : ι} {x : M} : x ∈ s i → x ∈ s j → F.IsSmoothAt (fun y => u i y * (u j y)⁻¹) x
  exists_isBundleMap (i : ι) : ∃ (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (b : M → FormSpace),
    (∀ x q, U x q = u i x * q * (u i x)⁻¹) ∧
      F'.IsBundleMap F (.ofSet (s i) (isOpen i)) U (fun _ => 1) b

end FurtherProofs.Orbifold.QuaternionBundle
