/-
Preserving orientation at a fixed point does not depend on the coordinates.
-/
import Canon.Bridge.Proofs.Surface.RiemannSurfaceOrientable

/-!
# Conjugates by local homeomorphisms

A map that preserves orientation at a fixed point does so after a local change of coordinates.

## Main results

* `FurtherProofs.SmallFacts.isOrientationPreservingAt_conj`: the conjugate.
-/

open Canon Filter Set
open scoped Topology

namespace FurtherProofs.SmallFacts

/-- The conjugate of a map that preserves orientation at a fixed point by a local homeomorphism
preserves orientation. -/
theorem isOrientationPreservingAt_conj {n : ℕ}
    {τ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ τ.source) (hk : IsOrientationPreservingAt k v) (hkv : k v = v)
    (hc : ∀ᶠ w in 𝓝 v, ContinuousAt k w) (hne : ∀ᶠ w in 𝓝[≠] v, k w ≠ k v) :
    IsOrientationPreservingAt (τ ∘ k ∘ τ.symm) (τ v) := by
  have hs : τ.symm (τ v) = v := τ.left_inv hv
  have hcs : ContinuousAt τ.symm (τ v) := τ.symm.continuousAt (τ.map_source hv)
  obtain ⟨F, hF⟩ := exists_hasLocalClass τ.continuousOn τ.injOn (τ.open_source.mem_nhds hv)
  obtain ⟨G, hG⟩ := exists_hasLocalClass τ.symm.continuousOn τ.symm.injOn
    (τ.open_target.mem_nhds (τ.map_source hv))
  -- a map at `v` after the inverse coordinates, then the coordinates
  have key : ∀ j : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), j v = v →
      IsOrientationPreservingAt j v → (∀ᶠ w in 𝓝 v, ContinuousAt j w) →
      (∀ᶠ w in 𝓝[≠] v, j w ≠ j v) → HasLocalClass (τ ∘ j ∘ τ.symm) (τ v)
        (sphereClassComp F (sphereClassComp (sphereToPunctured n) G)) := fun j hj ho hjc hjn => by
    have hjs : (j ∘ τ.symm) (τ v) = v := (congrArg j hs).trans hj
    refine HasLocalClass.comp (by rwa [hjs]) (HasLocalClass.comp (hs.symm ▸ ho) hG hcs
      (hs.symm ▸ hjc) (hs.symm ▸ hjn)) ((hs.symm ▸ hjc.self_of_nhds : ContinuousAt j _).comp hcs)
      ?_ ?_
    · rw [hjs]
      filter_upwards [τ.open_source.mem_nhds hv] with w hw using τ.continuousAt hw
    · rw [hjs, eventually_nhdsWithin_iff]
      filter_upwards [τ.open_source.mem_nhds hv] with w hw hwv h using hwv (τ.injOn hw hv h)
  refine (key k hkv hk hc hne).of_homotopic ((key id rfl (isOrientationPreservingAt_id v)
    (.of_forall fun _ => continuousAt_id) eventually_mem_nhdsWithin).homotopic ?_)
  refine HasLocalClass.congr (isOrientationPreservingAt_id (τ v)) ?_
  filter_upwards [τ.open_target.mem_nhds (τ.map_source hv)] with w hw using (τ.right_inv hw).symm

end FurtherProofs.SmallFacts
