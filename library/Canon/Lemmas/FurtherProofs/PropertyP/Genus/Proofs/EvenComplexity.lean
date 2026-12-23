/-
The complexity of a surface neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SurfaceNeck
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.LoopClasses
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.PairingCurve
import Canon.Lemmas.Surface.EulerType

/-!
# Complexities are even and not negative

The surface of a neck is orientable, and it is not a sphere.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.exists_complexity_eq`
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace FurtherProofs.PropertyP

/-- **The complexity of a neck is even and not negative**: its surface is not a sphere. -/
theorem SurfaceNeck.exists_complexity_eq (K : SurfaceNeck) : ∃ k : ℕ, K.complexity = 2 * k := by
  obtain ⟨o, u, m, hu, hu1, hm, h⟩ := K.exists_odd
  obtain ⟨n, hS⟩ := exists_isOfType o
  have := hS.pathConnectedSpace
  obtain ⟨c, k, hc, hk, hd⟩ := exists_hasDegree_of_circlePairing_ne_zero o isOpen_univ
    isPreconnected_univ isClosed_univ subset_rfl hu hu1 K.contMDiff_right K.norm_right
    (fun s hs => (hs (mem_univ s)).elim) (f := u) (by
      rw [h]
      rintro h0
      obtain rfl : m = 0 := mod_cast h0
      exact absurd hm (by decide))
  have hn : n ≠ 0 := by
    rintro rfl
    obtain ⟨E⟩ := nonempty_fundamentalGroup_mulEquiv hS (c 0)
    obtain ⟨a, ha⟩ := exists_loopDegree_eq (c 0) hc.continuous hc.periodic
    have h1 := ha ⟨fun s => ⟨u s, mem_sphere_zero_iff_norm.2 (hu1 s)⟩,
      hu.continuous.subtype_mk _⟩ k hd
    obtain ⟨w, hw⟩ := PresentedGroup.mk_surjective _ (E a)
    rw [Subsingleton.elim w 1, map_one] at hw
    rw [E.injective (hw.symm.trans E.map_one.symm), map_one] at h1
    exact hk h1.symm
  refine ⟨n - 1, ?_⟩
  rw [complexity, show AlgebraicTopology.eulerCharacteristic K = _ from
    hS.eulerCharacteristic_eq_of_punctured]
  push_cast
  omega

end FurtherProofs.PropertyP
