/-
The circles of the handles of the surface over a triangle.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Handles
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.SimplexInterior

/-!
# The circles of handles

Let a map to a triangulated four-manifold have handles over a triangle.  Their circles lie over the
open triangle.

## Main results

* `HandleCalculus.Gompf.IsHandle.carrier_eq`
-/

open Set Function Filter Topology
open HandleCalculus.Wall (ClosedFour)
open EulerVect (carrier mem_simplex_iff_carrier_subset)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {M N : ClosedFour} {T : TriangulationB N.carrier} {s : T.Simplex 2}

/-- The two circles of the torus are compact. -/
theorem isCompact_wedge : IsCompact wedge :=
  ((isClosed_singleton.preimage continuous_fst).union
    (isClosed_singleton.preimage continuous_snd)).isCompact

/-- The circles of a handle lie over the open triangle. -/
theorem IsHandle.carrier_eq {f : M.carrier → N.carrier} {e : HandleModel → M.carrier}
    (he : IsHandle f (T.simplex s.1) e) {p : Circle × Circle} (hp : p ∈ wedge) :
    carrier T (f (e (p, 0))) = s.1 := by
  obtain ⟨ψ, hψ, hψD, h⟩ := he.exists_tube
  obtain ⟨x, hx⟩ := (h p hp).self_of_nhds
  rw [hx]
  exact carrier_eq_of_injective (c := fun x => ψ (x, 0))
    (hψ.isLocalDiffeomorph.contMDiff.continuous.comp (.prodMk_left _))
    (hψ.injective.comp (Prod.mk_left_injective _)) (fun x => (hψD _).2 rfl) x

end HandleCalculus.Gompf
