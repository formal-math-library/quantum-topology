/-
The braid of a system of Puiseux roots, in the proofs.
-/
import Canon.Lemmas.Links2.Proofs.Braid.PlaneLoop
import Canon.Lemmas.Links2.Proofs.Puiseux.RootSystem
import Canon.Published2.Puiseux.Braid

/-!
# The braid of a system of Puiseux roots

The roots of a plane curve over a small circle are a loop of points of the plane, and the proofs
read its braid off from the crossings of a homotopic loop.  It is the official braid of the system,
the conjugacy class of a closed braid in the solid torus.

## Main result

* `Published2.Links.Puiseux.hasBraid_iff`
-/

open Filter Topology

namespace Published2.Links.Puiseux

/-- **The braid of a system of Puiseux roots.**  For all systems and braids, a system has a braid in
the sense of the proofs exactly when it has this braid in the official sense. -/
theorem hasBraid_iff {m : ℕ} (S : SkeinStructure.PlaneCurve.RootSystem m)
    (β : Braid.BraidGroup m) : (rootSystemEquiv m S).HasBraid β ↔ S.HasBraid β := by
  obtain ⟨δ, h⟩ := S.exists_isRadius
  refine eventually_congr ?_
  filter_upwards [Ioo_mem_nhdsGT h.pos] with r hr
  obtain ⟨B, hB, hY⟩ := (Braid.isPlaneLoop_iff (.refl _) _ _).1 (S.isPlaneLoop_loop h hr.1 hr.2)
  rw [Braid.hasPlaneBraid_iff_represents]
  change ClosedGeometricBraid.Represents (S.loop r) β ↔ _
  rw [← (funext hY : B.strand = S.loop r)]
  exact ⟨fun hβ => ⟨B, hB, rfl, hβ⟩, fun ⟨_, _, h1, h2⟩ => h1 ▸ h2⟩

end Published2.Links.Puiseux
