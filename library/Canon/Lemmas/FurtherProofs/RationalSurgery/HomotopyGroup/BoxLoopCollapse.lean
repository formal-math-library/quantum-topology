/-
The homotopy group of a collapsed cube is cyclic.
-/
import Canon.Lemmas.HomotopyGroup.BoxLoopDegree
import Canon.Lemmas.HomotopyGroup.BoxLoopFinite
import Canon.Lemmas.HomotopyGroup.BoxLoopZoom
import Canon.Lemmas.FurtherProofs.RationalSurgery.HomotopyGroup.BoxLoopSard

/-!
# The homotopy group of a collapsed cube is cyclic

Let `ℓ : I^k → T`, `k ≥ 1`, be a generalized loop onto a Hausdorff space that identifies two
points only when both lie on the boundary of the cube, so that `T` is a `k`-sphere.  Then the
class of `ℓ` generates the group `π_k (T)`.  Every loop is homotopic to a box loop, its map may
be taken differentiable with finitely many nondegenerate zeros, and the class of such a box loop
is a power of the class of `ℓ`.

## Main results

* `GenLoop.homotopyClass_mem_zpowers_of_collapse`: the class of every loop is a power of the
  class of `ℓ`.
-/

open scoped unitInterval Topology Topology.Homotopy

namespace FurtherProofs.RationalSurgery

/-- **The homotopy group of a collapsed cube is cyclic.** Let `ℓ : I^k → T`, `k ≥ 1`, be a
generalized loop onto a Hausdorff space that identifies two points only when both lie on the
boundary of the cube.  The class of every generalized loop `I^k → T` is a power of the class of
`ℓ`. -/
theorem GenLoop.homotopyClass_mem_zpowers_of_collapse {k : ℕ} [Nonempty (Fin k)] {T : Type*}
    [TopologicalSpace T] [T2Space T] {y : T} (ℓ : Ω^ (Fin k) T y) (hsurj : Function.Surjective ℓ)
    (hinj : ∀ u u', ℓ u = ℓ u' →
      (u ∈ Cube.boundary (Fin k) ∧ u' ∈ Cube.boundary (Fin k)) ∨ u = u')
    (f : Ω^ (Fin k) T y) :
    GenLoop.homotopyClass f ∈ Subgroup.zpowers (GenLoop.homotopyClass ℓ) := by
  obtain ⟨A, g, h, hf⟩ := BoxLoop.exists_homotopic_loop ℓ hsurj hinj f
  obtain ⟨q, h', hq, hreg⟩ := BoxLoop.exists_isRegular_homotopic ℓ h
  rw [hf.homotopyClass_eq, hq.homotopyClass_eq]
  exact BoxLoop.homotopyClass_loop_mem_zpowers_of_finite ℓ h' hreg (BoxLoop.finite_zeros h' hreg)

end FurtherProofs.RationalSurgery
