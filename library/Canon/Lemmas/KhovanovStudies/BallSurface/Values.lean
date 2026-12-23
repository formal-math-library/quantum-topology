/-
Characteristic properties of the surface in the ball of a cobordism to the empty link.
-/
import Canon.Knot.BallSurface
import Canon.Lemmas.Knot.BallSurfaceChart

/-!
# The surface in the ball of a cobordism to the empty link

The removed ball is a ball of the complement: the surface of a cobordism to the empty link stays
away from the sphere of radius `1 / 2`, so it lies in the open shell together with the unit
sphere.  No information is lost: the surface in the ball determines the surface of the cobordism.

## Main results

* `Knot.LinkCobordism.ballSurface_inter_innerSphere`: nothing of the surface is at radius `1 / 2`.
* `Knot.LinkCobordism.one_half_lt_norm_of_mem_ballSurface`: every point has norm above `1 / 2`.
* `Knot.LinkCobordism.ballSurface_eq_iff`: two cobordisms give one set in the ball exactly when
  their surfaces are one set.
-/

open scoped Manifold
open Metric Set

noncomputable section

namespace Knot.LinkCobordism

variable {n : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {E : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 0}

/-- A cobordism to the empty link has no point at time `1`. -/
theorem notMem_carrier_one (C : LinkCobordism L E) (x : EuclideanSpace ℝ (Fin 3)) :
    (x, (1 : ℝ)) ∉ C.carrier := fun h => by
  obtain ⟨ε, hε, ht⟩ := C.top'
  obtain ⟨i, -⟩ := Set.mem_iUnion.1 (((ht 1 (sub_lt_self 1 hε)).1 x).1 h)
  exact i.elim0

/-- Every point of the surface has norm above `1 / 2`. -/
theorem one_half_lt_norm_of_mem_ballSurface {C : LinkCobordism L E}
    {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ C.ballSurface) : 1 / 2 < ‖p‖ := by
  obtain ⟨⟨x, t⟩, ⟨hc, ht⟩, rfl⟩ := hp
  obtain ⟨-, ht1⟩ := ht
  have hlt : t < 1 := lt_of_le_of_ne ht1 fun e => C.notMem_carrier_one x (by rwa [← e])
  rw [slabToBall, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs]
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

/-- The surface does not meet the sphere of the removed ball. -/
theorem ballSurface_inter_innerSphere (C : LinkCobordism L E) :
    C.ballSurface ∩ sphere 0 (1 / 2) = ∅ :=
  eq_empty_of_forall_notMem fun _ h =>
    (one_half_lt_norm_of_mem_ballSurface h.1).ne' (mem_sphere_zero_iff_norm.1 h.2)

/-- The surface in the ball determines the surface of the cobordism, and conversely. -/
theorem ballSurface_eq_iff (C C' : LinkCobordism L E) :
    C.ballSurface = C'.ballSurface ↔ C.surface = C'.surface := by
  have hsub : ∀ D : LinkCobordism L E, D.surface ⊆ {p | p.2 < 2} := fun D _ hp =>
    lt_of_le_of_lt hp.2.2 one_lt_two
  exact injOn_slabToBall.image_eq_image_iff (hsub C) (hsub C')

end Knot.LinkCobordism

end
