import Canon.TangleGeneral.Continuous.Proofs.Path

/-!
# The planes carried by tangles

The points of a continuous family of tangles in `ℝ^k × ℝ^n` carry paths of planes.  In the proofs
these planes form the space `TangleGeneral.Continuous.Plane k n`, which is the official Grassmannian
of the planes of dimension `k` in `ℝ^(k + n)`.

## Main results

* `Published2.Links.CarriedPlanes.planeHomeo`: the homeomorphism of the two spaces.
* `Published2.Links.CarriedPlanes.toSubmodule_planeHomeo`: it moves no plane.
-/

open TangleGeneral.Continuous

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace Published2.Links.CarriedPlanes

/-- The coordinates of `ℝ^k × ℝ^n`, without the empty block that the proofs put before them. -/
def coordinates (k n : ℕ) :
    EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + n)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.emptySum (Fin 0) (Fin (k + n)))

/-- The range of a map, moved along an isometry. -/
theorem range_conjStarAlgEquiv {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (e : E ≃ₗᵢ[ℝ] F) (P : E →L[ℝ] E) :
    (e.conjStarAlgEquiv P).range = P.range.map e.toLinearEquiv.toLinearMap := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨_, ⟨e.symm w, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨e w, congrArg (fun x => e (P x)) (e.symm_apply_apply w)⟩

/-- **Planes.**  For all `k` and `n` the space of planes of the proofs is homeomorphic to the
Grassmannian of the planes of dimension `k` in `ℝ^(k + n)`. -/
def planeHomeo (k n : ℕ) : Plane k n ≃ₜ RealGrassmannian k (EuclideanSpace ℝ (Fin (k + n))) where
  toFun P := ⟨(coordinates k n).conjStarAlgEquiv P.1, P.2.1.map _, by
    rw [range_conjStarAlgEquiv, LinearEquiv.finrank_map_eq, P.2.2, zero_add]⟩
  invFun P := ⟨(coordinates k n).symm.conjStarAlgEquiv P.1, P.2.1.map _, by
    rw [range_conjStarAlgEquiv, LinearEquiv.finrank_map_eq, P.2.2, zero_add]⟩
  left_inv P := Subtype.ext ((coordinates k n).conjStarAlgEquiv.symm_apply_apply P.1)
  right_inv P := Subtype.ext ((coordinates k n).conjStarAlgEquiv.apply_symm_apply P.1)
  continuous_toFun := ((coordinates k n).toContinuousLinearEquiv.conjContinuousAlgEquiv.continuous
    |>.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((coordinates k n).symm.toContinuousLinearEquiv.conjContinuousAlgEquiv
    |>.continuous.comp continuous_subtype_val).subtype_mk _

/-- The homeomorphism carries a plane to the plane with the same points. -/
theorem toSubmodule_planeHomeo {k n : ℕ} (P : Plane k n) :
    (planeHomeo k n P).toSubmodule =
      P.toSubmodule.map (coordinates k n).toLinearEquiv.toLinearMap :=
  range_conjStarAlgEquiv _ _

end Published2.Links.CarriedPlanes
