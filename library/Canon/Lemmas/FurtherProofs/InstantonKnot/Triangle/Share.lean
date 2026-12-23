/-
The shares of the coordinates of a point of the projective plane.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Plane

/-!
# The shares of the coordinates

The share of a coordinate of a point of the projective plane is the part of the square of its length
in the square of the whole length.

## Main results

* `FurtherProofs.InstantonKnot.Circuit.share_mk_eq`: the shares.
* `FurtherProofs.InstantonKnot.Circuit.mem_affine_of_share_ne_zero`: the points with a nonzero
  share are those of the affine part.
-/

open scoped ComplexConjugate
open Kirby (ProjectivePlane)
open Kirby.ProjectivePlane

namespace FurtherProofs.InstantonKnot.Circuit

variable {l : Fin 3}

theorem sum_norm_sq_pos (v : { v : Fin 3 → ℂ // v ≠ 0 }) : 0 < ∑ k, ‖v.1 k‖ ^ 2 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 v.2
  exact Finset.sum_pos' (fun _ _ => by positivity)
    ⟨j, Finset.mem_univ j, pow_pos (norm_pos_iff.2 hj) 2⟩

theorem share_mk_eq (v : { v : Fin 3 → ℂ // v ≠ 0 }) (j : Fin 3) :
    share j (mk v) = ‖v.1 j‖ ^ 2 / ∑ k, ‖v.1 k‖ ^ 2 := by
  have h : pairing (mk v) (j, j) = v.1 j * conj (v.1 j) / ∑ k, v.1 k * conj (v.1 k) := rfl
  rw [share, h]
  simp only [Complex.mul_conj']
  norm_cast

theorem share_mk_ne_zero_iff {v : { v : Fin 3 → ℂ // v ≠ 0 }} {j : Fin 3} :
    share j (mk v) ≠ 0 ↔ v.1 j ≠ 0 := by
  simp [share_mk_eq, (sum_norm_sq_pos v).ne']

theorem mem_affine_of_share_ne_zero {p : ProjectivePlane} (hp : share l p ≠ 0) :
    p ∈ affine l := by
  obtain ⟨v, rfl⟩ := surjective_mk p
  exact mk_mem_affine.2 (share_mk_ne_zero_iff.1 hp)

end FurtherProofs.InstantonKnot.Circuit
