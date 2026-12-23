/-
The coboundary of cochains with values in the Lie algebra, in coordinates.
-/
import Canon.Lemmas.Gauge.MilnorTorsion.DeRhamIntegral
import Canon.Lemmas.Gauge.MilnorTorsion.Frames
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Representation

/-!
# The coboundary of cochains with values in the Lie algebra

On a triangulated space a cochain with values in the Lie algebra of a compact group has coordinates
in an orthonormal basis of the Lie algebra.  When the transition matrices of a local system are
adjoint matrices, its coboundary is the alternating sum over the faces, with the adjoint action.

## Main results

* `Gauge.IsReidemeisterTorsion.coboundary_mulVec_simplex`
* `Gauge.IsReidemeisterTorsion.coboundary_mulVec_conj`
-/

open scoped Manifold Matrix Matrix.Norms.L2Operator
open Gauge.IsReidemeisterTorsion

noncomputable section

namespace Gauge.IsReidemeisterTorsion

variable {M : Type} [TopologicalSpace M] {K : TriangulationB M} {r q : ℕ}
  {g : Finset (Fin K.numVertices) → Finset (Fin K.numVertices) → Matrix (Fin r) (Fin r) ℝ}

/-- The coboundary of a cochain at a simplex, as a sum over its faces. -/
theorem coboundary_mulVec_simplex (w : Face (faces K) q × Fin r → ℝ) (s : Face (faces K) (q + 1))
    (i : Fin r) : (coboundary (faces K) g (q + 1) q *ᵥ w) (s, i) =
      ∑ l : Fin (q + 2), (-1 : ℝ) ^ (l : ℕ) *
        ∑ j, g ((faceEquivSimplex K (q + 1) s).face l).1 s.1 i j *
          w ((faceEquivSimplex K q).symm ((faceEquivSimplex K (q + 1) s).face l), j) := by
  obtain ⟨s, rfl⟩ := (faceEquivSimplex K (q + 1)).symm.surjective s
  rw [Equiv.apply_symm_apply]
  have h := sum_vertices_eq s fun v : Fin K.numVertices => ∑ j, g (s.1.erase v) s.1 i j *
    if h : s.1.erase v ∈ faces K ∧ (s.1.erase v).card = q + 1 then w (⟨s.1.erase v, h⟩, j) else 0
  refine (coboundary_mulVec_mk (faces K) g (q + 1) q w s.1 _ i).trans (h.trans ?_)
  exact Finset.sum_congr rfl fun l _ => congrArg _ (Finset.sum_congr rfl fun j _ => congrArg _
    (dif_pos ((faceEquivSimplex K q).symm (s.face l)).2))

variable {n : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}
  {B : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ)}
  {v : Module.Basis (Fin r) ℝ (Submodule.span ℝ (lieAlgebra G))}

/-- **The coboundary of cochains with values in the Lie algebra.**  Let the transition matrices be the
adjoint matrices of elements `Q l` of the group in an orthonormal basis `v`.  The coboundary of the
coordinates of a cochain `b` with values in the Lie algebra is at a simplex the alternating sum of
the coordinates of the `Q_l b Q_l⁻¹` over its faces. -/
theorem coboundary_mulVec_conj (hB : IsInvariantInnerProduct G B)
    (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ) (hv : ∀ i j, B (v i) (v j) = if i = j then 1 else 0)
    {b : K.Simplex q → Matrix (Fin n) (Fin n) ℂ}
    (hb : ∀ s, b s ∈ Submodule.span ℝ (lieAlgebra G)) (s : Face (faces K) (q + 1))
    {Q : Fin (q + 2) → G.units} (hg : ∀ l, g ((faceEquivSimplex K (q + 1) s).face l).1 s.1 =
      Matrix.of fun i j => B (v i) ((Q l).1.1 * v j * (Q l).1⁻¹.1)) (i : Fin r) :
    (coboundary (faces K) g (q + 1) q *ᵥ fun x => B (v x.2) (b (faceEquivSimplex K q x.1))) (s, i) =
      B (v i) (∑ l : Fin (q + 2), (-1 : ℝ) ^ (l : ℕ) •
        ((Q l).1.1 * b ((faceEquivSimplex K (q + 1) s).face l) * (Q l).1⁻¹.1)) := by
  rw [coboundary_mulVec_simplex, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, smul_eq_mul, hg l]
  refine congrArg _ ?_
  have h1 := (hB.conj_basis hG hv 1).2 _ (hb ((faceEquivSimplex K (q + 1) s).face l))
  simp only [Subgroup.coe_one, Units.val_one, one_mul, inv_one, mul_one] at h1
  conv_rhs => rw [← h1]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, map_sum, map_smul,
    smul_eq_mul, Equiv.apply_symm_apply, Matrix.of_apply]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end Gauge.IsReidemeisterTorsion
