/-
The antipodal map of the projective line and the path connectedness of the unitary group.
-/
import Canon.Lemmas.FurtherTheory.FibreIntegration.LineClass
import Canon.Lemmas.Khovanov.Equivariant.ProjectiveLine
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Two facts on actions on the projective line

The map that exchanges orthogonal lines, which is the antipodal map of the sphere, carries the
class of a point to its negative, and the group `U(2)` is path connected.

## Main results

* `FurtherTheory.map_flip_isPointClass`: the antipodal map reverses the orientation.
* `FurtherTheory.pathConnectedSpace_unitaryGroup`: `U(2)` is path connected.
-/

open AlgebraicTopology KhovanovB MulAction Topology Matrix
open scoped LinearAlgebra.Projectivization ComplexConjugate

noncomputable section

namespace FurtherTheory

/-- The antipodal map carries the class of a point to its negative. -/
theorem map_flip_isPointClass {w : singularCohomologyB ℤ (ℙ ℂ (Fin 2 → ℂ)) ℤ 2}
    (hw : IsPointClass w) : singularCohomologyB.map ℤ ℤ 2 KhovanovB.flip w = -w := by
  set e : MilnorJoin.Point (Matrix.unitaryGroup (Fin 2) ℂ) := MilnorJoin.vertex 1
  have hq := isPointClass_map_fibreInclusion ((isQuotientChernClass_iff _).2 rfl) e
  rw [← existsUnique_isPointClass.unique hq hw]
  have h := congrArg (singularCohomologyB.map ℤ ℤ 2 (KhovanovB.fibreInclusion e))
    map_borelFlip_quotientEuler
  rw [map_sub, singularCohomologyB.map_map, singularCohomologyB.map_map,
    show borelFlip.comp (KhovanovB.fibreInclusion e) =
      (KhovanovB.fibreInclusion e).comp KhovanovB.flip from ContinuousMap.ext fun _ => rfl,
    show (borelProjection (ℙ ℂ (Fin 2 → ℂ))).comp (KhovanovB.fibreInclusion e) =
      ContinuousMap.const _ (MilnorJoin.proj (Matrix.unitaryGroup (Fin 2) ℂ) e) from rfl] at h
  obtain ⟨φ, hφ⟩ := singularCohomologyB.exists_mk_eq chernOne
  obtain ⟨hb, hb0⟩ := exists_classOf_const_eq_zero (X := ℙ ℂ (Fin 2 → ℂ))
    (MilnorJoin.proj (Matrix.unitaryGroup (Fin 2) ℂ) e) φ.1
  rw [← hφ, map_classOf _ φ.2 rfl hb, hb0] at h
  rw [singularCohomologyB.map_map]
  exact h.trans (zero_sub _)

/-- The unitary matrix with first column `v` and determinant `z`. -/
def unitaryOfColumn (p : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 × Circle) :
    Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨!![p.1.1 0, -(p.2 : ℂ) * conj (p.1.1 1); p.1.1 1, (p.2 : ℂ) * conj (p.1.1 0)], by
    obtain ⟨⟨v, hv⟩, z⟩ := p
    rw [mem_sphere_zero_iff_norm] at hv
    have hv' : v 0 * conj (v 0) + v 1 * conj (v 1) = 1 := by
      have h2 : ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 = 1 := by
        simpa [hv, Fin.sum_univ_two] using (EuclideanSpace.norm_sq_eq v).symm
      rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_add, h2, Complex.ofReal_one]
    have hz : conj (z : ℂ) * z = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe, Complex.ofReal_one]
    refine Matrix.mem_unitaryGroup_iff'.2 ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
    · linear_combination hv'
    · ring
    · ring
    · linear_combination (conj (z : ℂ) * z) * hv' + hz⟩

/-- Every unitary matrix of size two has this form. -/
theorem surjective_unitaryOfColumn : Function.Surjective unitaryOfColumn := fun u => by
  have hu := Matrix.mem_unitaryGroup_iff'.1 u.2
  have hcol : (u.1 0 0) * conj (u.1 0 0) + (u.1 1 0) * conj (u.1 1 0) = 1 := by
    have := congrFun (congrFun hu 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] at this
    linear_combination this
  have hdet : conj u.1.det * u.1.det = 1 := by
    have h := congrArg Matrix.det hu
    rwa [det_mul, star_eq_conjTranspose, det_conjTranspose, det_one] at h
  have h01 : conj (u.1 0 0) * u.1 0 1 + conj (u.1 1 0) * u.1 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] using congrFun (congrFun hu 0) 1
  let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![u.1 0 0, u.1 1 0]
  have hv : v ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm, ← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero,
      one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq] at hcol
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact_mod_cast hcol
  let z : Circle := ⟨u.1.det, mem_sphere_zero_iff_norm.2 (by
    rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, one_pow]
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq] at hdet
    exact_mod_cast hdet)⟩
  refine ⟨(⟨v, hv⟩, z), Subtype.ext ?_⟩
  change !![u.1 0 0, -u.1.det * conj (u.1 1 0); u.1 1 0, u.1.det * conj (u.1 0 0)] = u.1
  rw [det_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination u.1 0 1 * hcol - u.1 0 0 * h01
  · linear_combination u.1 1 1 * hcol - u.1 1 0 * h01

/-- **The group `U(2)` is path connected.** -/
theorem pathConnectedSpace_unitaryGroup : PathConnectedSpace (Matrix.unitaryGroup (Fin 2) ℂ) := by
  have : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere (by
      rw [← Module.finrank_eq_rank, ← Module.finrank_mul_finrank ℝ ℂ,
        Complex.finrank_real_complex, finrank_euclideanSpace_fin]
      norm_num) 0 zero_le_one)
  refine surjective_unitaryOfColumn.pathConnectedSpace (Continuous.subtype_mk ?_ _)
  exact continuous_matrix fun i j => by
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop

end FurtherTheory

end
