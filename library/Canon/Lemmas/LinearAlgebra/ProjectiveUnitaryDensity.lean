import Canon.LinearAlgebra.ProjectiveUnitaryGroup
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Unitary.Span

/-!
# Density in the projective unitary group as approximation up to a phase

A set of unitary matrices has dense image in the projective unitary group if and only if each
unitary matrix is approximated, in operator norm, by the multiples of the matrices of the set by
phases.

## Main results

* `Matrix.mem_center_unitaryGroup_iff`: the centre of the unitary group consists of the phases.
* `Matrix.hasDenseImageInPU_iff`: density as approximation.
-/

open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The centre of the unitary group consists of the phases. -/
theorem mem_center_unitaryGroup_iff {Z : unitaryGroup ι ℂ} :
    Z ∈ Subgroup.center (unitaryGroup ι ℂ) ↔
      ∃ a : ℂ, ‖a‖ = 1 ∧ (Z : Matrix ι ι ℂ) = a • (1 : Matrix ι ι ℂ) := by
  constructor
  · intro hZ
    have hc (M : Matrix ι ι ℂ) : M * Z = Z * M := by
      have hM : M ∈ Submodule.span ℂ (unitary (Matrix ι ι ℂ) : Set (Matrix ι ι ℂ)) := by
        rw [CStarAlgebra.span_unitary]
        trivial
      induction hM using Submodule.span_induction with
      | mem U hU => exact congrArg Subtype.val (Subgroup.mem_center_iff.1 hZ ⟨U, hU⟩)
      | zero => rw [zero_mul, mul_zero]
      | add M N _ _ hM hN => rw [add_mul, mul_add, hM, hN]
      | smul a M _ hM => rw [smul_mul_assoc, mul_smul_comm, hM]
    obtain ⟨a, ha⟩ := mem_range_scalar_of_commute_single fun i j _ => hc (single i j 1)
    have ha : (Z : Matrix ι ι ℂ) = a • (1 : Matrix ι ι ℂ) := by
      rw [← ha, scalar_apply, smul_one_eq_diagonal]
    rcases isEmpty_or_nonempty ι with _ | _
    · exact ⟨1, norm_one, Subsingleton.elim _ _⟩
    · refine ⟨a, ?_, ha⟩
      have h := CStarRing.norm_of_mem_unitary Z.2
      rwa [ha, norm_smul, CStarRing.norm_one, mul_one] at h
  · rintro ⟨a, -, ha⟩
    refine Subgroup.mem_center_iff.2 fun U => Subtype.ext ?_
    change (U : Matrix ι ι ℂ) * Z = Z * U
    rw [ha, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

/-- **Density is approximation up to a phase.** A set `S` of unitary matrices has dense image in
the projective unitary group if and only if for each unitary matrix `U` and each `ε > 0` there are
a matrix `W` in `S` and a phase `a` such that the operator norm of `U - a • W` is less than `ε`. -/
theorem hasDenseImageInPU_iff {S : Set (unitaryGroup ι ℂ)} :
    HasDenseImageInPU S ↔ ∀ (U : unitaryGroup ι ℂ) (ε : ℝ), 0 < ε →
      ∃ W ∈ S, ∃ a : ℂ, ‖a‖ = 1 ∧ ‖(U : Matrix ι ι ℂ) - a • (W : Matrix ι ι ℂ)‖ < ε := by
  rw [HasDenseImageInPU, QuotientGroup.dense_image_mk, Metric.dense_iff]
  refine forall_congr' fun U => forall₂_congr fun ε hε => ?_
  have key (W Z : unitaryGroup ι ℂ) {a : ℂ} (hZ : (Z : Matrix ι ι ℂ) = a • (1 : Matrix ι ι ℂ)) :
      W * Z ∈ Metric.ball U ε ↔ ‖(U : Matrix ι ι ℂ) - a • (W : Matrix ι ι ℂ)‖ < ε := by
    rw [Metric.mem_ball', Subtype.dist_eq, dist_eq_norm, UnitaryGroup.mul_val, hZ, mul_smul_comm,
      mul_one]
  constructor
  · rintro ⟨_, hV, W, hW, Z, hZ, rfl⟩
    obtain ⟨a, ha, hZa⟩ := mem_center_unitaryGroup_iff.1 hZ
    exact ⟨W, hW, a, ha, (key W Z hZa).1 hV⟩
  · rintro ⟨W, hW, a, ha, h⟩
    have hZ : a • (1 : Matrix ι ι ℂ) ∈ unitaryGroup ι ℂ := by
      rw [mem_unitaryGroup_iff, star_smul, star_one, smul_mul_smul_comm, mul_one, Complex.star_def,
        Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]
      simp
    exact ⟨_, (key W ⟨_, hZ⟩ rfl).2 h, Set.mul_mem_mul hW
      (mem_center_unitaryGroup_iff.2 ⟨a, ha, rfl⟩)⟩

end Matrix
