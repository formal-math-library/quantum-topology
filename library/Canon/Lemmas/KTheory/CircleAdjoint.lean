/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ConjugationTwisting
import Canon.Lemmas.Gauge.SimpleGroup
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The Lie algebra of the circle group

The unitary matrices of size one form a compact group whose Lie algebra is the imaginary scalars,
fixed by the group; the trivial group of matrices of size one has none.

## Main results

* `KTheory.ConjugationTwisting.circleGenerator`: the matrix `i` in the Lie algebra.
* `KTheory.ConjugationTwisting.circleProjection`: the imaginary part, a projection on it.
* `KTheory.ConjugationTwisting.exp_smul_circle`: its exponential.
-/

noncomputable section

namespace KTheory.ConjugationTwisting

open scoped Matrix.Norms.L2Operator

/-- The unitary matrices of size one as a group of matrices. -/
abbrev CircleMatrices : Subgroup (Matrix.unitaryGroup (Fin 1) ℂ) :=
  ⊤

instance : CompactSpace CircleMatrices := by
  have : CompactSpace (Matrix.unitaryGroup (Fin 1) ℂ) :=
    isCompact_iff_compactSpace.mp Gauge.isCompact_unitaryGroup
  exact isCompact_iff_compactSpace.mp (isCompact_univ (X := Matrix.unitaryGroup (Fin 1) ℂ))

/-- The matrix `i` in the Lie algebra of the circle group. -/
def circleGenerator : AdjointSpace CircleMatrices :=
  ⟨MatrixConj.mk (Complex.I • 1), Submodule.subset_span <| by
    have hG : matrixSubmonoid CircleMatrices = Matrix.unitaryGroup (Fin 1) ℂ := by
      ext M
      exact ⟨fun ⟨u, _, hu⟩ => hu ▸ u.2, fun hM => ⟨⟨M, hM⟩, trivial, rfl⟩⟩
    change (Complex.I • 1 : Matrix (Fin 1) (Fin 1) ℂ) ∈ Gauge.lieAlgebra (matrixSubmonoid CircleMatrices)
    rw [hG, Gauge.mem_lieAlgebra_unitaryGroup_iff]
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    apply Complex.ext <;> simp⟩

/-- Its only entry is `i`. -/
theorem circleGenerator_out : circleGenerator.out.out 0 0 = Complex.I := by
  simp [circleGenerator, AdjointSpace.out, MatrixConj.out, MatrixConj.mk]

/-- The elements of the Lie algebra of the circle group are imaginary. -/
theorem re_eq_zero_of_mem_circle {A : MatrixConj CircleMatrices}
    (hA : A ∈ adjointSubspace CircleMatrices) : (A.out 0 0).re = 0 := by
  induction hA using Submodule.span_induction with
  | mem B hB =>
    have hG : matrixSubmonoid CircleMatrices = Matrix.unitaryGroup (Fin 1) ℂ := by
      ext M
      exact ⟨fun ⟨u, _, hu⟩ => hu ▸ u.2, fun hM => ⟨⟨M, hM⟩, trivial, rfl⟩⟩
    change B.out ∈ Gauge.lieAlgebra (matrixSubmonoid CircleMatrices) at hB
    rw [hG, Gauge.mem_lieAlgebra_unitaryGroup_iff] at hB
    have h := congrArg Complex.re (congrFun (congrFun hB 0) 0)
    simp at h
    linarith
  | zero => rfl
  | add B C _ _ hB hC =>
    change (B.out 0 0 + C.out 0 0).re = 0
    rw [Complex.add_re, hB, hC, add_zero]
  | smul c B _ hB =>
    change (c • B.out 0 0).re = 0
    rw [Complex.smul_re, hB, smul_zero]

/-- The entry of a real multiple of the generator. -/
theorem smul_circleGenerator_out (t : ℝ) :
    (t • circleGenerator).out.out 0 0 = (t : ℂ) * Complex.I := by
  change t • circleGenerator.out.out 0 0 = _
  rw [circleGenerator_out, Complex.real_smul]

/-- The imaginary part of the entry, a projection on the Lie algebra of the circle group. -/
def circleProjection : MatrixConj CircleMatrices →ₗ[ℝ] AdjointSpace CircleMatrices where
  toFun A := (A.out 0 0).im • circleGenerator
  map_add' A B := by
    change (A.out 0 0 + B.out 0 0).im • circleGenerator = _
    rw [Complex.add_im, add_smul]
  map_smul' c A := by
    change (c • A.out 0 0).im • circleGenerator = _
    rw [Complex.smul_im, smul_eq_mul, mul_smul]
    rfl

/-- It fixes the Lie algebra. -/
theorem circleProjection_out (A : AdjointSpace CircleMatrices) : circleProjection A.out = A := by
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  fin_cases i
  fin_cases j
  refine (smul_circleGenerator_out _).trans ?_
  exact Complex.ext (by simpa [AdjointSpace.out, MatrixConj.out] using (re_eq_zero_of_mem_circle A.2).symm)
    (by simp [AdjointSpace.out, MatrixConj.out])

/-- The circle group fixes the matrices of size one. -/
theorem smul_matrixConj_circle (u : CircleMatrices) (A : MatrixConj CircleMatrices) : u • A = A := by
  change toMatrix CircleMatrices u * A.out * star (toMatrix CircleMatrices u) = A.out
  rw [show toMatrix CircleMatrices u * A.out = A.out * toMatrix CircleMatrices u from by
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, mul_comm], mul_assoc,
    show toMatrix CircleMatrices u * star (toMatrix CircleMatrices u) = 1 from
      Matrix.mem_unitaryGroup_iff.1 (u : Matrix.unitaryGroup (Fin 1) ℂ).2, mul_one]

/-- The circle group fixes its Lie algebra. -/
theorem smul_adjoint_circle (u : CircleMatrices) (A : AdjointSpace CircleMatrices) : u • A = A :=
  Subtype.ext (smul_matrixConj_circle u A.out)

/-- The circle group is commutative. -/
theorem mul_comm_circle (u v : CircleMatrices) : u * v = v * u := by
  refine Subtype.ext (Subtype.ext ?_)
  change toMatrix CircleMatrices u * toMatrix CircleMatrices v =
    toMatrix CircleMatrices v * toMatrix CircleMatrices u
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply, mul_comm]

/-- The exponential of a multiple of an element of the Lie algebra of the circle group. -/
theorem exp_smul_circle (A : AdjointSpace CircleMatrices) (r : ℝ) :
    NormedSpace.exp (r • A.out.out) = algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ)
      (Complex.exp ((r * (A.out.out 0 0).im : ℝ) * Complex.I)) := by
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.algebraMap_exp_comm]
  congr 1
  ext i j
  fin_cases i
  fin_cases j
  simpa [Matrix.algebraMap_matrix_apply, -map_mul] using
    Complex.ext (by simp [re_eq_zero_of_mem_circle A.2, AdjointSpace.out]) (by simp)

/-- The rotation `exp (i t)` in `U(1)`. -/
def circleRotation (t : ℝ) : CircleMatrices :=
  ⟨⟨algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ) (Complex.exp (t * Complex.I)), by
    rw [Matrix.mem_unitaryGroup_iff, ← algebraMap_star_comm, ← map_mul, Complex.star_def,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    simp⟩, trivial⟩

/-- The rotation depends continuously on the angle. -/
theorem continuous_circleRotation : Continuous circleRotation :=
  Continuous.subtype_mk (Continuous.subtype_mk
    ((continuous_algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ)).comp (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const))) _) _

/-- The trivial group as matrices of size one. -/
abbrev PointMatrices : Subgroup (Matrix.unitaryGroup (Fin 1) ℂ) :=
  ⊥

/-- Its one element is the identity matrix. -/
theorem toMatrix_point (u : PointMatrices) : toMatrix PointMatrices u = 1 := by
  rw [show u = 1 from Subtype.ext (Subgroup.mem_bot.1 u.2)]
  rfl

/-- The trivial group has no Lie algebra. -/
instance : Subsingleton (AdjointSpace PointMatrices) := by
  refine subsingleton_of_forall_eq 0 fun A => Subtype.ext ?_
  refine Submodule.span_induction (p := fun B _ => B = 0) ?_ rfl
    (fun B C _ _ hB hC => by rw [hB, hC, add_zero]) (fun c B _ hB => by rw [hB, smul_zero]) A.2
  intro B hB
  have hd := hasDerivAt_exp_smul_const (𝕂 := ℝ) B.out (0 : ℝ)
  have hc : (fun t : ℝ => NormedSpace.exp (t • B.out)) = fun _ => 1 := funext fun t => by
    obtain ⟨u, hu, hu'⟩ := Submonoid.mem_map.1 (hB t)
    rw [← hu', Subgroup.mem_bot.1 hu]
    rfl
  rw [hc, zero_smul, NormedSpace.exp_zero, one_mul] at hd
  exact hd.unique (hasDerivAt_const _ _)

end KTheory.ConjugationTwisting

end
