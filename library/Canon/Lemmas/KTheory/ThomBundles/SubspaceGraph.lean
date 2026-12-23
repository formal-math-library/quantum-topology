/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.LineBundle
import Canon.Lemmas.KTheory.Spinors.Subspaces

/-!
# The Thom class of a subspace of a unitary representation

The spinors of a subspace of `ℂⁿ` are an isometric part of those of `ℂⁿ`.  The graphs of Clifford
multiplication on them, completed by the other odd spinors, have the Thom class of the subspace.

## Main definitions

* `KTheory.SubspaceGraph.graphValue`: the completed graph of Clifford multiplication by a vector.

## Main results

* `KTheory.SubspaceGraph.compactClass_eq_thomClass`: the class of the graphs is the Thom class.
-/

noncomputable section

open Matrix Topology
open scoped ComplexConjugate

namespace KTheory

open CompactOperatorBundle SpinorModule Spinors LineFamily

namespace SubspaceGraph

variable {n d : ℕ}

variable (n) in
/-- The projection on the odd spinors of `ℂⁿ`. -/
def oddSpinors : Matrix (Fin (2 ^ (0 + n))) (Fin (2 ^ (0 + n))) ℂ :=
  (2 : ℂ)⁻¹ • (1 - spinorGrading (0 + n))

/-- The graph of Clifford multiplication by `z` on the spinors in the image of the projection `T`,
plus the projection on the other odd spinors. -/
def graphValue (T : Matrix (Fin (2 ^ (0 + n))) (Fin (2 ^ (0 + n))) ℂ) (z : Fin n → ℂ) :
    Matrix (Fin (2 ^ (0 + n))) (Fin (2 ^ (0 + n))) ℂ :=
  oddSpinors n + ((1 + linesNorm z : ℝ) : ℂ)⁻¹ •
    ((spinorGrading (0 + n) + unitaryClifford n z) * T)

/-- The square of Clifford multiplication. -/
theorem unitaryClifford_mul_self (z : Fin n → ℂ) :
    unitaryClifford n z * unitaryClifford n z = ((linesNorm z : ℝ) : ℂ) • 1 := by
  rw [← complexGamma_complexCoords, complexGamma_mul_self, complexCoords_dotProduct]

/-- Clifford multiplication is odd. -/
theorem spinorGrading_mul_unitaryClifford (z : Fin n → ℂ) :
    spinorGrading (0 + n) * unitaryClifford n z =
      -(unitaryClifford n z * spinorGrading (0 + n)) := by
  rw [← complexGamma_complexCoords, spinorGrading_mul_complexGamma]

/-- The square of the grading plus Clifford multiplication. -/
theorem graded_mul_self (z : Fin n → ℂ) : (spinorGrading (0 + n) + unitaryClifford n z) *
    (spinorGrading (0 + n) + unitaryClifford n z) = ((1 + linesNorm z : ℝ) : ℂ) • 1 := by
  rw [add_mul, mul_add, mul_add, spinorGrading_mul_self, unitaryClifford_mul_self,
    spinorGrading_mul_unitaryClifford]
  push_cast
  module

/-- The projection on the odd spinors in the standard basis. -/
theorem oddSpinors_eq_diagonal :
    oddSpinors n = diagonal fun i => if spinorParity (0 + n) i then 0 else 1 := by
  rw [oddSpinors, spinorGrading, ← diagonal_one, diagonal_sub, ← diagonal_smul]
  refine congrArg diagonal (funext fun i => ?_)
  by_cases h : spinorParity (0 + n) i = true
  · simp [h]
  · norm_num [h]

/-- The lift of a unitary matrix commutes with the projection on the odd spinors. -/
theorem vacuumLift_mul_oddSpinors (U : Matrix.unitaryGroup (Fin n) ℂ) :
    vacuumLift n U * oddSpinors n = oddSpinors n * vacuumLift n U := by
  rw [oddSpinors, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, one_mul,
    (isVacuumLift U).commute.eq]

/-- The projection on the odd spinors is idempotent. -/
theorem oddSpinors_mul_self : oddSpinors n * oddSpinors n = oddSpinors n := by
  have h := spinorGrading_mul_self (0 + n)
  rw [oddSpinors, smul_mul_smul_comm, sub_mul, mul_sub, mul_sub, h, one_mul, one_mul, mul_one]
  module

variable {T : Matrix (Fin (2 ^ (0 + n))) (Fin (2 ^ (0 + n))) ℂ} {z : Fin n → ℂ}

/-- The values are idempotent. -/
theorem graphValue_mul_self (hT : T * T = T)
    (hE : T * spinorGrading (0 + n) = spinorGrading (0 + n) * T)
    (hc : T * unitaryClifford n z = unitaryClifford n z * T) :
    graphValue T z * graphValue T z = graphValue T z := by
  have hne : ((1 + linesNorm z : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (add_pos_of_pos_of_nonneg one_pos (linesNorm_nonneg z)).ne'
  set A := spinorGrading (0 + n) + unitaryClifford n z with hA
  have hAT : T * A = A * T := by rw [hA, mul_add, add_mul, hE, hc]
  have hAA : A * A = ((1 + linesNorm z : ℝ) : ℂ) • 1 := graded_mul_self z
  have hOA : oddSpinors n * A + A * oddSpinors n = A - 1 := by
    rw [oddSpinors, hA]
    simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, mul_add, add_mul, one_mul, mul_one,
      spinorGrading_mul_self, spinorGrading_mul_unitaryClifford]
    module
  have hOT : T * oddSpinors n = oddSpinors n * T := by
    rw [oddSpinors, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, one_mul, hE]
  have h₁ : A * T * (A * T) = ((1 + linesNorm z : ℝ) : ℂ) • T := by
    rw [mul_assoc, ← mul_assoc T, hAT, mul_assoc A T, hT, ← mul_assoc, hAA, smul_mul_assoc, one_mul]
  have h₂ : oddSpinors n * (A * T) + A * T * oddSpinors n = A * T - T := by
    rw [mul_assoc A, hOT, ← mul_assoc, ← mul_assoc, ← add_mul, hOA, sub_mul, one_mul]
  have h₃ : oddSpinors n * (A * T) = A * T - T - A * T * oddSpinors n := eq_sub_of_add_eq h₂
  rw [graphValue, ← hA, add_mul, mul_add, mul_add, smul_mul_smul_comm, h₁, oddSpinors_mul_self,
    mul_smul_comm, smul_mul_assoc, smul_smul, inv_mul_cancel_right₀ hne, h₃]
  module

section inclusion

variable {b : Matrix (Fin n) (Fin d) ℂ} {i : Matrix (Fin (2 ^ (0 + n))) (Fin (2 ^ (0 + d))) ℂ}

/-- The inclusion of the spinors of a subspace keeps the projection on the odd spinors. -/
theorem oddSpinors_mul_inclusion (hi : IsSpinorInclusion b i) :
    oddSpinors n * i = i * oddSpinors d := by
  rw [oddSpinors, oddSpinors, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, hi.grading]

/-- An isometry keeps the sum of the squares. -/
theorem linesNorm_isometry (hb : bᴴ * b = 1) (w : Fin d → ℂ) :
    linesNorm (b *ᵥ w) = linesNorm w := by
  refine Complex.ofReal_injective ?_
  rw [ofReal_linesNorm, ofReal_linesNorm, star_mulVec, dotProduct_mulVec, vecMul_vecMul, hb,
    vecMul_one]

/-- **The values on a subspace** are those of its standard spinors plus a constant. -/
theorem graphValue_inclusion (hb : bᴴ * b = 1) (hi : IsSpinorInclusion b i) (w : Fin d → ℂ) :
    graphValue (i * iᴴ) (b *ᵥ w) = i * graphValue 1 w * iᴴ + oddSpinors n * (1 - i * iᴴ) := by
  rw [graphValue, graphValue, linesNorm_isometry hb, Matrix.mul_one, Matrix.mul_add,
    ← oddSpinors_mul_inclusion hi, Matrix.mul_smul, Matrix.mul_add, hi.clifford, hi.grading,
    ← Matrix.add_mul, Matrix.add_mul (oddSpinors n * i), Matrix.smul_mul, Matrix.mul_assoc,
    Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one]
  abel

/-- The limit in the same form. -/
theorem oddSpinors_inclusion (hi : IsSpinorInclusion b i) :
    oddSpinors n = i * oddSpinors d * iᴴ + oddSpinors n * (1 - i * iᴴ) := by
  rw [← oddSpinors_mul_inclusion hi, Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one,
    add_sub_cancel]

end inclusion

section spinors

variable {K V : Type*} [Group K] [TopologicalSpace K] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [MulAction K V]
  {q : V → ℝ} {δ : K →* Matrix.unitaryGroup (Fin d) ℂ} (hδ : Continuous δ)
  (e : V ≃ₗ[ℝ] (Fin d → ℂ)) (he : ∀ (k : K) v, e (k • v) = (δ k).1 *ᵥ e v)
  (hq : ∀ v, q v = linesNorm (e v))

/-- The odd projection of the spinors of a unitary representation. -/
theorem oddProj_unitarySpinors : (unitarySpinors hδ e he hq).oddProj = oddSpinors d :=
  oddSpinors_eq_diagonal.symm

/-- The graph projections of the spinors of a unitary representation. -/
theorem graphProj_unitarySpinors (v : V) :
    (unitarySpinors hδ e he hq).graphProj v = graphValue 1 (e v) := by
  have h₁ : (diagonal fun i => if spinorParity (0 + d) i then (1 : ℂ) else 0) =
      1 - oddSpinors d := by
    rw [oddSpinors_eq_diagonal, ← diagonal_one, diagonal_sub]
    refine congrArg diagonal (funext fun i => ?_)
    by_cases h : spinorParity (0 + d) i = true <;> simp [h]
  have hne : ((1 + linesNorm (e v) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (add_pos_of_pos_of_nonneg one_pos (linesNorm_nonneg _)).ne'
  have h₄ : spinorGrading (0 + d) = 1 - (2 : ℂ) • oddSpinors d := by
    rw [oddSpinors]
    module
  change ((1 + q v : ℝ) : ℂ)⁻¹ •
    ((diagonal fun i => if spinorParity (0 + d) i then (1 : ℂ) else 0) +
      complexGamma (0 + d) (complexCoords d (e v)) + (q v : ℂ) •
        diagonal fun i => if spinorParity (0 + d) i then (0 : ℂ) else 1) = _
  rw [h₁, ← oddSpinors_eq_diagonal, complexGamma_complexCoords, hq, graphValue, mul_one, h₄]
  refine smul_right_injective _ hne ?_
  dsimp only
  rw [smul_inv_smul₀ hne, smul_add _ (oddSpinors d), smul_inv_smul₀ hne]
  push_cast
  module

section fibre

variable [ContinuousSMul K V] {b : Matrix (Fin n) (Fin d) ℂ}
  {i : Matrix (Fin (2 ^ (0 + n))) (Fin (2 ^ (0 + d))) ℂ} {γ : K →* Matrix.unitaryGroup (Fin n) ℂ}

omit [TopologicalSpace K] in
/-- The inclusion of the spinors of an invariant subspace is equivariant. -/
theorem vacuumLift_mul_inclusion (hi : IsSpinorInclusion b i)
    (hγ : ∀ k, (γ k).1 * b = b * (δ k).1) (k : K) :
    vacuumLift n (γ k) * i = i * vacuumLift d (δ k) := by
  obtain ⟨h₁, h₂, h₃⟩ := isVacuumLift (γ k)
  obtain ⟨h₄, h₅, h₆⟩ := isVacuumLift (δ k)
  have h := IsSpinorInclusion.comp ⟨mem_unitaryGroup_iff'.1 h₁, h₂, h₃⟩ hi
  rw [hγ] at h
  exact h.unique (hi.comp ⟨mem_unitaryGroup_iff'.1 h₄, h₅, h₆⟩)

omit [TopologicalSpace K] in
/-- So is its adjoint. -/
theorem vacuumLift_mul_conjTranspose (hi : IsSpinorInclusion b i)
    (hγ : ∀ k, (γ k).1 * b = b * (δ k).1) (k : K) :
    vacuumLift d (δ k) * iᴴ = iᴴ * vacuumLift n (γ k) := by
  have h₁ : (vacuumLift n (γ k))ᴴ * vacuumLift n (γ k) = 1 :=
    mem_unitaryGroup_iff'.1 (isVacuumLift (γ k)).mem_unitaryGroup
  have h₂ : vacuumLift d (δ k) * (vacuumLift d (δ k))ᴴ = 1 :=
    mem_unitaryGroup_iff.1 (isVacuumLift (δ k)).mem_unitaryGroup
  have h := congrArg (fun A => vacuumLift d (δ k) * Aᴴ * vacuumLift n (γ k))
    (vacuumLift_mul_inclusion hi hγ k)
  simp only [conjTranspose_mul] at h
  rwa [Matrix.mul_assoc, Matrix.mul_assoc iᴴ, h₁, Matrix.mul_one, ← Matrix.mul_assoc, h₂,
    Matrix.one_mul] at h

/-- **The class on a fibre** is the Thom class of its standard spinors. -/
theorem compactClass_eq_thomClass (hb : bᴴ * b = 1) (hi : IsSpinorInclusion b i)
    (hγ : ∀ k, (γ k).1 * b = b * (δ k).1) {M : V → Matrix (Fin (2 ^ (0 + n))) (Fin (2 ^ (0 + n))) ℂ}
    (hM : ∀ v, M v = graphValue (i * iᴴ) (b *ᵥ e v))
    (h : IsProjectionFamily ((vacuumLift n).comp γ) M (oddSpinors n)) :
    h.compactClass = (unitarySpinors hδ e he hq).thomClass := by
  have hO := oddSpinors_mul_inclusion hi
  have hO' : iᴴ * oddSpinors n = oddSpinors d * iᴴ := by
    have h₁ (m : ℕ) : (oddSpinors m)ᴴ = oddSpinors m := by
      simp [oddSpinors, conjTranspose_spinorGrading]
    have h₂ := congrArg conjTranspose hO
    rwa [conjTranspose_mul, conjTranspose_mul, h₁, h₁] at h₂
  have hP : (1 - i * iᴴ) * i = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hi.isometry, Matrix.mul_one, sub_self]
  have hP' : iᴴ * (1 - i * iᴴ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hi.isometry, Matrix.one_mul, sub_self]
  have hOP : (1 - i * iᴴ) * oddSpinors n = oddSpinors n * (1 - i * iᴴ) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, hO', ← Matrix.mul_assoc, ← hO,
      Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_one]
  have hPP : (1 - i * iᴴ) * (1 - i * iᴴ) = 1 - i * iᴴ := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hP, Matrix.zero_mul, sub_zero]
  have hS := (unitarySpinors hδ e he hq).isProjectionFamily
  have hS' : IsProjectionFamily ((vacuumLift d).comp δ) (fun v => graphValue 1 (e v))
      (oddSpinors d) := by
    rw [funext (graphProj_unitarySpinors hδ e he hq), oddProj_unitarySpinors] at hS
    exact hS
  refine (hS'.compactClass_summand (i := i) (q := iᴴ) (R := oddSpinors n * (1 - i * iᴴ))
    hi.isometry (vacuumLift_mul_inclusion hi hγ) (vacuumLift_mul_conjTranspose hi hγ) ?_ ?_ ?_
    (fun k => ?_) (fun v => ?_) (oddSpinors_inclusion hi) h).trans
    ((hS'.compactClass_congr hS rfl (funext fun v => (graphProj_unitarySpinors hδ e he hq v).symm)
      (oddProj_unitarySpinors hδ e he hq).symm).trans
        (unitarySpinors hδ e he hq).compactClass_isProjectionFamily)
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (1 - i * iᴴ), hOP, Matrix.mul_assoc, hPP,
      ← Matrix.mul_assoc, oddSpinors_mul_self]
  · rw [Matrix.mul_assoc, hP, Matrix.mul_zero]
  · rw [← Matrix.mul_assoc, hO', Matrix.mul_assoc, hP', Matrix.mul_zero]
  · have h₁ : vacuumLift n (γ k) * (i * iᴴ) = i * iᴴ * vacuumLift n (γ k) := by
      rw [← Matrix.mul_assoc, vacuumLift_mul_inclusion hi hγ, Matrix.mul_assoc,
        vacuumLift_mul_conjTranspose hi hγ, Matrix.mul_assoc]
    change vacuumLift n (γ k) * _ = _ * vacuumLift n (γ k)
    rw [← mul_assoc, vacuumLift_mul_oddSpinors, mul_assoc, mul_assoc, mul_sub, sub_mul, h₁, mul_one,
      one_mul]
  · rw [hM, graphValue_inclusion hb hi]

end fibre

end spinors

/-- The entries of a matrix are bounded by the diagonal of its square. -/
theorem normSq_le_conjTranspose_mul_self {k l : Type*} [Fintype k] {A : Matrix k l ℂ} {b : l}
    {r : ℝ} (h : (Aᴴ * A) b b = r) (a : k) : Complex.normSq (A a b) ≤ r := by
  have h' : ∑ c, Complex.normSq (A c b) = r := by
    refine Complex.ofReal_injective ?_
    rw [← h, Complex.ofReal_sum, mul_apply]
    exact Finset.sum_congr rfl fun c _ => Complex.normSq_eq_conj_mul_self
  rw [← h']
  exact Finset.single_le_sum (f := fun c => Complex.normSq (A c b))
    (fun c _ => Complex.normSq_nonneg _) (Finset.mem_univ a)

/-- For long vectors the values are close to the limit. -/
theorem norm_graphValue_sub_le (hTh : Tᴴ = T) (hT : T * T = T) (a b : Fin (2 ^ (0 + n))) :
    ‖graphValue T z a b - oddSpinors n a b‖ ^ 2 ≤ (1 + linesNorm z)⁻¹ := by
  have h0 : 0 < 1 + linesNorm z := add_pos_of_pos_of_nonneg one_pos (linesNorm_nonneg z)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, T b b = s := ⟨(T b b).re, (Complex.conj_eq_iff_re.1
    (congrFun (congrFun hTh b) b)).symm⟩
  have hs1 : s ≤ 1 := by
    have h := normSq_le_conjTranspose_mul_self (A := T) (b := b) (r := s) (by rw [hTh, hT, hs]) b
    rw [hs, Complex.normSq_ofReal] at h
    nlinarith
  have hA : ((spinorGrading (0 + n) + unitaryClifford n z) * T)ᴴ *
      ((spinorGrading (0 + n) + unitaryClifford n z) * T) = ((1 + linesNorm z : ℝ) : ℂ) • T := by
    rw [conjTranspose_mul, conjTranspose_add, conjTranspose_spinorGrading,
      conjTranspose_unitaryClifford, hTh, mul_assoc, ← mul_assoc _ _ T, graded_mul_self,
      smul_mul_assoc, one_mul, mul_smul_comm, hT]
  have hN := normSq_le_conjTranspose_mul_self (b := b) (r := (1 + linesNorm z) * s) (by
    rw [hA, Matrix.smul_apply, hs, smul_eq_mul, Complex.ofReal_mul]) a
  rw [graphValue, Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul, norm_mul,
    mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0,
    ← Complex.normSq_eq_norm_sq]
  calc _ ≤ (1 + linesNorm z)⁻¹ ^ 2 * (1 + linesNorm z) :=
        mul_le_mul_of_nonneg_left (hN.trans (mul_le_of_le_one_right h0.le hs1)) (sq_nonneg _)
    _ = _ := by field_simp

end SubspaceGraph

end KTheory
