/-
Matrices by their blocks, and the spheres of matrices over arcs.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.SphereCurves
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.Handle
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.SplitForm

/-!
# Matrices by their blocks

A point of the unit sphere gives mixed blocks for a projection, and its height is the entry of its
matrix along the kernel.  With numbers for the other blocks these are the matrices over arcs.

## Main definitions

* `SymplecticKhovanov.crossVector P m u q`: the point of the sphere from the matrix and the height.

## Main results

* `SymplecticKhovanov.splitEntry_eq_inner`: the entry is the height.
* `SymplecticKhovanov.crossMatrix_mem_arcMatrices`, `SymplecticKhovanov.exists_crossMatrix_eq`: the
  matrices over arcs.
* `SymplecticKhovanov.crossVector_crossMatrix`.
-/

open Matrix Metric FurtherProofs.SeidelSmith SeidelSmith Set
open scoped ComplexConjugate ContDiff InnerProductSpace Matrix.Norms.Frobenius

noncomputable section

namespace SymplecticKhovanov

variable {P N : Matrix (Fin 2) (Fin 2) ℂ} {a e q : ℂ}

/-- The mixed blocks. -/
theorem crossMatrix_blocks (hP : P * P = P) :
    P * crossMatrix P N a e q * (1 - P) = q • (P * N * (1 - P)) ∧
      (1 - P) * crossMatrix P N a e q * P = q • ((1 - P) * N * P) := by
  have h1 := mul_one_sub_self hP
  have h2 := one_sub_mul_self hP
  have h3 := one_sub_mul_one_sub hP
  rw [crossMatrix]
  generalize 1 - P = R at h1 h2 h3 ⊢
  have h1' : ∀ x, P * (R * x) = 0 := fun x => by rw [← mul_assoc, h1, zero_mul]
  have h2' : ∀ x, R * (P * x) = 0 := fun x => by rw [← mul_assoc, h2, zero_mul]
  have h3' : ∀ x, R * (R * x) = R * x := fun x => by rw [← mul_assoc, h3]
  have h4' : ∀ x, P * (P * x) = P * x := fun x => by rw [← mul_assoc, hP]
  simp only [mul_add, add_mul, mul_assoc, Matrix.mul_smul, Matrix.smul_mul, h1, h1', h2, h2', h3,
    h3', hP, h4', add_zero, zero_add, smul_zero, and_self]

section RankOne

variable (htr : P.trace = 1) (hdet : P.det = 0)
include htr hdet

/-- The entries on the kernel and the image. -/
theorem trace_mul_crossMatrix : ((1 - P) * crossMatrix P N a e q).trace = a ∧
    (P * crossMatrix P N a e q).trace = e := by
  have hP := mul_self_of_trace_eq_one htr hdet
  obtain ⟨h1, h2⟩ := trace_mul_mixed (N := N) htr hdet q q
  have h3 : (1 - P).trace = 1 := by
    rw [Matrix.trace_sub, Matrix.trace_one, htr]
    norm_num
  rw [crossMatrix, smul_add]
  generalize q • (P * N * (1 - P)) + q • ((1 - P) * N * P) = m at h1 h2 ⊢
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, h1, h2, h3, htr,
    mul_one_sub_self hP, one_sub_mul_self hP, one_sub_mul_one_sub hP, hP]
  simp

/-- The entry of the matrix of a point along the kernel is the height of the point. -/
theorem trace_one_sub_mul_splitPauli (v : EuclideanSpace ℝ (Fin 3)) :
    ((1 - P) * splitPauli P v).trace = (⟪poleVector 1 P, v⟫_ℝ : ℂ) := by
  have h1 := trace_metricPauli_mul (posDef_splitMetric one_pos P) (poleVector 1 P) v
  change (splitPauli P (poleVector 1 P) * splitPauli P v).trace = _ at h1
  have h2 : (splitPauli P v).trace = 0 := trace_metricPauli (posDef_splitMetric one_pos P) v
  have h3 : (1 - P - P) * splitPauli P v =
      (1 - P) * splitPauli P v + (1 - P) * splitPauli P v - splitPauli P v := by
    noncomm_ring
  rw [splitPauli_poleVector htr hdet, one_smul, h3, Matrix.trace_sub, Matrix.trace_add, h2] at h1
  push_cast at h1
  linear_combination h1 / 2

/-- The entry of the matrix of a point along the kernel is the height of the point. -/
theorem splitEntry_eq_inner (v : EuclideanSpace ℝ (Fin 3)) :
    splitEntry P v = ⟪poleVector 1 P, v⟫_ℝ := by
  rw [splitEntry, trace_one_sub_mul_splitPauli htr hdet, Complex.ofReal_re]

/-- The determinant. -/
theorem det_crossMatrix {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) :
    (crossMatrix P (splitPauli P v) a e q).det =
      a * e - q ^ 2 * (1 - (splitEntry P v : ℂ) ^ 2) := by
  obtain ⟨h1, h2, -⟩ := splitPauli_spec P hv
  have h3 := det_blockMatrix (a := 0) (e := 0) (β := 1) (γ := 1) htr hdet h1 h2
  obtain ⟨h4, h5⟩ := trace_mul_mixed (N := splitPauli P v) htr hdet 1 1
  have h6 := det_smul_add_smul_add htr hdet a e
    (q • (P * splitPauli P v * (1 - P) + (1 - P) * splitPauli P v * P))
  simp only [blockMatrix, zero_smul, one_smul, zero_add] at h3 h4 h5
  rw [crossMatrix, h6, Matrix.det_smul, h3, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_smul, h4, h5, (splitEntry_spec htr hdet hv).1, Fintype.card_fin]
  simp
  ring

/-- The mixed blocks are adjoint to each other up to a phase. -/
theorem exists_circle_crossMatrix (v : EuclideanSpace ℝ (Fin 3)) (hq : q ≠ 0) :
    ∃ ζ : Circle, (ζ : ℂ) * conj q = q ∧
      (1 - P) * crossMatrix P (splitPauli P v) a e q * P =
        (ζ : ℂ) • blockAdjoint P (P * crossMatrix P (splitPauli P v) a e q * (1 - P)) := by
  have hP := mul_self_of_trace_eq_one htr hdet
  have hq' : conj q ≠ 0 := (map_ne_zero _).2 hq
  have hζ : (Circle.ofConjDivSelf (conj q) hq' : ℂ) * conj q = q := by
    change conj (conj q) / conj q * _ = _
    rw [Complex.conj_conj, div_mul_cancel₀ _ hq']
  have hN : (splitMetric 1 P * splitPauli P v).IsHermitian :=
    isHermitian_mul_metricPauli (posDef_splitMetric one_pos P) v
  refine ⟨_, hζ, ?_⟩
  obtain ⟨h1, h2⟩ := crossMatrix_blocks (N := splitPauli P v) (a := a) (e := e) (q := q) hP
  rw [h1, h2, blockAdjoint_complex_smul, blockAdjoint_mixed hP hN, smul_smul, hζ]

variable {p q₀ x β : ℂ} {Γ : Set ℂ}

/-- The matrices of the sphere lie over the arcs. -/
theorem crossMatrix_mem_arcMatrices {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) (hx : x ∈ Γ)
    (hβ : β ≠ 0) (h : β ^ 2 * (1 - (splitEntry P v : ℂ) ^ 2) = -(x ^ 3 + p * x - q₀)) :
    crossMatrix P (splitPauli P v) (-x) (x ^ 2 + p) β ∈ arcMatrices P p q₀ Γ := by
  have hP := mul_self_of_trace_eq_one htr hdet
  obtain ⟨h1, h2, h3⟩ := splitPauli_spec P hv
  have h4 := mixed_mul_mixed htr hdet h1
  rw [h2, (splitEntry_spec htr hdet hv).1, neg_neg] at h4
  obtain ⟨ζ, hζ, -⟩ := exists_circle_crossMatrix (a := 0) (e := 0) htr hdet v hβ
  refine ⟨x, hx, β • (P * splitPauli P v * (1 - P)), ζ, ?_, ?_, ?_⟩
  · rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP,
      Matrix.mul_assoc _ (1 - P), one_sub_mul_one_sub hP]
  · rw [blockAdjoint_complex_smul, blockAdjoint_mixed hP h3, Matrix.smul_mul, Matrix.mul_smul, h4,
      smul_smul, smul_smul, smul_smul, hζ, ← h, sq β]
  · rw [blockAdjoint_complex_smul, blockAdjoint_mixed hP h3, smul_smul, hζ, crossMatrix, smul_add,
      ← add_assoc]

/-- The matrices over the arcs are matrices of the sphere, with any height and factor that are
possible. -/
theorem exists_crossMatrix_eq {u : ℝ} (hu : |u| ≤ 1) (hβ : β ≠ 0)
    (h : β ^ 2 * (1 - (u : ℂ) ^ 2) = -(x ^ 3 + p * x - q₀)) {m : Matrix (Fin 2) (Fin 2) ℂ}
    (hm : m ∈ arcMatrices P p q₀ {x}) :
    ∃ v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 ∧ splitEntry P v = u ∧
      crossMatrix P (splitPauli P v) (-x) (x ^ 2 + p) β = m := by
  have hP := mul_self_of_trace_eq_one htr hdet
  have hpos := posDef_splitMetric one_pos P
  obtain ⟨_, rfl, b, ζ, hb, hζ, rfl⟩ := hm
  obtain ⟨r, hr, hrb⟩ := exists_blockAdjoint_mul_self htr hdet hb
  have hR : (1 - P).trace = 1 := by
    rw [Matrix.trace_sub, Matrix.trace_one, htr]
    norm_num
  -- the norm of the mixed block
  have h8 : (ζ : ℂ) * r = β ^ 2 * (1 - (u : ℂ) ^ 2) := by
    have h8 := congrArg Matrix.trace hζ
    rw [hrb, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, hR, ← h] at h8
    simpa only [smul_eq_mul, mul_one, Complex.real_smul] using h8
  have hu2 : 0 ≤ 1 - u ^ 2 := by nlinarith [abs_le.1 hu]
  have h9 : r = ‖β‖ ^ 2 * (1 - u ^ 2) := by
    have h9 := congrArg norm h8
    rw [norm_mul, norm_mul, Circle.norm_coe, one_mul, norm_pow, Complex.norm_of_nonneg hr] at h9
    rw [h9, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_of_nonneg hu2]
  obtain ⟨b', rfl⟩ : ∃ b', b = β • b' := ⟨β⁻¹ • b, by rw [smul_smul, mul_inv_cancel₀ hβ, one_smul]⟩
  have hb' : P * b' * (1 - P) = b' := by
    rw [Matrix.mul_smul, Matrix.smul_mul] at hb
    exact smul_right_injective _ hβ hb
  have hqq : conj β * β = (‖β‖ ^ 2 : ℝ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hrb' : blockAdjoint P b' * b' = (1 - u ^ 2) • (1 - P) := by
    rw [blockAdjoint_complex_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hqq, h9, mul_smul,
      Complex.coe_smul] at hrb
    exact smul_right_injective _ (by simpa using hβ : ‖β‖ ^ 2 ≠ 0) hrb
  have h10 : (ζ : ℂ) • blockAdjoint P (β • b') = β • blockAdjoint P b' := by
    rcases eq_or_ne (1 - u ^ 2) 0 with h10 | h10
    · rw [h10, zero_smul] at hrb'
      rw [eq_zero_of_blockAdjoint_mul_self hrb', smul_zero, blockAdjoint_zero, smul_zero, smul_zero]
    · rw [blockAdjoint_complex_smul, smul_smul]
      congr 1
      have h11 : (1 - (u : ℂ) ^ 2) ≠ 0 := by exact_mod_cast h10
      have h12 : (ζ : ℂ) * conj β * β = β * β := by
        rw [mul_assoc, hqq]
        apply mul_right_cancel₀ h11
        rw [h9] at h8
        push_cast at h8 ⊢
        linear_combination h8
      exact mul_right_cancel₀ hβ h12
  -- the matrix of the point of the sphere
  have hc := blockAdjoint_upper hP hb'
  have hK := isHermitian_add_blockAdjoint P b'
  have k1 := mul_one_sub_self hP
  have k2 := one_sub_mul_self hP
  rw [h10]
  generalize blockAdjoint P b' = c at hc hK hrb' ⊢
  have k4 : P * (b' + c) * (1 - P) = b' := by
    rw [Matrix.mul_add, Matrix.add_mul, hb', ← hc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, k1]
    simp
  have k5 : (1 - P) * (b' + c) * P = c := by
    rw [Matrix.mul_add, Matrix.add_mul, hc, ← hb', ← Matrix.mul_assoc, ← Matrix.mul_assoc, k2]
    simp
  obtain ⟨N, hN⟩ : ∃ N, N = blockMatrix P (b' + c) u (-u) 1 (1 * 1) := ⟨_, rfl⟩
  obtain ⟨n1, n2⟩ := trace_mul_blockMatrix (N := b' + c) (a := u) (e := -u) (β := 1) (γ := 1 * 1)
    htr hdet
  obtain ⟨-, -, n3, n4⟩ := blockMatrix_blocks (N := b' + c) (a := u) (e := -u) (β := 1)
    (γ := 1 * 1) hP
  rw [← hN] at n1 n2 n3 n4
  rw [k4, one_smul] at n3
  rw [k5, one_mul, one_smul] at n4
  have n5 : N.trace = 0 := by
    rw [← Matrix.one_mul N, ← sub_add_cancel 1 P, Matrix.add_mul, Matrix.trace_add, n1, n2]
    simp
  obtain ⟨v, rfl⟩ := exists_metricPauli_eq hpos (hN ▸ isHermitian_splitMetric_mul hP hK) n5
  have n6 := mixed_mul_mixed htr hdet n5
  rw [n3, n4, hrb', n1, det_metricPauli hpos, neg_neg] at n6
  have hv : ‖v‖ = 1 := by
    have n7 := congrArg Matrix.trace n6
    rw [Matrix.trace_smul, Matrix.trace_smul, hR, Complex.real_smul, mul_one, smul_eq_mul,
      mul_one] at n7
    have n8 : 1 - u ^ 2 = ‖v‖ ^ 2 - u ^ 2 := by exact_mod_cast n7
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg v) two_ne_zero).1 (by linarith)
  refine ⟨v, hv, by rw [splitEntry, splitPauli, n1, Complex.ofReal_re], ?_⟩
  rw [crossMatrix, splitPauli, n3, n4, smul_add, ← add_assoc]

end RankOne

/-- These matrices depend smoothly on all data. -/
theorem contDiff_crossMatrix : ContDiff ℝ ∞
    fun x : Matrix (Fin 2) (Fin 2) ℂ × EuclideanSpace ℝ (Fin 3) × ℂ × ℂ × ℂ =>
      crossMatrix x.1 (splitPauli x.1 x.2.1) x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  have h1 := contDiff_splitPauli.comp (contDiff_fst.prodMk contDiff_snd.fst :
    ContDiff ℝ ∞ fun x : Matrix (Fin 2) (Fin 2) ℂ × EuclideanSpace ℝ (Fin 3) × ℂ × ℂ × ℂ =>
      (x.1, x.2.1))
  have h2 : ContDiff ℝ ∞ fun x : Matrix (Fin 2) (Fin 2) ℂ × EuclideanSpace ℝ (Fin 3) × ℂ × ℂ × ℂ =>
      1 - x.1 := contDiff_const.sub contDiff_fst
  exact ((contDiff_snd.snd.fst.smul h2).add (contDiff_snd.snd.snd.fst.smul contDiff_fst)).add
    (contDiff_snd.snd.snd.snd.smul
      (((contDiff_fst.mul h1).mul h2).add ((h2.mul h1).mul contDiff_fst)))

/-- The vector of the height `u` whose mixed blocks, multiplied with `q`, are those of `m`. -/
def crossVector (P m : Matrix (Fin 2) (Fin 2) ℂ) (u : ℝ) (q : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  metricCoord (splitMetric 1 P) (u • (1 - P - P) + q⁻¹ • (P * m * (1 - P) + (1 - P) * m * P))

/-- The matrix and the height give the point. -/
theorem crossVector_crossMatrix (htr : P.trace = 1) (hdet : P.det = 0) (hq : q ≠ 0)
    (v : EuclideanSpace ℝ (Fin 3)) :
    crossVector P (crossMatrix P (splitPauli P v) a e q) (splitEntry P v) q = v := by
  have h := posDef_splitMetric one_pos P
  obtain ⟨h1, h2⟩ := crossMatrix_blocks (N := splitPauli P v) (a := a) (e := e) (q := q)
    (mul_self_of_trace_eq_one htr hdet)
  have h3 : (splitPauli P v).trace = 0 := trace_metricPauli h v
  have h4 : (P * splitPauli P v).trace = -((1 - P) * splitPauli P v).trace := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, h3]
    ring
  have h5 := eq_blocks htr hdet (splitPauli P v)
  rw [h4, trace_one_sub_mul_splitPauli htr hdet, ← splitEntry_eq_inner htr hdet] at h5
  have h6 : splitEntry P v • (1 - P - P) + q⁻¹ • (q • (P * splitPauli P v * (1 - P)) +
      q • ((1 - P) * splitPauli P v * P)) = splitPauli P v := by
    rw [← smul_add, smul_smul, inv_mul_cancel₀ hq, one_smul, ← Complex.coe_smul, smul_sub,
      sub_eq_add_neg, ← neg_smul]
    exact h5.symm
  rw [crossVector, h1, h2, h6]
  exact metricCoord_metricPauli h v

/-- The point depends smoothly on all data. -/
theorem contDiffAt_crossVector {x : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ × ℝ × ℂ}
    (hx : x.2.2.2 ≠ 0) : ContDiffAt ℝ ∞
      (fun x : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ × ℝ × ℂ =>
        crossVector x.1 x.2.1 x.2.2.1 x.2.2.2) x := by
  have h1 : ContDiff ℝ ∞ fun x : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ × ℝ × ℂ =>
      1 - x.1 := contDiff_const.sub contDiff_fst
  have h2 : ContDiffAt ℝ ∞ (fun x : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ × ℝ × ℂ =>
      splitMetric 1 x.1) x :=
    (contDiff_splitMetric.comp (contDiff_const.prodMk contDiff_fst)).contDiffAt
  have h3 : ContDiffAt ℝ ∞ (fun x : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ × ℝ × ℂ =>
      x.2.2.1 • (1 - x.1 - x.1) +
        x.2.2.2⁻¹ • (x.1 * x.2.1 * (1 - x.1) + (1 - x.1) * x.2.1 * x.1)) x :=
    (contDiff_snd.snd.fst.smul (h1.sub contDiff_fst)).contDiffAt.add
      ((contDiff_snd.snd.snd.contDiffAt.inv hx).smul
        (((contDiff_fst.mul contDiff_snd.fst).mul h1).add
          ((h1.mul contDiff_snd.fst).mul contDiff_fst)).contDiffAt)
  have h4 := (contDiffAt_metricCoord (posDef_splitMetric one_pos x.1)
    (x.2.2.1 • (1 - x.1 - x.1) +
      x.2.2.2⁻¹ • (x.1 * x.2.1 * (1 - x.1) + (1 - x.1) * x.2.1 * x.1))).comp x (h2.prodMk h3)
  exact h4

end SymplecticKhovanov
