import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.CollisionPhase
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.SplitForm
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.StrandCharts

/-!
# Bundles of spheres over segments

For three close points the bundles of spheres over the two segments between them are those that
arise when a third point joins a small pair.

## Main results

* `SymplecticKhovanov.mem_arcMatrices_sideArc_iff`: the matrices over a segment.
* `SeidelSmith.IsCollision.image_end`: the end of the motion of a third point to a small pair.
* `SeidelSmith.IsCollision.collisionPoint_end_pole`: the poles.
-/

open Function Matrix Metric FurtherProofs.SeidelSmith SeidelSmith Set SymplecticKhovanov
open scoped ComplexConjugate

noncomputable section

namespace SymplecticKhovanov

/-- The sign of a segment. -/
def sideSign (b : Bool) : ℝ := if b then 1 else -1

theorem mem_sideArc_iff {b : Bool} {η : ℝ} {x : ℂ} :
    x ∈ sideArc b η ↔ ∃ t : ℝ, x = -t ∧ sideSign b * t ∈ Icc (-η) 0 := by
  cases b
  · simp only [sideArc, sideSign, graphArc, Bool.false_eq_true, if_false, mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨-t, by apply Complex.ext <;> simp, by constructor <;> linarith [ht.1, ht.2]⟩
    · rintro ⟨t, rfl, ht⟩
      exact ⟨-t, by constructor <;> linarith [ht.1, ht.2], by apply Complex.ext <;> simp⟩
  · simp only [sideArc, sideSign, graphArc, if_true, mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨-t, by apply Complex.ext <;> simp, by constructor <;> linarith [ht.1, ht.2]⟩
    · rintro ⟨t, rfl, ht⟩
      exact ⟨-t, by constructor <;> linarith [ht.1, ht.2], by apply Complex.ext <;> simp⟩

variable {P m : Matrix (Fin 2) (Fin 2) ℂ}

/-- **The matrices over a segment.** -/
theorem mem_arcMatrices_sideArc_iff (htr : P.trace = 1) {b : Bool} {η : ℝ} :
    m ∈ arcMatrices P (-η ^ 2) 0 (sideArc b η) ↔ IsClusterMatrix (sideSign b) η P m := by
  have h1 : (1 - P).trace = 1 := by
    rw [Matrix.trace_sub, Matrix.trace_one, htr]
    norm_num
  have hP (a : ℝ) : -((-a : ℂ) ^ 3 + -(η : ℂ) ^ 2 * -a - 0) = ((a * (a ^ 2 - η ^ 2) : ℝ) : ℂ) := by
    push_cast
    ring
  have hm (a : ℝ) (β γ : Matrix (Fin 2) (Fin 2) ℂ) : - -(a : ℂ) • (1 - P) +
      ((-a : ℂ) ^ 2 + -(η : ℂ) ^ 2) • P + β + γ = a • (1 - P) + (a ^ 2 - η ^ 2) • P + β + γ := by
    rw [neg_neg, Complex.coe_smul, neg_sq, ← sub_eq_add_neg, ← Complex.ofReal_pow,
      ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.coe_smul]
  constructor
  · rintro ⟨x, hx, β, ζ, hβ, hζ, rfl⟩
    obtain ⟨a, rfl, ha⟩ := mem_sideArc_iff.1 hx
    rw [hP] at hζ
    rw [hm]
    -- the factor is the sign, if the mixed blocks are not zero
    have hζb : β ≠ 0 → (ζ : ℂ) = sideSign b := fun h0 => by
      have h2 := congrArg Matrix.trace hζ
      rw [Matrix.trace_smul, Matrix.trace_smul, h1, Matrix.trace_mul_comm, smul_eq_mul,
        smul_eq_mul, mul_one] at h2
      have h3 : conj (β * blockAdjoint P β).trace = (β * blockAdjoint P β).trace := by
        rw [← trace_blockAdjoint, blockAdjoint_mul, blockAdjoint_blockAdjoint]
      have h4 : 0 < (β * blockAdjoint P β).trace.re := by
        rw [blockAdjoint_eq]
        exact trace_mul_adjoint_pos (posDef_splitMetric one_pos P) h0
      rw [← Complex.conj_eq_iff_re.1 h3] at h2
      generalize (β * blockAdjoint P β).trace.re = r at h2 h4
      have h5 := congrArg norm h2
      rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg h4.le, Real.norm_eq_abs] at h5
      have h6 : a * (a ^ 2 - η ^ 2) = sideSign b * r := by
        rw [h5]
        cases b
        · simp only [sideSign, Bool.false_eq_true, if_false] at ha ⊢
          rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith [ha.2])
            (by nlinarith [ha.1, ha.2])), neg_one_mul, neg_neg]
        · simp only [sideSign, if_true] at ha ⊢
          rw [abs_of_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith [ha.2])
            (by nlinarith [ha.1, ha.2])), one_mul]
      rw [h6, Complex.ofReal_mul] at h2
      exact mul_right_cancel₀ (Complex.ofReal_ne_zero.2 h4.ne') h2
    have hζ' : (ζ : ℂ) • blockAdjoint P β = sideSign b • blockAdjoint P β := by
      rcases eq_or_ne β 0 with rfl | h0
      · simp [blockAdjoint]
      · rw [hζb h0, Complex.coe_smul]
    rw [← Matrix.smul_mul, hζ', Complex.coe_smul, Matrix.smul_mul] at hζ
    exact ⟨a, β, ha, hβ, hζ, by rw [hζ']⟩
  · rintro ⟨a, β, ha, hβ, hζ, rfl⟩
    refine ⟨-a, mem_sideArc_iff.2 ⟨a, rfl, ha⟩, β, ⟨(sideSign b : ℂ), ?_⟩, hβ, ?_, ?_⟩
    · cases b <;> simp [sideSign, Submonoid.unitSphere]
    · rw [hP, Complex.coe_smul, Complex.coe_smul]
      exact hζ
    · rw [hm, Complex.coe_smul]

end SymplecticKhovanov

namespace SeidelSmith.IsCollision

variable {n : ℕ} {ε δ η : ℝ} {c : ℝ → Fin (2 * n) → ℂ} {k₀ : Fin (2 * n)} {κ : ℝ → ℂ}
  (h : IsCollision ε δ c k₀ κ) (hn : 1 ≤ n) (hη : 0 < η) (hη' : η ≤ 1 / 4)
include h hn hη hη'

/-- **In the end the bundles of spheres are those over the segments.** -/
theorem image_end {b : Bool} (hb : ε = sideSign b) {A : Set (Slice n)} (hA : A ⊆ fibre n (c 1)) :
    collisionPoint ε δ η c k₀ κ 1 '' A ×ˢ sphere 0 1 =
      arcBundle (c 1) k₀ (-η ^ 2) 0 (sideArc b η) A := by
  have hP (Q : Slice n) (hQ : Q ∈ A) : (strandProjection (c 1) k₀ Q).trace = 1 ∧
      (strandProjection (c 1) k₀ Q).det = 0 := by
    have h1 := h.movingProjection_spec hn (right_mem_Icc.2 zero_le_one) (hA hQ)
    rwa [h.movingProjection_end] at h1
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    rw [h.collisionPoint_end hn hη hη' ⟨hA hz.1, hz.2⟩]
    refine ⟨z.1, hz.1, _, (mem_arcMatrices_sideArc_iff (hP z.1 hz.1).1).2 ?_, rfl⟩
    rw [← hb]
    exact clusterMatrix_spec (hP z.1 hz.1).1 (hP z.1 hz.1).2 h.sign hη
      (mem_sphere_zero_iff_norm.1 hz.2)
  · rintro _ ⟨Q, hQ, m, hm, rfl⟩
    rw [mem_arcMatrices_sideArc_iff (hP Q hQ).1, ← hb] at hm
    obtain ⟨a, β, ha, hβ, hab, rfl⟩ := hm
    obtain ⟨v, hv, hv'⟩ := exists_clusterMatrix_eq (hP Q hQ).1 (hP Q hQ).2 h.sign hη ha hβ hab
    rw [← hv']
    exact ⟨(Q, v), ⟨hQ, hv⟩, h.collisionPoint_end hn hη hη' (z := (Q, v)) ⟨hA hQ, hv⟩⟩

/-- The poles of these bundles. -/
theorem collisionPoint_end_pole {Q : Slice n} (hQ : Q ∈ fibre n (c 1)) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) : collisionPoint ε δ η c k₀ κ 1
      (Q, poleVector σ (movingProjection c k₀ κ (1, Q))) =
        arcPole (c 1) k₀ (-η ^ 2) (η / 2 * (ε + σ) : ℝ) Q := by
  obtain ⟨h1, h2⟩ := h.movingProjection_spec hn (right_mem_Icc.2 zero_le_one) hQ
  have h3 := splitPauli_poleVector h1 h2 σ
  have h4 := norm_poleVector h1 h2 hσ
  rw [h.collisionPoint_end hn hη hη' (z := (Q, poleVector σ (movingProjection c k₀ κ (1, Q))))
    ⟨hQ, mem_sphere_zero_iff_norm.2 h4⟩]
  rw [h.movingProjection_end] at h1 h2 h3 ⊢
  rw [clusterMatrix, splitEntry_pole h1 h2 h3,
    blockMatrix_pole (mul_self_of_trace_eq_one h1 h2) h3]
  have h5 (a : ℝ) (P : Matrix (Fin 2) (Fin 2) ℂ) : -a • (1 - P) + ((-a) ^ 2 - η ^ 2) • P =
      -(a : ℂ) • (1 - P) + ((a : ℂ) ^ 2 + -(η : ℂ) ^ 2) • P := by
    rw [neg_sq, ← sub_eq_add_neg, ← Complex.ofReal_neg, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      ← Complex.ofReal_sub, Complex.coe_smul, Complex.coe_smul]
  exact congrArg (fun m => strandChart (c 1) k₀ (Q, m)) (h5 _ _)

end SeidelSmith.IsCollision
