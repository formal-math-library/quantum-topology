/-
Paths of isometries of a degenerate symmetric form.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Quadratic.ComplexOrthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Isometries of a degenerate symmetric form

Let `H` be a symmetric complex matrix.  For a matrix `a` the form `xᵀ H x` changes, when `x` is
replaced by `x + a H x`, by the value at `H x` of the form of the symmetric matrix
`defect H a = a + aᵀ + aᵀ H a`.  So `1 + a H` is an isometry if `defect H a` vanishes on the image
of `H`.

Two isometries `1 + a₀ H` and `1 + a₁ H` with the same determinant are joined by a path of
invertible matrices `1 + a H`, along which `defect H a` is a combination of the values at the ends.

## Main definitions

* `FurtherNotions.ChartMonodromy.defect`: the change of the form.

## Main results

* `FurtherNotions.ChartMonodromy.det_eq_one_or_neg_one`: isometries have the determinants `1` and `-1`.
* `FurtherNotions.ChartMonodromy.joinedIn_defect`: the path.
-/

open Matrix Set FarTopology.SkeinFloer

open scoped Matrix

noncomputable section

namespace FurtherNotions.ChartMonodromy

variable {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}

/-- A symmetric matrix `H` has a matrix `L` with `L H Lᵀ = 1` and `H Lᵀ L H = H`. -/
theorem exists_orthonormal_rows (hH : Hᵀ = H) :
    ∃ (r : Type) (_ : Fintype r) (_ : DecidableEq r) (L : Matrix r (Fin n) ℂ),
      L * H * Lᵀ = 1 ∧ H * Lᵀ * L * H = H := by
  have : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  have hsymm : ∀ x y : Fin n → ℂ, x ⬝ᵥ H *ᵥ y = y ⬝ᵥ H *ᵥ x := fun x y => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hH, dotProduct_comm]
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := Matrix.toBilin' H)
    ⟨fun x y => by simpa only [Matrix.toBilin'_apply', RingHom.id_apply] using hsymm x y⟩
  have hoff : ∀ i j, i ≠ j → v i ⬝ᵥ H *ᵥ v j = 0 := fun i j h => by
    simpa only [Matrix.toBilin'_apply'] using hv h
  choose c hc using fun i => IsAlgClosed.exists_pow_nat_eq (v i ⬝ᵥ H *ᵥ v i)⁻¹ (n := 2) two_pos
  classical
  refine ⟨{i // v i ⬝ᵥ H *ᵥ v i ≠ 0}, inferInstance, inferInstance, of fun i => c i • v i, ?_, ?_⟩
  · ext i j
    have h : (of (fun i : {i // v i ⬝ᵥ H *ᵥ v i ≠ 0} => c i • v i) * H *
        (of fun i : {i // v i ⬝ᵥ H *ᵥ v i ≠ 0} => c i • v i)ᵀ) i j =
          (c i • v i) ⬝ᵥ H *ᵥ (c j • v j) := (dotProduct_mulVec _ _ _).symm
    rw [h, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, one_apply]
    split_ifs with hij
    · rw [← hij, ← pow_two, hc, smul_eq_mul, inv_mul_cancel₀ i.2]
    · rw [hoff _ _ fun h => hij (Subtype.ext h), smul_zero]
  · set L : Matrix {i // v i ⬝ᵥ H *ᵥ v i ≠ 0} (Fin n) ℂ := of fun i => c i • v i
    have hL : ∀ i k, (L *ᵥ (H *ᵥ v k)) i = c i * (v i ⬝ᵥ H *ᵥ v k) := fun i k => by
      change (c i • v i) ⬝ᵥ (H *ᵥ v k) = _
      rw [smul_dotProduct, smul_eq_mul]
    refine Matrix.toBilin'.injective (LinearMap.BilinForm.ext_basis v fun j k => ?_)
    rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply', Matrix.mul_assoc, Matrix.mul_assoc,
      ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hH,
      dotProduct_mulVec, vecMul_transpose]
    change ∑ i, (L *ᵥ (H *ᵥ v j)) i * (L *ᵥ (H *ᵥ v k)) i = _
    simp only [hL]
    by_cases h : v k ⬝ᵥ H *ᵥ v k = 0
    · rw [Finset.sum_eq_zero fun i _ => by rw [hoff i k fun h' => i.2 (h' ▸ h), mul_zero, mul_zero]]
      rcases eq_or_ne j k with rfl | hjk
      · exact h.symm
      · exact (hoff j k hjk).symm
    · rw [Finset.sum_eq_single_of_mem ⟨k, h⟩ (Finset.mem_univ _) fun i _ hi => by
        rw [hoff i k fun h' => hi (Subtype.ext h'), mul_zero, mul_zero], hsymm (v j)]
      linear_combination (v k ⬝ᵥ H *ᵥ v j) * (v k ⬝ᵥ H *ᵥ v k) * hc k +
        (v k ⬝ᵥ H *ᵥ v j) * inv_mul_cancel₀ h

/-- The symmetric matrix whose form has at `H x` the value by which the form of `H` changes when `x`
is replaced by `x + a H x`. -/
def defect (H a : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  a + aᵀ + aᵀ * H * a

section Rows

variable {r : Type*} [Fintype r] [DecidableEq r] {L : Matrix r (Fin n) ℂ}
  {a : Matrix (Fin n) (Fin n) ℂ}

/-- The orthogonal matrix that an isometry induces on the non-degenerate quotient. -/
theorem quotient_mem_complexOrthogonalSet (hH : Hᵀ = H) (h₁ : L * H * Lᵀ = 1)
    (h₂ : H * Lᵀ * L * H = H) (ha : (1 + a * H)ᵀ * H * (1 + a * H) = H) :
    L * H * (1 + a * H) * Lᵀ ∈ complexOrthogonalSet r := by
  change (L * H * (1 + a * H) * Lᵀ)ᵀ * (L * H * (1 + a * H) * Lᵀ) = 1
  calc _ = L * ((1 + a * H)ᵀ * (H * Lᵀ * L * H) * (1 + a * H)) * Lᵀ := by
        simp only [transpose_mul, transpose_transpose, hH, Matrix.mul_assoc]
    _ = 1 := by rw [h₂, ha, h₁]

/-- The map that `1 + a H` induces on the non-degenerate quotient has the same determinant. -/
theorem det_quotient (h₁ : L * H * Lᵀ = 1) (h₂ : H * Lᵀ * L * H = H) :
    (L * H * (1 + a * H) * Lᵀ).det = (1 + a * H).det := by
  calc _ = (1 + L * H * a * (H * Lᵀ)).det := by
        rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, h₁]
        simp only [Matrix.mul_assoc]
    _ = (1 + H * Lᵀ * L * H * a).det := by
        rw [det_one_add_mul_comm]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h₂, det_one_add_mul_comm]

end Rows

/-- The determinant of an isometry of a symmetric form, if it is the identity on the kernel. -/
theorem det_eq_one_or_neg_one {a : Matrix (Fin n) (Fin n) ℂ} (hH : Hᵀ = H)
    (ha : (1 + a * H)ᵀ * H * (1 + a * H) = H) : (1 + a * H).det = 1 ∨ (1 + a * H).det = -1 := by
  obtain ⟨r, _, _, L, h₁, h₂⟩ := exists_orthonormal_rows hH
  have h := congrArg det (show _ = _ from quotient_mem_complexOrthogonalSet hH h₁ h₂ ha)
  rw [det_mul, det_transpose, det_one, det_quotient h₁ h₂] at h
  exact mul_self_eq_one_iff.1 h

/-- The projection to the non-degenerate quotient takes an isometry `1 + a H` to the map that it
induces there. -/
theorem quotient_mul {r : Type*} [Fintype r] {L : Matrix r (Fin n) ℂ}
    {a : Matrix (Fin n) (Fin n) ℂ} (hH : Hᵀ = H) (h₂ : H * Lᵀ * L * H = H)
    (ha : (1 + a * H)ᵀ * H * (1 + a * H) = H) :
    L * H * (1 + a * H) * Lᵀ * L * H = L * H * (1 + a * H) := by
  have hu : IsUnit (1 + a * H)ᵀ.det := by
    rw [det_transpose, isUnit_iff_ne_zero]
    rcases det_eq_one_or_neg_one hH ha with h | h <;> simp [h]
  have h' : (1 + a * H)ᵀ * (H * (1 + a * H) * Lᵀ * L * H) =
      (1 + a * H)ᵀ * (H * (1 + a * H)) := by
    calc _ = (1 + a * H)ᵀ * H * (1 + a * H) * Lᵀ * L * H := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [ha, h₂, ← Matrix.mul_assoc, ha]
  have h : H * (1 + a * H) * Lᵀ * L * H = H * (1 + a * H) := by
    have h'' := congrArg ((1 + a * H)ᵀ⁻¹ * ·) h'
    rwa [nonsing_inv_mul_cancel_left _ _ hu, nonsing_inv_mul_cancel_left _ _ hu] at h''
  calc _ = L * (H * (1 + a * H) * Lᵀ * L * H) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.mul_assoc]

/-- The defect of a composition. -/
theorem defect_comp (hH : Hᵀ = H) (a b : Matrix (Fin n) (Fin n) ℂ) :
    defect H (b + a * (1 + H * b)) = defect H b + (1 + H * b)ᵀ * defect H a * (1 + H * b) := by
  simp only [defect, transpose_add, transpose_mul, transpose_one, hH]
  noncomm_ring

/-- The defect on a segment, corrected by a quadratic term. -/
theorem defect_segment (hH : Hᵀ = H) {x d : Matrix (Fin n) (Fin n) ℂ} (hd : H * d * H = 0)
    (t : ℂ) : defect H (x + t • d + (t * (1 - t) / 2) • (dᵀ * H * d)) =
      (1 - t) • defect H x + t • defect H (x + d) := by
  have h₁ : H * dᵀ * H = 0 := by
    have := congrArg transpose hd
    rwa [transpose_mul, transpose_mul, hH, ← Matrix.mul_assoc, transpose_zero] at this
  have h₂ : ∀ M : Matrix (Fin n) (Fin n) ℂ, H * (d * (H * M)) = 0 := fun M => by
    rw [← Matrix.mul_assoc d, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hd, Matrix.zero_mul]
  have h₃ : ∀ M : Matrix (Fin n) (Fin n) ℂ, H * (dᵀ * (H * M)) = 0 := fun M => by
    rw [← Matrix.mul_assoc dᵀ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h₁, Matrix.zero_mul]
  simp only [defect, transpose_add, transpose_mul, transpose_smul, transpose_transpose, hH,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, h₂, h₃,
    Matrix.mul_zero, smul_zero, add_zero]
  module

/-- The isometries that come from the non-degenerate quotient have no defect. -/
theorem defect_quotient {r : Type*} [Fintype r] [DecidableEq r] {L : Matrix r (Fin n) ℂ}
    (hL : L * H * Lᵀ = 1) {P : Matrix r r ℂ} (hP : P ∈ complexOrthogonalSet r) :
    defect H (Lᵀ * (P - 1) * L) = 0 := by
  have h : P - 1 + (P - 1)ᵀ + (P - 1)ᵀ * (L * H * Lᵀ) * (P - 1) = 0 := by
    rw [hL, Matrix.mul_one, transpose_sub, transpose_one, Matrix.sub_mul, Matrix.mul_sub,
      show Pᵀ * P = 1 from hP]
    noncomm_ring
  calc _ = Lᵀ * (P - 1 + (P - 1)ᵀ + (P - 1)ᵀ * (L * H * Lᵀ) * (P - 1)) * L := by
        simp only [defect, transpose_mul, transpose_transpose, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_assoc]
    _ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]

/-- **Isometries with the same determinant are joined**, with control of the defect. -/
theorem joinedIn_defect (hH : Hᵀ = H) {a₀ a₁ : Matrix (Fin n) (Fin n) ℂ}
    (h₀ : (1 + a₀ * H)ᵀ * H * (1 + a₀ * H) = H) (h₁ : (1 + a₁ * H)ᵀ * H * (1 + a₁ * H) = H)
    (hdet : (1 + a₀ * H).det = (1 + a₁ * H).det) :
    JoinedIn {p : Matrix (Fin n) (Fin n) ℂ × ℂ × ℂ |
      defect H p.1 = p.2.1 • defect H a₀ + p.2.2 • defect H a₁ ∧ (1 + p.1 * H).det ≠ 0}
      (a₀, 1, 0) (a₁, 0, 1) := by
  obtain ⟨r, _, _, L, hL, hL'⟩ := exists_orthonormal_rows hH
  set P₀ := L * H * (1 + a₀ * H) * Lᵀ with hP₀
  set P₁ := L * H * (1 + a₁ * H) * Lᵀ with hP₁
  have hm₀ : P₀ ∈ complexOrthogonalSet r := quotient_mem_complexOrthogonalSet hH hL hL' h₀
  have hm₁ : P₁ ∈ complexOrthogonalSet r := quotient_mem_complexOrthogonalSet hH hL hL' h₁
  have hm₁' : P₁ᵀ ∈ complexOrthogonalSet r := by
    change P₁ᵀᵀ * P₁ᵀ = 1
    rw [transpose_transpose]
    exact mul_eq_one_comm.1 hm₁
  have hne : (1 + a₁ * H).det ≠ 0 := by
    rcases det_eq_one_or_neg_one hH h₁ with h | h <;> simp [h]
  -- the first part of the path changes the action on the quotient
  let b : Matrix r r ℂ → Matrix (Fin n) (Fin n) ℂ := fun P =>
    a₁ + Lᵀ * (P - 1) * L * (1 + H * a₁)
  have hb : ∀ P, 1 + b P * H = (1 + Lᵀ * ((P - 1) * L * H)) * (1 + a₁ * H) := fun P => by
    change 1 + (a₁ + Lᵀ * (P - 1) * L * (1 + H * a₁)) * H = _
    rw [show Lᵀ * ((P - 1) * L * H) = Lᵀ * (P - 1) * L * H by simp only [Matrix.mul_assoc]]
    generalize Lᵀ * (P - 1) * L = Q
    noncomm_ring
  have hbdet : ∀ P, (1 + b P * H).det = P.det * (1 + a₁ * H).det := fun P => by
    rw [hb, det_mul, det_one_add_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc L,
      hL, Matrix.mul_one, add_sub_cancel]
  have hdef : ∀ P ∈ complexOrthogonalSet r, defect H (b P) = defect H a₁ := fun P hP => by
    rw [defect_comp hH, defect_quotient hL hP, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  have hPdet : (P₀ * P₁ᵀ).det = 1 := by
    rw [det_mul, det_transpose, hP₀, hP₁, det_quotient hL hL', det_quotient hL hL', hdet]
    rcases det_eq_one_or_neg_one hH h₁ with h | h <;> simp [h]
  have hpath := (joinedIn_one_of_det_eq_one (mul_mem_complexOrthogonalSet hm₀ hm₁') hPdet).map
    (f := fun P => (b P, (0 : ℂ), (1 : ℂ))) (by fun_prop)
  have hb1 : b 1 = a₁ := by simp [b]
  rw [hb1] at hpath
  set x := b (P₀ * P₁ᵀ) with hx
  have hxH : H * x * H = H * a₀ * H := by
    have h₂ : L * H * (1 + a₀ * H) = P₀ * L * H := (quotient_mul hH hL' h₀).symm
    have h₃ : L * H * (1 + a₁ * H) = P₁ * L * H := (quotient_mul hH hL' h₁).symm
    have h₄ : H * (1 + x * H) = H * (1 + a₀ * H) := by
      calc _ = (H + (H * Lᵀ * (P₀ * P₁ᵀ) * L * H - H * Lᵀ * L * H)) * (1 + a₁ * H) := by
            rw [hb, ← Matrix.mul_assoc H]
            simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
              Matrix.one_mul, Matrix.mul_assoc]
        _ = H * Lᵀ * P₀ * P₁ᵀ * (L * H * (1 + a₁ * H)) := by
            rw [hL', add_sub_cancel]
            simp only [Matrix.mul_assoc]
        _ = H * Lᵀ * P₀ * (P₁ᵀ * P₁) * L * H := by
            rw [h₃]
            simp only [Matrix.mul_assoc]
        _ = H * Lᵀ * (P₀ * L * H) := by
            rw [show P₁ᵀ * P₁ = 1 from hm₁, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = H * Lᵀ * L * H * (1 + a₀ * H) := by
            rw [← h₂]
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hL']
    rwa [Matrix.mul_add, Matrix.mul_add, add_right_inj, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      at h₄
  refine JoinedIn.trans (JoinedIn.symm ?_) (hpath.symm.mono ?_)
  · -- the second part of the path is a segment, up to a quadratic term
    set d := a₀ - x with hd
    have hdH : H * d * H = 0 := by
      rw [hd, Matrix.mul_sub, Matrix.sub_mul, hxH, sub_self]
    refine JoinedIn.ofLine (f := fun t : ℝ =>
      (x + (t : ℂ) • d + ((t : ℂ) * (1 - t) / 2) • (dᵀ * H * d), (t : ℂ), 1 - (t : ℂ)))
      (by fun_prop) (by simp) (by simp [hd]) ?_
    rintro _ ⟨t, -, rfl⟩
    refine ⟨?_, ?_⟩
    · change defect H _ = (t : ℂ) • defect H a₀ + (1 - (t : ℂ)) • defect H a₁
      rw [defect_segment hH hdH, hx, hdef _ (mul_mem_complexOrthogonalSet hm₀ hm₁'), ← hx, hd,
        add_sub_cancel, add_comm]
    · have h : H * (x + (t : ℂ) • d + ((t : ℂ) * (1 - t) / 2) • (dᵀ * H * d)) * H = H * x * H := by
        have h' : H * (dᵀ * H * d) * H = H * dᵀ * (H * d * H) := by simp only [Matrix.mul_assoc]
        rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_smul,
          Matrix.smul_mul, hdH, Matrix.mul_smul, Matrix.smul_mul, h', hdH, Matrix.mul_zero,
          smul_zero, smul_zero, add_zero, add_zero]
      change (1 + _ * H).det ≠ 0
      rw [← det_quotient hL hL', Matrix.mul_assoc L, Matrix.mul_add, ← Matrix.mul_assoc H, h,
        Matrix.mul_assoc H x, ← Matrix.mul_add, ← Matrix.mul_assoc L, det_quotient hL hL', hx,
        hbdet, hPdet, one_mul]
      exact hne
  · rintro _ ⟨P, hP, rfl⟩
    refine ⟨?_, ?_⟩
    · change defect H (b P) = (0 : ℂ) • defect H a₀ + (1 : ℂ) • defect H a₁
      rw [hdef P hP, zero_smul, one_smul, zero_add]
    · change (1 + b P * H).det ≠ 0
      have h := congrArg det (show Pᵀ * P = 1 from hP)
      rw [det_mul, det_one] at h
      rw [hbdet]
      exact mul_ne_zero (right_ne_zero_of_mul_eq_one h) hne

end FurtherNotions.ChartMonodromy
