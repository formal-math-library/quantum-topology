/-
Paths of positive changes of a frame which keep one of two vectors off a plane.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FramingNumberHomotopy

/-!
# Upright changes of a frame

A positive endomorphism of three-space is *upright* when the last two coordinate vectors do not
both become horizontal. Such endomorphisms are products of a turn about the third axis, a
triangular endomorphism, a shear and a turn about the first axis, so they are connected by paths.

In the applications the columns are a frame along a surface, the plane is that of the surface, and
an upright frame is one whose first vector is not normal to it.

## Main results

* `FurtherProofs.KuperbergFramed.joinedIn_uprightMaps`: upright endomorphisms are connected.
* `FurtherProofs.KuperbergFramed.homotopicWith_upright`: two families of positive endomorphisms
  on a contractible space which are upright on a subset are homotopic as such families, when the
  contraction keeps the subset.
-/

open Set Manifold3.KKT Matrix
open scoped Topology Real

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The positive endomorphisms of three-space which do not make both of the last two coordinate
vectors horizontal. -/
def uprightMaps : Set EndThree :=
  {A | 0 < A.det ∧ ∃ i ≠ 0, endMatrix A 2 i ≠ 0}

/-- The product of a turn about the third axis, a given matrix, a shear and a turn about the first
axis. -/
def uprightMatrix (θ x φ : ℝ) (N : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1] * N *
    !![1, 0, 0; 0, 1, 0; x, 0, 1] *
      !![1, 0, 0; 0, Real.cos φ, -Real.sin φ; 0, Real.sin φ, Real.cos φ]

theorem det_uprightMatrix (θ x φ : ℝ) (N : Matrix (Fin 3) (Fin 3) ℝ) :
    (uprightMatrix θ x φ N).det = N.det := by
  have h1 := Real.sin_sq_add_cos_sq θ
  have h2 := Real.sin_sq_add_cos_sq φ
  simp only [uprightMatrix, Matrix.det_mul]
  have e1 : (!![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1] :
      Matrix (Fin 3) (Fin 3) ℝ).det = 1 := by
    simp [Matrix.det_fin_three]
    linarith
  have e2 : (!![1, 0, 0; 0, 1, 0; x, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ).det = 1 := by
    simp [Matrix.det_fin_three]
  have e3 : (!![1, 0, 0; 0, Real.cos φ, -Real.sin φ; 0, Real.sin φ, Real.cos φ] :
      Matrix (Fin 3) (Fin 3) ℝ).det = 1 := by
    simp [Matrix.det_fin_three]
    linarith
  rw [e1, e2, e3]
  ring

/-- The last row of the product, when that of the given matrix is a multiple of the third vector. -/
theorem uprightMatrix_apply_two {N : Matrix (Fin 3) (Fin 3) ℝ} (h0 : N 2 0 = 0) (h1 : N 2 1 = 0)
    (θ x φ : ℝ) : uprightMatrix θ x φ N 2 1 = N 2 2 * Real.sin φ ∧
      uprightMatrix θ x φ N 2 2 = N 2 2 * Real.cos φ := by
  constructor <;> simp only [uprightMatrix, Matrix.mul_apply, Fin.sum_univ_three] <;>
    simp [h0, h1]

/-- **Upright matrices** are such products of triangular matrices. -/
theorem exists_uprightMatrix {a : Matrix (Fin 3) (Fin 3) ℝ} (ha : 0 < a.det)
    (h2 : ∃ i ≠ 0, a 2 i ≠ 0) : ∃ (θ x φ : ℝ) (N : Matrix (Fin 3) (Fin 3) ℝ),
      a = uprightMatrix θ x φ N ∧ N 1 0 = 0 ∧ N 2 0 = 0 ∧ N 2 1 = 0 ∧
        0 < N 0 0 ∧ 0 < N 1 1 ∧ 0 < N 2 2 := by
  let z : ℂ := ⟨a 2 2, a 2 1⟩
  have hz : z ≠ 0 := fun h => by
    obtain ⟨i, hi, h3⟩ := h2
    have e1 : a 2 2 = 0 := congrArg Complex.re h
    have e2 : a 2 1 = 0 := congrArg Complex.im h
    fin_cases i
    exacts [hi rfl, h3 e2, h3 e1]
  have hm : 0 < ‖z‖ := norm_pos_iff.2 hz
  set φ := z.arg
  have hc : ‖z‖ * Real.cos φ = a 2 2 := Complex.norm_mul_cos_arg z
  have hs : ‖z‖ * Real.sin φ = a 2 1 := Complex.norm_mul_sin_arg z
  have hφ := Real.sin_sq_add_cos_sq φ
  set x := a 2 0 / ‖z‖
  have hx : x * ‖z‖ = a 2 0 := div_mul_cancel₀ _ hm.ne'
  set R : Matrix (Fin 3) (Fin 3) ℝ :=
    !![1, 0, 0; 0, Real.cos φ, -Real.sin φ; 0, Real.sin φ, Real.cos φ]
  set R' : Matrix (Fin 3) (Fin 3) ℝ :=
    !![1, 0, 0; 0, Real.cos φ, Real.sin φ; 0, -Real.sin φ, Real.cos φ]
  set E : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; x, 0, 1]
  set E' : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; -x, 0, 1]
  have hR : R' * R = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [R, R', Matrix.mul_apply, Fin.sum_univ_three] <;> linarith
  have hE : E' * E = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E, E', Matrix.mul_apply, Fin.sum_univ_three]
  obtain ⟨b, hb⟩ : ∃ b, b = a * R' * E' := ⟨_, rfl⟩
  have hba : b * E * R = a := by
    rw [hb, Matrix.mul_assoc _ E' E, hE, Matrix.mul_one, Matrix.mul_assoc, hR, Matrix.mul_one]
  have b0 : b 2 0 = 0 := by
    rw [hb]
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    simp [R', E']
    linear_combination -hx - x * (-Real.sin φ * hs - Real.cos φ * hc + ‖z‖ * hφ)
  have b1 : b 2 1 = 0 := by
    rw [hb]
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    simp [R', E']
    linear_combination -Real.cos φ * hs + Real.sin φ * hc
  have b2 : b 2 2 = ‖z‖ := by
    rw [hb]
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    simp [R', E']
    linear_combination -Real.sin φ * hs - Real.cos φ * hc + ‖z‖ * hφ
  have hdb : 0 < b 0 0 * b 1 1 - b 0 1 * b 1 0 := by
    have h3 : a.det = b.det := by
      have e1 : E.det = 1 := by simp [E, Matrix.det_fin_three]
      have e2 : R.det = 1 := by
        simp [R, Matrix.det_fin_three]
        linarith
      rw [← hba, Matrix.det_mul, Matrix.det_mul, e1, e2, mul_one, mul_one]
    rw [h3, Matrix.det_fin_three, b0, b1, b2] at ha
    refine (mul_pos_iff_of_pos_right hm).1 (ha.trans_eq ?_)
    ring
  let w : ℂ := ⟨b 0 0, b 1 0⟩
  have hw : 0 < ‖w‖ := norm_pos_iff.2 fun h => by
    have e1 : b 0 0 = 0 := congrArg Complex.re h
    have e2 : b 1 0 = 0 := congrArg Complex.im h
    rw [e1, e2] at hdb
    simp at hdb
  set θ := w.arg
  have hc' : ‖w‖ * Real.cos θ = b 0 0 := Complex.norm_mul_cos_arg w
  have hs' : ‖w‖ * Real.sin θ = b 1 0 := Complex.norm_mul_sin_arg w
  have hθ := Real.sin_sq_add_cos_sq θ
  have hU : (!![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1] *
      !![Real.cos θ, Real.sin θ, 0; -Real.sin θ, Real.cos θ, 0; 0, 0, 1] :
        Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> linarith
  refine ⟨θ, x, φ, !![Real.cos θ, Real.sin θ, 0; -Real.sin θ, Real.cos θ, 0; 0, 0, 1] * b, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [uprightMatrix, ← Matrix.mul_assoc, hU, Matrix.one_mul]
    exact hba.symm
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    simp [b0, b1, b2]
  · linear_combination Real.sin θ * hc' - Real.cos θ * hs'
  · refine hw.trans_eq ?_
    linear_combination Real.cos θ * hc' + Real.sin θ * hs' - ‖w‖ * hθ
  · refine sub_pos.1 ((mul_pos_iff_of_pos_left hw).1 (hdb.trans_eq ?_))
    linear_combination -b 1 1 * hc' + b 0 1 * hs'
  · exact norm_pos_iff.1 hm

/-- **Upright endomorphisms are connected** by paths of upright endomorphisms. -/
theorem joinedIn_uprightMaps {A : EndThree} (hA : A ∈ uprightMaps) : JoinedIn uprightMaps 1 A := by
  obtain ⟨hd, h2⟩ := hA
  obtain ⟨θ, x, φ, N, hN, h10, h20, h21, h00, h11, h22⟩ :=
    exists_uprightMatrix (hd.trans_eq (det_endMatrix A).symm) h2
  let f : ℝ → EndThree := fun s =>
    endMatrix.symm (uprightMatrix (s * θ) (s * x) (s * φ) ((1 - s) • 1 + s • N))
  have hf : Continuous f := by
    have h1 : Continuous endMatrix.symm :=
      endMatrix.symm.toLinearMap.continuous_of_finiteDimensional
    refine h1.comp ?_
    unfold uprightMatrix
    fun_prop
  refine JoinedIn.ofLine (f := f) hf.continuousOn ?_ ?_ ?_
  · rw [← map_one endMatrix.symm]
    refine congrArg endMatrix.symm ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [uprightMatrix]
  · simp only [f, one_mul, sub_self, zero_smul, zero_add, one_smul, ← hN]
    exact endMatrix.symm_apply_apply A
  · rintro _ ⟨s, hs, rfl⟩
    have e (i j) : ((1 - s) • 1 + s • N : Matrix (Fin 3) (Fin 3) ℝ) i j =
      (1 - s) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j + s * N i j := rfl
    have hpos {c : ℝ} (hc : 0 < c) : 0 < (1 - s) + s * c := by
      rcases hs.1.eq_or_lt with rfl | h
      · norm_num
      · linarith [mul_pos h hc, hs.2]
    have h3 := uprightMatrix_apply_two (N := (1 - s) • 1 + s • N) (by simp [h20]) (by simp [h21])
      (s * θ) (s * x) (s * φ)
    have h4 : ((1 - s) • 1 + s • N : Matrix (Fin 3) (Fin 3) ℝ) 2 2 ≠ 0 := by
      rw [e, Matrix.one_apply_eq, mul_one]
      exact (hpos h22).ne'
    refine ⟨?_, ?_⟩
    · rw [← det_endMatrix, AlgEquiv.apply_symm_apply, det_uprightMatrix, Matrix.det_fin_three]
      simp only [e, h10, h20, h21]
      simpa using mul_pos (mul_pos (hpos h00) (hpos h11)) (hpos h22)
    · simp only [f, AlgEquiv.apply_symm_apply]
      by_contra h5
      push Not at h5
      have h6 := h3.1.symm.trans (h5 1 (by decide))
      have h7 := h3.2.symm.trans (h5 2 (by decide))
      have h8 := Real.sin_sq_add_cos_sq (s * φ)
      rw [(mul_eq_zero.1 h6).resolve_left h4, (mul_eq_zero.1 h7).resolve_left h4] at h8
      norm_num at h8

/-- **Families of upright endomorphisms.** On a contractible space two families of positive
endomorphisms which are upright on a subset are homotopic as such families, when the contraction
keeps the subset. -/
theorem homotopicWith_upright {X : Type*} [TopologicalSpace X] {Z : Set X}
    {c : C(unitInterval × X, X)} {x₀ : X} (hx₀ : x₀ ∈ Z) (hc0 : ∀ x, c (0, x) = x)
    (hc1 : ∀ x, c (1, x) = x₀) (hcZ : ∀ t, ∀ x ∈ Z, c (t, x) ∈ Z) {A B : C(X, EndThree)}
    (hA : ∀ x, 0 < (A x).det ∧ (x ∈ Z → A x ∈ uprightMaps))
    (hB : ∀ x, 0 < (B x).det ∧ (x ∈ Z → B x ∈ uprightMaps)) :
    ContinuousMap.HomotopicWith A B fun f => ∀ x, 0 < (f x).det ∧ (x ∈ Z → f x ∈ uprightMaps) := by
  have h1 {A : C(X, EndThree)} (hA : ∀ x, 0 < (A x).det ∧ (x ∈ Z → A x ∈ uprightMaps)) :
      ContinuousMap.HomotopicWith A (.const X 1)
        fun f => ∀ x, 0 < (f x).det ∧ (x ∈ Z → f x ∈ uprightMaps) := by
    have h2 : ContinuousMap.HomotopicWith A (.const X (A x₀))
        fun f => ∀ x, 0 < (f x).det ∧ (x ∈ Z → f x ∈ uprightMaps) :=
      ⟨{ toContinuousMap := A.comp c
         map_zero_left := fun x => congrArg A (hc0 x)
         map_one_left := fun x => congrArg A (hc1 x)
         prop' := fun t x => ⟨(hA _).1, fun hx => (hA _).2 (hcZ t x hx)⟩ }⟩
    obtain ⟨γ, hγ⟩ := joinedIn_uprightMaps ((hA x₀).2 hx₀)
    refine h2.trans (ContinuousMap.HomotopicWith.symm
      ⟨{ toContinuousMap := ⟨fun q => γ q.1, γ.continuous.comp continuous_fst⟩
         map_zero_left := fun x => γ.source
         map_one_left := fun x => γ.target
         prop' := fun t x => ⟨(hγ t).1, fun _ => hγ t⟩ }⟩)
  exact (h1 hA).trans (h1 hB).symm

end FurtherProofs.KuperbergFramed

end
