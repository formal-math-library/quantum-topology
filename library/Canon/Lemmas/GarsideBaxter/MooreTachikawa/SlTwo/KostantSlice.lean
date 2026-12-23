/-
The Kostant slices of the Lie algebra of SL₂.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Slice
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SlTwoLie
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SpecialLinearAdjoint
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Interface
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Kostant slices for `SL₂`

The nilpotent members of an `𝔰𝔩₂`-triple in `𝔰𝔩₂` are squares of vectors, and the relations of
the triple make the two vectors the columns of a matrix of determinant one.  As the Killing form
is four times the trace form, every slice `e + ker ad f` is then a conjugate of the line of the
forms `tr (!![0, 1; t, 0] ·)`.

## Main results

* `GarsideBaxter.MooreTachikawa.SlTwo.exists_kostantSlice_eq`: the slice of a triple.
-/

noncomputable section

open HopfAlgebra ComplexAlgebraicGroup
open SlTwo (Lie mat mat_injective mat_lie mat_eta killingForm_apply)

namespace GarsideBaxter.MooreTachikawa.SlTwo

/-- A point of the nilpotent cone of `𝔰𝔩₂` is a square. -/
theorem exists_sq_of_nilpotent {a b c : ℂ} (h : a ^ 2 + b * c = 0) :
    ∃ u v, a = -(u * v) ∧ b = u ^ 2 ∧ c = -v ^ 2 := by
  obtain ⟨u, rfl⟩ := IsAlgClosed.exists_pow_nat_eq b zero_lt_two
  rcases eq_or_ne u 0 with rfl | hu
  · obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (-c) zero_lt_two
    have ha : a = 0 := sq_eq_zero_iff.mp (by simpa using h)
    exact ⟨0, v, by simp [ha], rfl, by rw [hv, neg_neg]⟩
  · refine ⟨u, -a / u, by field_simp, rfl, ?_⟩
    field_simp
    linear_combination h

/-- The nilpotent members of a triple are the standard ones in a basis of determinant one, up to
a factor four. -/
theorem exists_conjugate_triple {e h f : Lie} (ht : IsSl2Triple h e f) :
    ∃ B : Matrix (Fin 2) (Fin 2) ℂ, B.det = 1 ∧
      (4 : ℂ) • mat e = B * !![0, 1; 0, 0] * B.adjugate ∧
      mat f = (4 : ℂ) • (B * !![0, 0; 1, 0] * B.adjugate) := by
  have he : mat h * mat e - mat e * mat h = 2 • mat e := by
    rw [← mat_lie, ht.lie_h_e_nsmul, map_nsmul]
  have hf : mat h * mat f - mat f * mat h = -(2 • mat f) := by
    rw [← mat_lie, ht.lie_h_f_nsmul, map_neg, map_nsmul]
  have hh : mat e * mat f - mat f * mat e = mat h := by rw [← mat_lie, ht.lie_e_f]
  obtain ⟨u, v, he0, he1, he2⟩ :=
    exists_sq_of_nilpotent (a := mat e 0 0) (b := mat e 0 1) (c := mat e 1 0) (by
      rw [mat_eta e, mat_eta h] at he
      have h00 := congrFun₂ he 0 0
      have h01 := congrFun₂ he 0 1
      have h10 := congrFun₂ he 1 0
      simp at h00 h01 h10
      linear_combination -(mat e 0 0 / 2) * h00 - (mat e 1 0 / 4) * h01 - (mat e 0 1 / 4) * h10)
  obtain ⟨w, z, hf0, hf1, hf2⟩ :=
    exists_sq_of_nilpotent (a := -mat f 0 0) (b := -mat f 0 1) (c := -mat f 1 0) (by
      rw [mat_eta f, mat_eta h] at hf
      have h00 := congrFun₂ hf 0 0
      have h01 := congrFun₂ hf 0 1
      have h10 := congrFun₂ hf 1 0
      simp at h00 h01 h10
      linear_combination (mat f 0 0 / 2) * h00 + (mat f 1 0 / 4) * h01 + (mat f 0 1 / 4) * h10)
  rw [neg_inj] at hf0 hf2
  rw [neg_eq_iff_eq_neg] at hf1
  have hD : (u * z - v * w) ^ 2 = 1 := by
    obtain hne | hne : u ^ 2 ≠ 0 ∨ v ^ 2 ≠ 0 := by
      by_contra hne
      simp only [not_or, not_not, sq_eq_zero_iff] at hne
      refine ht.e_ne_zero (mat_injective ?_)
      rw [map_zero, mat_eta e, he0, he1, he2, hne.1, hne.2]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    all_goals
      rw [← hh, mat_eta e, mat_eta f, he0, he1, he2, hf0, hf1, hf2] at he
      have h01 := congrFun₂ he 0 1
      have h10 := congrFun₂ he 1 0
      simp at h01 h10
      refine mul_left_cancel₀ hne ?_
      first
        | linear_combination h01 / 2
        | linear_combination -h10 / 2
  obtain ⟨s, hs, hdet⟩ : ∃ s : ℂ, s ^ 2 = 1 ∧ (u * z - v * w) * s = 1 :=
    ⟨u * z - v * w, hD, by rw [← sq, hD]⟩
  refine ⟨!![2 * u, s * w / 2; 2 * v, s * z / 2], ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two_of]
    linear_combination hdet
  · rw [mat_eta e, he0, he1, he2, Matrix.adjugate_fin_two_of]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  · rw [mat_eta f, hf0, hf1, hf2, Matrix.adjugate_fin_two_of]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · linear_combination -(w * z) * hs
    · linear_combination -(w ^ 2) * hs
    · linear_combination -(z ^ 2) * hs
    · linear_combination -(w * z) * hs

/-- The slice of a triple in `𝔰𝔩₂` is a conjugate of the line `(0 1; t 0)` for the trace form. -/
theorem exists_kostantSlice_eq [LieAlgebra.IsSemisimple ℂ Lie] {e h f : Lie}
    (hehf : IsPrincipalSl2Triple e h f) :
    ∃ a : (specialLinear 2).Point, kostantSlice hehf =
      (fun ν ↦ ν ∘ₗ PointDerivation.adjoint a) '' Set.range fun t : ℂ ↦
        traceDual !![0, 1; t, 0] := by
  obtain ⟨B, hB, he, hf⟩ := exists_conjugate_triple hehf.1
  have hA : B.adjugate.det = 1 := by rw [Matrix.det_adjugate, hB, one_pow]
  let a : (specialLinear 2).Point := SpecialLinearFunctions.lift B.adjugate hA
  have hm : ∀ ξ, mat (PointDerivation.adjoint a ξ) = B.adjugate * mat ξ * B := fun ξ ↦ by
    refine (SpecialLinearFunctions.tangentMatrix_adjoint_point a ξ).trans
      ((congrArg (fun M ↦ M * mat ξ * M.adjugate) (show a.mapMatrix
        (SpecialLinearFunctions.generic ℂ 2) = B.adjugate from
          Matrix.ext fun i j ↦ SpecialLinearFunctions.lift_entry _ hA i j)).trans ?_)
    rw [Matrix.adjugate_adjugate _ (by simp), hB]
    simp
  -- the form of `e + x` when `x` is the conjugate of `s f`
  have key : ∀ x s, mat x = (s : ℂ) • (B * !![0, 0; 1, 0] * B.adjugate) →
      killingForm ℂ Lie (e + x) =
        traceDual !![0, 1; 4 * s, 0] ∘ₗ PointDerivation.adjoint a := fun x s hx ↦ by
    refine LinearMap.ext fun ξ ↦ ?_
    rw [killingForm_apply, map_add, LinearMap.comp_apply, ← smul_eq_mul (4 : ℂ),
      ← Matrix.trace_smul, ← smul_mul_assoc, smul_add, he, hx, smul_smul,
      ← smul_mul_assoc, ← Matrix.mul_smul, ← add_mul, ← Matrix.mul_add]
    rw [show !![0, 1; 0, 0] + (4 * s) • !![0, 0; 1, 0] =
        (!![0, 1; 4 * s, 0] : Matrix (Fin 2) (Fin 2) ℂ) by
      ext i j; fin_cases i <;> fin_cases j <;> simp]
    refine Eq.trans ?_ (congrArg (fun M ↦ (!![0, 1; 4 * s, 0] * M).trace) (hm ξ)).symm
    rw [← mul_assoc, Matrix.trace_mul_comm _ B, ← mul_assoc, ← mul_assoc]
  refine ⟨a, Set.ext fun ν ↦ ⟨?_, ?_⟩⟩
  · intro h
    obtain ⟨x, hx, rfl⟩ := (mem_kostantSlice_iff hehf).1 h
    have hcomm : mat f * mat x = mat x * mat f :=
      sub_eq_zero.mp (by rw [← mat_lie, hx, map_zero])
    have hY : (mat (PointDerivation.adjoint a x)) =
        mat (PointDerivation.adjoint a x) 1 0 • !![0, 0; 1, 0] := by
      have hc : (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) *
          mat (PointDerivation.adjoint a x) =
            mat (PointDerivation.adjoint a x) * !![0, 0; 1, 0] := by
        have hfa : B.adjugate * mat f * B = (4 : ℂ) • !![0, 0; 1, 0] := by
          have h1 : B.adjugate * B = 1 := by rw [Matrix.adjugate_mul, hB, one_smul]
          rw [hf, Matrix.mul_smul, Matrix.smul_mul]
          simp only [← mul_assoc, h1, one_mul]
          rw [mul_assoc, h1, mul_one]
        have h4 : ((4 : ℂ) • !![0, 0; 1, 0]) * mat (PointDerivation.adjoint a x) =
            mat (PointDerivation.adjoint a x) * ((4 : ℂ) • !![0, 0; 1, 0]) := by
          have hBB : B * B.adjugate = 1 := by rw [Matrix.mul_adjugate, hB, one_smul]
          rw [hm, ← hfa]
          calc _ = B.adjugate * (mat f * (B * B.adjugate) * mat x) * B := by simp only [mul_assoc]
            _ = B.adjugate * (mat x * (B * B.adjugate) * mat f) * B := by simp [hBB, hcomm]
            _ = _ := by simp only [mul_assoc]
        rw [Matrix.smul_mul, Matrix.mul_smul] at h4
        exact smul_right_injective _ (by norm_num : (4 : ℂ) ≠ 0) h4
      rw [mat_eta (PointDerivation.adjoint a x)] at hc ⊢
      have h00 := congrFun₂ hc 0 0
      have h10 := congrFun₂ hc 1 0
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h10
      have h0 : mat (PointDerivation.adjoint a x) 0 0 = 0 := by linear_combination h10 / 2
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h0, ← h00]
    exact ⟨_, ⟨_, rfl⟩, (key x _ (by
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← hY, hm]
      simp [← mul_assoc, Matrix.mul_adjugate, hB, mul_assoc _ B])).symm⟩
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    refine (mem_kostantSlice_iff hehf).2 ⟨(t / 16) • f, by rw [lie_smul, lie_self, smul_zero], ?_⟩
    rw [key _ (t / 4) (by rw [map_smul, hf, smul_smul]; ring_nf)]
    ring_nf

end GarsideBaxter.MooreTachikawa.SlTwo
