/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Spinors.Irreducible
import Canon.Lemmas.KTheory.Spinors.SpinOrientation
import Mathlib.Analysis.Complex.Circle

/-!
# Uniqueness of equivariant spinors

Two modules of spinors of one representation with one form differ by a unitary map that respects
Clifford multiplication: only a sign of the grading and a character of the group remain.

## Main results

* `FurtherNotions.exists_unitary_spinorModule_gamma`: in orthonormal coordinates every module of spinors
  is the standard one.
* `FurtherNotions.exists_unitary_of_spinorModules`: two modules of spinors of one representation.
-/

noncomputable section

open Matrix KTheory KTheory.Spinors

namespace FurtherNotions

variable {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [MulAction G V] {q : V → ℝ}

/-- Orthonormal coordinates for the form of a module of spinors. -/
theorem exists_spinor_coordinates (S : SpinorModule G V q) :
    ∃ e : V ≃ₗ[ℝ] (Fin (2 * S.m) → ℝ), ∀ v, e v ⬝ᵥ e v = q v := by
  let i₀ : Fin (2 ^ S.m) := ⟨0, Nat.two_pow_pos _⟩
  let ι : V →ₗ[ℝ] EuclideanSpace ℂ (Fin (2 ^ S.m)) :=
    { toFun := fun v => WithLp.toLp 2 (S.clifford v i₀)
      map_add' := fun v w => by rw [map_add]; rfl
      map_smul' := fun r v => by rw [map_smul]; rfl }
  have hι : ∀ v, ‖ι v‖ ^ 2 = q v := fun v => by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Complex.ofReal_injective ?_
    have h := congrFun (congrFun (S.clifford_mul_self v) i₀) i₀
    simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, mul_apply] at h
    rw [← h, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_rhs => rw [← congrFun (congrFun (S.clifford_conjTranspose v) j) i₀]
    rw [conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rfl
  have hinj : Function.Injective ι := (injective_iff_map_eq_zero ι).2 fun v hv => by
    by_contra hne
    have h := S.form_pos v hne
    rw [← hι, hv, norm_zero] at h
    simp at h
  obtain ⟨e, he⟩ := exists_coordinates ι hinj S.finrank_eq
  exact ⟨e, fun v => (he v).trans (hι v)⟩

/-- In orthonormal coordinates a module of spinors is the standard one, up to the sign of the
grading. -/
theorem exists_unitary_spinorModule_gamma (S : SpinorModule G V q) {m : ℕ} (hm : S.m = m)
    (e : V ≃ₗ[ℝ] (Fin (2 * m) → ℝ)) (he : ∀ v, e v ⬝ᵥ e v = q v) :
    ∃ (W : Matrix (Fin (2 ^ S.m)) (Fin (2 ^ m)) ℂ) (σ : ℤˣ), Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
      (∀ v, S.clifford v * W = W * complexGamma m (e v)) ∧
      (S.evenProj - S.oddProj) * W = ((σ : ℤ) : ℂ) • (W * spinorGrading m) := by
  subst hm
  obtain ⟨W, hW, hc⟩ := exists_unitary_complexGamma (S.clifford ∘ₗ e.symm.toLinearMap)
    (fun u => by
      rw [LinearMap.comp_apply, S.clifford_mul_self, ← he]
      simp)
    fun u => S.clifford_conjTranspose _
  have h1 : Wᴴ * W = 1 := mem_unitaryGroup_iff'.1 hW
  have h2 : W * Wᴴ = 1 := mem_unitaryGroup_iff.1 hW
  have hcv : ∀ v, S.clifford v * W = W * complexGamma S.m (e v) := fun v => by
    have h := hc (e v)
    simpa using h
  have hE : (S.evenProj - S.oddProj) * (S.evenProj - S.oddProj) = 1 := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := S.oddProj_mul_self
    rw [mul_sub, sub_mul, sub_mul, h1, h2, h3, h4, sub_zero, zero_sub, sub_neg_eq_add, h5]
  obtain ⟨σ, hσ⟩ := exists_sign_of_anticommute (m := S.m)
    (E := Wᴴ * (S.evenProj - S.oddProj) * W) (fun u => by
      have h3 : complexGamma S.m u = Wᴴ * S.clifford (e.symm u) * W := by
        rw [mul_assoc, hcv, ← mul_assoc, h1, one_mul, LinearEquiv.apply_symm_apply]
      obtain ⟨h4, h5⟩ := S.evenProj_clifford (e.symm u)
      have h6 : (S.evenProj - S.oddProj) * S.clifford (e.symm u) =
          -(S.clifford (e.symm u) * (S.evenProj - S.oddProj)) := by
        rw [sub_mul, mul_sub, h4, h5, neg_sub]
      calc Wᴴ * (S.evenProj - S.oddProj) * W * complexGamma S.m u
          = Wᴴ * (S.evenProj - S.oddProj) * (W * Wᴴ) * S.clifford (e.symm u) * W := by
            rw [h3]; simp only [mul_assoc]
        _ = Wᴴ * ((S.evenProj - S.oddProj) * S.clifford (e.symm u)) * W := by
            rw [h2, mul_one, mul_assoc Wᴴ]
        _ = -(Wᴴ * S.clifford (e.symm u) * (W * Wᴴ) * (S.evenProj - S.oddProj) * W) := by
            rw [h6, h2, mul_one, mul_neg, neg_mul]
            simp only [mul_assoc]
        _ = _ := by rw [h3]; simp only [mul_assoc])
    (by
      calc Wᴴ * (S.evenProj - S.oddProj) * W * (Wᴴ * (S.evenProj - S.oddProj) * W)
          = Wᴴ * (S.evenProj - S.oddProj) * (W * Wᴴ) * (S.evenProj - S.oddProj) * W := by
            simp only [mul_assoc]
        _ = Wᴴ * ((S.evenProj - S.oddProj) * (S.evenProj - S.oddProj)) * W := by
            rw [h2, mul_one, mul_assoc Wᴴ]
        _ = 1 := by rw [hE, mul_one, h1])
  refine ⟨W, σ, h1, h2, hcv, ?_⟩
  calc (S.evenProj - S.oddProj) * W = W * Wᴴ * (S.evenProj - S.oddProj) * W := by rw [h2, one_mul]
    _ = W * (Wᴴ * (S.evenProj - S.oddProj) * W) := by simp only [mul_assoc]
    _ = _ := by rw [hσ, mul_smul_comm]

/-- **Spinors are unique** up to the sign of the grading and a character of the group: a unitary map
of two modules of spinors of one representation respects Clifford multiplication, and the gradings
and the actions of the group up to these. -/
theorem exists_unitary_of_spinorModules (S S' : SpinorModule G V q) :
    ∃ (U : Matrix (Fin (2 ^ S'.m)) (Fin (2 ^ S.m)) ℂ) (σ : ℤˣ) (χ : G →* Circle),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ Continuous χ ∧ (∀ v, S'.clifford v * U = U * S.clifford v) ∧
      (S'.evenProj - S'.oddProj) * U = ((σ : ℤ) : ℂ) • (U * (S.evenProj - S.oddProj)) ∧
      ∀ g, S'.rep g * U = (χ g : ℂ) • (U * S.rep g) := by
  obtain ⟨e, he⟩ := exists_spinor_coordinates S
  have hm : S'.m = S.m := by
    have h := S.finrank_eq.symm.trans S'.finrank_eq
    omega
  obtain ⟨W, σ, h1, h2, hc, hE⟩ := exists_unitary_spinorModule_gamma S rfl e he
  obtain ⟨W', σ', h1', h2', hc', hE'⟩ := exists_unitary_spinorModule_gamma S' hm e he
  have hcW : ∀ v, complexGamma S.m (e v) * Wᴴ = Wᴴ * S.clifford v := fun v => by
    calc complexGamma S.m (e v) * Wᴴ = Wᴴ * (W * complexGamma S.m (e v)) * Wᴴ := by
          rw [← mul_assoc, h1, one_mul]
      _ = Wᴴ * S.clifford v * (W * Wᴴ) := by rw [← hc]; simp only [mul_assoc]
      _ = _ := by rw [h2, mul_one]
  have hEW : spinorGrading S.m * Wᴴ = ((σ : ℤ) : ℂ) • (Wᴴ * (S.evenProj - S.oddProj)) := by
    have hσ : ((σ : ℤ) : ℂ) * ((σ : ℤ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> norm_num
    calc spinorGrading S.m * Wᴴ
        = ((σ : ℤ) : ℂ) • (Wᴴ * (((σ : ℤ) : ℂ) • (W * spinorGrading S.m)) * Wᴴ) := by
          rw [mul_smul_comm, smul_mul_assoc, smul_smul, hσ, one_smul, ← mul_assoc, h1, one_mul]
      _ = ((σ : ℤ) : ℂ) • (Wᴴ * (S.evenProj - S.oddProj) * (W * Wᴴ)) := by
          rw [← hE]; simp only [mul_assoc]
      _ = _ := by rw [h2, mul_one]
  set U := W' * Wᴴ with hU
  have hUU : Uᴴ * U = 1 := by
    rw [hU, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc W'ᴴ, h1', Matrix.one_mul, h2]
  have hUU' : U * Uᴴ = 1 := by
    rw [hU, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ,
      h1, Matrix.one_mul, h2']
  have hUc : ∀ v, S'.clifford v * U = U * S.clifford v := fun v => by
    rw [hU, ← Matrix.mul_assoc, hc', Matrix.mul_assoc, hcW, Matrix.mul_assoc]
  have hUE : (S'.evenProj - S'.oddProj) * U =
      (((σ * σ' : ℤˣ) : ℤ) : ℂ) • (U * (S.evenProj - S.oddProj)) := by
    rw [hU, ← Matrix.mul_assoc, hE', Matrix.smul_mul, Matrix.mul_assoc, hEW, Matrix.mul_smul,
      smul_smul, ← Matrix.mul_assoc, Units.val_mul, Int.cast_mul, mul_comm]
  clear_value U
  have hUc' : ∀ v, S.clifford v * Uᴴ = Uᴴ * S'.clifford v := fun v => by
    have h := congrArg conjTranspose (hUc v)
    rwa [conjTranspose_mul, conjTranspose_mul, S.clifford_conjTranspose, S'.clifford_conjTranspose,
      eq_comm] at h
  let R : G → Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) ℂ := fun g => Uᴴ * S'.rep g * U
  let Y : G → Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) ℂ := fun g => S.rep g⁻¹ * R g
  have hR : ∀ g h, R (g * h) = R g * R h := fun g h => by
    calc Uᴴ * S'.rep (g * h) * U = Uᴴ * S'.rep g * (U * Uᴴ) * (S'.rep h * U) := by
          rw [map_mul, hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [R, Matrix.mul_assoc]
  have hRc : ∀ g v, R g * S.clifford v = S.clifford (g • v) * R g := fun g v => by
    calc Uᴴ * S'.rep g * U * S.clifford v = Uᴴ * (S'.rep g * S'.clifford v) * U := by
          rw [Matrix.mul_assoc, ← hUc]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * S'.clifford (g • v) * S'.rep g * U := by
          rw [S'.rep_clifford]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [← hUc']; simp only [R, Matrix.mul_assoc]
  have hY : ∀ g, ∃ r : ℂ, Y g = r • 1 := fun g => by
    have hYc : ∀ v, Y g * S.clifford v = S.clifford v * Y g := fun v => by
      rw [show Y g = S.rep g⁻¹ * R g from rfl, mul_assoc, hRc, ← mul_assoc, S.rep_clifford,
        inv_smul_smul, mul_assoc]
    obtain ⟨r, hr⟩ := exists_smul_one_of_commute_complexGamma (X := Wᴴ * Y g * W) fun u => by
      have hu := hcW (e.symm u)
      have hu' := hc (e.symm u)
      rw [LinearEquiv.apply_symm_apply] at hu hu'
      calc Wᴴ * Y g * W * complexGamma S.m u = Wᴴ * (Y g * S.clifford (e.symm u)) * W := by
            rw [mul_assoc, ← hu']; simp only [mul_assoc]
        _ = Wᴴ * S.clifford (e.symm u) * Y g * W := by rw [hYc]; simp only [mul_assoc]
        _ = _ := by rw [← hu]; simp only [mul_assoc]
    refine ⟨r, ?_⟩
    calc Y g = W * Wᴴ * Y g * (W * Wᴴ) := by rw [h2, one_mul, mul_one]
      _ = W * (Wᴴ * Y g * W) * Wᴴ := by simp only [mul_assoc]
      _ = r • 1 := by rw [hr, mul_smul_comm, smul_mul_assoc, mul_one, h2]
  choose r hr using hY
  have hY0 : ∀ g, Y g ⟨0, Nat.two_pow_pos _⟩ ⟨0, Nat.two_pow_pos _⟩ = r g := fun g => by
    rw [hr, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one]
  have hinj : ∀ a b : ℂ, a • (1 : Matrix (Fin (2 ^ S.m)) (Fin (2 ^ S.m)) ℂ) = b • 1 → a = b :=
    fun a b h => by
      have h := congrFun (congrFun h ⟨0, Nat.two_pow_pos _⟩) ⟨0, Nat.two_pow_pos _⟩
      simpa using h
  have hmul : ∀ g h, r (g * h) = r g * r h := fun g h => hinj _ _ <| by
    calc r (g * h) • 1 = S.rep h⁻¹ * (S.rep g⁻¹ * R g) * R h := by
          rw [← hr, show Y (g * h) = S.rep (g * h)⁻¹ * R (g * h) from rfl, hR,
            _root_.mul_inv_rev, map_mul]
          simp only [mul_assoc]
      _ = r g • Y h := by
          rw [show S.rep g⁻¹ * R g = r g • 1 from hr g, mul_smul_comm, mul_one, smul_mul_assoc]
      _ = _ := by rw [hr, smul_smul]
  have hRr : ∀ g, R g = r g • S.rep g := fun g => by
    calc R g = S.rep g * Y g := by
          rw [show Y g = S.rep g⁻¹ * R g from rfl, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one,
            one_mul]
      _ = _ := by rw [hr, mul_smul_comm, mul_one]
  have hnorm : ∀ g, ‖r g‖ = 1 := fun g => by
    have hYg : Y g ∈ unitaryGroup (Fin (2 ^ S.m)) ℂ := by
      refine mul_mem (S.rep_mem_unitary _) (mem_unitaryGroup_iff'.2 ?_)
      rw [star_eq_conjTranspose]
      calc (Uᴴ * S'.rep g * U)ᴴ * (Uᴴ * S'.rep g * U)
          = Uᴴ * ((S'.rep g)ᴴ * (U * Uᴴ) * S'.rep g) * U := by
            simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = 1 := by
            rw [hUU', Matrix.mul_one, ← star_eq_conjTranspose,
              mem_unitaryGroup_iff'.1 (S'.rep_mem_unitary g), Matrix.mul_one, hUU]
    have h := mem_unitaryGroup_iff.1 hYg
    rw [hr, star_smul, star_one, smul_mul_smul_comm, mul_one, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq] at h
    have h' := hinj _ 1 (h.trans (one_smul _ _).symm)
    have h'' : ‖r g‖ ^ 2 = 1 := by exact_mod_cast h'
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h''
  have hcont : Continuous r := by
    have h : r = fun g => ((S.rep g)ᴴ * (Uᴴ * S'.rep g * U)) ⟨0, Nat.two_pow_pos _⟩
        ⟨0, Nat.two_pow_pos _⟩ := funext fun g => by
      have hg : S.rep g⁻¹ = (S.rep g)ᴴ := by
        calc S.rep g⁻¹ = S.rep g⁻¹ * (S.rep g * star (S.rep g)) := by
              rw [mem_unitaryGroup_iff.1 (S.rep_mem_unitary g), mul_one]
          _ = _ := by rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]; rfl
      rw [← hY0, ← hg]
    rw [h]
    exact (S.continuous_rep.matrix_conjTranspose.matrix_mul ((continuous_const.matrix_mul
      S'.continuous_rep).matrix_mul continuous_const)).matrix_elem _ _
  let χ : G →* Circle := MonoidHom.mk' (fun g => ⟨r g, mem_sphere_zero_iff_norm.2 (hnorm g)⟩)
    fun g h => Circle.ext (hmul g h)
  refine ⟨U, σ * σ', χ, hUU, hUU', Continuous.subtype_mk hcont _, hUc, hUE, fun g => ?_⟩
  calc S'.rep g * U = U * Uᴴ * S'.rep g * U := by rw [hUU', Matrix.one_mul]
    _ = U * R g := by simp only [R, Matrix.mul_assoc]
    _ = _ := by rw [hRr, Matrix.mul_smul]; rfl

end FurtherNotions
