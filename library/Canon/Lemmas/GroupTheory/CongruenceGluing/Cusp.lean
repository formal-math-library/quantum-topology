/-
Power quotients of Kleinian groups along rank-two cusps.
-/
import Canon.Lemmas.GroupTheory.CongruenceGluing.Linear
import Canon.Torsion.Adjoint
import Mathlib.Analysis.Complex.Basic

/-!
# Power quotients of Kleinian groups along rank-two cusps

A finitely generated subgroup of `PSL(2, ℂ)` with finitely many parabolic subgroups of rank two,
each consisting of all the elements of the group that are translations at its fixed point, has
power quotients for them.  The representation used is the sum of the adjoint representation and
its complex conjugate: it is faithful and makes both coordinates of a translation with respect
to a basis of the cusp lattice linear in the matrix entries.

* `Hyperbolic.adjointPSL_injective`: the adjoint representation is faithful.
* `Hyperbolic.hasPowerQuotients_of_cusps`: the theorem.
-/

open Matrix ComplexConjugate
open scoped MatrixGroups

namespace Hyperbolic

/-- The adjoint representation of `PSL(2, ℂ)` is faithful. -/
theorem adjointPSL_injective : Function.Injective adjointPSL := by
  refine (injective_iff_map_eq_one _).2 fun g hg => ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
  have h : adjointMatrixHom g = 1 := congrArg Units.val hg
  have h01 : g 0 1 = 0 := by simpa [adjointMatrixHom] using congrFun (congrFun h 0) 2
  have h10 : g 1 0 = 0 := by simpa [adjointMatrixHom] using congrFun (congrFun h 2) 0
  have h00 : g 0 0 ^ 2 = 1 := by simpa [adjointMatrixHom] using congrFun (congrFun h 0) 0
  have hd : g 0 0 * g 1 1 = 1 := by
    simpa [adjointMatrixHom, h01, h10] using congrFun (congrFun h 1) 1
  have heq : g 1 1 = g 0 0 := by linear_combination g 0 0 * hd - g 1 1 * h00
  rw [QuotientGroup.eq_one_iff]
  refine Matrix.SpecialLinearGroup.mem_center_iff.2 ⟨g 0 0, by simpa using h00, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h01, h10, heq]

/-- The matrix of an upper unitriangular element in the adjoint representation. -/
theorem adjointPSL_coe_of_unitriangular {M : SL(2, ℂ)} (h00 : M 0 0 = 1) (h10 : M 1 0 = 0) :
    (adjointPSL (M : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) =
      !![1, -2 * M 0 1, -M 0 1 ^ 2; 0, 1, M 0 1; 0, 0, 1] := by
  have h11 : M 1 1 = 1 := by
    have h := M.2
    rw [Matrix.det_fin_two] at h
    linear_combination h + M 0 1 * h10 - M 1 1 * h00
  change adjointMatrixHom M = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjointMatrixHom, h00, h10, h11]

variable {H : Type*} [Group H] [Group.FG H] {J : Type*} [Finite J]

/-- **Congruence quotients along cusps.**  A finitely generated group of orientation preserving
isometries of hyperbolic space has power quotients for finitely many parabolic subgroups of rank
two that contain all its translations at their fixed points: the `A j` move the fixed points to
infinity, where the subgroups are the translations by the lattices spanned by `ω j`. -/
theorem hasPowerQuotients_of_cusps (ρ : H →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
    (hρ : Function.Injective ρ) (A : J → Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
    (ω : J → Fin 2 → ℂ) (hω : ∀ j, (ω j 0 * conj (ω j 1)).im ≠ 0)
    (e : J → Multiplicative (Fin 2 → ℤ) →* H)
    (he : ∀ j a, ∃ M : SL(2, ℂ),
      (M : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = (A j)⁻¹ * ρ (e j a) * A j ∧
        M 0 0 = 1 ∧ M 1 0 = 0 ∧
        M 0 1 = (Multiplicative.toAdd a 0 : ℂ) * ω j 0 + (Multiplicative.toAdd a 1 : ℂ) * ω j 1)
    (hmax : ∀ j h (M : SL(2, ℂ)),
      (M : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = (A j)⁻¹ * ρ h * A j →
        M 0 0 = 1 → M 1 0 = 0 → h ∈ (e j).range) :
    Group.HasPowerQuotients fun j => (e j).range := by
  classical
  let Ad : H →* Matrix (Fin 3) (Fin 3) ℂ := (Units.coeHom _).comp (adjointPSL.comp ρ)
  let f : H →* Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ :=
    { toFun := fun h => fromBlocks (Ad h) 0 0 ((starRingEnd ℂ).mapMatrix (Ad h))
      map_one' := by rw [map_one, map_one, fromBlocks_one]
      map_mul' := fun g h => by simp [fromBlocks_multiply] }
  -- the two blocks in the coordinates of a cusp
  let C : J → Matrix (Fin 3) (Fin 3) ℂ := fun j => (adjointPSL (A j) : Matrix (Fin 3) (Fin 3) ℂ)
  let D : J → Matrix (Fin 3) (Fin 3) ℂ := fun j =>
    (adjointPSL (A j)⁻¹ : Matrix (Fin 3) (Fin 3) ℂ)
  have hframe : ∀ j h, D j * Ad h * C j =
      (adjointPSL ((A j)⁻¹ * ρ h * A j) : Matrix (Fin 3) (Fin 3) ℂ) := fun j h => by
    simp only [C, D, Ad, MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply, map_mul,
      Units.val_mul]
  have hCD : ∀ j, C j * D j = 1 := fun j => by
    simp only [C, D, map_inv]
    exact Units.mul_inv _
  let first : J → Fin 3 → Fin 3 → Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ →ₗ[ℂ] ℂ :=
    fun j r s =>
    { toFun := fun M => (D j * M.toBlocks₁₁ * C j) r s
      map_add' := fun M M' => by
        rw [show (M + M').toBlocks₁₁ = M.toBlocks₁₁ + M'.toBlocks₁₁ from rfl, mul_add, add_mul]
        rfl
      map_smul' := fun c M => by
        rw [show (c • M).toBlocks₁₁ = c • M.toBlocks₁₁ from rfl, Matrix.mul_smul,
          Matrix.smul_mul]
        rfl }
  let second : J → Fin 3 → Fin 3 → Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ →ₗ[ℂ] ℂ :=
    fun j r s =>
    { toFun := fun M => ((starRingEnd ℂ).mapMatrix (D j) * M.toBlocks₂₂ *
        (starRingEnd ℂ).mapMatrix (C j)) r s
      map_add' := fun M M' => by
        rw [show (M + M').toBlocks₂₂ = M.toBlocks₂₂ + M'.toBlocks₂₂ from rfl, mul_add, add_mul]
        rfl
      map_smul' := fun c M => by
        rw [show (c • M).toBlocks₂₂ = c • M.toBlocks₂₂ from rfl, Matrix.mul_smul,
          Matrix.smul_mul]
        rfl }
  have hfirst : ∀ j r s h, first j r s (f h) = (D j * Ad h * C j) r s := fun _ _ _ _ => rfl
  have hsecond : ∀ j r s h, second j r s (f h) = conj ((D j * Ad h * C j) r s) := by
    intro j r s h
    change ((starRingEnd ℂ).mapMatrix (D j) * (starRingEnd ℂ).mapMatrix (Ad h) *
      (starRingEnd ℂ).mapMatrix (C j)) r s = _
    rw [← map_mul, ← map_mul]
    rfl
  let δ : J → ℂ := fun j => ω j 0 * conj (ω j 1) - conj (ω j 0) * ω j 1
  have hδ : ∀ j, δ j ≠ 0 := fun j h => hω j (by
    have h' := congrArg Complex.im h
    simp only [δ, Complex.sub_im, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.zero_im] at h' ⊢
    linarith)
  let ℓ : J → Fin 2 → Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ →ₗ[ℂ] ℂ := fun j =>
    ![(δ j)⁻¹ • (conj (ω j 1) • first j 1 2 - ω j 1 • second j 1 2),
      (δ j)⁻¹ • (ω j 0 • second j 1 2 - conj (ω j 0) • first j 1 2)]
  refine Group.hasPowerQuotients_of_unipotent f ?_ e ℓ ?_ 3 ?_ ?_
  · intro g h hgh
    refine hρ (adjointPSL_injective (Units.ext ?_))
    simpa [f, Ad] using congrArg Matrix.toBlocks₁₁ hgh
  · intro j a i
    obtain ⟨M, hM, h00, h10, h01⟩ := he j a
    have h1 : (D j * Ad (e j a) * C j) 1 2 = M 0 1 := by
      rw [hframe, ← hM, adjointPSL_coe_of_unitriangular h00 h10]
      simp
    fin_cases i
    all_goals
      simp only [ℓ, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one,
        LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul, hfirst, hsecond, h1, h01, map_add,
        map_mul, map_intCast]
      rw [inv_mul_eq_iff_eq_mul₀ (hδ j)]
      ring
  · intro j a
    obtain ⟨M, hM, h00, h10, -⟩ := he j a
    let N : Matrix (Fin 3) (Fin 3) ℂ := D j * Ad (e j a) * C j - 1
    have hN : N ^ 3 = 0 := by
      simp only [N, hframe, ← hM, adjointPSL_coe_of_unitriangular h00 h10]
      ext r s
      fin_cases r <;> fin_cases s <;>
        simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
    have hDC : D j * C j = 1 := mul_eq_one_comm.1 (hCD j)
    have hDC' : ∀ X, D j * (C j * X) = X := fun X => by rw [← mul_assoc, hDC, one_mul]
    have hAd : Ad (e j a) - 1 = C j * N * D j := by
      calc Ad (e j a) - 1 = (C j * D j) * Ad (e j a) * (C j * D j) - C j * D j := by simp [hCD]
        _ = C j * N * D j := by simp only [N, mul_sub, sub_mul, mul_assoc, one_mul]
    have hpow : (Ad (e j a) - 1) ^ 3 = 0 := by
      rw [hAd, show (C j * N * D j) ^ 3 = C j * N ^ 3 * D j by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc, hDC'], hN]
      simp
    have hsub : f (e j a) - 1 = fromBlocks (Ad (e j a) - 1) 0 0
        ((starRingEnd ℂ).mapMatrix (Ad (e j a) - 1)) := by
      rw [map_sub, map_one, ← fromBlocks_one]
      ext (r | r) (s | s) <;> simp [f, Matrix.one_apply]
    rw [hsub, show ∀ (X : Matrix (Fin 3) (Fin 3) ℂ) (Y : Matrix (Fin 3) (Fin 3) ℂ),
      (fromBlocks X 0 0 Y) ^ 3 = fromBlocks (X ^ 3) 0 0 (Y ^ 3) from fun X Y => by
        simp [pow_succ, fromBlocks_multiply], ← map_pow, hpow, map_zero]
    simp
  · intro j h hh
    have hker : ∀ L : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ →ₗ[ℂ] ℂ,
        (∀ a, L (f (e j a)) = 0) → L (f h) = 0 := fun L hL =>
      LinearMap.mem_ker.1 (Submodule.span_le (p := LinearMap.ker L).2 (by
        rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
        exact hL a) hh)
    have hlow := hker (first j 2 0) fun a => by
      obtain ⟨M, hM, h00, h10, -⟩ := he j a
      rw [hfirst, hframe, ← hM, adjointPSL_coe_of_unitriangular h00 h10]
      simp
    have hdiag := hker (first j 0 0 - first j 1 1) fun a => by
      obtain ⟨M, hM, h00, h10, -⟩ := he j a
      rw [LinearMap.sub_apply, hfirst, hfirst, hframe, ← hM,
        adjointPSL_coe_of_unitriangular h00 h10]
      simp
    obtain ⟨M, hM⟩ := QuotientGroup.mk_surjective ((A j)⁻¹ * ρ h * A j)
    rw [LinearMap.sub_apply, hfirst, hfirst, hframe, ← hM] at hdiag
    rw [hfirst, hframe, ← hM] at hlow
    change adjointMatrixHom M 2 0 = 0 at hlow
    change adjointMatrixHom M 0 0 - adjointMatrixHom M 1 1 = 0 at hdiag
    have h10 : M 1 0 = 0 := by simpa [adjointMatrixHom] using hlow
    have hdet : M 0 0 * M 1 1 = 1 := by
      have hM2 := M.2
      rw [Matrix.det_fin_two] at hM2
      linear_combination hM2 + M 0 1 * h10
    have h00 : M 0 0 ^ 2 = 1 := by
      simpa [adjointMatrixHom, h10, hdet, sub_eq_zero] using hdiag
    rcases sq_eq_one_iff.1 h00 with h1 | h1
    · exact hmax j h M hM h1 h10
    · refine hmax j h (-M) ?_ (by simp [h1]) (by simp [h10])
      rw [← hM, QuotientGroup.eq]
      refine Matrix.SpecialLinearGroup.mem_center_iff.2 ⟨-1, by simp, ?_⟩
      rw [inv_neg, neg_mul, inv_mul_cancel]
      ext r s
      fin_cases r <;> fin_cases s <;> simp

end Hyperbolic
