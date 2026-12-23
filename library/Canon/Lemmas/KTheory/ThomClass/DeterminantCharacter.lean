/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.CharacterInjective
import Mathlib.Analysis.Complex.Circle

/-!
# Characters from determinants

If two representations of a compact group differ on a circle by one character, then the quotient of
their determinants is a character of the group that restricts to it.

## Main results

* `KTheory.exists_character_of_trace`: the character.
-/

open Matrix Topology

namespace KTheory

variable {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]

omit [IsTopologicalGroup L] in
/-- The angle of a continuous homomorphism to the nonzero numbers. -/
theorem exists_angle_character {δ : L →* ℂ} (hδ : Continuous δ) :
    ∃ χ : L →ₜ* Circle, ∀ l, ‖δ l‖ = 1 → (χ l : ℂ) = δ l := by
  have h₀ (l : L) : (‖δ l‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 ((Group.isUnit l).map δ).ne_zero)
  have hc (l : L) : δ l / ‖δ l‖ ∈ Submonoid.unitSphere ℂ := mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (by exact_mod_cast h₀ l)])
  exact ⟨
    { toFun := fun l => ⟨δ l / ‖δ l‖, hc l⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun l l' => Subtype.ext (by
        show δ (l * l') / ‖δ (l * l')‖ = δ l / ‖δ l‖ * (δ l' / ‖δ l'‖)
        rw [map_mul, norm_mul, Complex.ofReal_mul, mul_div_mul_comm])
      continuous_toFun := (hδ.div (Complex.continuous_ofReal.comp hδ.norm) h₀).subtype_mk _ },
    fun l hl => by
      show δ l / ‖δ l‖ = δ l
      rw [hl, Complex.ofReal_one, div_one]⟩

/-- **A character from a difference of representations**: two representations that on a circle
differ by the inverse have the quotient of their determinants as a character. -/
theorem exists_character_of_trace {s : Circle →* L} (hs : Continuous s) {k m : ℕ}
    {ρ : L →* Matrix (Fin k) (Fin k) ℂ} (hρ : Continuous ρ) {π : L →* Matrix (Fin m) (Fin m) ℂ}
    (hπ : Continuous π) (h : ∀ z : Circle, (ρ (s z)).trace = (π (s z)).trace + (z⁻¹ : Circle)) :
    ∃ χ : L →ₜ* Circle, ∀ z, χ (s z) = z⁻¹ := by
  let δ : L →* ℂ :=
    { toFun := fun l => (ρ l).det * (π l⁻¹).det
      map_one' := by simp
      map_mul' := fun l l' => by
        rw [_root_.mul_inv_rev, map_mul, map_mul, det_mul, det_mul]
        ring }
  have hδ : Continuous δ := hρ.matrix_det.mul (hπ.comp continuous_inv).matrix_det
  obtain ⟨χ, hχ⟩ := exists_angle_character hδ
  suffices hz : ∀ z, δ (s z) = (z⁻¹ : Circle) from
    ⟨χ, fun z => Subtype.ext ((hχ _ (by rw [hz]; exact Circle.norm_coe _)).trans (hz z))⟩
  -- on the circle the representation is the sum of the other and the inverse
  let ι : Circle →* Matrix (Fin 1) (Fin 1) ℂ :=
    { toFun := fun z => ((z⁻¹ : Circle) : ℂ) • 1
      map_one' := by simp
      map_mul' := fun z z' => by rw [smul_mul_smul_comm, mul_one, _root_.mul_inv, Circle.coe_mul] }
  have hc : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
  have hι : Continuous ι := (hc.comp continuous_inv).smul continuous_const
  let P := (EquivariantIdempotent.ofRep (1 : Circle →* (ℂ →ₐ[ℂ] ℂ)) (π.comp s) (hπ.comp hs)).sum
    (EquivariantIdempotent.ofRep 1 ι hι)
  have hP (z : Circle) : P.rep z = reindex finSumFinEquiv finSumFinEquiv
    (fromBlocks (π (s z)) 0 0 (ι z)) := rfl
  obtain ⟨u, v, hvu, huv, hu, -⟩ := exists_intertwiner_of_trace_eq (θ := ρ.comp s) (hρ.comp hs)
    P.continuous_rep fun z => by
      refine (h z).trans (Eq.trans ?_ (congrArg Matrix.trace (hP z)).symm)
      refine Eq.trans ?_ (Equiv.sum_comp finSumFinEquiv.symm
        fun i => fromBlocks (π (s z)) 0 0 (ι z) i i).symm
      rw [Fintype.sum_sum_type]
      simp [ι, Matrix.trace]
  intro z
  have hdet : (ρ (s z)).det = (π (s z)).det * (z⁻¹ : Circle) := by
    have h₁ : ρ (s z) = v * P.rep z * u := by
      rw [Matrix.mul_assoc, hu, ← Matrix.mul_assoc, hvu, Matrix.one_mul]
      rfl
    rw [h₁, det_conj_of_mul_eq_one hvu huv]
    have h₂ := det_submatrix_equiv_self finSumFinEquiv.symm (fromBlocks (π (s z)) 0 0 (ι z))
    rw [det_fromBlocks_zero₂₁] at h₂
    refine (congrArg det (hP z)).trans (h₂.trans ?_)
    simp [ι]
  have hinv : (π (s z)).det * (π (s z)⁻¹).det = 1 := by
    rw [← det_mul, ← map_mul, mul_inv_cancel, map_one, det_one]
  show (ρ (s z)).det * (π (s z)⁻¹).det = _
  rw [hdet, mul_right_comm, hinv, one_mul]

end KTheory
