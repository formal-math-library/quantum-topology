import Canon.FurtherNotions.AffineHilbertRep
import Canon.Lemmas.FurtherNotions.AffineHilbertRep.CanonicalForm

/-!
# The form of Graham and Lehrer

The product of two diagrams `D`, `D'` from `t` to `n` points is the coefficient of `D* ∘ D'` at the
generator of the cell module `W_{t,z}(t)`, where each erased circle counts the loop value. The cell
modules carry a positive semidefinite invariant form exactly when this one is.

## Main results

* `FurtherNotions.carriesPositiveCellForm_iff_grahamLehrer`
-/

namespace FurtherNotions

open AnnularTL
open scoped ComplexOrder

variable {t : ℕ} {z : ℂˣ} {δ : ℝ}

/-- A cell module with curves through carries a positive form only if `z` has modulus one. -/
theorem CarriesPositiveCellForm.norm_eq_one (h : CarriesPositiveCellForm t z δ) (ht : 0 < t) :
    ‖(z : ℂ)‖ = 1 := by
  obtain ⟨B, hB, -, h1⟩ := h
  have h := hB t t (Diagram.rotation t 1) (CellModule.value z (Diagram.id t))
    (CellModule.value z (Diagram.id t))
  rw [CellForm.adjoint_rotation, CellForm.act_rotation _ ht, CellForm.act_rotation _ ht,
    map_smulₛₗ, LinearMap.smul_apply, map_smul, h1, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    zpow_one, zpow_neg_one, Units.val_inv_eq_inv_val] at h
  have h2 : (starRingEnd ℂ) (z : ℂ) * z = 1 := by rw [h, inv_mul_cancel₀ z.ne_zero]
  rw [Complex.conj_mul'] at h2
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast h2)

/-- The value of a closed curve around the hole is real when the cell modules carry a positive
form. -/
theorem CarriesPositiveCellForm.conj_add_inv (h : CarriesPositiveCellForm t z δ) :
    (starRingEnd ℂ) ((z : ℂ) + (z⁻¹ : ℂˣ)) = (z : ℂ) + (z⁻¹ : ℂˣ) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · obtain ⟨B, hB, -, h1⟩ := h
    have h2 := hB 0 0 (Diagram.concentric 1) (CellModule.value z (Diagram.id 0))
      (CellModule.value z (Diagram.id 0))
    have h3 : CellModule.act δ z (Diagram.concentric 1) (CellModule.value z (Diagram.id 0)) =
        ((z : ℂ) + (z⁻¹ : ℂˣ)) • CellModule.value z (Diagram.id 0) := by
      have ht : ∀ D : Diagram 0 0, D.throughCount = 0 := fun D =>
        (Diagram.throughCount_eq_iff _).2 fun x => x.2.elim0
      rw [CellModule.act_value, Diagram.circles_id_right, pow_zero, one_smul, Diagram.comp_id,
        CellModule.value, dif_pos (ht _), CellModule.value, dif_pos (ht _), smul_smul, ← pow_succ']
      refine congrArg₂ (· • ·) rfl (congrArg _ (CellDiagram.ext (Diagram.ext ?_ rfl)))
      exact funext fun x => by rcases x with x | x <;> exact x.2.elim0
    have h4 : (Diagram.concentric 1).adjoint = Diagram.concentric 1 :=
      Diagram.ext (funext fun x => by rcases x with x | x <;> exact x.2.elim0) rfl
    rw [h4, h3, map_smulₛₗ, LinearMap.smul_apply, map_smul, h1, smul_eq_mul, smul_eq_mul, mul_one,
      mul_one] at h2
    exact h2
  · rw [Units.val_inv_eq_inv_val, Complex.inv_eq_conj (h.norm_eq_one ht), map_add,
      Complex.conj_conj, add_comm]

/-- **The form of Graham and Lehrer.** The cell modules `W_{t,z}` carry a positive semidefinite
invariant form exactly when the products `δ ^ circles • (coefficient of D* ∘ D' at the generator)`
of diagrams give one: `z` has modulus one, or `t = 0` and `z + z⁻¹` is real, and no combination of
diagrams has a negative square. -/
theorem carriesPositiveCellForm_iff_grahamLehrer :
    CarriesPositiveCellForm t z δ ↔ (0 < t → ‖(z : ℂ)‖ = 1) ∧
      (starRingEnd ℂ) ((z : ℂ) + (z⁻¹ : ℂˣ)) = (z : ℂ) + (z⁻¹ : ℂˣ) ∧
      ∀ (n : ℕ) (c : CellDiagram t n →₀ ℂ),
        0 ≤ c.sum fun D a => c.sum fun D' b => (starRingEnd ℂ) a * b *
          ((δ : ℂ) ^ D.diagram.adjoint.circles D'.diagram *
            generatorCoeff t z (CellModule.value z (D.diagram.adjoint.comp D'.diagram))) := by
  constructor
  · intro h
    refine ⟨h.norm_eq_one, h.conj_add_inv, fun n c => ?_⟩
    have hz := h.norm_eq_one
    obtain ⟨B, hB, hpos, h1⟩ := h
    rw [← canonicalForm_mk hz, ← eq_canonicalForm hz hB h1]
    exact Complex.nonneg_iff.2 ⟨(hpos _ _).1, (hpos _ _).2.symm⟩
  · rintro ⟨hz, hr, h⟩
    refine ⟨canonicalForm δ hz, fun n p a v w => canonicalForm_act hz hr a v w, fun n v => ?_,
      canonicalForm_id hz hr⟩
    obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    have h1 := Complex.nonneg_iff.1 (h n c)
    rw [← canonicalForm_mk hz] at h1
    exact ⟨h1.1, h1.2.symm⟩

end FurtherNotions
