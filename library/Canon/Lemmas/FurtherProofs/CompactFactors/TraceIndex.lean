/-
The index of a representation of a simple Lie algebra.
-/
import Canon.Lemmas.Gauge.Sl2Trace
import Canon.Lemmas.FurtherProofs.CompactFactors.NormalizedForm

/-!
# The index of a representation of a simple Lie algebra

The trace form of a faithful representation of a simple Lie algebra by matrices is a natural
multiple of the invariant form for which long roots have square length two: on the coroot of a long
root the latter is two, and the former is twice a natural number.

## Main results

* `FurtherProofs.CompactFactors.exists_trace_mul_eq`
-/

open Module LieAlgebra LieAlgebra.IsKilling

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace FurtherProofs.CompactFactors

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]

/-- The square lengths of a root and of its coroot in the Killing form. -/
theorem killingForm_coroot_mul_dualForm {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
    {α : LieModule.Weight ℂ H L} (hα : α.IsNonZero) :
    killingForm ℂ L (coroot α) (coroot α) *
      H.dualForm (killingForm ℂ L) α.toLinear α.toLinear = 4 := by
  let t := (cartanEquivDual H).symm α.toLinear
  have ht : α t ≠ 0 := root_apply_cartanEquivDual_symm_ne_zero hα
  have hd : H.dualForm (killingForm ℂ L) α.toLinear α.toLinear = α t := by
    have h := dualForm_apply_apply (bijective_killingForm H) t t
    have ht : (killingForm ℂ L).compl₁₂ (H.incl : H →ₗ[ℂ] L) (H.incl : H →ₗ[ℂ] L) t =
      α.toLinear := (cartanEquivDual H).apply_symm_apply _
    rwa [ht] at h
  have hc : killingForm ℂ L (coroot α) (coroot α) = 2 • (α t)⁻¹ • (2 : ℂ) :=
    (traceForm_coroot α (coroot α)).trans (by rw [root_apply_coroot hα])
  rw [hd, hc, nsmul_eq_mul, smul_eq_mul]
  push_cast
  field_simp
  norm_num

/-- The trace form of a representation by matrices. -/
def matrixTraceForm {L : Type*} [LieRing L] [LieAlgebra ℂ L] {n : Type*} [Fintype n] [DecidableEq n]
    (φ : L →ₗ⁅ℂ⁆ Matrix n n ℂ) : LinearMap.BilinForm ℂ L :=
  ((LinearMap.mul ℂ (Matrix n n ℂ)).compr₂ (Matrix.traceLinearMap n ℂ ℂ)).compl₁₂
    (φ : L →ₗ[ℂ] Matrix n n ℂ) (φ : L →ₗ[ℂ] Matrix n n ℂ)

omit [FiniteDimensional ℂ L] [IsKilling ℂ L] in
/-- The trace form of a representation is invariant. -/
theorem lieInvariant_matrixTraceForm {n : Type*} [Fintype n] [DecidableEq n]
    (φ : L →ₗ⁅ℂ⁆ Matrix n n ℂ) : (matrixTraceForm φ).lieInvariant L := fun x y z ↦ by
  change (φ ⁅x, y⁆ * φ z).trace = -(φ y * φ ⁅x, z⁆).trace
  rw [LieHom.map_lie, LieHom.map_lie, Ring.lie_def, Ring.lie_def, sub_mul, mul_sub,
    Matrix.trace_sub, Matrix.trace_sub, neg_sub, ← mul_assoc, ← mul_assoc,
    Matrix.trace_mul_cycle (φ y) (φ z)]

/-- **The trace form of a representation of a simple Lie algebra is a natural multiple of the form
for which long roots have square length two.** -/
theorem exists_trace_mul_eq [IsSimple ℂ L] {H : LieSubalgebra ℂ L} {β : LinearMap.BilinForm ℂ L}
    (hβ : H.IsLongRootNormalized β) {n : Type*} [Fintype n] [DecidableEq n]
    {φ : L →ₗ⁅ℂ⁆ Matrix n n ℂ} (hφ : Function.Injective φ) :
    ∃ m : ℕ, 0 < m ∧ ∀ x y, (φ x * φ y).trace = m * β x y := by
  have hH := hβ.1
  obtain ⟨c, rfl⟩ := exists_eq_smul_killingForm hβ.2.2.2.1
  obtain ⟨c', hc'⟩ := exists_eq_smul_killingForm (lieInvariant_matrixTraceForm φ)
  replace hc' (x y : L) : (φ x * φ y).trace = c' * killingForm ℂ L x y :=
    LinearMap.congr_fun₂ hc' x y
  obtain ⟨θ, hθ, hlong⟩ := exists_longRoot (H := H)
  have hs : IsSimple ℂ (⊤ : LieIdeal ℂ L) :=
    isSimple_of_range (s := LieHom.id) (by simp) Function.injective_id
  have hd (γ : Dual ℂ H) :
      H.dualForm (c • killingForm ℂ L) γ γ = c⁻¹ * H.dualForm (killingForm ℂ L) γ γ :=
    LinearMap.congr_fun₂ (dualForm_smul (bijective_killingForm H) c) γ γ
  have h2 : c⁻¹ * H.dualForm (killingForm ℂ L) θ θ = 2 := by
    rw [← hd]
    refine hβ.2.2.2.2 ⊤ hs θ hθ fun γ hγ => ?_
    obtain ⟨r, hr, hγr⟩ := hlong γ hγ
    exact ⟨r, hr, by rw [hd, hd, hγr, mul_left_comm]⟩
  obtain ⟨α, hα⟩ := exists_weight_of_isRootOf hθ
  obtain rfl : α.toLinear = θ := DFunLike.coe_injective hα
  have hα0 : α.IsNonZero := fun h => hθ.1 (LieModule.Weight.coe_toLinear_eq_zero_iff.2 h)
  obtain ⟨h, e, f, t, he, hf⟩ := exists_isSl2Triple_of_weight_isNonZero hα0
  have h4 := killingForm_coroot_mul_dualForm hα0
  rw [← t.h_eq_coroot hα0 he hf] at h4
  obtain ⟨m, hm, htr⟩ := IsSl2Triple.exists_nat_trace_mul_self (h := φ h) (e := φ e) (f := φ f)
    ⟨(map_ne_zero_iff φ hφ).2 t.h_ne_zero, by rw [← LieHom.map_lie, t.lie_e_f],
      by rw [← LieHom.map_lie, t.lie_h_e_nsmul, map_nsmul],
      by rw [← LieHom.map_lie, t.lie_h_f_nsmul, map_neg, map_nsmul]⟩
  refine ⟨m, hm, fun x y ↦ ?_⟩
  rw [hc'] at htr ⊢
  have hc0 : c ≠ 0 := fun h ↦ by simp [h] at h2
  rw [inv_mul_eq_iff_eq_mul₀ hc0] at h2
  rw [h2] at h4
  have : c' = m * c := by linear_combination (c / 2) * htr - (c' / 4) * h4
  rw [this, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, mul_assoc]

end FurtherProofs.CompactFactors
