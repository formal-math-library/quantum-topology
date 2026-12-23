/-
Values of the bilinear form induced on a dual module.
-/
import Canon.Lemmas.Links2.LieSuper.OspOneTwo
import Canon.Lie.RootLength

/-!
# Values of the form induced on a dual module

A bilinear form `B` on a module that identifies it with its dual by `x ↦ B x` induces a form on the
dual, with the value `B x y` at `B x` and `B y`.
-/

namespace Published2.LieSuper

/-- The form induced on the dual by `B` has the value `B x y` at `B x` and `B y`. -/
theorem dualForm_apply {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {B : LinearMap.BilinForm R M} (hB : Function.Bijective B) (x y : M) : B.dualForm (B x) (B y) = B x y := by
  rw [LinearMap.BilinForm.dualForm, dif_pos hB]
  have h : ∀ z : M, (LinearEquiv.ofBijective B hB).symm (B z) = z :=
    (LinearEquiv.ofBijective B hB).symm_apply_apply
  simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, h]

/-- On the line spanned by `h` in `osp(1|2)`, a form with `B(h, h) = b ≠ 0` induces the form on the
dual with the value `c d / b` at `c δ` and `d δ`. -/
theorem dualForm_ospWeight {K : Type*} [Field K] {B : LinearMap.BilinForm K (ospCartan K)} {b : K}
    (hb : b ≠ 0) (hB : B (ospH K) (ospH K) = b) (c d : K) :
    B.dualForm (ospWeight c) (ospWeight d) = c * d / b := by
  have h1 : ∀ c : K, B ((c / b) • ospH K) = ospWeight c := fun c => by
    rw [eq_ospWeight (B _), map_smul, LinearMap.smul_apply, hB, smul_eq_mul, div_mul_cancel₀ c hb]
  have h2 : Function.Bijective B := by
    refine ⟨fun x y h => ?_, fun α => ⟨_, (h1 _).trans (eq_ospWeight α).symm⟩⟩
    have h3 : ∀ z : ospCartan K, B z (ospH K) = (z : Fin 5 → K) 0 * b := fun z => by
      conv_lhs => rw [eq_smul_ospH z, map_smul, LinearMap.smul_apply, hB, smul_eq_mul]
    have h4 := h3 x
    rw [h, h3 y] at h4
    rw [eq_smul_ospH x, eq_smul_ospH y, mul_right_cancel₀ hb h4]
  rw [← h1, ← h1, dualForm_apply h2, map_smul, map_smul, LinearMap.smul_apply, hB, smul_eq_mul,
    smul_eq_mul]
  field_simp

end Published2.LieSuper
