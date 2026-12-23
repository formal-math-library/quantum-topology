import Canon.Lemmas.Anyon.Invariants
import Canon.Lemmas.FSymbol.Realization
import Canon.Lemmas.Links3.TensorCat.Rotation
import Canon.Lemmas.FurtherTheorems.RelativeSpherical.Indicator

/-!
# The Frobenius–Schur indicator from F-symbols

The F-symbols of a pivotal category with simple objects of positive dimension determine the
indicators of the simple objects that are their own duals.

## Main results

* `Anyon.frobeniusSchur_fSymbol_eq_indicator`: the indicator of a label, computed from F-symbols, is
  the second indicator of the simple object.
-/

universe w v u

open CategoryTheory MonoidalCategory FrobeniusSchur PivotalCategoryB

namespace Anyon

section Pentagon

variable {M : Type*} [Fintype M] {N : M → M → M → Prop} [∀ a b c, Decidable (N a b c)]
  {F : M → M → M → M → M → M → ℂ}

/-- F-symbols that vanish outside the allowed trees and satisfy the pentagon equation for all labels
satisfy it for the allowed trees. -/
theorem pentagon_of_supported (hF : FSymbol.Pentagon F) (hN : FSymbol.Supported N F) :
    Pentagon N F := by
  intro x y z w u p q s t h1 h2 h3 h4 h5 h6
  have h := hF x y z w u p q t s
  rw [ite_eq_left_iff.2 fun h7 => ?_, mul_comm, h]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [eq_comm, ite_eq_left_iff.2 fun h7 => ?_]
    · ring
    · exact by_contra fun h8 => h7 (by
        rw [eq_comm, ← ne_eq, mul_ne_zero_iff, mul_ne_zero_iff] at h8
        exact ⟨(hN _ _ _ _ _ _ h8.1.1).1, (hN _ _ _ _ _ _ h8.1.2).1, (hN _ _ _ _ _ _ h8.1.1).2.1⟩)
  · exact by_contra fun h8 => h7 (by
      rw [eq_comm, ← ne_eq, mul_ne_zero_iff] at h8
      exact (hN _ _ _ _ _ _ h8.2).2.2.2)

end Pentagon

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RightRigidCategory C] [PivotalCategoryB C]
  {S : Type w} [Fintype S] {N : S → S → S → Prop} [∀ a b c, Decidable (N a b c)]

omit [Fintype S] [∀ a b c, Decidable (N a b c)] in
/-- A morphism `𝟙 ⟶ V ⊗ V` and a morphism back that satisfy one zigzag identity up to a scalar `c`:
the rotation of the first, followed by the second, is `c` times the dimension of `V`. -/
theorem rotate_comp_eq_smul_dim {V : C} {e : 𝟙_ C ⟶ V ⊗ V} {q : V ⊗ V ⟶ 𝟙_ C} {c : ℂ}
    (h : (λ_ V).inv ≫ e ▷ V ≫ (α_ V V V).hom ≫ V ◁ q = c • (ρ_ V).inv) :
    Pivotal.bendLeft V (Vᘁ : C) e ▷ V ≫ q = c • ε_ V (Vᘁ : C) ∧ rotate e ≫ q = c • dim V := by
  have h1 : Pivotal.bendLeft V (Vᘁ : C) e ▷ V ≫ q = c • ε_ V (Vᘁ : C) := by
    refine (tensorLeftHomEquiv V V (Vᘁ : C) (𝟙_ C)).injective ?_
    have h2 := Pivotal.coevaluation_comp_whiskerLeft_bendLeft V (Vᘁ : C) e
    rw [← h2] at h
    simp only [tensorLeftHomEquiv, Equiv.coe_fn_mk, MonoidalLinear.whiskerLeft_smul,
      Linear.comp_smul, ExactPairing.evaluation_coevaluation, Iso.inv_hom_id_assoc]
    rw [← h]
    simp
  refine ⟨h1, ?_⟩
  change (_ ≫ _ ≫ Pivotal.bendLeft V (Vᘁ : C) e ▷ V) ≫ q = _
  rw [Category.assoc, Category.assoc, h1, dim, leftTrace, Category.comp_id, Linear.comp_smul,
    Linear.comp_smul]

omit [Fintype S] [∀ a b c, Decidable (N a b c)] in
/-- The rotation acts on the morphisms `𝟙 ⟶ V ⊗ V` as the second indicator of `V` when the
endomorphisms of `V` are the scalars and `V` is isomorphic to its dual. -/
theorem rotate_eq_indicator_smul {V : C} (hV : ModifiedTrace.IsSimple ℂ V) (i : V ≅ (Vᘁ : C))
    (e : 𝟙_ C ⟶ V ⊗ V) : rotate e = indicator ℂ 2 V • e := by
  have h := Pivotal.coevaluation_comp_whiskerLeft_bendLeft V (Vᘁ : C) e
  rw [← h, ← id_tensorHom, Published3.Links.Rotation.rotate_comp_tensorHom,
    Published3.Links.Rotation.rotate_coevaluation, tensorHom_id, id_tensorHom, Category.assoc,
    whisker_exchange, ← coevaluation_comp_rightAdjointMate_assoc,
    ← MonoidalCategory.whiskerLeft_comp,
    FurtherTheorems.RelativeSpherical.rightAdjointMate_comp_pivotalIso_inv hV i,
    MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RightRigidCategory C] [PivotalCategoryB C]
  [∀ a b c, Decidable (N a b c)] in
/-- The F-symbols of a unital realisation satisfy the triangle equations. -/
theorem triangle_of_isUnital (R : FSymbol.Realization ℂ C N) {one : S} {ε : 𝟙_ C ≅ R.X one}
    (h : R.IsUnital one ε) : Triangle N R.fSymbol one := by
  intro x w u hN
  refine ⟨R.fSymbol_normalized h x w u hN, ?_, ?_⟩
  · have h1 : R.v one x x ▷ R.X w ≫ (α_ (R.X one) (R.X x) (R.X w)).hom ≫
        R.X one ◁ R.w x w u = R.w x w u ≫ R.v one u u := by
      rw [h.v_left, h.v_left, comp_whiskerRight, Category.assoc, leftUnitor_inv_whiskerRight,
        Category.assoc, ← associator_inv_naturality_left_assoc, Iso.inv_hom_id_assoc,
        ← whisker_exchange, leftUnitor_inv_naturality_assoc]
    rw [FSymbol.Realization.fSymbol, reassoc_of% h1, reassoc_of% (R.v_w x w u hN),
      R.v_w _ _ _ ((h.fusion_left u u).2 rfl), R.coeff_id]
  · have h1 : R.v u one u ≫ R.v x w u ▷ R.X one ≫ (α_ (R.X x) (R.X w) (R.X one)).hom =
        R.v x w u ≫ R.X x ◁ R.v w one w := by
      rw [h.v_right, h.v_right]
      simp [whisker_exchange_assoc]
    rw [FSymbol.Realization.fSymbol, reassoc_of% h1, ← MonoidalCategory.whiskerLeft_comp_assoc,
      R.v_w _ _ _ ((h.fusion_right w w).2 rfl), MonoidalCategory.whiskerLeft_id, Category.id_comp,
      R.v_w _ _ _ hN, R.coeff_id]

/-- **The indicator of a label is the second indicator of its simple object.** -/
theorem frobeniusSchur_fSymbol_eq_indicator (R : FSymbol.Realization ℂ C N) {one a : S}
    {ε : 𝟙_ C ≅ R.X one} (h : R.IsUnital one ε) {dual : S → S} (ha : dual a = a)
    (hU : Unitary N R.fSymbol) (hD : Duality N R.fSymbol one dual) {d : ℝ} (hd : 0 < d)
    (hdim : dim (R.X a) = (d : ℂ) • 𝟙 (𝟙_ C)) :
    frobeniusSchur N R.fSymbol one dual a = indicator ℂ 2 (R.X a) := by
  set V := R.X a
  set c := R.fSymbol a a a a one one with hc
  have hN : N a a one := by simpa only [ha] using (hD.2 a).1
  have hs : ModifiedTrace.IsSimple ℂ V :=
    ⟨fun x y hxy => by simpa [V, R.coeff_smul_id] using congrArg (R.coeff a) hxy,
      fun f => ⟨R.coeff a f, (R.eq_coeff_smul a f).symm⟩⟩
  let e : 𝟙_ C ⟶ V ⊗ V := ε.hom ≫ R.v a a one
  let q : V ⊗ V ⟶ 𝟙_ C := R.w a a one ≫ ε.inv
  have heq : e ≫ q = 𝟙 _ := by simp [e, q, reassoc_of% (R.v_w a a one hN)]
  have hw : R.w a one a = V ◁ ε.inv ≫ (ρ_ V).hom := by
    have h1 := R.v_w a one a ((h.fusion_right a a).2 rfl)
    rw [h.v_right, Category.assoc] at h1
    rw [← cancel_epi ((ρ_ V).inv ≫ V ◁ ε.hom), Category.assoc, h1]
    simp [V]
  have hz : (λ_ V).inv ≫ e ▷ V ≫ (α_ V V V).hom ≫ V ◁ q = c • (ρ_ V).inv := by
    have h1 : R.v one a a ≫ R.v a a one ▷ V ≫ (α_ V V V).hom ≫ V ◁ R.w a a one ≫ R.w a one a =
      c • 𝟙 V := R.eq_coeff_smul a _
    rw [hw, h.v_left] at h1
    rw [← cancel_mono (ρ_ V).hom, Linear.smul_comp, Iso.inv_hom_id]
    refine Eq.trans ?_ h1
    simp [e, q, V]
  obtain ⟨h1, h2⟩ := rotate_comp_eq_smul_dim hz
  have hc0 : c ≠ 0 := by simpa only [ha] using (hD.2 a).2.2.2.2
  have h0 : 𝟙 (𝟙_ C) ≠ 0 := fun h => by
    have h3 : 𝟙 (R.X one) = 0 := by
      rw [← ε.inv_hom_id, ← Category.id_comp ε.hom, h, Limits.zero_comp, Limits.comp_zero]
    exact one_ne_zero ((R.coeff_id one).symm.trans (h3 ▸ R.coeff_zero one))
  let f := Pivotal.bendLeft V (Vᘁ : C) e
  let r : V ⟶ (Vᘁ : C) := c⁻¹ • (tensorRightHomEquiv V V (Vᘁ : C) (𝟙_ C) q ≫ (λ_ (Vᘁ : C)).hom)
  have hfr : f ≫ r = 𝟙 _ := by
    have h3 : f ≫ tensorRightHomEquiv V V (Vᘁ : C) (𝟙_ C) q = c • (λ_ (Vᘁ : C)).inv := by
      refine (tensorRightHomEquiv (Vᘁ : C) V (Vᘁ : C) (𝟙_ C)).symm.injective ?_
      rw [tensorRightHomEquiv_symm_naturality, Equiv.symm_apply_apply, h1]
      simp [tensorRightHomEquiv, ← unitors_equal]
    rw [Linear.comp_smul, reassoc_of% h3, Linear.smul_comp, Iso.inv_hom_id, smul_smul,
      inv_mul_cancel₀ hc0, one_smul]
  have hrf : r ≫ f = 𝟙 _ := by
    have h3 := R.eq_coeff_smul a (r ≫ f)
    have h4 : f = R.coeff a (r ≫ f) • f := by
      conv_lhs => rw [← Category.id_comp f, ← hfr, Category.assoc, h3, Linear.comp_smul]
      simp [V]
    have h5 : f ≠ 0 := fun h5 => h0 (by
      rw [← heq, ← Pivotal.coevaluation_comp_whiskerLeft_bendLeft V (Vᘁ : C) e]
      change (_ ≫ V ◁ f) ≫ q = 0
      rw [h5, MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero, Limits.zero_comp])
    have h6 : R.coeff a (r ≫ f) = 1 := by
      refine smul_left_injective ℂ h5 ?_
      simpa using h4.symm
    rw [h3, h6, one_smul]
  have i : V ≅ (Vᘁ : C) := ⟨r, f, hrf, hfr⟩
  have hν := FurtherTheorems.RelativeSpherical.indicator_two_mul_self hs i
  have hcd : c * d = indicator ℂ 2 V := by
    rw [rotate_eq_indicator_smul hs i, Linear.smul_comp, heq, hdim, smul_smul] at h2
    exact (smul_left_injective ℂ h0 h2).symm
  rw [frobeniusSchur_eq (pentagon_of_supported R.fSymbol_pentagon R.fSymbol_supported) hU
    (triangle_of_isUnital R h) hD ha, ← hcd]
  have hn : ‖c‖ * d = 1 := by
    have h3 := congrArg norm hν
    rw [← hcd, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hd.le, norm_one] at h3
    nlinarith [mul_nonneg (norm_nonneg c) hd.le]
  rw [div_eq_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hc0)), mul_assoc, mul_comm (d : ℂ),
    ← Complex.ofReal_mul, hn, Complex.ofReal_one, mul_one]

end Anyon
