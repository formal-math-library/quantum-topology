/-
The powers of the antipode and of the tilt for integrals of any type.
-/
import Canon.Lemmas.Hennings.TypedIntegrals.Twisted
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Algebra.Automorphisms
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Algebra.Translations

/-!
# The endomorphisms of the crossings

Let `P` be a system of integrals of any type of a Hopf object `H`. A crossing of a framed diagram
carries a power of the antipode and a power of the tilt of `H`. Both are automorphisms, they
commute, and an even power of the antipode with any power of the tilt is an automorphism of the
bimonoid. An odd power of the antipode reverses products and coproducts. The tilt fixes the twisted
integrals and cointegrals.

## Main definitions

* `AdditionalLemmas.Hennings.crossing P n t`: the endomorphism `𝒮ⁿ ∘ Tᵗ` of a crossing.

## Main results

* `AdditionalLemmas.Hennings.crossing_comp_crossing`: the exponents are added.
* `AdditionalLemmas.Hennings.isBimonHom_crossing`, `AdditionalLemmas.Hennings.crossing_odd`.
* `AdditionalLemmas.Hennings.cointegral_crossing`, `AdditionalLemmas.Hennings.crossing_integral`.
-/

open CategoryTheory MonoidalCategory Kuperberg Opposite FieldTheoryResults.Kuperberg
open FurtherProofs.KuperbergFramed (isBimonHom_coadjointEnd isBimonHom_comp isBimonHom_inv
  isBimonHom_antipode_antipode)
open scoped MonObj ComonObj HopfObj

universe v u

namespace AdditionalLemmas.Hennings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {H : C}
  [HopfObj H] {L : C} (P : TypedIntegrals H L)

/-- The antipode and the tilt as automorphisms. -/
theorem exists_antipode_tilt : ∃ F : Aut H × Aut H, F.1.hom = 𝒮 ∧
    F.2.hom = coadjointEnd (dualPhase P) (𝒮 ≫ dualPhase P) ≫ (F.1 ^ (-2 : ℤ)).hom :=
  (Supplements.TypedSystem.existsUnique_antipode_tilt P (isDualPhase_dualPhase P)).exists

/-- The antipode as an automorphism. -/
noncomputable def antipodeAut : Aut H := (exists_antipode_tilt P).choose.1

/-- The tilt `𝒮⁻² ∘ Ad*_α` as an automorphism. -/
noncomputable def tiltAut : Aut H := (exists_antipode_tilt P).choose.2

/-- The automorphism `antipodeAut P` is the antipode. -/
theorem antipodeAut_hom : (antipodeAut P).hom = 𝒮 := (exists_antipode_tilt P).choose_spec.1

/-- The tilt is the coadjoint action of the dual phase element, followed by a power of the
antipode. -/
theorem tiltAut_hom : (tiltAut P).hom =
    coadjointEnd (dualPhase P) (𝒮 ≫ dualPhase P) ≫ (antipodeAut P ^ (-2 : ℤ)).hom :=
  (exists_antipode_tilt P).choose_spec.2

/-- The endomorphism `𝒮ⁿ ∘ Tᵗ` of a crossing, with the powers `n` of the antipode and `t` of the
tilt. -/
noncomputable def crossing (n t : ℤ) : H ⟶ H := (tiltAut P ^ t).hom ≫ (antipodeAut P ^ n).hom

/-- One crossing after another. -/
@[reassoc (attr := simp)]
theorem crossing_comp_crossing (n t n' t' : ℤ) :
    crossing P n t ≫ crossing P n' t' = crossing P (n + n') (t + t') := by
  have h := (Supplements.TypedSystem.commute_antipode_tilt P (isDualPhase_dualPhase P)
    (antipodeAut_hom P) (tiltAut_hom P)).zpow_zpow n t'
  have h1 : antipodeAut P ^ n' * tiltAut P ^ t' * (antipodeAut P ^ n * tiltAut P ^ t) =
      antipodeAut P ^ (n + n') * tiltAut P ^ (t + t') := by
    rw [h.symm.mul_mul_mul_comm, ← zpow_add, ← zpow_add, add_comm n', add_comm t']
  exact congrArg Iso.hom h1

/-- The crossing with the exponents `0` carries the identity. -/
@[simp]
theorem crossing_zero_zero : crossing P 0 0 = 𝟙 H := by
  rw [crossing, zpow_zero, zpow_zero]
  exact Category.comp_id _

/-- The crossing with the exponents `1` and `0` carries the antipode. -/
theorem crossing_one_zero : crossing P 1 0 = 𝒮 := by
  rw [crossing, zpow_zero, zpow_one, antipodeAut_hom]
  exact Category.id_comp _

/-- The endomorphism of a crossing as an automorphism. -/
@[simps]
noncomputable def crossingIso (n t : ℤ) : H ≅ H where
  hom := crossing P n t
  inv := crossing P (-n) (-t)
  hom_inv_id := by rw [crossing_comp_crossing, add_neg_cancel, add_neg_cancel, crossing_zero_zero]
  inv_hom_id := by rw [crossing_comp_crossing, neg_add_cancel, neg_add_cancel, crossing_zero_zero]

/-- The tilt is the coadjoint action of the dual phase element, followed by a power of the
antipode. -/
theorem crossing_zero_one : crossing P 0 1 =
    (coadjointEnd (dualPhase P) (𝒮 ≫ dualPhase P) : H ⟶ H) ≫ crossing P (-2) 0 := by
  have h : crossing P (-2) 0 = (antipodeAut P ^ (-2 : ℤ)).hom := by
    rw [crossing, zpow_zero]
    exact Category.id_comp _
  rw [h, ← tiltAut_hom, crossing, zpow_zero, zpow_one]
  exact Category.comp_id _

/-- The powers of an automorphism of the bimonoid are automorphisms of the bimonoid. -/
theorem isBimonHom_crossing_mul {n t : ℤ} (h : IsBimonHom (crossing P n t)) (j : ℤ) :
    IsBimonHom (crossing P (j * n) (j * t)) := by
  have : IsBimonHom (crossingIso P n t).hom := h
  have h' : IsBimonHom (crossing P (-n) (-t)) := isBimonHom_inv (crossingIso P n t)
  induction j using Int.induction_on with
  | zero =>
    rw [zero_mul, zero_mul, crossing_zero_zero]
    infer_instance
  | succ i ih =>
    rw [add_mul, add_mul, one_mul, one_mul, ← crossing_comp_crossing]
    infer_instance
  | pred i ih =>
    rw [sub_mul, sub_mul, one_mul, one_mul, sub_eq_add_neg, sub_eq_add_neg,
      ← crossing_comp_crossing]
    infer_instance

/-- An even power of the antipode with a power of the tilt is an automorphism of the bimonoid. -/
theorem isBimonHom_crossing {n : ℤ} (hn : Even n) (t : ℤ) : IsBimonHom (crossing P n t) := by
  have h1 : IsBimonHom (crossing P 2 0) := by
    have h := isBimonHom_antipode_antipode (H := H)
    rwa [← crossing_one_zero P, crossing_comp_crossing] at h
  have h2 : IsBimonHom (crossing P 0 1) := by
    have := isMonHom_antipode_comp (dualPhase P)
    have h := isBimonHom_coadjointEnd (dualPhase P) (𝒮 ≫ dualPhase P)
      (Supplements.TypedSystem.antipode_formMul _) (Supplements.TypedSystem.formMul_antipode _)
    have h' : IsBimonHom (crossing P (-2) 0) := by simpa using isBimonHom_crossing_mul P h1 (-1)
    rw [crossing_zero_one]
    exact isBimonHom_comp (H := H) _ _
  obtain ⟨j, rfl⟩ := hn
  have h3 := isBimonHom_crossing_mul P h1 j
  have h4 := isBimonHom_crossing_mul P h2 t
  have h : crossing P (j + j) t = crossing P (j * 2) (j * 0) ≫ crossing P (t * 0) (t * 1) := by
    rw [crossing_comp_crossing]
    congr 1 <;> omega
  rw [h]
  infer_instance

/-- An odd power of the antipode with a power of the tilt reverses products and coproducts. -/
theorem crossing_odd {n : ℤ} (hn : Odd n) (t : ℤ) :
    crossing P n t ≫ Δ = Δ ≫ (β_ H H).hom ≫ (crossing P n t ⊗ₘ crossing P n t) ∧
      μ ≫ crossing P n t = (crossing P n t ⊗ₘ crossing P n t) ≫ (β_ H H).hom ≫ μ ∧
      crossing P n t ≫ ε = ε ∧ η ≫ crossing P n t = η := by
  have := isBimonHom_crossing P (hn.sub_odd odd_one) t
  have e : crossing P n t = 𝒮 ≫ crossing P (n - 1) t := by
    rw [← crossing_one_zero P, crossing_comp_crossing, add_sub_cancel, zero_add]
  generalize crossing P (n - 1) t = τ at this e
  rw [e]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, IsComonHom.hom_comul, reassoc_of% HopfObj.antipode_comul H,
      tensorHom_comp_tensorHom]
  · rw [reassoc_of% HopfObj.mul_antipode H, IsMonHom.mul_hom,
      ← BraidedCategory.braiding_naturality_assoc, tensorHom_comp_tensorHom_assoc]
  · rw [Category.assoc, IsComonHom.hom_counit, HopfObj.antipode_counit]
  · rw [HopfObj.one_antipode_assoc, IsMonHom.one_hom]

section Cointegrals

/-- The even powers of the antipode multiply the twisted cointegrals by the powers of `q`. -/
@[reassoc]
theorem cointegral_crossing_two (m j : ℤ) :
    cointegral P m ≫ crossing P (2 * j) 0 = scale (qPow P j) (cointegral P m) := by
  have h1 : cointegral P m ≫ crossing P 2 0 = scale (qPow P 1) (cointegral P m) := by
    have e : crossing P 2 0 = 𝒮 ≫ 𝒮 := by
      rw [← crossing_one_zero P, crossing_comp_crossing, one_add_one_eq_two, add_zero]
    have h := signScalar_comp P.exists_inverse (-1) (-1)
    rw [neg_mul_neg, one_mul, signScalar_one, End.one_def] at h
    rw [e, reassoc_of% cointegral_antipode P m, scale_comp, cointegral_antipode, scale_scale,
      Category.assoc, unit_comm (qPow P (1 - m)), Category.assoc, reassoc_of% h, qPow_comp,
      sub_sub_cancel, add_sub_cancel]
  induction j using Int.induction_on with
  | zero => rw [mul_zero, crossing_zero_zero, Category.comp_id, qPow_zero, scale_one]
  | succ i ih =>
    have e : crossing P (2 * (i + 1)) 0 = crossing P (2 * i) 0 ≫ crossing P 2 0 := by
      rw [crossing_comp_crossing, add_zero, mul_add, mul_one]
    rw [e, reassoc_of% ih, scale_comp, h1, scale_scale, qPow_comp]
  | pred i ih =>
    have h2 : cointegral P m = scale (qPow P (-1)) (cointegral P m ≫ crossing P 2 0) := by
      rw [h1, scale_scale, qPow_comp, neg_add_cancel, qPow_zero, scale_one]
    have e : crossing P 2 0 ≫ crossing P (2 * (-i - 1)) 0 = crossing P (2 * -i) 0 := by
      rw [crossing_comp_crossing, add_zero]
      congr 1
      omega
    calc _ = scale (qPow P (-1)) (cointegral P m ≫ crossing P 2 0) ≫
          crossing P (2 * (-i - 1)) 0 := by rw [← h2]
      _ = _ := by
          rw [scale_comp, Category.assoc, e, ih, scale_scale, qPow_comp, neg_add_eq_sub]

/-- The tilt fixes the twisted cointegrals. -/
@[reassoc (attr := simp)]
theorem cointegral_crossing (m t : ℤ) : cointegral P m ≫ crossing P 0 t = cointegral P m := by
  have h1 : cointegral P m ≫ crossing P 0 1 = cointegral P m := by
    have h := cointegral_crossing_two P m (-1)
    have e : 𝒮 ≫ dualPhase P = dualPhasePow P (-1) := (formZPow_neg_one _).symm
    rw [mul_neg, mul_one] at h
    rw [crossing_zero_one, coadjointEnd_eq, Category.assoc, e, cointegral_rightSlice_assoc,
      cointegral_leftSlice_dualPhase_assoc, scale_comp, neg_add_cancel_right, h, scale_scale,
      qPow_comp, add_neg_cancel, qPow_zero, scale_one]
  have h2 (t : ℤ) : cointegral P m ≫ crossing P 0 (t + 1) = cointegral P m ≫ crossing P 0 t := by
    have h : crossing P 0 (t + 1) = crossing P 0 1 ≫ crossing P 0 t := by
      rw [crossing_comp_crossing, add_zero, add_comm]
    rw [h, reassoc_of% h1]
  induction t using Int.induction_on with
  | zero => rw [crossing_zero_zero, Category.comp_id]
  | succ i ih => rw [h2, ih]
  | pred i ih => rw [← h2, sub_add_cancel, ih]

end Cointegrals

section Integrals

/-- The tilt fixes the right integral. -/
@[reassoc (attr := simp)]
theorem crossing_rightIntegral (t : ℤ) : crossing P 0 t ≫ P.rightIntegral = P.rightIntegral := by
  have : IsBimonHom (crossing P 0 t) := isBimonHom_crossing P .zero t
  have e : (crossing P 0 t ≫ P.rightIntegral) ▷ H =
      (crossing P 0 t ⊗ₘ crossing P 0 t) ≫ P.rightIntegral ▷ H ≫ L ◁ crossing P 0 (-t) := by
    rw [← tensorHom_id, ← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp,
      crossing_comp_crossing, add_zero, add_neg_cancel, crossing_zero_zero]
  have h := Supplements.TypedSystem.rightIntegral_unique P (f := crossing P 0 t ≫ P.rightIntegral)
    (by
      have : IsBimonHom (crossing P 0 (-t)) := isBimonHom_crossing P .zero (-t)
      rw [e, ← IsComonHom.hom_comul_assoc, reassoc_of% P.comul_rightIntegral, ← whiskerLeft_comp,
        IsMonHom.one_hom, Category.assoc])
  have h' := cointegral_crossing P 0 t
  rw [cointegral_zero] at h'
  rwa [reassoc_of% h', P.rightCointegral_rightIntegral, Category.comp_id] at h

/-- The tilt fixes the phase element. -/
@[reassoc]
theorem phase_crossing (t : ℤ) : phase P ≫ crossing P 0 t = phase P := by
  have := isBimonHom_crossing P .zero t
  have h : P.rightCointegral ≫ Δ ≫ H ◁ P.rightIntegral = (λ_ L).inv ≫ phase P ▷ L :=
    isPhase_phase P
  have h' := cointegral_crossing P 0 t
  rw [cointegral_zero] at h'
  have e : H ◁ P.rightIntegral ≫ crossing P 0 t ▷ L =
      (crossing P 0 t ⊗ₘ crossing P 0 t) ≫ H ◁ P.rightIntegral := by
    simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom, crossing_rightIntegral,
      Category.comp_id, Category.id_comp]
  refine TypedIntegrals.IsPhase.eq P (?_ : _ = _) (isPhase_phase P)
  rw [comp_whiskerRight, ← reassoc_of% h, e, ← IsComonHom.hom_comul_assoc, reassoc_of% h']

/-- The tilt fixes the powers of the phase element. -/
@[reassoc]
theorem phasePow_crossing (k t : ℤ) : phasePow P k ≫ crossing P 0 t = phasePow P k := by
  have := isBimonHom_crossing P .zero t
  obtain k | k := k
  · exact (FurtherProofs.KuperbergFramed.elementPow_comp _ _ k).trans
      (by rw [phase_crossing]; rfl)
  · have h : (𝒮 : H ⟶ H) ≫ crossing P 0 t = crossing P 0 t ≫ 𝒮 := by
      rw [← crossing_one_zero P, crossing_comp_crossing, crossing_comp_crossing, add_comm,
        add_comm 0 t]
    refine (FurtherProofs.KuperbergFramed.elementPow_comp _ _ (k + 1)).trans ?_
    rw [Category.assoc, h, phase_crossing_assoc]
    rfl

/-- The tilt fixes the twisted integrals. -/
@[reassoc (attr := simp)]
theorem crossing_integral (k t : ℤ) : crossing P 0 t ≫ integral P k = integral P k := by
  have := isBimonHom_crossing P .zero (-t)
  have h := mul_point_comp_isMonHom (phasePow P k) (crossing P 0 (-t)) (crossing P 0 t)
    (by rw [crossing_comp_crossing, add_zero, add_neg_cancel, crossing_zero_zero])
  have h' := congrArg (fun f => f ≫ P.rightIntegral) h
  rw [phasePow_crossing] at h'
  simp only [Category.assoc, crossing_rightIntegral] at h'
  exact h'.symm

end Integrals

end AdditionalLemmas.Hennings
