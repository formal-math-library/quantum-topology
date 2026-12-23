/-
A braided fusion category with the Fibonacci fusion rules is the centre of no fusion category.
-/
import Canon.HigherFusion.GappedBoundary.LoopValues
import Canon.Lemmas.FurtherProofs.TVRT.Fibonacci.Nondegenerate
import Canon.Lemmas.FurtherProofs.TVRT.Fibonacci.UnitSummand
import Canon.Lemmas.TensorCat.HasFusionRulesFPdim
import Canon.Lemmas.TensorCat.SemisimpleExact

/-!
# Fibonacci categories are no Drinfeld centres

Let the simple objects of a braided fusion category be the unit and `τ`, with `τ ⊗ τ ≅ 𝟙 ⊕ τ`.
Were the category the Drinfeld centre of a multifusion category, the restriction `W` of `τ` to a
component of the unit would receive a nonzero morphism from the unit, so the Frobenius–Perron
dimension `w` of `W` would be `1` or at least `2`; but `w ^ 2 = 1 + w`.

* `FurtherProofs.TVRT.hom_unit_eq_zero_of_fibonacci`: the second step.
* `FurtherProofs.TVRT.not_isBraidedEquivalent_drinfeldCenter_of_fibonacci`,
  `FurtherProofs.TVRT.not_isCentreOf_of_fibonacci`: the result.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat HigherFusion
  TensorCat.ComponentCenter

universe w v₁ u₁ v u

noncomputable section

namespace FurtherProofs.TVRT

section Field

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C] {L : Fin 2 → C}

/-- An additive monoidal functor from a fusion category with the Fibonacci rules to a fusion
category sends `τ` to an object that receives no nonzero morphism from the unit. -/
theorem hom_unit_eq_zero_of_fibonacci (h : RealisesFusionRules k FusionRules.fibonacci L)
    {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A] [IsFusion k A]
    (F : C ⥤ A) [F.Monoidal] [F.Additive] (f : 𝟙_ A ⟶ F.obj (L 1)) : f = 0 := by
  by_contra hf
  let _ := IsLocallyFinite.toAbelian k A
  have := preservesFiniteLimits_of_isSemisimple k F
  have := preservesFiniteColimits_of_isSemisimple k F
  have := IsFusion.simple_unit k A
  have hmono : Mono f := mono_of_nonzero_from_simple hf
  obtain ⟨u⟩ := h.unit_iso
  have hw := h.FPdim_mul 1 1
  rw [Fin.sum_univ_two, FrobeniusPerron.FPdim_eq_of_iso u, FrobeniusPerron.FPdim_unit k] at hw
  norm_num [FusionRules.fibonacci] at hw
  have hs := FrobeniusPerron.FPdim_shortExact k (T := ShortComplex.mk f (cokernel.π f) (by simp))
    { exact := ShortComplex.exact_cokernel f
      mono_f := hmono
      epi_g := inferInstance }
  rw [FrobeniusPerron.FPdim_map_obj k k F, FrobeniusPerron.FPdim_unit k] at hs
  by_cases hY : IsZero (cokernel f)
  · rw [FrobeniusPerron.FPdim_of_isZero hY, add_zero] at hs
    rw [hs] at hw
    norm_num at hw
  · have hY1 := FrobeniusPerron.one_le_FPdim k _ hY
    nlinarith

/-- A braided fusion category with the Fibonacci fusion rules is braided equivalent to the Drinfeld
centre of no multifusion category. -/
theorem not_isBraidedEquivalent_drinfeldCenter_of_fibonacci [BraidedCategory C]
    (h : RealisesFusionRules k FusionRules.fibonacci L) {M : Type u} [Category.{v} M]
    [Preadditive M] [Linear k M] [MonoidalCategory M] [MonoidalPreadditive M] [MonoidalLinear k M]
    [IsMultifusion k M] : ¬ IsBraidedEquivalent k C (DrinfeldCenter M) := by
  rintro ⟨E, hEb, hE, hEe⟩
  have hEadd : E.Additive := hE.additive
  have hElin : E.Linear k := hE.linear
  obtain ⟨i, p, -, -, hi, -⟩ := exists_summands_of_fibonacci h
  obtain ⟨u⟩ := h.unit_iso
  have hL : IsEmpty (L 1 ≅ 𝟙_ C) := ⟨fun e => one_ne_zero (h.eq_of_iso (e ≪≫ u.symm))⟩
  obtain ⟨U, R, X, hU, hX, hX1, f, hf⟩ :=
    exists_simple_hom_ne_zero (k := k) E (h.simple 1) hL ⟨i, p, hi⟩
  have hA : IsFusion k (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory :=
    isFusion_component k R hU
  obtain ⟨l, ⟨e⟩⟩ := h.exists_iso X
  obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
  · exact hX1.false (e ≪≫ u)
  · obtain ⟨f', hf'⟩ := exists_hom_restrict_ne_zero R hf
    have : (restrict R).Additive :=
      ⟨fun {_ _ f g} => ObjectProperty.hom_ext _ (MonoidalPreadditive.add_whiskerRight f.f g.f)⟩
    refine hf' ?_
    rw [← cancel_mono ((E ⋙ restrict R).mapIso e).hom, zero_comp]
    exact hom_unit_eq_zero_of_fibonacci h (E ⋙ restrict R) _

end Field

/-- A complex braided multifusion category with the Fibonacci fusion rules is the Drinfeld centre of
no fusion category, whatever its unit. -/
theorem not_isCentreOf_of_fibonacci {B : Type 1} [Category.{0} B] [Preadditive B] [Linear ℂ B]
    [MonoidalCategory B] [BraidedCategory B] [IsMultifusion ℂ B] {L : Fin 2 → B}
    (h : RealisesFusionRules ℂ FusionRules.fibonacci L) {Φ : FinTensorCat.{0, 0, 1} ℂ}
    (hΦ : IsFusionCat Φ) : ¬ IsCentreOf B Φ :=
  have := isFusion_of_realisesFusionRules h
  have := hΦ.1
  not_isBraidedEquivalent_drinfeldCenter_of_fibonacci h

end FurtherProofs.TVRT

end
