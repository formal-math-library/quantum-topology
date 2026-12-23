/-
The labels of the simple objects of a Kauffman quotient.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.ModelCategories
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.ModelRegular
import Canon.Lemmas.KazhdanWenzl.BCD.Engine.Layers
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.QuotientCategory
import Canon.Lemmas.KazhdanWenzl.BCD.TowerGenerated
import Canon.Lemmas.KazhdanWenzl.BCD.TowerLabelling

/-!
# Labelling the simple objects of a quotient

The tower of a semisimple quotient of the Kauffman category is generated, and it is nondegenerate
as soon as some category has a nondegenerate generated tower at the same parameters. A walk rule
at these parameters then labels the simple objects.

* `TubaWenzl.IsKauffmanQuotient.exists_labelling`: this statement.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat KazhdanWenzl

namespace TubaWenzl.IsKauffmanQuotient

universe v u v' u'

variable {D : Type u} [Category.{v} D] [Abelian D] [Linear ℂ D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D] [BraidedCategory D] [IsSemisimple D]
  {V : D} {q r : ℂ}

/-- **The labels of a quotient.** A walk rule at the parameters of the quotient times a sign `γ`,
with some category that realises these parameters, labels the simple objects. -/
theorem exists_labelling
    (h : IsKauffmanQuotient ℂ V (q - q⁻¹) r (1 + (r - r⁻¹) / (q - q⁻¹)))
    (hd : 1 + (r - r⁻¹) / (q - q⁻¹) ≠ 0) {P : Param ℂ} {γ : ℂ} (hγ : γ ^ 2 = 1)
    (hPq : (P.q : ℂ) = γ * q) (hPr : (P.r : ℂ) = γ * r) (hη : P.eta ≠ 0)
    (hP : HasPowerCategory.{v', u'} P) {S : Set YoungDiagram} {Γ : WalkRule P}
    {f : Γ.V → YoungDiagram} (hΓ : Γ.IsMarkedBoxRule S f) :
    ∃ Y : YoungDiagram → D, IsBoxRuleLabelling S Y := by
  obtain ⟨C, _, _, _, _, _, X, p₀, T₀, -, -, -, hnd₀, hgen₀, -, -⟩ := hP
  have hγ0 : γ ≠ 0 := fun h0 => by simp [h0] at hγ
  have hq : q ≠ 0 := right_ne_zero_of_mul (hPq ▸ P.q.ne_zero)
  have hγi : γ⁻¹ = γ := inv_eq_of_mul_eq_one_right (by rw [← sq, hγ])
  have hPη : P.eta = γ * (q - q⁻¹) := by rw [Param.eta, hPq, mul_inv, hγi]; ring
  have hz : q - q⁻¹ ≠ 0 := right_ne_zero_of_mul (hPη ▸ hη)
  obtain ⟨P', p, T, hq', hr', hd', hT, -, hgen, hnd⟩ := h.exists_powerTower_of_sq hq hd hγ
  obtain rfl : P' = P := by
    refine Param.eq_of_values (Units.ext (hq'.trans hPq.symm)) (Units.ext (hr'.trans hPr.symm)) ?_
    have e := P.skein
    rw [hPr, mul_inv, hγi, ← mul_sub, ← Param.eta, hPη, mul_assoc] at e
    have e' := mul_left_cancel₀ hγ0 e
    rw [hd', e', mul_div_cancel_left₀ _ hz]
    ring
  have := h.isTensor hq hd
  obtain ⟨hbot, hright⟩ := hnd
  have hN : T.IsNondegenerate :=
    ⟨hbot, fun n a b => T.trace_comm_of_surjective T₀ hnd₀ hgen n a b, hright⟩
  have := IsLocallyFinite.hasKernels ℂ D
  obtain ⟨K⟩ := T.exists_cornerRule (T.isGenerated_of_surjective hgen) hN Γ
  obtain ⟨Y, hY, -⟩ := K.exists_labelling hT hγ0 h.exists_retract_lpow h.lpow_eq_zero_of_not_modEq
    f hΓ.isBoxRule.injective hΓ.isBoxRule.range hΓ.isBoxRule.root hΓ.isBoxRule.nbr hΓ.mem.1
  exact ⟨Y, hY⟩

end TubaWenzl.IsKauffmanQuotient
