/-
Categories with the fusion rules of a fusion category of O(1).
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.RowCases

/-!
# The fusion rules of the orthogonal categories of rank one

For `r = ±1` and loop value `1` the generator of a semisimple Kauffman quotient is invertible.

* `TubaWenzl.exists_orthogonalOne_model`: a category with the ring of such a quotient is one of
  them or the twist of one along the parity.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat KazhdanWenzl

namespace TubaWenzl

universe v u

/-- **A category with the ring of a quotient of `O(1)` type is one or the twist of one.** The
skein parameter is free. -/
theorem exists_orthogonalOne_model {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C]
    [IsSemisimple C] [IsTensor ℂ C] {D₀ : Type u} [Category.{v} D₀] [Abelian D₀] [Linear ℂ D₀]
    [MonoidalCategory D₀] [MonoidalPreadditive D₀] [MonoidalLinear ℂ D₀] [BraidedCategory D₀]
    [IsSemisimple D₀] [IsTensor ℂ D₀] {V₀ : D₀} {q r : ℂ} (hq : q ≠ 0)
    (hr : r ^ 2 = 1) (hK : IsKauffmanQuotient ℂ V₀ (q - q⁻¹) r (1 + (r - r⁻¹) / (q - q⁻¹)))
    (i : GrothendieckRing D₀ ≃+* GrothendieckRing C)
    (hi : i '' GrothendieckRing.simpleClasses D₀ = GrothendieckRing.simpleClasses C) :
    ∃ (D : Type u) (_ : Category.{v} D) (_ : Abelian D) (_ : Linear ℂ D) (_ : MonoidalCategory D)
      (_ : MonoidalPreadditive D) (_ : MonoidalLinear ℂ D) (_ : BraidedCategory D)
      (_ : IsSemisimple D) (V : D) (c : ℂ),
      (c = 1 ∨ c = -1) ∧ (GrothendieckRing.simpleClasses D).Finite ∧
      (∀ z : ℂ, IsKauffmanQuotient ℂ V z c 1) ∧
      (∃ j : GrothendieckRing D ≃+* GrothendieckRing C,
        j '' GrothendieckRing.simpleClasses D = GrothendieckRing.simpleClasses C) ∧
      (IsTensorEquivalent ℂ C D ∨
        ∃ (γ : Grading (Multiplicative (ZMod 2)) D) (ξ : ℂˣ) (hξ : ξ ^ 4 = 1),
          (∀ (W : D) (n : ℕ), Simple W → Nontrivial (W ⟶ BraidRep.tensorPow V n) →
            γ.component (Multiplicative.ofAdd (n : ZMod 2)) W) ∧
          (ξ : ℂ) ^ 2 = -1 ∧ IsTensorEquivalent ℂ C (ParityTwist γ ξ hξ).1) := by
  have := IsLocallyFinite.hasKernels ℂ D₀
  have hr0 : r ≠ 0 := fun h0 => by simp [h0] at hr
  have hri : r⁻¹ = r := inv_eq_of_mul_eq_one_right (by rw [← sq, hr])
  have hd : 1 + (r - r⁻¹) / (q - q⁻¹) = 1 := by rw [hri, sub_self, zero_div, add_zero]
  obtain ⟨p, hsk, hk1, hk2, hloop, hspan⟩ := hK.exists_pairing_span
  let := p
  have h : SelfDual.CrossingData (k := ℂ) V₀ q (-q⁻¹) r⁻¹ (1 + (r - r⁻¹) / (q - q⁻¹)) :=
    IsKauffmanQuotient.crossingData p hq hr0 hK.loop_relation hsk hk1 hk2 hloop
  have hd0 : 1 + (r - r⁻¹) / (q - q⁻¹) ≠ 0 := by rw [hd]; exact one_ne_zero
  have hγ : ((1 : ℂˣ) : ℂ) ^ 2 = -(q * -q⁻¹) := by
    rw [mul_neg, neg_neg, mul_inv_cancel₀ hq, Units.val_one, one_pow]
  have hT : (h.tower hd0 hγ).IsPowerTower p 1 := by
    simpa using h.isPowerTower_tower hd0 hγ
  have hPd : (h.param hd0 hγ).d = 1 := by simp [SelfDual.CrossingData.param, hd]
  have hPr : ((h.param hd0 hγ).r : ℂ) ^ 2 = 1 := by
    simp [SelfDual.CrossingData.param, SelfDual.CrossingData.coe_rParam, hr]
  have hVV := hT.nonempty_tensor_self_iso one_ne_zero ((h.trace_tower_nondegenerate hd0 hγ).2 2)
    (hT.genHom_surjective_of_span one_ne_zero fun n => hspan n n) hPd hPr
  obtain ⟨X, -, hX2, hX, hall⟩ := hK.exists_rankOne_of_iso hVV i hi
  obtain ⟨D, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, V, c, hc, hfin, hDK, hiso, heq⟩ :=
    exists_rankOne_model hX2 hX hall (s := (1 : ℂ)) (one_pow 2)
  have hci : c⁻¹ = c := inv_eq_of_mul_eq_one_right (by rw [← sq, hc])
  refine ⟨D, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, V, c, sq_eq_one_iff.1 hc, hfin, fun z => ?_, hiso, heq⟩
  have hK' := hDK z (by rw [sub_self, mul_zero, hci, sub_self])
  rwa [hci] at hK'

end TubaWenzl
