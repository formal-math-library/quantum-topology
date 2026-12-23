/-
Braided traces of the labels when the double braiding of the object of one box is a scalar.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.BraidTrace
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.Labelled
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.Monodromy

/-!
# The braided traces of the labels

Let the simple objects of a braided tensor category be labelled by a set `S` connected below
under the one-box rule, and let the double braiding of the object `X` of one box with itself be a
scalar `σ`. Then the double braiding of the object of `μ` with `X` is `σ ^ |μ|`
(`TubaWenzl.IsBoxRuleLabelling.monodromy_eq`), and the braided traces of the labels satisfy the
linear equations of the one-box rule (`TubaWenzl.IsBoxRuleLabelling.exists_labelTrace`).
-/

open CategoryTheory MonoidalCategory BraidedCategory Limits KazhdanWenzl TensorCat

namespace TubaWenzl

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsTensor k C] [BraidedCategory C]
  {S : Set YoungDiagram} {Y : YoungDiagram → C}

namespace IsBoxRuleLabelling

/-- The double braiding of every label with the object of one box is a power of that of the
object of one box with itself. -/
theorem monodromy_eq (h : IsBoxRuleLabelling S Y) (hS : IsConnectedBelow S) {σ : k}
    (hsq : (β_ (Y oneBox) (Y oneBox)).hom ≫ (β_ (Y oneBox) (Y oneBox)).hom =
      σ • 𝟙 (Y oneBox ⊗ Y oneBox)) :
    ∀ (n : ℕ) (μ : YoungDiagram), μ ∈ S → μ.card = n →
      (β_ (Y μ) (Y oneBox)).hom ≫ (β_ (Y oneBox) (Y μ)).hom =
        σ ^ n • 𝟙 (Y μ ⊗ Y oneBox) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have nat : ∀ {Z W : C} (f : Z ⟶ W),
      f ▷ Y oneBox ≫ (β_ W (Y oneBox)).hom ≫ (β_ (Y oneBox) W).hom =
        ((β_ Z (Y oneBox)).hom ≫ (β_ (Y oneBox) Z).hom) ≫ f ▷ Y oneBox := fun f => by
    rw [braiding_naturality_left_assoc, braiding_naturality_right, Category.assoc]
  intro n
  induction n with
  | zero =>
    intro μ hμ hc
    obtain rfl : μ = ⊥ := YoungDiagram.eq_bot_of_card_eq_zero hc
    obtain ⟨e⟩ := h.2.2.1
    rw [pow_zero, one_smul, ← cancel_epi (e.hom ▷ Y oneBox), nat e.hom]
    simp [braiding_tensorUnit_left, braiding_tensorUnit_right]
  | succ n ih =>
    intro μ hμ hc
    obtain ⟨ν, hν, hle, hcard⟩ := hS μ hμ (by omega)
    obtain ⟨s, -⟩ := exists_boxRetracts h hν
    let r := s ⟨μ, hμ, Or.inl ⟨hle, hcard⟩⟩
    have hZ : (β_ (Y ν ⊗ Y oneBox) (Y oneBox)).hom ≫ (β_ (Y oneBox) (Y ν ⊗ Y oneBox)).hom =
        σ ^ (n + 1) • 𝟙 ((Y ν ⊗ Y oneBox) ⊗ Y oneBox) := by
      rw [monodromy_tensor, ih ν hν (by omega), MonoidalLinear.smul_whiskerRight, id_whiskerRight,
        Linear.smul_comp, Category.id_comp, Linear.comp_smul, ← lastTwo_comp, hsq, pow_succ,
        mul_smul]
      congr 1
      simp [lastTwo, MonoidalLinear.whiskerLeft_smul]
    calc (β_ (Y μ) (Y oneBox)).hom ≫ (β_ (Y oneBox) (Y μ)).hom
        = ((β_ (Y μ) (Y oneBox)).hom ≫ (β_ (Y oneBox) (Y μ)).hom) ≫
            r.i ▷ Y oneBox ≫ r.r ▷ Y oneBox := by
          rw [← comp_whiskerRight, r.retract, id_whiskerRight, Category.comp_id]
      _ = σ ^ (n + 1) • 𝟙 _ := by
          rw [← Category.assoc, ← nat r.i, hZ]
          simp only [Linear.comp_smul, Linear.smul_comp, Category.comp_id]
          rw [← comp_whiskerRight, r.retract, id_whiskerRight]

/-- **The braided traces of the labels**: there are scalars `D μ`, one at the empty diagram, with
`σ⁻|μ| l δ D μ` the sum of `D ν` over the labels `ν` one box away from `μ`. -/
theorem exists_labelTrace (h : IsBoxRuleLabelling S Y) (hS : IsConnectedBelow S)
    [ExactPairing (Y oneBox) (Y oneBox)] {σ l δ : k} (hσ : σ ≠ 0)
    (hsq : (β_ (Y oneBox) (Y oneBox)).hom ≫ (β_ (Y oneBox) (Y oneBox)).hom =
      σ • 𝟙 (Y oneBox ⊗ Y oneBox))
    (hl : η_ (Y oneBox) (Y oneBox) ≫ (β_ (Y oneBox) (Y oneBox)).hom =
      l • η_ (Y oneBox) (Y oneBox))
    (hd : η_ (Y oneBox) (Y oneBox) ≫ ε_ (Y oneBox) (Y oneBox) = δ • 𝟙 (𝟙_ C)) :
    ∃ D : YoungDiagram → k, D ⊥ = 1 ∧ ∀ μ ∈ S, ∀ T : Finset YoungDiagram,
      (∀ ν, ν ∈ T ↔ ν ∈ S ∧ Adjacent μ ν) → (σ ^ μ.card)⁻¹ * l * δ * D μ = ∑ ν ∈ T, D ν := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := C)
  have sc : ∀ f : 𝟙_ C ⟶ 𝟙_ C, ∃ c : k, f = c • 𝟙 _ := fun f => by
    obtain ⟨c, hc⟩ := (IsTensor.unit_end (k := k) (C := C)).2 (End.of f)
    exact ⟨c, by simpa [Algebra.algebraMap_eq_smul_one] using hc.symm⟩
  choose t ht using fun μ => sc (braidTrace (Y μ) (Y μ)ᘁ (𝟙 (Y μ)))
  have hinj : Function.Injective fun z : k => z • 𝟙 (𝟙_ C) := fun y z hyz =>
    (IsTensor.unit_end (k := k) (C := C)).1 (by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      exact hyz)
  refine ⟨t, hinj ?_, fun μ hμ T hT => hinj ?_⟩
  · obtain ⟨e⟩ := h.2.2.1
    dsimp only
    rw [← ht, ← e.inv_hom_id, braidTrace_comp_comm (W := 𝟙_ C) (W' := 𝟙_ C), e.hom_inv_id,
      braidTrace_unit, one_smul]
  · obtain ⟨s, hs⟩ := exists_boxRetracts h hμ
    have hZX := braidTrace_tensor_id (pow_ne_zero μ.card hσ)
      (monodromy_eq h hS hsq _ μ hμ rfl) hl hd (ht μ)
    rw [← hs, braidTrace_sum] at hZX
    dsimp only
    rw [← hZX, Finset.sum_smul, Finset.sum_subtype (p := fun ν => ν ∈ S ∧ Adjacent μ ν) T hT]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [braidTrace_comp_comm (W := Y ν.1) (W' := (Y ν.1)ᘁ), (s ν).retract, ht]

end IsBoxRuleLabelling

end TubaWenzl
