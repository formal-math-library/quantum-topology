/-
The triples of simple objects of `SU(2)` at a level with an invariant in their product.
-/
import Canon.Lemmas.QuantumSl2.TiltingRibbon
import Canon.Lemmas.QuantumSl2.VerlindeFusion

/-!
# Admissible triples of quantum `sl₂`

Let `q ^ 2 = s ^ 4` be a primitive root of unity of order `K + 2`.  For the simple objects
`W_0, …, W_K` of the quotient of the tilting modules of quantum `sl₂` there is a non-zero morphism
from the unit object to `W_a ⊗ (W_b ⊗ W_c)` exactly when `a + b + c` is even, no one of the three
is greater than the sum of the others, and `a + b + c ≤ 2 K`.

## Main results

* `FurtherTheory.HandlebodySpine.nonempty_rightDual_weylSeq_iso`: the simple objects are self-dual.
* `FurtherTheory.HandlebodySpine.exists_unit_hom_ne_zero_iff`: the rule.
-/

open CategoryTheory MonoidalCategory QuantumSl2 QuantumSl2.VerlindeCat

universe v u

namespace FurtherTheory.HandlebodySpine

/-- Morphisms out of the unit object into `Y ⊗ Z` are morphisms out of the dual of `Y` into `Z`. -/
theorem exists_unit_hom_tensor_ne_zero_iff {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [Preadditive C] [MonoidalPreadditive C] (Y Y' Z : C) [ExactPairing Y Y'] :
    (∃ f : 𝟙_ C ⟶ Y ⊗ Z, f ≠ 0) ↔ ∃ g : Y' ⟶ Z, g ≠ 0 := by
  have h0 : tensorLeftHomEquiv (𝟙_ C) Y Y' Z 0 = 0 := by
    simp [tensorLeftHomEquiv]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨(ρ_ Y').inv ≫ (tensorLeftHomEquiv (𝟙_ C) Y Y' Z).symm f, fun h => hf ?_⟩
    rw [Iso.inv_comp_eq, Limits.comp_zero, Equiv.symm_apply_eq, h0] at h
    exact h
  · rintro ⟨g, hg⟩
    refine ⟨tensorLeftHomEquiv (𝟙_ C) Y Y' Z ((ρ_ Y').hom ≫ g), fun h => hg ?_⟩
    have h' := (tensorLeftHomEquiv (𝟙_ C) Y Y' Z).injective (h.trans h0.symm)
    rwa [← Iso.eq_inv_comp, Limits.comp_zero] at h'

variable {k : Type u} [Field k] {s : kˣ} {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
  (hs : IsPrimitiveRoot ((s : k) ^ 4) ℓ)

include hℓ hs

/-- The simple objects `W_0, …, W_K`, `K + 2 = ℓ`, are self-dual. -/
theorem nonempty_rightDual_weylSeq_iso [RightRigidCategory (VerlindeCat s)] (K : ℕ)
    (hK : K + 2 = ℓ) (a : ℕ) (ha : a ≤ K) :
    Nonempty ((weylSeq hℓ hs a : VerlindeCat s)ᘁ ≅ weylSeq hℓ hs a) := by
  have := isFusion hℓ hs
  have := TensorCat.IsMultitensor.monoidalPreadditiveB (k := k) (C := VerlindeCat s)
  have := TensorCat.IsMultitensor.monoidalLinear (k := k) (C := VerlindeCat s)
  have hW := simple_weylSeq hℓ hs a (by omega)
  have hW' : Simple ((weylSeq hℓ hs a : VerlindeCat s)ᘁ) :=
    TensorCat.IsMultitensor.simple_of_exactPairing k (weylSeq hℓ hs a) _
  obtain ⟨m, hm, ⟨e⟩⟩ := exists_weylSeq_iso_of_simple hℓ hs _ hW'
  obtain ⟨f, hf⟩ := (exists_unit_hom_tensor_ne_zero_iff (weylSeq hℓ hs a)
    ((weylSeq hℓ hs a : VerlindeCat s)ᘁ) _).2 ⟨e.hom, fun h => id_nonzero _ <| by
      rw [← e.hom_inv_id, h, Limits.zero_comp]⟩
  obtain ⟨e0⟩ := nonempty_weylSeq_zero_iso hℓ hs
  have hdim := finrank_hom_weylSeq_tensor hℓ hs K hK a m 0 ha (by omega) (by omega)
  have hne : e0.hom ≫ f ≠ 0 := fun h => hf <| by
    rw [← e0.inv_hom_id_assoc f, h, Limits.comp_zero]
  have hfin := finite_hom_weylSeq hℓ hs K hK 0 (by omega) (weylSeq hℓ hs a ⊗ weylSeq hℓ hs m)
  have hpos := (Module.finrank_pos_iff_exists_ne_zero (R := k)).2 ⟨_, hne⟩
  rw [hdim] at hpos
  split_ifs at hpos with h
  · obtain rfl : a = m := by omega
    exact ⟨e⟩
  · exact absurd hpos (lt_irrefl 0)

/-- **Admissible triples.** -/
theorem exists_unit_hom_ne_zero_iff [RightRigidCategory (VerlindeCat s)] (K : ℕ) (hK : K + 2 = ℓ)
    (a b c : ℕ) (ha : a ≤ K) (hb : b ≤ K) (hc : c ≤ K) :
    (∃ f : 𝟙_ (VerlindeCat s) ⟶ weylSeq hℓ hs a ⊗ (weylSeq hℓ hs b ⊗ weylSeq hℓ hs c), f ≠ 0) ↔
      a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b ∧ a + b + c ≤ 2 * K ∧ Even (a + b + c) := by
  have := isFusion hℓ hs
  have := TensorCat.IsMultitensor.monoidalPreadditiveB (k := k) (C := VerlindeCat s)
  obtain ⟨e⟩ := nonempty_rightDual_weylSeq_iso hℓ hs K hK a ha
  have hfin := finite_hom_weylSeq hℓ hs K hK a ha (weylSeq hℓ hs b ⊗ weylSeq hℓ hs c)
  have hdim := finrank_hom_weylSeq_tensor hℓ hs K hK b c a hb hc ha
  have hiff : (∃ g : weylSeq hℓ hs a ⟶ weylSeq hℓ hs b ⊗ weylSeq hℓ hs c, g ≠ 0) ↔
      a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b ∧ a + b + c ≤ 2 * K ∧ Even (a + b + c) := by
    rw [← Module.finrank_pos_iff_exists_ne_zero (R := k), hdim, Nat.even_iff]
    split_ifs with h
    · exact iff_of_true one_pos (by omega)
    · exact iff_of_false (lt_irrefl 0) (by omega)
  rw [exists_unit_hom_tensor_ne_zero_iff (weylSeq hℓ hs a) ((weylSeq hℓ hs a : VerlindeCat s)ᘁ),
    ← hiff]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨e.inv ≫ g, fun h => hg (by rw [← e.hom_inv_id_assoc g, h, Limits.comp_zero])⟩
  · rintro ⟨g, hg⟩
    exact ⟨e.hom ≫ g, fun h => hg (by rw [← e.inv_hom_id_assoc g, h, Limits.comp_zero])⟩

end FurtherTheory.HandlebodySpine
