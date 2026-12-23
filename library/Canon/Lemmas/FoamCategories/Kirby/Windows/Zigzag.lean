/-
The two zigzags of an annulus, from their round trips.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.UnitMultiple
import Mathlib.Algebra.Field.Basic

/-!
# The two zigzags

The saddles at the marked point change the two turnbacks one at a time.  The product of the two
zigzags is that of two round trips.  If a birth followed by the change of one turnback is, up to a
unit, the other birth followed by the change of the other, both zigzags are units.

## Main results

* `FoamCat.zigzag_comp_zigzag`: two zigzags are two round trips.
* `FoamCat.exists_zigzag_units`: both zigzags are units.
-/

open CategoryTheory

namespace FoamCat

variable {k : Type} [Field k] {C : Type*} [Category C] [Preadditive C] [Linear k C]

/-- **Two zigzags are two round trips.**  `βa`, `βb` are the births, `δa`, `δb` the deaths, `G`,
`G'`, `G₁` change one turnback and `H`, `H'`, `H₁` the other; the round trip of the first has the
value `μ` and that of the second `ν`, and the two changes back commute. -/
theorem zigzag_comp_zigzag {X A B M N A' B' : C} {βa : X ⟶ A} {G : A ⟶ M} {H : M ⟶ B'}
    {δb : B' ⟶ X} {βb : X ⟶ B} {G' : B ⟶ N} {H' : N ⟶ A'} {δa : A' ⟶ X} {H₁ : B ⟶ M}
    {G₁ : M ⟶ A'} {μ ν : k} (hex : G' ≫ H' = H₁ ≫ G₁)
    (hg : (βa ≫ G) ≫ G₁ ≫ δa = μ • 𝟙 X) (hh : (βb ≫ H₁) ≫ H ≫ δb = ν • 𝟙 X)
    [IsIso (βb ≫ H₁)] :
    (βa ≫ G ≫ H ≫ δb) ≫ βb ≫ G' ≫ H' ≫ δa = (μ * ν) • 𝟙 X := by
  have hq : H ≫ δb = ν • inv (βb ≫ H₁) := by
    rw [← cancel_epi (βb ≫ H₁), hh, Linear.comp_smul, IsIso.hom_inv_id]
  have hmid : (H ≫ δb) ≫ βb ≫ H₁ = ν • 𝟙 M := by
    rw [hq, Linear.smul_comp, IsIso.inv_hom_id]
  simp only [Category.assoc] at hg hmid ⊢
  rw [reassoc_of% hex, reassoc_of% hmid]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, hg, smul_smul]
  rw [mul_comm]

/-- **Both zigzags are units**, with the product of the two round trips, if the birth `βa` and
the change `G` agree up to a unit with `βb` and `H₁`. -/
theorem exists_zigzag_units {X A B M N A' B' : C} {βa : X ⟶ A} {G : A ⟶ M} {H : M ⟶ B'}
    {δb : B' ⟶ X} {βb : X ⟶ B} {G' : B ⟶ N} {H' : N ⟶ A'} {δa : A' ⟶ X} {H₁ : B ⟶ M}
    {G₁ : M ⟶ A'} {μ ν : kˣ} (hex : G' ≫ H' = H₁ ≫ G₁)
    (hg : (βa ≫ G) ≫ G₁ ≫ δa = (μ : k) • 𝟙 X) (hh : (βb ≫ H₁) ≫ H ≫ δb = (ν : k) • 𝟙 X)
    (hι : EqUpToUnit k (βa ≫ G) (βb ≫ H₁)) [IsIso (βb ≫ H₁)] :
    ∃ z z' : kˣ, z * z' = μ * ν ∧ βa ≫ G ≫ H ≫ δb = (z : k) • 𝟙 X ∧
      βb ≫ G' ≫ H' ≫ δa = (z' : k) • 𝟙 X := by
  obtain ⟨c, hc⟩ := hι
  simp only [Category.assoc] at hh
  have hz : βa ≫ G ≫ H ≫ δb = ((c * ν : kˣ) : k) • 𝟙 X := by
    rw [← Category.assoc, hc, Linear.smul_comp, Category.assoc, hh, smul_smul, Units.val_mul]
  refine ⟨c * ν, μ * ν * (c * ν)⁻¹, by rw [mul_comm (c * ν), inv_mul_cancel_right], hz, ?_⟩
  have key := zigzag_comp_zigzag hex hg (by simp only [Category.assoc]; exact hh)
  rw [hz, Linear.smul_comp, Category.id_comp] at key
  have e := congrArg ((((c * ν)⁻¹ : kˣ) : k) • ·) key
  simp only [smul_smul, Units.inv_mul, one_smul] at e
  rw [e, ← Units.val_mul, ← Units.val_mul, mul_comm (c * ν)⁻¹]

end FoamCat
