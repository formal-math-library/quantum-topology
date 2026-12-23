/-
Categories with the fusion rules of a fusion category of Sp(2).
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.RankOneCases
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.RowChainRoot
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.RowTop
import Canon.Lemmas.KazhdanWenzl.BCD.CategoryTower
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.Closing

/-!
# The fusion rules of the symplectic categories of rank one

* `TubaWenzl.IsRowChain.exists_transport`: the fusion rule of one row passes along an isomorphism
  of Grothendieck rings that matches the simple objects.
* `TubaWenzl.IsKauffmanQuotient.crossingData`: the crossing data of a Kauffman quotient.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat KazhdanWenzl Module

namespace TubaWenzl

universe v u v' u'

/-- **Transport of the fusion rule of one row** along a ring isomorphism that matches the simple
objects. -/
theorem IsRowChain.exists_transport {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear ℂ D]
    [MonoidalCategory D] [IsTensor ℂ D] [IsSemisimple D] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [IsTensor ℂ C] [IsSemisimple C]
    {S : ℕ → D} {M : ℕ} (h : IsRowChain S M) (i : GrothendieckRing D ≃+* GrothendieckRing C)
    (hi : i '' GrothendieckRing.simpleClasses D = GrothendieckRing.simpleClasses C) :
    ∃ T : ℕ → C, IsRowChain T M := by
  classical
  have hex : ∀ j, ∃ Y : C, j ≤ M →
      Simple Y ∧ (GrothendieckRing.mk Y : GrothendieckRing C) = i (GrothendieckRing.mk (S j)) := by
    intro j
    by_cases hj : j ≤ M
    · obtain ⟨Y, hY, e⟩ : i (GrothendieckRing.mk (S j)) ∈ GrothendieckRing.simpleClasses C :=
        hi ▸ ⟨_, ⟨S j, h.simple j hj, rfl⟩, rfl⟩
      exact ⟨Y, fun _ => ⟨hY, e.symm⟩⟩
    · exact ⟨𝟙_ C, fun h' => absurd h' hj⟩
  choose T hT using hex
  have h2 := h.two_le
  refine ⟨T, h2, ?_, fun j hj => (hT j hj).1, fun a ha b hb e => ?_, fun Y hY => ?_,
    fun j hj => ?_, fun j hj => ?_⟩
  · refine GrothendieckRing.nonempty_iso_of_mk_eq ℂ ?_
    rw [(hT 0 (Nat.zero_le M)).2, GrothendieckRing.mk_eq_of_iso h.unit.some,
      GrothendieckRing.mk_unit, map_one, GrothendieckRing.mk_unit]
  · refine h.eq_of_iso a ha b hb (GrothendieckRing.nonempty_iso_of_mk_eq ℂ (i.injective ?_))
    rw [← (hT a ha).2, ← (hT b hb).2, GrothendieckRing.mk_eq_of_iso e.some]
  · obtain ⟨_, ⟨Z, hZ, rfl⟩, e⟩ : GrothendieckRing.mk Y ∈
        i '' GrothendieckRing.simpleClasses D := hi.symm ▸ ⟨Y, hY, rfl⟩
    obtain ⟨j, hj, ⟨φ⟩⟩ := h.exists_iso Z hZ
    refine ⟨j, hj, GrothendieckRing.nonempty_iso_of_mk_eq ℂ ?_⟩
    rw [← e, (hT j hj).2, GrothendieckRing.mk_eq_of_iso φ]
  · rw [GrothendieckRing.mk_tensor, (hT (j + 1) (by omega)).2, (hT 1 (by omega)).2,
      (hT j (by omega)).2, (hT (j + 2) hj).2, ← map_mul, ← map_add, ← GrothendieckRing.mk_tensor,
      h.mk_mul j hj]
  · rw [GrothendieckRing.mk_tensor, (hT M le_rfl).2, (hT 1 (by omega)).2, (hT j (by omega)).2,
      ← map_mul, ← GrothendieckRing.mk_tensor, h.mk_mul_last j hj]

/-- **The crossing data of a quotient** with skein parameter `q - q⁻¹`. -/
theorem IsKauffmanQuotient.crossingData {k : Type*} [Field k] {D : Type u} [Category.{v} D]
    [Preadditive D] [Linear k D] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
    [BraidedCategory D] {V : D} {q r d : k} (p : ExactPairing V V) (hq : q ≠ 0) (hr : r ≠ 0)
    (hrel : r - r⁻¹ = (q - q⁻¹) * (d - 1))
    (hsk : (β_ V V).hom - (β_ V V).inv = (q - q⁻¹) • (𝟙 (V ⊗ V) - p.evaluation' ≫ p.coevaluation'))
    (hk1 : p.coevaluation' ≫ (β_ V V).hom = r⁻¹ • p.coevaluation')
    (hk2 : (β_ V V).hom ≫ p.evaluation' = r⁻¹ • p.evaluation')
    (hloop : p.coevaluation' ≫ p.evaluation' = d • 𝟙 (𝟙_ D)) :
    SelfDual.CrossingData (k := k) V q (-q⁻¹) r⁻¹ d where
  mu_ne_zero := inv_ne_zero hr
  mul_sq_eq_one := by rw [mul_neg, mul_inv_cancel₀ hq]; norm_num
  loop := hloop
  loop_relation := by
    linear_combination r⁻¹ * hrel + (1 - r⁻¹ * (q - q⁻¹) * d) * mul_inv_cancel₀ hq -
      mul_inv_cancel₀ hr
  coev_braiding := hk1
  braiding_ev := hk2
  quadratic := by
    have h := congrArg ((β_ V V).hom ≫ ·) hsk
    simp only [Preadditive.comp_sub, Iso.hom_inv_id, Linear.comp_smul, Category.comp_id,
      reassoc_of% hk2, Linear.smul_comp] at h
    rw [sub_eq_iff_eq_add] at h
    rw [h]
    show (q - q⁻¹) • ((β_ V V).hom - r⁻¹ • (p.evaluation' ≫ p.coevaluation')) + 𝟙 (V ⊗ V) =
      (q + -q⁻¹) • (β_ V V).hom - (q * -q⁻¹) • 𝟙 (V ⊗ V) +
        (r⁻¹ * (q * -q⁻¹) * (q + -q⁻¹)) • (p.evaluation' ≫ p.coevaluation')
    match_scalars
    all_goals field_simp
    all_goals ring

end TubaWenzl
