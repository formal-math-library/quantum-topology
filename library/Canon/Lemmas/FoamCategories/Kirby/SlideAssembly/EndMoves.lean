/-
Annuli born and dying split, so scalars between them are units.
-/
import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.SoloExistence

/-!
# Annuli with retractions and sections

In every marking a circle is twice a unit, so an annulus born has a retraction and one dying has
a section.  So an annulus that is a multiple of a map is a unit times it, and its image in other
towers needs no more than scalars at each of its moves.

## Main results

* `FoamCat.eqUpToUnit_of_eq_smul`: multiples with a retraction or a section.
* `FoamCat.TangleMarking.exists_retraction_of_isBirthMovie`,
  `FoamCat.TangleMarking.exists_section_of_isDeathMovie`: annuli split.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

/-- **A multiple with a retraction or a section** is a multiple by a unit. -/
theorem eqUpToUnit_of_eq_smul {k : Type} [Field k] {C : Type*} [Category C] [Preadditive C]
    [Linear k C] {A B : C} {x y : A ⟶ B} {s : k} (e : x = s • y)
    (h : (∃ r, x ≫ r = 𝟙 A) ∨ ∃ r, r ≫ x = 𝟙 B) : EqUpToUnit k x y := by
  by_cases hs : s = 0
  · subst hs
    rw [zero_smul] at e
    subst e
    have hy : y = 0 := by
      rcases h with ⟨r, hr⟩ | ⟨r, hr⟩
      · rw [← Category.id_comp y, ← hr, Limits.zero_comp, Limits.zero_comp]
      · rw [← Category.comp_id y, ← hr, Limits.comp_zero, Limits.comp_zero]
    rw [hy]
  · exact ⟨Units.mk0 s hs, e⟩

namespace TangleMarking

variable {k : Type} [Field k] [CharZero k] {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}
  (M : TangleMarking T) {t : Fin r → ℤ} {m m' : Fin r → ℕ} {i : Fin r} {a : ℕ}

/-- **An annulus born has a retraction.** -/
theorem exists_retraction_of_isBirthMovie (ha : a ≤ m i) (hs : IsTurnStep i m m')
    {f : M.colourArrow k t m ⟶ M.colourArrow k t m'}
    (hf : IsBirthMovie M t t m m' i a (M.towerAfter_colourTower t m)
      (M.towerAfter_colourTower t m') f) :
    ∃ g, f ≫ g = 𝟙 (M.colourArrow k t m) := by
  obtain ⟨c, hc⟩ := M.exists_unit_of_isBirthMovie i ha (by rw [hs.self]) rfl
    (fun j hj => ⟨rfl, hs.other j hj⟩) hf (M.isBirthMovie_soloCup k ha hs)
  replace hc : f = (c : k) • M.soloCup k t ha hs := hc
  obtain ⟨u, hu⟩ := (M.soloFamily_keepsLaws k).circle i a (t := t) ha hs
  refine ⟨((c : k) * (2 * u))⁻¹ • M.soloCap k t ha hs, ?_⟩
  have e : M.soloCup k t ha hs ≫ M.soloCap k t ha hs = (2 * u : k) • 𝟙 _ := by
    simpa only [M.soloFamily_cup k, M.soloFamily_cap k] using hu
  rw [hc, Linear.smul_comp, Linear.comp_smul, e, smul_smul, smul_smul,
    mul_right_comm, mul_inv_cancel₀ (mul_ne_zero c.ne_zero (mul_ne_zero two_ne_zero u.ne_zero)),
    one_smul]

/-- **An annulus dying has a section.** -/
theorem exists_section_of_isDeathMovie (ha : a ≤ m i) (hs : IsTurnStep i m m')
    {f : M.colourArrow k t m' ⟶ M.colourArrow k t m}
    (hf : IsDeathMovie M t t m' m i a (M.towerAfter_colourTower t m')
      (M.towerAfter_colourTower t m) f) :
    ∃ g, g ≫ f = 𝟙 (M.colourArrow k t m) := by
  obtain ⟨c, hc⟩ := M.exists_unit_of_isDeathMovie i ha (by rw [hs.self]) rfl
    (fun j hj => ⟨rfl, hs.other j hj⟩) hf (M.isDeathMovie_soloCap k ha hs)
  replace hc : f = (c : k) • M.soloCap k t ha hs := hc
  obtain ⟨u, hu⟩ := (M.soloFamily_keepsLaws k).circle i a (t := t) ha hs
  refine ⟨((c : k) * (2 * u))⁻¹ • M.soloCup k t ha hs, ?_⟩
  have e : M.soloCup k t ha hs ≫ M.soloCap k t ha hs = (2 * u : k) • 𝟙 _ := by
    simpa only [M.soloFamily_cup k, M.soloFamily_cap k] using hu
  rw [hc, Linear.comp_smul, Linear.smul_comp, e, smul_smul, smul_smul]
  refine (congrArg (· • 𝟙 (M.colourArrow k t m)) ?_).trans (one_smul k _)
  field_simp

end TangleMarking

end FoamCat

end
