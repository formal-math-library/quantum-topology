/-
Maps of annuli vanish only on cables that vanish.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.MarkedAgreement
import Canon.Lemmas.FoamCategories.Kirby.Windows.UnitMultiple

/-!
# Essential annuli

In a satellite functor a turnback and the turnback back at the same place compose to twice the
identity.  So the map of an annulus vanishes only if a cable at an end vanishes.  A comparison of
two such maps by any scalar is then a comparison by a unit, so maps between windows whose classes
are the multiples of one need not be shown different from zero one by one.

## Main definitions

* `FoamCat.TangleMarking.HasEssentialAnnuli`: annuli vanish only on vanishing cables.

## Main results

* `FoamCat.TangleMarking.hasEssentialAnnuli_of_functor`: with a satellite functor they do.
* `FoamCat.exists_unit_of_exists_smul`: scalars are units.
-/

noncomputable section

open CategoryTheory BarNatan

namespace FoamCat

/-- **A scalar between two maps is a unit** if both ends of the square vanish whenever one of
them does. -/
theorem exists_unit_of_exists_smul {k : Type} [Field k] {C : Type*} [Category C] [Preadditive C]
    [Linear k C] {X Y X' Y' : C} {i : X ≅ X'} {j : Y ≅ Y'} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (hf : f = 0 → 𝟙 X = 0 ∨ 𝟙 Y = 0) (h : ∃ c : k, f ≫ j.hom = c • (i.hom ≫ f')) :
    ∃ c : kˣ, f ≫ j.hom = (c : k) • (i.hom ≫ f') := by
  obtain ⟨c, hc⟩ := h
  rcases eq_or_ne c 0 with rfl | hc0
  · have h0 : f = 0 := by
      rw [← cancel_mono j.hom, hc, zero_smul, Limits.zero_comp]
    refine ⟨1, ?_⟩
    rw [h0, Limits.zero_comp, Units.val_one, one_smul]
    rcases hf h0 with hX | hY
    · rw [← Category.id_comp i.hom, hX, Limits.zero_comp, Limits.zero_comp]
    · rw [← Category.comp_id (i.hom ≫ f'), ← j.inv_hom_id, ← Category.id_comp j.hom, hY,
        Limits.zero_comp, Limits.comp_zero, Limits.comp_zero]
  · exact ⟨Units.mk0 c hc0, hc⟩

namespace TangleMarking

variable {k : Type} [Field k] {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}

variable (k) in
/-- The map of an annulus vanishes only if the cable at one of its ends does. -/
def HasEssentialAnnuli (M : TangleMarking T) : Prop :=
  ∀ (g : DottedTLGen) (i : Fin r) (a b : ℕ) (t t' : Fin r → ℤ) (m m' : Fin r → ℕ),
    g ≠ .dot → a + g.dom + b = m i → a + g.cod + b = m' i → g.degree = t i - t' i →
    (∀ j, j ≠ i → t j = t' j ∧ m j = m' j) →
    ∀ f : M.cableObj k t m ⟶ M.cableObj k t' m', M.IsGenMap g i a t t' m m' f → f = 0 →
      𝟙 (M.cableObj k t m) = 0 ∨ 𝟙 (M.cableObj k t' m') = 0

variable [CharZero k]

/-- **With a satellite functor the annuli are essential.** -/
theorem hasEssentialAnnuli_of_functor (M : TangleMarking T)
    {Φ : (Fin r → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k (u.length + v.length)}
    (hΦ : LinearInEach Φ) (e : ∀ t m, Φ.obj (powerTuple k t m) ≅ M.cableObj k t m)
    (he : ∀ (g : DottedTLGen) (t : Fin r → ℤ) (m : Fin r → ℕ) (i : Fin r) (a b : ℕ)
      (hn : a + g.dom + b = m i), ∃ f, M.IsGenMap g i a t (Function.update t i (t i - g.degree)) m
          (Function.update m i (a + g.cod + b)) f ∧
        Φ.map (tupleGen g t m i a b hn) = (e t m).hom ≫ f ≫ (e _ _).inv) :
    M.HasEssentialAnnuli k := by
  have key : ∀ (g : DottedTLGen) (i : Fin r) (a b : ℕ) {t t' : Fin r → ℤ} {m m' : Fin r → ℕ}
      (hn : a + g.dom + b = m i) (hm : a + g.cod + b = m' i) (hd : g.degree = t i - t' i)
      (ho : ∀ j, j ≠ i → t j = t' j ∧ m j = m' j)
      (f : M.cableObj k t m ⟶ M.cableObj k t' m'), M.IsGenMap g i a t t' m m' f → f = 0 →
      Φ.map (ShiftedDottedTL.genAt i g a b hn hm hd ho) = 0 := by
    intro g i a b t t' m m' hn hm hd ho f hf h0
    obtain rfl : t' = Function.update t i (t i - g.degree) := funext fun l => by
      rcases eq_or_ne l i with rfl | h
      · simp [hd]
      · simp [h, (ho l h).1]
    obtain rfl : m' = Function.update m i (a + g.cod + b) := funext fun l => by
      rcases eq_or_ne l i with rfl | h
      · simp [hm]
      · simp [h, (ho l h).2]
    obtain ⟨f', hf', e'⟩ := he g t m i a b hn
    obtain ⟨c, -, hc⟩ := M.exists_unit_of_isGenMap g hn hm hd ho hf' hf
    rw [ShiftedDottedTL.genAt_eq_tupleGen, e', hc, h0, smul_zero, Limits.zero_comp,
      Limits.comp_zero]
  intro g i a b t t' m m' hg hn hm hd ho f hf h0
  obtain rfl : t = t' := funext fun l => by
    rcases eq_or_ne l i with rfl | h
    · rcases g with ⟨⟩ | _ | _
      · exact absurd rfl hg
      all_goals simp only [DottedTLGen.degree] at hd; omega
    · exact (ho l h).1
  rcases g with ⟨⟩ | _ | _
  · exact absurd rfl hg
  · left
    have h2 := hΦ.map_cup_cap_self hn hm ho (a := a) (b := b) (hn' := by
      simpa [DottedTLGen.dom, DottedTLGen.cod] using hm) (hm' := by
      simpa [DottedTLGen.dom, DottedTLGen.cod] using hn)
      (ho' := fun l hl => ⟨rfl, (ho l hl).2.symm⟩) (by simp [DottedTLGen.degree])
      (by simp [DottedTLGen.degree])
    rw [Φ.map_comp, key .cup i a b hn hm hd ho f hf h0, Limits.zero_comp, eq_comm,
      IsUnit.smul_eq_zero (Ne.isUnit (two_ne_zero : (2 : k) ≠ 0))] at h2
    rw [← (e t m).inv_hom_id, ← Category.id_comp (e t m).hom, h2, Limits.zero_comp,
      Limits.comp_zero]
  · right
    have h2 := hΦ.map_cup_cap_self (k := k) (i := i) (a := a) (b := b) (t := t) (m := m')
      (m' := m) (by simpa [DottedTLGen.dom, DottedTLGen.cod] using hm)
      (by simpa [DottedTLGen.dom, DottedTLGen.cod] using hn)
      (fun l hl => ⟨rfl, (ho l hl).2.symm⟩) hn hm ho (by simp [DottedTLGen.degree])
      (by simp [DottedTLGen.degree])
    rw [Φ.map_comp, key .cap i a b hn hm hd ho f hf h0, Limits.comp_zero, eq_comm,
      IsUnit.smul_eq_zero (Ne.isUnit (two_ne_zero : (2 : k) ≠ 0))] at h2
    rw [← (e t m').inv_hom_id, ← Category.id_comp (e t m').hom, h2, Limits.zero_comp,
      Limits.comp_zero]

end TangleMarking

end FoamCat

end
