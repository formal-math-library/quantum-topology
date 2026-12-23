import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.SquareGauge
import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.TupleLift

/-!
# A functor of tuples from values known up to units

Values on generators in each place whose laws hold up to units on turnbacks are, after multiplying
the turnbacks by units, those of a functor of tuples linear in each place.

## Main results

* `FoamCat.GenFamily.IsExactUpToUnits.exists_functor`.
-/

noncomputable section

open CategoryTheory

namespace FoamCat.GenFamily

open ShiftedDottedTL

variable {k : Type} [Field k] [CharZero k] {r : ℕ} {C : Type*} [Category C] [Preadditive C]
  [Linear k C] {F : GenFamily C r}

/-- **Values known up to units on turnbacks give a functor of tuples** that is linear in each
place, agrees with them on dots and up to units on cups and caps. -/
theorem IsExactUpToUnits.exists_functor (hF : F.IsExactUpToUnits k) :
    ∃ (Φ : (Fin r → ShiftedDottedTL k) ⥤ C) (_ : LinearInEach Φ)
      (e : ∀ t m, Φ.obj (powerTuple k t m) ≅ F.obj t m),
      ∀ (i : Fin r) (g : DottedTLGen) (a b : ℕ) {t t' : Fin r → ℤ} {m m' : Fin r → ℕ}
        (hn : a + g.dom + b = m i) (hm : a + g.cod + b = m' i) (hd : g.degree = t i - t' i)
        (ho : ∀ j, j ≠ i → t j = t' j ∧ m j = m' j),
        ∃ c : kˣ, (g = .dot → c = 1) ∧ Φ.map (genAt i g a b hn hm hd ho) ≫ (e t' m').hom =
          (c : k) • ((e t m).hom ≫ F.gen i g a b hn hm hd ho) := by
  obtain ⟨w, hw, hN⟩ := hF.exists_isNormalised
  obtain ⟨w', hw', hE⟩ := hN.exists_isExact
  obtain ⟨Φ, hΦ, e, he⟩ := hE.exists_functor
  refine ⟨Φ, hΦ, e, fun i g a b {t t' m m'} hn hm hd ho => ⟨w' i g a t m * w i g a t m, ?_, ?_⟩⟩
  · rintro rfl
    rw [hw, hw', one_mul]
  · refine (he i g a b hn hm hd ho).trans ?_
    simp only [rescale, Linear.comp_smul, smul_smul, Units.val_mul]

end FoamCat.GenFamily
