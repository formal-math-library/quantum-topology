/-
Satellite functors seen from any marking of the framed tangle.
-/
import Canon.Lemmas.FurtherNotions.FoamCategories.SatelliteHomology

/-!
# Satellite functors in a marking

The values of a satellite functor are the towers of cables, and its generators the maps of dots and
annuli, for one marking of the framed tangle.  Since any two markings agree, this holds for every
marking, up to scalars.

## Main results

* `FoamCat.IsSatelliteFunctor.exists_iso_of_marking`.
-/

open CategoryTheory BarNatan FoamCat.ShiftedDottedTL

noncomputable section

namespace FoamCat

variable {k : Type} [Field k] [CharZero k] {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}
  {ν : Option (ℤ → ℤ × ℤ)}
  {Φ : (Fin r → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k (u.length + v.length)}

/-- **Satellite functors in a marking**: the values are the towers of the cables with this marking,
and the maps of dots and annuli there are those of the generators, up to scalars; for dots these do
not depend on the shifts. -/
theorem IsSatelliteFunctor.exists_iso_of_marking (hΦ : IsSatelliteFunctor T Φ ν)
    (M : TangleMarking T) (hM : ∀ t m, towerAfter u.length (M.colourTower t m ν) = v.length) :
    ∃ (e : ∀ t m, Φ.obj (powerTuple k t m) ≅ towerObj k u.length (M.colourTower t m ν) (hM t m))
      (δ : Fin r → (Fin r → ℕ) → kˣ),
      ∀ (g : DottedTLGen) (i : Fin r) (a b : ℕ) (t t' : Fin r → ℤ) (m m' : Fin r → ℕ)
        (hn : a + g.dom + b = m i) (hm : a + g.cod + b = m' i) (hd : g.degree = t i - t' i)
        (ho : ∀ j, j ≠ i → t j = t' j ∧ m j = m' j) (f),
        M.IsGeneratorMap g t t' m m' i a (hM t m) (hM t' m') f →
        ∃ c : kˣ, (g = .dot → c = δ i m) ∧
          Φ.map (genAt i g a b hn hm hd ho) ≫ (e t' m').hom = (c : k) • ((e t m).hom ≫ f) := by
  obtain ⟨-, M', hM', w, hw⟩ := hΦ
  obtain ⟨e, δ, he⟩ := FurtherNotions.SatelliteHomology.exists_agreement (k := k) M M' hM hM'
  refine ⟨fun t m => w t m ≪≫ (e t m).symm, fun i m => (δ i m)⁻¹,
    fun g i a b t t' m m' hn hm hd ho f hf => ?_⟩
  obtain rfl : t' = Function.update t i (t i - g.degree) := funext fun j => by
    rcases eq_or_ne j i with rfl | h
    · rw [Function.update_self]
      omega
    · rw [Function.update_of_ne h, (ho j h).1]
  obtain rfl : m' = Function.update m i (a + g.cod + b) := funext fun j => by
    rcases eq_or_ne j i with rfl | h
    · rw [Function.update_self, hm]
    · rw [Function.update_of_ne h, (ho j h).2]
  obtain ⟨f', hf', q⟩ := hw g t m i a b hn
  obtain ⟨c, hc, p⟩ := he g i a b _ _ _ _ hn hm hd ho f f' hf hf'
  refine ⟨c⁻¹, fun h => by rw [hc h], ?_⟩
  have p' : f' ≫ (e _ _).inv = ((c⁻¹ : kˣ) : k) • ((e t m).inv ≫ f) := by
    rw [Iso.comp_inv_eq, Linear.smul_comp, Category.assoc, p, Linear.comp_smul, smul_smul,
      Units.inv_mul, one_smul, Iso.inv_hom_id_assoc]
  rw [genAt_eq_tupleGen, Iso.trans_hom, reassoc_of% q, Iso.symm_hom, p', Linear.comp_smul,
    Iso.trans_hom, Iso.symm_hom, Category.assoc]

end FoamCat

end
