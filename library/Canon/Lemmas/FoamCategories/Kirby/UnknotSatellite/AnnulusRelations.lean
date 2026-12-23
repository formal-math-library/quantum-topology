/-
Relations between the maps of annuli in a cable.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.EssentialAnnuli
import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.SoloExistence

/-!
# Relations between the maps of annuli

The maps of dots and annuli in the cables of a framed tangle satisfy the relations of the dotted
Temperley-Lieb category up to units: they are the values of a functor, up to units.

## Main results

* `FoamCat.TangleMarking.exists_unit_comp_isGenMap`: a relation between two generators.
-/

open CategoryTheory CategoryTheory.Limits BarNatan

noncomputable section

namespace FoamCat.TangleMarking

variable {k : Type} [Field k] [CharZero k] {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}
  (M : TangleMarking T) {i : Fin r}

/-- **Relations of the annular category hold for the maps of annuli, up to units.** -/
theorem exists_unit_comp_isGenMap {g g' : DottedTLGen} {a b a' b' : ℕ} {t t' : Fin r → ℤ}
    {m m' : Fin r → ℕ} (hn : a + g.dom + b = m i) (hm : a + g.cod + b = m' i)
    (hd : g.degree = t i - t' i) (ho : ∀ j, j ≠ i → t j = t' j ∧ m j = m' j)
    (hn' : a' + g'.dom + b' = m' i) (hm' : a' + g'.cod + b' = m i) (hd' : g'.degree = t' i - t i)
    {c : k} (h : ShiftedDottedTL.gen (k := k) g a b hn hm hd ≫
      ShiftedDottedTL.gen g' a' b' hn' hm' hd' = c • 𝟙 _)
    {f : M.cableObj k t m ⟶ M.cableObj k t' m'} (hf : M.IsGenMap g i a t t' m m' f)
    {f' : M.cableObj k t' m' ⟶ M.cableObj k t m} (hf' : M.IsGenMap g' i a' t' t m' m f') :
    ∃ x : kˣ, f ≫ f' = ((x : k) * c) • 𝟙 _ := by
  have L := M.soloFamily_keepsLaws k
  obtain ⟨Φ, e, hΦ, he⟩ := M.exists_satellite_of_gen (gen := (M.soloFamily k).gen)
    (fun i g a b {_ _ _ _} hn hm hd ho => M.isGenMap_soloFamily k i g a b hn hm hd ho)
    ⟨L.interchange, L.comm, L.circle, L.zigzags, L.dotCap, L.dotCup, L.dotSq, L.neck⟩
  have key : ∀ (g : DottedTLGen) (a b : ℕ) {t t' : Fin r → ℤ} {m m' : Fin r → ℕ}
      (hn : a + g.dom + b = m i) (hm : a + g.cod + b = m' i) (hd : g.degree = t i - t' i)
      (ho : ∀ j, j ≠ i → t j = t' j ∧ m j = m' j) (f : M.cableObj k t m ⟶ M.cableObj k t' m'),
      M.IsGenMap g i a t t' m m' f → ∃ x : kˣ, (e t m).hom ≫ f = (x : k) •
        (Φ.map (ShiftedDottedTL.genAt i g a b hn hm hd ho) ≫ (e t' m').hom) := by
    intro g a b t t' m m' hn hm hd ho f hf
    obtain rfl : t' = Function.update t i (t i - g.degree) := funext fun l => by
      rcases eq_or_ne l i with rfl | h
      · simp [hd]
      · simp [h, (ho l h).1]
    obtain rfl : m' = Function.update m i (a + g.cod + b) := funext fun l => by
      rcases eq_or_ne l i with rfl | h
      · simp [hm]
      · simp [h, (ho l h).2]
    obtain ⟨f', hf', e'⟩ := he g t m i a b hn
    obtain ⟨x, -, hx⟩ := M.exists_unit_of_isGenMap g hn hm hd ho hf hf'
    refine ⟨x, ?_⟩
    rw [ShiftedDottedTL.genAt_eq_tupleGen, e', hx]
    simp
  have ho' : ∀ j, j ≠ i → t' j = t j ∧ m' j = m j := fun j hj =>
    ⟨(ho j hj).1.symm, (ho j hj).2.symm⟩
  obtain ⟨x, hx⟩ := key g a b hn hm hd ho f hf
  obtain ⟨y, hy⟩ := key g' a' b' hn' hm' hd' ho' f' hf'
  refine ⟨x * y, ?_⟩
  have h₁ := LinearInEach.map_genAt_comp hΦ.1 hn hm hd ho hn' hm' hd' ho' c h
  rw [← cancel_epi (e t m).hom, ← Category.assoc, hx, Linear.smul_comp, Category.assoc, hy,
    Linear.comp_smul, smul_smul, ← Category.assoc, ← Φ.map_comp, h₁]
  simp [smul_smul]

end FoamCat.TangleMarking

end
