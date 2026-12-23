/-
A satellite functor from any chosen values of the generators.
-/
import Canon.Lemmas.FoamCategories.Kirby.Moves.AnnulusMovies
import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.SatelliteFamily

/-!
# A satellite functor from chosen values

The laws up to units are asked of values chosen for the purpose: for dots to pass turnbacks
exactly, the maps of annuli cannot be any.

## Main results

* `FoamCat.TangleMarking.exists_satellite_of_gen`: the functor at the marking, with its maps.
* `FoamCat.TangleMarking.exists_isSatelliteFunctor_of_gen`: the functor from such values.
-/

noncomputable section

open CategoryTheory BarNatan

namespace FoamCat

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}

variable {k : Type} [Field k] [CharZero k] (M : TangleMarking T)
    {gen : ∀ (i : Fin r) (g : DottedTLGen) (a b : ℕ) {t t' : Fin r → ℤ} {m m' : Fin r → ℕ},
      a + g.dom + b = m i → a + g.cod + b = m' i → g.degree = t i - t' i →
        (∀ j, j ≠ i → t j = t' j ∧ m j = m' j) → (M.cableObj k t m ⟶ M.cableObj k t' m')}
    (hgen : ∀ (i : Fin r) (g : DottedTLGen) (a b : ℕ) {t t' : Fin r → ℤ} {m m' : Fin r → ℕ}
      (hn : a + g.dom + b = m i) (hm : a + g.cod + b = m' i) (hd : g.degree = t i - t' i)
      (ho : ∀ j, j ≠ i → t j = t' j ∧ m j = m' j),
      M.IsGenMap g i a t t' m m' (gen i g a b hn hm hd ho))
    (h : GenFamily.IsExactUpToUnits k ⟨M.cableObj k, gen⟩)

include hgen h

/-- **Values that are maps of dots and of annuli and keep the laws up to units give a satellite
functor at their marking**: through isomorphisms with the cables of the marking it takes every
generator to one of its maps. -/
theorem TangleMarking.exists_satellite_of_gen :
    ∃ (Φ : (Fin r → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k (u.length + v.length))
      (e : ∀ t m, Φ.obj (powerTuple k t m) ≅ M.cableObj k t m),
      IsSatelliteFunctor T Φ ∧ ∀ (g : DottedTLGen) (t : Fin r → ℤ) (m : Fin r → ℕ) (i : Fin r)
        (a b : ℕ) (hn : a + g.dom + b = m i),
        ∃ f, M.IsGenMap g i a t (Function.update t i (t i - g.degree)) m
            (Function.update m i (a + g.cod + b)) f ∧
          Φ.map (tupleGen g t m i a b hn) = (e t m).hom ≫ f ≫ (e _ _).inv := by
  obtain ⟨Φ, hΦ, e, he⟩ := h.exists_functor
  have key : ∀ (g : DottedTLGen) (t : Fin r → ℤ) (m : Fin r → ℕ) (i : Fin r) (a b : ℕ)
      (hn : a + g.dom + b = m i), ∃ f, M.IsGenMap g i a t (Function.update t i (t i - g.degree)) m
          (Function.update m i (a + g.cod + b)) f ∧
        Φ.map (tupleGen g t m i a b hn) = (e t m).hom ≫ f ≫ (e _ _).inv := by
    intro g t m i a b hn
    obtain ⟨c, hc, hce⟩ := he i g a b (t := t) (t' := Function.update t i (t i - g.degree))
      (m := m) (m' := Function.update m i (a + g.cod + b)) hn (by simp) (by simp)
      fun j hj => by simp [hj]
    rw [ShiftedDottedTL.genAt_eq_tupleGen] at hce
    have hf := hgen i g a b (t := t) (t' := Function.update t i (t i - g.degree)) (m := m)
      (m' := Function.update m i (a + g.cod + b)) hn (by simp) (by simp) fun j hj => by simp [hj]
    refine ⟨(c : k) • gen i g a b hn _ _ _, ?_,
      by rw [← Category.assoc, Iso.eq_comp_inv, Linear.comp_smul]; exact hce⟩
    rcases g with ⟨⟩ | _ | _
    exacts [by rw [hc rfl, Units.val_one, one_smul]; exact hf, hf.smul M c, hf.smul M c]
  exact ⟨Φ, e, ⟨hΦ, M, M.towerAfter_colourTower, e, fun g t m i a b hn =>
    let ⟨f, hf, h⟩ := key g t m i a b hn
    ⟨f, isGeneratorMap_iff.2 hf, by rw [h]; simp⟩⟩, key⟩

/-- **Values that are maps of dots and of annuli and keep the laws up to units give a satellite
functor.** -/
theorem TangleMarking.exists_isSatelliteFunctor_of_gen :
    ∃ Φ : (Fin r → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k (u.length + v.length),
      IsSatelliteFunctor T Φ :=
  let ⟨Φ, _, hΦ, _⟩ := M.exists_satellite_of_gen hgen h
  ⟨Φ, hΦ⟩

end FoamCat

end
