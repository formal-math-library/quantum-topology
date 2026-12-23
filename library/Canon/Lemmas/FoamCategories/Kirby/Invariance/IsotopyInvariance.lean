/-
Framed isotopic tangles have isomorphic satellite functors.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.EssentialAnnuli
import Canon.Lemmas.FoamCategories.Kirby.Invariance.IsotopySteps
import Canon.Lemmas.FoamCategories.Kirby.Invariance.StepAgreement
import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.FamilyFunctor

/-!
# Isotopy invariance of satellite functors

Where annuli are essential every move has a pair of markings that agree, so if moreover the markings
of each diagram agree, framed isotopic diagrams have isomorphic satellite functors.  Markings with
values of the generators that keep the laws of the dotted Temperley-Lieb category have essential
annuli.

## Main results

* `FoamCat.TangleMarking.hasEssentialAnnuli_of_gen`: essential annuli from chosen values.
* `FoamCat.nonempty_iso_of_isFramedIsotopic`: isomorphic satellite functors.
-/

noncomputable section

open CategoryTheory BarNatan

namespace FoamCat

variable {k : Type} [Field k] [CharZero k] {r : ℕ} {u v : List Bool}

/-- **Values that keep the laws up to units make annuli essential.** -/
theorem TangleMarking.hasEssentialAnnuli_of_gen {T : FramedTangle r u v} (M : TangleMarking T)
    {gen : ∀ (i : Fin r) (g : DottedTLGen) (a b : ℕ) {t t' : Fin r → ℤ} {m m' : Fin r → ℕ},
      a + g.dom + b = m i → a + g.cod + b = m' i → g.degree = t i - t' i →
        (∀ j, j ≠ i → t j = t' j ∧ m j = m' j) → (M.cableObj k t m ⟶ M.cableObj k t' m')}
    (hgen : ∀ (i : Fin r) (g : DottedTLGen) (a b : ℕ) {t t' : Fin r → ℤ} {m m' : Fin r → ℕ}
      (hn : a + g.dom + b = m i) (hm : a + g.cod + b = m' i) (hd : g.degree = t i - t' i)
      (ho : ∀ j, j ≠ i → t j = t' j ∧ m j = m' j),
      M.IsGenMap g i a t t' m m' (gen i g a b hn hm hd ho))
    (h : GenFamily.IsExactUpToUnits k ⟨M.cableObj k, gen⟩) : M.HasEssentialAnnuli k := by
  obtain ⟨Φ, hΦ, e, he⟩ := h.exists_functor
  refine M.hasEssentialAnnuli_of_functor hΦ e fun g t m i a b hn => ?_
  obtain ⟨c, hc, hce⟩ := he i g a b (t := t) (t' := Function.update t i (t i - g.degree))
    (m := m) (m' := Function.update m i (a + g.cod + b)) hn (by simp) (by simp)
    fun j hj => by simp [hj]
  rw [ShiftedDottedTL.genAt_eq_tupleGen] at hce
  have hf := hgen i g a b (t := t) (t' := Function.update t i (t i - g.degree)) (m := m)
    (m' := Function.update m i (a + g.cod + b)) hn (by simp) (by simp) fun j hj => by simp [hj]
  refine ⟨(c : k) • gen i g a b hn (by simp) (by simp) fun j hj => by simp [hj], ?_, ?_⟩
  · rcases g with ⟨⟩ | _ | _
    · rw [hc rfl, Units.val_one, one_smul]
      exact hf
    · exact hf.smul M c
    · exact hf.smul M c
  · rw [← Category.assoc, Iso.eq_comp_inv, Linear.comp_smul]
    exact hce

/-- **Satellite functors are invariant under framed isotopy**, where annuli are essential and
markings of one diagram agree. -/
theorem nonempty_iso_of_isFramedIsotopic
    (hmark : ∀ (T : FramedTangle r u v) (M M' : TangleMarking T), M.Agree k M')
    (hes : ∀ (T : FramedTangle r u v) (M : TangleMarking T), M.HasEssentialAnnuli k)
    {T T' : FramedTangle r u v} (h : T.IsFramedIsotopic T')
    {Φ Φ' : (Fin r → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k (u.length + v.length)}
    (hΦ : IsSatelliteFunctor T Φ) (hΦ' : IsSatelliteFunctor T' Φ') : Nonempty (Φ ≅ Φ') :=
  TangleMarking.Agree.nonempty_iso (TangleMarking.agree_of_isFramedIsotopic hmark
    (fun _ _ => TangleMarking.exists_agree_of_tangleStep hes) h) hΦ hΦ'

end FoamCat

end
