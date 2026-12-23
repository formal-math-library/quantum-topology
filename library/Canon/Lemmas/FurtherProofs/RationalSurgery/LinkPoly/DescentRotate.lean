/-
The value of an oriented link diagram computed by switching its crossings towards a descending
diagram: the base point of a component can be moved.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.LinkPoly.DescentSkein
import Canon.Lemmas.FurtherProofs.RationalSurgery.LinkPoly.MarkingExists
import Canon.Lemmas.FurtherProofs.RationalSurgery.LinkPoly.MarkingSmooth

/-!
# Moving the base point of a component

A marking of an oriented diagram starts each component at a first passage.  This file proves
that the value `LinkPoly.Descent.descentValue` computed with a marking does not change when the
first passage of a component is made its last one (`LinkPoly.Descent.descentValue_rotate`), under
the properties `LinkPoly.Descent.InvariantUpTo` of the diagrams with fewer crossings: the two
markings disagree at one crossing at most, and there the skein relation trades the switch for a
smoothing that splits off an unknotted component.

As a consequence the time can be made to rise along any given list of passages that do not follow
one another (`LinkPoly.Descent.exists_marking_rise_list`).
-/

namespace FurtherProofs.RationalSurgery.LinkPoly

open FurtherProofs.RationalSurgery

namespace Descent

open _root_.Diagram PD

variable {R : Type*} [CommRing R]

/-- A passage and the next one lie on the same component. -/
theorem sameCycle_nextPass_self (D : PD) (p : D.Dart) :
    (nextPass D).SameCycle p (nextPass D p) :=
  ⟨1, by simp⟩

section Rotate

variable {a : Rˣ} {z δ : R} {n : ℕ}

/-- The smoothing of a self-crossing at the first or last passage of a component of a diagram
whose other crossings are not bad has the value of a trivial link with one more component. -/
theorem homflyValue_smoothed_of_sameCycle (L : InvariantUpTo a z δ n) {X : Σ D : PD, D.Orientation}
    (hX : X.1.IsPlanar) (hn : X.1.numCrossings = n + 1) {t : X.1.Dart → ℕ} (ht : IsMarking X t)
    {p q : X.1.Dart} (hpq : p ≠ q) (hq : q.1 = p.1) (hpo : X.2.out p = false)
    (hqo : X.2.out q = false) (hcyc : (nextPass X.1).SameCycle p q)
    (hext : (∀ j, (nextPass X.1).SameCycle p j → t p ≤ t j) ∨
      (∀ j, (nextPass X.1).SameCycle p j → t j ≤ t p) ∨ nextPass X.1 p = q)
    (hgood : ∀ c, c ≠ p.1 → ¬ IsBad X t c) :
    homflyValue a z δ (smoothed X p.1) = δ ^ X.1.numComponentsB := by
  have hm := IsMarking.smoothed ht hpq hq hpo hqo hcyc hext
  rw [← L.marking (smoothed X p.1) (IsPlanar.smoothed hX p.1) (numCrossings_smoothed hn p.1).le
      _ hm,
    descentValue_of_forall_not_isBad a z δ _ _ _ fun y hy =>
      hgood _ (skip_ne p.1 y) ((isBad_smoothed X t p.1 y).mp hy),
    numComponents_smoothed_of_sameCycle hpq hq hpo hqo hcyc, Nat.add_sub_cancel]

/-- Making the first passage of a component its last one does not change the value computed
with the marking: of two markings that order the passages in the same way, except that a passage
is the first of its component for the one and the last for the other, both give the same
value. -/
theorem descentValue_rotate (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (L : InvariantUpTo a z δ n) :
    ∀ (k : ℕ) (X : Σ D : PD, D.Orientation) (t t' : X.1.Dart → ℕ) (p : X.1.Dart),
      ((badSet X t).erase p.1).card = k → X.1.IsPlanar → X.1.numCrossings = n + 1 →
      IsMarking X t → IsMarking X t' → X.2.out p = false →
      (∀ j, (nextPass X.1).SameCycle p j → t p ≤ t j) →
      (∀ j, (nextPass X.1).SameCycle p j → t' j ≤ t' p) →
      (∀ i j, X.2.out i = false → X.2.out j = false → i ≠ p → j ≠ p →
        (t' i < t' j ↔ t i < t j)) →
      (∀ j, X.2.out j = false → ¬ (nextPass X.1).SameCycle p j → (t' p < t' j ↔ t p < t j)) →
      descentValue a z δ (homflyValue a z δ) X t = descentValue a z δ (homflyValue a z δ) X t' := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro X t t' p hk hX hn ht ht' hp hmin hmax hord hoth
    -- the crossings away from `p`
    have F1 : ∀ y, y ≠ p.1 → (IsBad X t' y ↔ IsBad X t y) := by
      intro y hy
      obtain ⟨i, j, hi, hj, hio, hju⟩ := exists_arriving X.2 y
      rw [isBad_iff hi hj hio hju, isBad_iff hi hj hio hju]
      exact hord _ _ hj hi (fun h => hy (congrArg Prod.fst h)) (fun h => hy (congrArg Prod.fst h))
    by_cases hex : ∃ y, y ≠ p.1 ∧ IsBad X t y
    · obtain ⟨y, hy, hyb⟩ := hex
      have hyb' : IsBad X t' y := (F1 y hy).mpr hyb
      have hcard : ((badSet (switched X y) t).erase p.1).card < k := by
        rw [badSet_switched hyb, Finset.erase_right_comm, ← hk]
        exact Finset.card_erase_lt_of_mem
          (Finset.mem_erase.mpr ⟨hy, mem_badSet.mpr hyb⟩)
      rw [descentValue_skein L hX hn ht y, descentValue_skein L hX hn ht' y,
        ih _ hcard (switched X y) t t' p rfl (isPlanar_switched hX y) hn
          (isMarking_switched ht y) (isMarking_switched ht' y) hp hmin hmax hord hoth]
    · have hgood : ∀ c, c ≠ p.1 → ¬ IsBad X t c := fun c hc hb => hex ⟨c, hc, hb⟩
      have hgood' : ∀ c, c ≠ p.1 → ¬ IsBad X t' c := fun c hc hb => hgood c hc ((F1 c hc).mp hb)
      obtain ⟨q, hqp, hq1, hqo, hqov⟩ := exists_other_arriving X.2 hp
      have B := isBad_iff_of_arriving (t := t) hp hqo hq1 hqov
      have B' := isBad_iff_of_arriving (t := t') hp hqo hq1 hqov
      have hne : t p ≠ t q := fun h => hqp (ht.injective _ _ hp hqo h).symm
      have hne' : t' p ≠ t' q := fun h => hqp (ht'.injective _ _ hp hqo h).symm
      by_cases hcyc : (nextPass X.1).SameCycle p q
      · -- the status of the crossing of `p` is reversed
        have h1 : t p < t q := lt_of_le_of_ne (hmin q hcyc) hne
        have h2 : t' q < t' p := lt_of_le_of_ne (hmax q hcyc) (Ne.symm hne')
        have hsm := homflyValue_smoothed_of_sameCycle L hX hn ht (Ne.symm hqp) hq1 hp hqo hcyc
          (Or.inl hmin) hgood
        have hrev : IsBad X t' p.1 ↔ ¬ IsBad X t p.1 := by
          rw [B, B']
          cases X.1.isOver p
          · simp only [Bool.false_eq_true, if_false]
            exact ⟨fun h => absurd h (not_lt.mpr h2.le), fun h => absurd h1 h⟩
          · simp only [if_true]
            exact ⟨fun _ => not_lt.mpr h1.le, fun _ => h2⟩
        by_cases hb : IsBad X t p.1
        · have hb' : ¬ IsBad X t' p.1 := fun h => hrev.mp h hb
          rw [descentValue_of_unique_isBad a z δ _ X t p.1 hb hgood, hsm,
            coeff_identity hδ,
            descentValue_of_forall_not_isBad a z δ _ X t' fun c hc => by
              by_cases hcp : c = p.1
              · exact hb' (hcp ▸ hc)
              · exact hgood' c hcp hc]
        · have hb' : IsBad X t' p.1 := hrev.mpr hb
          rw [descentValue_of_unique_isBad a z δ _ X t' p.1 hb' hgood', hsm,
            coeff_identity hδ,
            descentValue_of_forall_not_isBad a z δ _ X t fun c hc => by
              by_cases hcp : c = p.1
              · exact hb (hcp ▸ hc)
              · exact hgood c hcp hc]
      · -- the status of the crossing of `p` is kept
        have hkeep : IsBad X t' p.1 ↔ IsBad X t p.1 := by
          rw [B, B']
          have h3 := hoth q hqo hcyc
          cases X.1.isOver p
          · simp only [Bool.false_eq_true, if_false]
            exact h3
          · simp only [if_true]
            constructor
            · intro h
              by_contra hcon
              exact absurd (h3.mpr (lt_of_le_of_ne (not_lt.mp hcon) hne)) (not_lt.mpr h.le)
            · intro h
              by_contra hcon
              exact absurd (h3.mp (lt_of_le_of_ne (not_lt.mp hcon) hne')) (not_lt.mpr h.le)
        by_cases hb : IsBad X t p.1
        · rw [descentValue_of_unique_isBad a z δ _ X t p.1 hb hgood,
            descentValue_of_unique_isBad a z δ _ X t' p.1 (hkeep.mpr hb) hgood']
        · rw [descentValue_of_forall_not_isBad a z δ _ X t fun c hc => by
              by_cases hcp : c = p.1
              · exact hb (hcp ▸ hc)
              · exact hgood c hcp hc,
            descentValue_of_forall_not_isBad a z δ _ X t' fun c hc => by
              by_cases hcp : c = p.1
              · exact hb (hkeep.mp (hcp ▸ hc))
              · exact hgood' c hcp hc]

end Rotate

section Normalise

variable {a : Rˣ} {z δ : R} {n : ℕ}

/-- The time can be made to rise from a given passage to the next one, without changing the
value computed with the marking nor the order of the times of the other passages. -/
theorem exists_marking_rise (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (L : InvariantUpTo a z δ n)
    {X : Σ D : PD, D.Orientation} (hX : X.1.IsPlanar) (hn : X.1.numCrossings = n + 1)
    {t : X.1.Dart → ℕ} (ht : IsMarking X t) {i : X.1.Dart} (hi : X.2.out i = false)
    (hne : nextPass X.1 i ≠ i) :
    ∃ t' : X.1.Dart → ℕ, IsMarking X t' ∧
      descentValue a z δ (homflyValue a z δ) X t' = descentValue a z δ (homflyValue a z δ) X t ∧
      t' i < t' (nextPass X.1 i) ∧
      ∀ j k, X.2.out j = false → X.2.out k = false → j ≠ nextPass X.1 i → k ≠ nextPass X.1 i →
        (t' j < t' k ↔ t j < t k) := by
  by_cases hlt : t i < t (nextPass X.1 i)
  · exact ⟨t, ht, rfl, hlt, fun _ _ _ _ _ _ => Iff.rfl⟩
  · have hp : X.2.out (nextPass X.1 i) = false := (out_nextPass X.2 i).trans hi
    have hmin : ∀ j, (nextPass X.1).SameCycle (nextPass X.1 i) j → t (nextPass X.1 i) ≤ t j :=
      fun j hj => (ht.le_of_not_lt hi hlt ((sameCycle_nextPass_self X.1 i).trans hj)).1
    obtain ⟨t', ht', hmax, hord, hoth⟩ := exists_rotate ht hp hmin
    refine ⟨t', ht', (descentValue_rotate hδ L _ X t t' _ rfl hX hn ht ht' hp hmin hmax hord
      hoth).symm, ?_, fun j k hj hk hjp hkp => hord j k hj hk hjp hkp⟩
    have h1 : t' i ≤ t' (nextPass X.1 i) := hmax i (sameCycle_nextPass_self X.1 i).symm
    exact lt_of_le_of_ne h1 (fun h => hne (ht'.injective _ _ hi hp h).symm)

/-- The time can be made to rise after every passage of a list, when no passage of the list
follows a passage of the list. -/
theorem exists_marking_rise_list (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (L : InvariantUpTo a z δ n)
    {X : Σ D : PD, D.Orientation} (hX : X.1.IsPlanar) (hn : X.1.numCrossings = n + 1)
    {t : X.1.Dart → ℕ} (ht : IsMarking X t) :
    ∀ l : List X.1.Dart, (∀ i ∈ l, ∀ j ∈ l, nextPass X.1 i ≠ j) →
      ∃ t' : X.1.Dart → ℕ, IsMarking X t' ∧
        descentValue a z δ (homflyValue a z δ) X t' =
          descentValue a z δ (homflyValue a z δ) X t ∧
        ∀ i ∈ l, X.2.out i = false → t' i < t' (nextPass X.1 i) := by
  intro l
  induction l with
  | nil => exact fun _ => ⟨t, ht, rfl, fun i hi => absurd hi (List.not_mem_nil)⟩
  | cons i l ih =>
    intro hl
    obtain ⟨t', ht', hv, hr⟩ := ih fun x hx y hy =>
      hl x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    by_cases hi : X.2.out i = false
    · obtain ⟨t'', ht'', hv', hr', hord⟩ := exists_marking_rise hδ L hX hn ht' hi
        (hl i List.mem_cons_self i List.mem_cons_self)
      refine ⟨t'', ht'', hv'.trans hv, fun j hj hjo => ?_⟩
      by_cases hji : j = i
      · rw [hji]
        exact hr'
      · have hj' : j ∈ l := (List.mem_cons.mp hj).resolve_left hji
        have hjo' : X.2.out (nextPass X.1 j) = false := (out_nextPass X.2 j).trans hjo
        exact (hord j (nextPass X.1 j) hjo hjo' (fun h => hl i List.mem_cons_self j hj h.symm)
          (fun h => hji ((nextPass X.1).injective h))).mpr (hr j hj' hjo)
    · refine ⟨t', ht', hv, fun j hj hjo => ?_⟩
      by_cases hji : j = i
      · exact absurd (hji ▸ hjo) hi
      · exact hr j ((List.mem_cons.mp hj).resolve_left hji) hjo

end Normalise

end Descent

end FurtherProofs.RationalSurgery.LinkPoly
