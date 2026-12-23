/-
Relative 2-handlebodies in standard form realise normal forms.
-/
import Canon.Lemmas.FurtherNotions.KirbyFullness.StrandLabels
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Placing

/-!
# Standard forms realise normal forms

## Main results

* `FurtherNotions.RelativeHandlebody.Handlebody.IsBuiltFrom.exists_realises`: a relative 2-handlebody
  built from a framed tangle realises a normal form.
-/

open Set TangleB FurtherNotions.AdjoinedStates FurtherNotions.KirbyHandles
open FurtherNotions.KirbyHandles.Undotted (bundle)

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {s t m a c : ℕ} {k k' : ℕ → ℕ} {S : FramedTangleB a c}

/-- The ends on a face are as many as their places. -/
theorem length_faceWord_eq (T : TangleB a c) (top : Bool) {P : List ℝ}
    (hP : P.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ P ↔ (x, 0, if top = true then T.height else 0) ∈ T.carrier) :
    (T.faceWord top).length = P.length := by
  rw [← T.ptWord_map_snd (fun _ => ()), List.length_map, ← List.length_map (f := Prod.fst),
    map_fst_ptWord_eq T _ top hP hmem, List.length_map]

/-- How a handlebody is built depends only on the numbers of legs of its `m` handles. -/
theorem Handlebody.IsBuiltFrom.congr {W : Handlebody s t} (hW : W.IsBuiltFrom m k S)
    (h : ∀ i < m, k i = k' i) : W.IsBuiltFrom m k' S := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, ε, h7, h8⟩ := hW
  refine ⟨⟨h1, h2, fun x => ?_, h4⟩, h5, h6, ε, h7, ?_⟩
  · rw [← lowerLegs_congr h]
    exact h3 x
  · rw [← lowerLegs_congr h]
    exact h8

/-- Every strand through a 1-handle has two legs. -/
theorem length_flatMap_places (l : List (Stand s m t)) :
    (l.flatMap (Stand.places k)).length = 2 * (l.map (Stand.count k)).sum := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.map_cons, List.sum_cons, Stand.places,
      List.length_append, List.length_map, List.length_map, List.length_finRange]
    omega

/-- **A relative 2-handlebody built from a framed tangle realises a normal form.** -/
theorem Handlebody.IsBuiltFrom.exists_realises {W : Handlebody s t} (hW : W.IsBuiltFrom m k S) :
    ∃ x : NormalForm (2 * s) (2 * t), x.Realises W := by
  let l := ((List.range m).map k).reverse
  have hbot : S.botWord.length = 2 * s + 2 * l.sum := by
    refine (length_faceWord_eq S.toTangleB false
      (Stand.pairwise_places (pairwise_lowerStands (s := s) (m := m) (t := t))) fun x =>
        mem_places_lowerStands.trans (hW.isPlaced.bottom x).symm).trans ?_
    have h1 : (lowerStands s m t).map (Stand.count k) =
        (List.finRange s).map (fun _ => 1) ++ (List.range m).map k := by
      rw [← List.map_coe_finRange_eq_range, lowerStands, List.map_append, List.map_map,
        List.map_map, List.map_map]
      rfl
    rw [length_flatMap_places, h1, List.sum_append, List.sum_reverse]
    simp [mul_add]
  have htop : S.topWord.length = 2 * t := by
    refine (length_faceWord_eq S.toTangleB true
      (Stand.pairwise_places (k := k) (pairwise_upperStands (s := s) (m := m) (t := t))) fun x =>
        (mem_places_upperStands (h := S.height + 2)).trans ?_).trans ?_
    · rw [show S.height + 2 - 1 = S.height + 1 by ring]
      exact (hW.isPlaced.top x).symm
    · have h1 : (upperStands s m t).map (Stand.count k) = (List.finRange t).map fun _ => 1 := by
        rw [upperStands, List.map_map]
        rfl
      rw [length_flatMap_places, h1]
      simp
  obtain ⟨T, hT⟩ : ∃ T : withStates KirbyHandles.legs (bundle (2 * s)) l ⟶ bundle (2 * t),
      Undotted.Draws T S := by
    have e : withStates KirbyHandles.legs (bundle (2 * s)) l = bundle S.botWord.length := by
      exact CategoryTheory.PROB.Presented.ext ((NormalForm.rank_withStates _ _).trans hbot.symm)
    rw [e, ← htop]
    exact Undotted.exists_draws S
  refine ⟨⟨l, T⟩, _, _, S, hT, ?_⟩
  have hl : l.length = m := by simp [l]
  change W.IsBuiltFrom l.length _ S
  rw [hl]
  refine hW.congr fun i hi => ?_
  simp [NormalForm.legNumber, l, hi]

end FurtherNotions.RelativeHandlebody

end
