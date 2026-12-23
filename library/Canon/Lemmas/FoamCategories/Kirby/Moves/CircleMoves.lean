/-
The birth and the death of a small circle between strands.
-/
import Canon.Lemmas.FoamCategories.Kirby.Moves.MoveLifts
import Canon.Lemmas.FoamCategories.Kirby.Windows.CircleRetraction

/-!
# Small circles

A small circle that is born and dies with a dot leaves nothing behind.  So over a field the birth of
a small circle has a retraction, and its death a section, in the same stage.

## Main results

* `FoamCat.exists_isWindowRetract_circle`: the retraction and the section.
-/

open CategoryTheory BarNatan Bicategory
open TemperleyLiebB (Diagram)

noncomputable section

namespace FoamCat

variable {K : Type} [Field K] {n m b pos g : ℕ} {h q q' : ℤ} {S S' : List TowerStage}
  {hS : towerAfter n S = b} {hS' : towerAfter n S' = b} {pre post : List TowerStage}

/-- The identity of a planar stage without circles is not zero. -/
theorem id_planarStage_ne_zero {c : ℕ} {w : List PlanarPiece} (hp : IsPlanarWord m c w)
    {D : Diagram m c} (hs : HasSmoothing K m w D 0) :
    𝟙 (towerArrow K m [(h, q, w)] hp.after) ≠ 0 := by
  have ht : IsTopPair (planarObj K hp q) (planarObj K hp q) :=
    isTopPair_planarObj hs hs (isApart_birth D 0 0) (by simp)
  rw [← topClass_self h hs ht]
  exact topClass_ne_zero h ht

/-- Straight strands without crossings. -/
theorem isPlanarWord_nil (m : ℕ) : IsPlanarWord m m [] := ⟨trivial, rfl, rfl⟩

/-- A small circle between strands has no crossings. -/
theorem isPlanarWord_circle (hg : g ≤ m) : IsPlanarWord m m [.cup g, .cap g] :=
  ⟨⟨hg, Nat.add_le_add_right hg 2, trivial⟩, rfl, wordAfter_circle⟩

/-- The smoothing of a small circle between strands. -/
theorem hasSmoothing_circle {k : Type} [CommRing k] (hg : g ≤ m) :
    HasSmoothing k m [.cup g, .cap g] (Diagram.id m) 1 := by
  have h := (HasSmoothing.nil (k := k) m).insert_circle (HasSmoothing.nil m) hg
  rw [Diagram.comp_id, Diagram.loops_id_right] at h
  exact h

/-- **A circle is born with a retraction, and dies after one.** -/
theorem exists_isWindowRetract_circle {w w' : List PlanarPiece} (hg : g ≤ m)
    (hl : pre.length = pos)
    (hm : towerAfter n pre = m) (hpost : towerAfter m post = b)
    (eS : S = pre ++ ([(h, q, [])] ++ post))
    (eS' : S' = pre ++ ([(h, q', [.cup g, .cap g])] ++ post)) :
    (q' = q - 1 → ∀ f : towerArrow K n S hS ⟶ towerArrow K n S' hS', IsMorseMove pos w w' f →
      ∃ r, IsWindowRetract pos 1 1 f r) ∧
    (q' = q + 1 → ∀ f : towerArrow K n S' hS' ⟶ towerArrow K n S hS, IsMorseMove pos w w' f →
      ∃ r, IsWindowRetract pos 1 1 r f) := by
  have hp := isPlanarWord_nil m
  have hp' := isPlanarWord_circle hg
  have hs : HasSmoothing K m [] (Diagram.id m) 0 := HasSmoothing.nil m
  have hs' := hasSmoothing_circle (k := K) hg
  have key : q - q' = 1 ∨ q - q' = -1 → _ := fun hq =>
    exists_retraction_circles (k := K) (n := m) (c := m) (C := []) le_rfl
      (CirclesIn.insert (v := []) (x := []) (j := g) CirclesIn.refl hg)
      (S := [(h, q, [])]) (S' := [(h, q', [.cup g, .cap g])])
      (.of_wordMove (.of_eq (by simp [stagesWord, TowerStage.word])))
      (.of_wordMove (.of_eq (by simp [stagesWord, TowerStage.word]))) hp.after hp'.after
      (by simp [stagesHShift, stagesWord, TowerStage.word, TowerStage.hShift,
        PlanarPiece.crossings])
      (by simpa [stagesQShift, stagesHShift, TowerStage.qShift, TowerStage.hShift] using hq)
  constructor <;> intro hq f hf
  · obtain ⟨G, R, hR⟩ := key (by omega)
    have hG : G ≠ 0 := fun e => id_planarStage_ne_zero hp hs (by rw [← hR, e, Limits.zero_comp])
    obtain ⟨G', hG', hl'⟩ := hf.exists_isLift hl hm eS eS' hp hp'
    have ht : IsTopPair (planarObj K hp q) (planarObj K hp' q') :=
      isTopPair_planarObj hs hs' (isApart_birth _ 0 1) (by simp [hq])
    obtain ⟨c, hc⟩ := (eqUpToUnit_topClass h ht hG).trans (eqUpToUnit_topClass h ht hG').symm
    obtain ⟨F, hF⟩ := exists_isLift (hS := hS') (hS' := hS) ((c : K) • R) eS' eS hm hpost
    exact ⟨F, m, m, [(h, q, [])], [(h, q', [.cup g, .cap g])], hp.after, hp'.after, G', _, rfl, rfl,
      by rw [Linear.comp_smul, ← Linear.smul_comp, ← hc, hR], hl', hl ▸ hF⟩
  · obtain ⟨G, R, hR⟩ := key (by omega)
    have hR0 : R ≠ 0 := fun e => id_planarStage_ne_zero hp hs (by rw [← hR, e, Limits.comp_zero])
    obtain ⟨G', hG', hl'⟩ := hf.exists_isLift hl hm eS' eS hp' hp
    have ht : IsTopPair (planarObj K hp' q') (planarObj K hp q) :=
      isTopPair_planarObj hs' hs (isApart_birth _ 1 0) (by simp [hq])
    obtain ⟨c, hc⟩ := (eqUpToUnit_topClass h ht hR0).trans (eqUpToUnit_topClass h ht hG').symm
    obtain ⟨F, hF⟩ := exists_isLift (hS := hS) (hS' := hS') ((c : K) • G) eS eS' hm hpost
    exact ⟨F, m, m, [(h, q, [])], [(h, q', [.cup g, .cap g])], hp.after, hp'.after, _, G', rfl, rfl,
      by rw [Linear.smul_comp, ← Linear.comp_smul, ← hc, hR], hl ▸ hF, hl'⟩

end FoamCat

end
