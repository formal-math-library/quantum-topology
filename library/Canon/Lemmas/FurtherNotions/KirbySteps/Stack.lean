/-
Framed tangles with the same ends are put on top of each other.
-/
import Canon.Lemmas.FurtherNotions.KirbyHandles.Placed
import Canon.Lemmas.Tangle.WordStack

/-!
# Stacks of framed tangles with given places

Two framed tangles of the same width with vertical ends and the blackboard framing near them can be
put on top of each other when the places and the signs of their ends agree.

## Main results

* `FurtherNotions.KirbySteps.exists_isProduct_of_places`
-/

open Set TangleB

namespace FurtherNotions.KirbySteps

variable {a₁ c₁ a₂ c₂ : ℕ}

/-- Sorted lists of pairs with the same first and the same second components are equal. -/
theorem eq_of_map_snd_eq {L L' : List (ℝ × Bool)} (hL : L.Pairwise fun p q => p.1 < q.1)
    (hL' : L'.Pairwise fun p q => p.1 < q.1) (h : L.map Prod.snd = L'.map Prod.snd)
    (hx : ∀ x, x ∈ L.map Prod.fst ↔ x ∈ L'.map Prod.fst) : L = L' := by
  have h1 : (L.map Prod.fst).Pairwise (· < ·) := List.pairwise_map.2 hL
  have h2 : (L'.map Prod.fst).Pairwise (· < ·) := List.pairwise_map.2 hL'
  have h3 : L.map Prod.fst = L'.map Prod.fst := by
    refine List.Perm.eq_of_pairwise (fun a b _ _ h h' => (lt_asymm h h').elim) h1 h2 ?_
    exact (List.perm_ext_iff_of_nodup (h1.imp ne_of_lt) (h2.imp ne_of_lt)).2 hx
  rw [← List.zip_unzip L, ← List.zip_unzip L', List.unzip_eq_map, List.unzip_eq_map, h, h3]

/-- **Framed tangles with the same ends** can be put on top of each other. -/
theorem exists_isProduct_of_places {T₁ : FramedTangleB a₁ c₁} {T₂ : FramedTangleB a₂ c₂}
    (hw : T₁.width = T₂.width) (h : T₁.botWord = T₂.topWord)
    (hp : ∀ x, (x, 0, 0) ∈ T₁.carrier ↔ (x, 0, T₂.height) ∈ T₂.carrier)
    (hv₁ : T₁.toTangleB.HasVerticalEnds) (hb₁ : T₁.HasBlackboardEnds)
    (hv₂ : T₂.toTangleB.HasVerticalEnds) (hb₂ : T₂.HasBlackboardEnds) :
    ∃ (m n : ℕ) (T : FramedTangleB m n), T.toTangleB.HasVerticalEnds ∧ T.HasBlackboardEnds ∧
      T₁.IsProduct T₂ T := by
  obtain ⟨L₁, hs₁, hm₁, hw₁⟩ := T₁.toTangleB.exists_list_faceWord_eq_map_snd false
  obtain ⟨L₂, hs₂, hm₂, hw₂⟩ := T₂.toTangleB.exists_list_faceWord_eq_map_snd true
  have hfst : ∀ {a c : ℕ} (T : TangleB a c) (top : Bool) {L : List (ℝ × Bool)},
      (∀ x s, (x, s) ∈ L ↔
        ∃ i, T.arc i (if s = top then 0 else 1) = (x, 0, if top = true then T.height else 0)) →
      ∀ x, x ∈ L.map Prod.fst ↔ (x, 0, if top = true then T.height else 0) ∈ T.carrier := by
    intro a c T top L hm x
    constructor
    · intro hx
      obtain ⟨⟨x, s⟩, hp, rfl⟩ := List.mem_map.1 hx
      obtain ⟨i, hi⟩ := (hm x s).1 hp
      rw [← hi]
      exact Or.inl (mem_iUnion.2 ⟨i, _, by split_ifs <;> simp, rfl⟩)
    · intro hx
      obtain ⟨i, hi | hi⟩ := T.exists_eq_arc_end_of_mem_carrier hx (by cases top <;> simp)
      · exact List.mem_map.2 ⟨(x, top), (hm x top).2 ⟨i, by rw [if_pos rfl, hi]⟩, rfl⟩
      · exact List.mem_map.2 ⟨(x, !top), (hm x !top).2 ⟨i, by simp [hi]⟩, rfl⟩
  obtain rfl : L₁ = L₂ := eq_of_map_snd_eq hs₁ hs₂ (hw₁.symm.trans (h.trans hw₂)) fun x =>
    ((hfst T₁.toTangleB false hm₁ x).trans (hp x)).trans (hfst T₂.toTangleB true hm₂ x).symm
  obtain ⟨S₁, hS₁, hs₁, hvS₁, hbS₁, he₁⟩ := T₁.exists_isReparam_hasStraightEnds hv₁ hb₁
  obtain ⟨S₂, hS₂, hs₂, hvS₂, hbS₂, he₂⟩ := T₂.exists_isReparam_hasStraightEnds hv₂ hb₂
  have hh : S₂.height = T₂.height := hS₂.toTangleB.height_eq.symm
  have hends := ends_iff_of_hasStraightEnds hs₁ hs₂ hvS₁.deriv_ends hvS₂.deriv_ends
    (fun x => by
      simp only [fun i => (he₁ i).1, fun i => (he₂ i).2, hh]
      simpa using (hm₁ x false).symm.trans (hm₂ x false))
    (fun x => by
      simp only [fun i => (he₁ i).2, fun i => (he₂ i).1, hh]
      simpa using (hm₁ x true).symm.trans (hm₂ x true))
  obtain ⟨m, n, T, -, hbT, hP⟩ := FramedTangleB.exists_isProduct
    (hS₁.toTangleB.width_eq.symm.trans (hw.trans hS₂.toTangleB.width_eq)) hends hs₁ hs₂ hbS₁ hbS₂
  refine ⟨m, n, T, hP.1.hasVerticalEnds hvS₁ hvS₂, hbT, ?_⟩
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := hP
  rw [← hS₁.toTangleB.width_eq, ← hS₂.toTangleB.width_eq] at h1
  rw [← hS₂.toTangleB.width_eq] at h2
  rw [← hS₁.toTangleB.height_eq, ← hS₂.toTangleB.height_eq] at h3
  rw [hS₁.toTangleB.orientedCarrier_eq, hS₂.toTangleB.orientedCarrier_eq, hh] at h5
  simp only [hS₁.toTangleB.orientedCarrier_eq, hS₂.toTangleB.orientedCarrier_eq, hh] at h4
  rw [← hS₁.framing_eq, ← hS₂.framing_eq, hh] at h6
  exact ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩

end FurtherNotions.KirbySteps
