import Canon.Lemmas.Links.Proofs.GaussDiagram.GaussWordLetter
import Mathlib.Data.List.Permutation

/-!
# Gauss words and their arrows

A long Gauss diagram with arrows and chords is written as a list of points `GaussWord.Pt` or as a
word in the letters `Published.GaussDiagram.Letter ℕ`. The two notions of a Gauss word agree, and so
do those of a Gauss word with all arrows pointing to the right.

## Main results

* `Published.Links.GaussWord.isValid_iff`: the Gauss words agree.
* `Published.Links.GaussWord.allRight_iff`: the Gauss words with all arrows pointing to the right
  agree.
-/

open Published.GaussDiagram
open _root_.GaussWord (Pt IsValid AllRight)

namespace Published.Links.GaussWord

/-- A letter has the name of its point. -/
theorem name_letterEquiv_symm (p : Pt) : (letterEquiv.symm p).name = p.name := by
  rw [← name_letterEquiv, Equiv.apply_symm_apply]

/-- The tails are the letters of the points of the kind `some false`. -/
theorem isTail_letterEquiv_symm (p : Pt) : (letterEquiv.symm p).isTail ↔ p.kind = some false := by
  rw [isTail_iff, Equiv.apply_symm_apply]

/-- Two points fit together exactly when their letters are opposite. -/
theorem letterEquiv_symm_eq_opposite_iff (p q : Pt) :
    letterEquiv.symm p = (letterEquiv.symm q).opposite ↔
      p.name = q.name ∧ p.sign = q.sign ∧ p.kind = q.kind.map (!·) := by
  have h : letterEquiv (letterEquiv.symm q).opposite = ⟨q.name, q.kind.map (!·), q.sign⟩ := by
    obtain ⟨a, _ | _ | _, s⟩ := q <;> rfl
  rw [Equiv.symm_apply_eq, h]
  obtain ⟨a, k, s⟩ := p
  simp [and_comm]

/-- The opposite of the opposite letter is the letter. -/
theorem opposite_opposite {ι : Type*} (p : Letter ι) : p.opposite.opposite = p := by
  cases p <;> rfl

/-- **`GaussWord.IsValid` agrees with `Published.GaussDiagram.IsGaussWord`.** A list of points is
valid exactly when the word of its letters is a Gauss word. -/
theorem isValid_iff (w : List Pt) : IsValid w ↔ IsGaussWord (w.map letterEquiv.symm) := by
  have key (p : Pt) :
      (w.map letterEquiv.symm).filter (fun q => q.name = (letterEquiv.symm p).name) =
        (w.filter fun q => q.name = p.name).map letterEquiv.symm := by
    simp [List.filter_map, Function.comp_def, name_letterEquiv_symm]
  simp only [IsValid, IsGaussWord, List.forall_mem_map, key]
  refine forall₂_congr fun p hp => ?_
  have hpm : p ∈ w.filter fun q => q.name = p.name := List.mem_filter.2 ⟨hp, by simp⟩
  have hn : ∀ q ∈ w.filter fun q => q.name = p.name, q.name = p.name := fun q hq => by
    simpa using (List.mem_filter.1 hq).2
  constructor
  · rintro ⟨u, v, h, hs, hk⟩
    rw [h] at hpm hn ⊢
    have huv := (letterEquiv_symm_eq_opposite_iff u v).2
      ⟨(hn u (by simp)).trans (hn v (by simp)).symm, hs, hk⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpm
    rcases hpm with rfl | rfl
    · rw [huv, opposite_opposite]
      exact .of_eq (by simp [huv])
    · rw [← huv]
      exact .swap _ _ _
  · intro h
    obtain ⟨u, v, huv⟩ := List.length_eq_two.1 (by simpa using h.length_eq)
    refine ⟨u, v, huv, ?_⟩
    rw [huv] at h hn
    refine ((letterEquiv_symm_eq_opposite_iff u v).1 ?_).2
    rcases List.perm_pair.1 h with h | h
    · simp_all [opposite_opposite]
    · simp_all

/-- In a valid word a point does not stand between two points of the same name. -/
theorem name_ne_of_mem {pre post : List Pt} {x y z : Pt} (hw : IsValid (pre ++ x :: post))
    (hy : y ∈ pre) (hyx : y.name = x.name) (hz : z ∈ post) : z.name ≠ x.name := by
  intro hzx
  obtain ⟨u, v, huv, -⟩ := hw x (by simp)
  have h := congrArg List.length huv
  rw [List.filter_append, List.filter_cons_of_pos (by simp)] at h
  have h₁ : y ∈ pre.filter fun p => p.name = x.name := List.mem_filter.2 ⟨hy, by simpa⟩
  have h₂ : z ∈ post.filter fun p => p.name = x.name := List.mem_filter.2 ⟨hz, by simpa⟩
  have h₃ := List.length_pos_of_mem h₁
  have h₄ := List.length_pos_of_mem h₂
  simp only [List.length_append, List.length_cons, List.length_nil] at h
  omega

/-- **`GaussWord.AllRight` agrees with `Published.GaussDiagram.ArrowsPointRight`.** In a Gauss word
no arrow is met first at its head exactly when the tail of every arrow comes before its head. -/
theorem allRight_iff {w : List Pt} (hw : IsValid w) :
    AllRight w ↔ ArrowsPointRight (w.map letterEquiv.symm) := by
  constructor
  · rintro h ⟨i, hi'⟩ ⟨j, hj'⟩ hi hj
    rw [List.length_map] at hi' hj'
    simp only [Fin.getElem_fin, List.getElem_map] at hi hj
    obtain ⟨hn, -, hk⟩ := (letterEquiv_symm_eq_opposite_iff _ _).1 hj
    have hw' : w = w.take j ++ w[j] :: w.drop (j + 1) := by simp
    have hj₁ : w[j].kind = some true := by rw [hk, (isTail_letterEquiv_symm _).1 hi]; rfl
    obtain ⟨y, hy, hyn⟩ := _root_.GaussWord.mem_names.1 (h _ _ _ hw' hj₁)
    by_contra hij
    have hji : j ≤ i := not_lt.1 hij
    rcases hji.eq_or_lt with rfl | hji
    · simp [hj₁] at hk
    · rw [hw'] at hw
      refine name_ne_of_mem hw hy hyn ?_ hn.symm
      exact List.mem_drop_iff_getElem.2 ⟨i - (j + 1), by omega, by congr 1; omega⟩
  · rintro h pre x post rfl hx
    obtain ⟨y, hy, hxy⟩ : ∃ y ∈ pre ++ x :: post,
        letterEquiv.symm x = (letterEquiv.symm y).opposite := by
      have h₁ := (isValid_iff _).1 hw _ (List.mem_map_of_mem (a := x) (by simp))
      obtain ⟨y, hy, hyx⟩ := List.mem_map.1 (List.mem_filter.1 (h₁.mem_iff.2
        (List.mem_cons_of_mem _ (List.mem_singleton_self _)))).1
      exact ⟨y, hy, by rw [hyx, opposite_opposite]⟩
    obtain ⟨hn, -, hk⟩ := (letterEquiv_symm_eq_opposite_iff _ _).1 hxy
    rw [List.mem_append, List.mem_cons] at hy
    rcases hy with hy | rfl | hy
    · exact _root_.GaussWord.mem_names.2 ⟨y, hy, hn.symm⟩
    · simp [hx] at hk
    · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hy
      have h₁ : (letterEquiv.symm post[m]).isTail := by
        obtain ⟨b, hb, hb'⟩ := Option.map_eq_some_iff.1 (hk.symm.trans hx)
        obtain rfl : b = false := by simpa using hb'
        exact (isTail_letterEquiv_symm _).2 hb
      have h₂ : (pre ++ x :: post)[pre.length + 1 + m]'(by simp; omega) = post[m] := by
        rw [List.getElem_append_right (by omega)]
        simp [show pre.length + 1 + m - pre.length = m + 1 by omega]
      have h₃ := h ⟨pre.length + 1 + m, by simp; omega⟩ ⟨pre.length, by simp⟩
        (by simpa only [Fin.getElem_fin, List.getElem_map, h₂] using h₁)
        (by simpa only [Fin.getElem_fin, List.getElem_map, h₂, List.getElem_append_right le_rfl,
          Nat.sub_self, List.getElem_cons_zero] using hxy)
      exact absurd (Fin.lt_def.1 h₃) (by simp; omega)

/-- In a word that is not a Gauss word an arrow may lack its tail. Then its head alone counts for
`GaussWord.AllRight`, and the arrow does not count for `Published.GaussDiagram.ArrowsPointRight`. -/
theorem not_allRight_and_arrowsPointRight :
    ¬ AllRight [⟨0, some true, 1⟩] ∧ ArrowsPointRight [letterEquiv.symm ⟨0, some true, 1⟩] :=
  ⟨fun h => by simpa [_root_.GaussWord.names] using h [] _ [] rfl rfl, by decide⟩

end Published.Links.GaussWord
