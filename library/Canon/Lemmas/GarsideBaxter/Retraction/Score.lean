import Canon.Lemmas.GarsideBaxter.Retraction.Matching
import Mathlib.Data.List.MinMax
import Mathlib.Data.Prod.Lex

/-!
# The score of a spelling

A list of keys scores better, that is lower, when its largest key is larger, or equal and last found
further right. Replacing a segment by one of the same length that ends in a key above all of the old
ones does not make the score worse.

* `GarsideBaxter.Retraction.score`: the score.
* `GarsideBaxter.Retraction.score_segment_le`: replacing a segment.
-/

namespace GarsideBaxter.Retraction

variable {K : Type*} [LinearOrder K]

/-- The position of the last occurrence of `r`, zero if there is none. -/
def lastPos (r : K) : List K → ℕ
  | [] => 0
  | _ :: l => if r ∈ l then lastPos r l + 1 else 0

/-- The last occurrence in the second of two lists. -/
theorem lastPos_append_mem {r : K} (a : List K) {b : List K} (h : r ∈ b) :
    lastPos r (a ++ b) = a.length + lastPos r b := by
  induction a with
  | nil => simp
  | cons x a ih => simp [lastPos, h, ih]; omega

/-- The last occurrence outside the second of two lists. -/
theorem lastPos_append_notMem {r : K} (a : List K) {b : List K} (h : r ∉ b) :
    lastPos r (a ++ b) = lastPos r a := by
  induction a with
  | nil =>
    rcases b with _ | ⟨x, b⟩
    · rfl
    · simp only [List.mem_cons, not_or] at h
      simp [lastPos, h.2]
  | cons x a ih =>
    simp only [List.cons_append, lastPos, List.mem_append, h, or_false, ih]

/-- The last occurrence is a position of the list. -/
theorem lastPos_lt {r : K} {l : List K} (h : r ∈ l) : lastPos r l < l.length := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    simp only [lastPos, List.length_cons]
    split_ifs with h'
    · exact Nat.succ_lt_succ (ih h')
    · exact Nat.succ_pos _

/-- The score of a list of keys. -/
def score (l : List K) : (WithBot K)ᵒᵈ ×ₗ ℕᵒᵈ :=
  toLex (OrderDual.toDual l.maximum,
    OrderDual.toDual (l.maximum.recBotCoe 0 fun r => lastPos r l))

/-- A largest key at least as large and, if equal, as far right, scores as well. -/
theorem score_le_of_top {l l' : List K} {r : K} (hr : l.maximum = r)
    (h : (∃ k ∈ l', r < k) ∨ (r ∈ l' ∧ lastPos r l ≤ lastPos r l')) : score l' ≤ score l := by
  rcases lt_or_ge (r : WithBot K) l'.maximum with hlt | hge
  · exact Prod.Lex.toLex_le_toLex.2 (Or.inl (OrderDual.toDual_lt_toDual.2 (hr ▸ hlt)))
  · rcases h with ⟨k, hk, hrk⟩ | ⟨hr', h⟩
    · exact absurd ((List.le_maximum_of_mem' hk).trans hge) (by simpa using hrk)
    have he : l'.maximum = r := le_antisymm hge (List.le_maximum_of_mem' hr')
    refine Prod.Lex.toLex_le_toLex.2 (Or.inr ⟨by rw [he, hr], ?_⟩)
    rw [he, hr]
    exact OrderDual.toDual_le_toDual.2 h

/-- A larger largest key, or an equal one further right, scores better. -/
theorem score_lt_of_top {l l' : List K} {r : K} (hr : l.maximum = r)
    (h : (∃ k ∈ l', r < k) ∨ (r ∈ l' ∧ lastPos r l < lastPos r l')) : score l' < score l := by
  refine (score_le_of_top hr (h.imp_right fun h => ⟨h.1, h.2.le⟩)).lt_of_ne fun he => ?_
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (toLex.injective he)
  replace h1 : l'.maximum = r := (OrderDual.toDual.injective h1).trans hr
  replace h2 := OrderDual.toDual.injective h2
  rw [hr, h1] at h2
  rcases h with ⟨k, hk, hrk⟩ | ⟨-, h⟩
  · exact (List.le_of_mem_argmax (f := id) hk h1).not_gt hrk
  · exact h.ne' h2

/-- Replacing a segment by one of the same length with a last key above all of the old keys does
not make the score worse. -/
theorem score_segment_le {a c b t : List K} {g : K} (hlen : (t ++ [g]).length = b.length)
    (hmax : ∀ k ∈ b, k ≤ g) : score (a ++ (t ++ [g]) ++ c) ≤ score (a ++ b ++ c) := by
  obtain ⟨r, hr⟩ : ∃ r : K, (a ++ b ++ c).maximum = r := by
    refine ⟨_, (WithBot.coe_unbot _ fun h => ?_).symm⟩
    rw [List.maximum_eq_bot] at h
    simp only [List.append_eq_nil_iff] at h
    simp [h.1.2] at hlen
  have hmem := List.maximum_mem hr
  by_cases hg : r < g
  · exact score_le_of_top hr (Or.inl ⟨g, by simp, hg⟩)
  rw [not_lt] at hg
  refine score_le_of_top hr (Or.inr ?_)
  simp only [List.mem_append] at hmem
  by_cases hc : r ∈ c
  · refine ⟨by simp [hc], ?_⟩
    rw [lastPos_append_mem _ hc, lastPos_append_mem _ hc]
    simp [hlen]
  rw [lastPos_append_notMem _ hc, lastPos_append_notMem _ hc]
  by_cases hb : r ∈ b
  · obtain rfl : r = g := le_antisymm (hmax r hb) hg
    refine ⟨by simp, ?_⟩
    rw [lastPos_append_mem _ hb, lastPos_append_mem _ (by simp),
      lastPos_append_mem _ (List.mem_singleton_self r)]
    have := lastPos_lt hb
    simp at hlen
    simp [lastPos]
    omega
  have ha : r ∈ a := by tauto
  refine ⟨by simp [ha], ?_⟩
  rw [lastPos_append_notMem _ hb]
  by_cases hb' : r ∈ t ++ [g]
  · rw [lastPos_append_mem _ hb']
    exact (lastPos_lt ha).le.trans (Nat.le_add_right _ _)
  · rw [lastPos_append_notMem _ hb']

end GarsideBaxter.Retraction
