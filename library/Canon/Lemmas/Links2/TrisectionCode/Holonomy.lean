/-
The words that the curves of a trisection datum read from their crossings.
-/
import Canon.Published2.TrisectionCode.Crossings
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Rotate

/-!
# The holonomy of the curves of a trisection datum

Every crossing of a trisection datum lies on one curve of each of two colours. A curve of one
colour can therefore be written as a word in the curves of another colour: it crosses them one
after the other, from one side or from the other. This word is the class of the curve in the free
fundamental group of the handlebody in which the curves of the other colour bound discs.

## Main definitions and results

* `Published2.TrisectionCode.holonomy D c d a l`: the value of this word for given elements of a
  group.
* `Published2.TrisectionCode.existsUnique_mem_crossings`: a crossing lies on one curve of each of its
  two colours.
-/

open Trisection

namespace Published2.TrisectionCode

attribute [local instance] lawfulBEq_sum

variable {g : ℕ} {D : Code g}

/-- The colour that does not pass through a crossing. -/
def missed (D : Code g) : Crossing D → Fin 3 :=
  Sum.elim (fun _ => 2) (Sum.elim (fun _ => 0) fun _ => 1)

/-- In a family of lists in which every element is listed once, an element is in one list. -/
theorem existsUnique_mem {X : Type*} {L : Fin g → List X}
    (hL : (List.ofFn L).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn L).flatten) (x : X) :
    ∃! i, x ∈ L i := by
  obtain ⟨l, hl, hx⟩ := List.mem_flatten.1 (hL.2 x)
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hl
  refine ⟨i, hx, fun j hj => by_contra fun h => ?_⟩
  have hd := List.pairwise_ofFn.1 (List.nodup_flatten.1 hL.1).2
  rcases lt_or_gt_of_ne h with h | h
  · exact hd h hj hx
  · exact hd h hx hj

/-- Every crossing lies on exactly one curve of each colour that it does not miss. -/
theorem existsUnique_mem_crossings (x : Crossing D) {c : Fin 3} (hc : c ≠ missed D x) :
    ∃! i, x ∈ crossings D c i := by
  match c, x with
  | 0, .inl x => simpa [crossings] using existsUnique_mem D.curveA_once (.inl x)
  | 0, .inr (.inl x) => exact absurd rfl hc
  | 0, .inr (.inr x) => simpa [crossings] using existsUnique_mem D.curveA_once (.inr x)
  | 1, .inl x => simpa [crossings] using existsUnique_mem D.curveB_once (.inl x)
  | 1, .inr (.inl x) => simpa [crossings] using existsUnique_mem D.curveB_once (.inr x)
  | 1, .inr (.inr x) => exact absurd rfl hc
  | 2, .inl x => exact absurd rfl hc
  | 2, .inr (.inl x) => simpa [crossings] using existsUnique_mem D.curveC_once (.inl x)
  | 2, .inr (.inr x) => simpa [crossings] using existsUnique_mem D.curveC_once (.inr x)

/-- A crossing lies on no curve of the colour that it misses. -/
theorem ne_missed_of_mem {x : Crossing D} {c : Fin 3} {i : Fin g} (hx : x ∈ crossings D c i) :
    c ≠ missed D x := by
  match c, x with
  | 0, .inl x => simp [missed]
  | 0, .inr (.inl x) => simp [crossings] at hx
  | 0, .inr (.inr x) => simp [missed]
  | 1, .inl x => simp [missed]
  | 1, .inr (.inl x) => simp [missed]
  | 1, .inr (.inr x) => simp [crossings] at hx
  | 2, .inl x => simp [crossings] at hx
  | 2, .inr (.inl x) => simp [missed]
  | 2, .inr (.inr x) => simp [missed]

/-- A crossing lies on at most one curve of each colour. -/
theorem eq_of_mem {x : Crossing D} {c : Fin 3} {i j : Fin g} (hi : x ∈ crossings D c i)
    (hj : x ∈ crossings D c j) : i = j :=
  (existsUnique_mem_crossings x (ne_missed_of_mem hi)).unique hi hj

/-- A curve passes through a crossing at most once. -/
theorem nodup_crossings (c : Fin 3) (i : Fin g) : (crossings D c i).Nodup := by
  have key : ∀ {X : Type} {L : Fin g → List X}, (List.ofFn L).flatten.Nodup → (L i).Nodup :=
    fun hL => (List.nodup_flatten.1 hL).1 _ (List.mem_ofFn.2 ⟨i, rfl⟩)
  match c with
  | 0 =>
    exact (key D.curveA_once.1).map
      (Sum.map_injective.2 ⟨Function.injective_id, Sum.inr_injective⟩)
  | 1 =>
    exact (key D.curveB_once.1).map
      (Sum.map_injective.2 ⟨Function.injective_id, Sum.inl_injective⟩)
  | 2 => exact (key D.curveC_once.1).map Sum.inr_injective

variable {G : Type*} [Group G]

/-- The letter of a crossing on a curve of the colour `d` for elements `a k` of a group, one for
each curve `k` of the colour `c`: the element of the curve of the colour `c` through the crossing,
or its inverse when the curve is crossed from its left to its right. -/
def letter (D : Code g) (c d : Fin 3) (a : Fin g → G) (x : Crossing D) : G :=
  ((List.finRange g).map fun k =>
    if x ∈ crossings D c k then a k ^ ((if d = c + 1 then sign D x else -sign D x : ℤˣ) : ℤ)
      else 1).prod

/-- The holonomy along the curve `l` of the colour `d`, for elements `a k` of a group, one for each
curve `k` of the colour `c`: the product of the letters of the crossings on the curve, in order. -/
def holonomy (D : Code g) (c d : Fin 3) (a : Fin g → G) (l : Fin g) : G :=
  ((crossings D d l).map (letter D c d a)).prod

/-- The letter of a crossing with the curve `k`. -/
theorem letter_of_mem {c d : Fin 3} {a : Fin g → G} {x : Crossing D} {k : Fin g}
    (hx : x ∈ crossings D c k) :
    letter D c d a x = a k ^ ((if d = c + 1 then sign D x else -sign D x : ℤˣ) : ℤ) := by
  rw [letter, List.prod_map_eq_pow_single k _ fun k' hk' _ => if_neg fun h => hk' (eq_of_mem h hx),
    List.count_eq_one_of_mem (List.nodup_finRange g) (List.mem_finRange k), pow_one, if_pos hx]

/-- The letter of a crossing with no curve of the colour. -/
theorem letter_of_notMem {c d : Fin 3} {a : Fin g → G} {x : Crossing D}
    (hx : ∀ k, x ∉ crossings D c k) : letter D c d a x = 1 :=
  List.prod_eq_one fun y hy => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hy
    exact if_neg (hx k)

/-- A product along a rotated list is conjugate. -/
theorem isConj_prod_of_isRotated {l l' : List G} (h : l.IsRotated l') : IsConj l.prod l'.prod := by
  obtain ⟨n, rfl⟩ := h
  obtain ⟨u, v, huv, huv'⟩ : ∃ u v, l = u ++ v ∧ l.rotate n = v ++ u :=
    ⟨l.take (n % l.length), l.drop (n % l.length), (List.take_append_drop _ _).symm,
      by rw [List.rotate_eq_drop_append_take_mod]⟩
  rw [huv', huv, List.prod_append, List.prod_append]
  exact isConj_iff.2 ⟨v.prod, by group⟩

/-- The holonomy of a curve may be computed from any list that is a rotation of its crossings. -/
theorem isConj_holonomy_of_isRotated {c d : Fin 3} {a : Fin g → G} {l : Fin g}
    {L : List (Crossing D)} (h : (crossings D d l).IsRotated L) :
    IsConj (holonomy D c d a l) (L.map (letter D c d a)).prod :=
  isConj_prod_of_isRotated (h.map _)

end Published2.TrisectionCode
