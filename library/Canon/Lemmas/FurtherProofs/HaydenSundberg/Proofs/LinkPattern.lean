import Canon.Lemmas.GroupTheory.FreeGroup.RankTwoInner

/-!
# The pattern of a knot with four rings

This file records what the exclusion of symmetries uses of a link that consists of a knot and four
rings about it: linking numbers, and the class of the knot in the complement of two of the rings,
whose group is free on their meridians.

## Main definitions

* `FurtherProofs.HaydenSundberg.knotWord`: the class of the knot.
* `FurtherProofs.HaydenSundberg.Pattern`: a group with the meridians and longitudes of the link.
-/

namespace FurtherProofs.HaydenSundberg

open FreeGroup Knot.GenusOneFibred

/-- The class of the knot in the free group on the meridians of two rings. -/
def knotWord : FreeGroup (Fin 2) := of 0 * (of 1)⁻¹ * of 0 ^ 2 * of 1 * (of 0)⁻¹ * of 1

theorem toAdd_abelianMap_knotWord : (abelianMap knotWord).toAdd = ![2, 1] := by
  ext i
  fin_cases i <;> simp [knotWord, abelianMap]

/-- A conjugate of an element has an exponent sum that only the element decides. -/
theorem abelianMap_eq_of_isConj {x y : FreeGroup (Fin 2)} (h : IsConj x y) :
    abelianMap x = abelianMap y :=
  isConj_iff_eq.1 (abelianMap.map_isConj h)

/-- The linking numbers of the knot with the four rings, and zero for the knot itself. -/
def ringLinking : Fin 5 → ℤ := ![0, 2, 2, 1, 0]

/-- **The pattern of the link.**  A group `N` with meridians `m i` and longitudes `l i`, where the
index `0` is a knot and the others are four rings about it: the meridians generate `N` normally,
the characters `linking i` count the turns of a loop about the component `i`, the rings are not
linked with one another, and in the complement of the rings `1` and `3`, whose group is free on
their meridians, the knot has the class `knotWord`. -/
structure Pattern (N : Type*) [Group N] where
  /-- The meridian of each component. -/
  m : Fin 5 → N
  /-- The longitude of each component. -/
  l : Fin 5 → N
  normalClosure_m : Subgroup.normalClosure (Set.range m) = ⊤
  /-- The linking number of a loop with the component `i`. -/
  linking : Fin 5 → N →* Multiplicative ℤ
  linking_self : ∀ i, linking i (m i) = .ofAdd 1
  linking_m : ∀ i j, i ≠ j → linking i (m j) = 1
  linking_l_zero : ∀ i, i ≠ 0 → linking i (l 0) = .ofAdd (ringLinking i)
  linking_zero_l : ∀ i, i ≠ 0 → linking 0 (l i) = .ofAdd (ringLinking i)
  linking_l : ∀ i j, i ≠ 0 → j ≠ 0 → linking i (l j) = 1
  /-- The class of a loop in the complement of the rings `1` and `3`. -/
  word : N →* FreeGroup (Fin 2)
  word_surjective : Function.Surjective word
  ker_word : word.ker ≤ Subgroup.normalClosure {m 0, m 2, m 4}
  word_m_zero : word (m 0) = 1
  word_m_one : IsConj (word (m 1)) (of 0)
  word_m_two : word (m 2) = 1
  word_m_three : IsConj (word (m 3)) (of 1)
  word_m_four : word (m 4) = 1
  word_l_zero : IsConj (word (l 0)) knotWord

namespace Pattern

variable {N N' : Type*} [Group N] [Group N']

/-- Two characters that agree on the meridians are equal. -/
theorem character_ext (P : Pattern N) {A : Type*} [CommGroup A] {f g : N →* A}
    (h : ∀ i, f (P.m i) = g (P.m i)) : f = g := by
  have hle : Subgroup.normalClosure (Set.range P.m) ≤ (f / g).ker := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨i, rfl⟩
    exact div_eq_one.2 (h i)
  ext x
  exact div_eq_one.1 (hle (P.normalClosure_m ▸ Subgroup.mem_top x))

/-- A pattern carried along an isomorphism of groups. -/
def transport (P : Pattern N) (e : N ≃* N') : Pattern N' where
  m i := e (P.m i)
  l i := e (P.l i)
  normalClosure_m := by
    have h := Subgroup.map_normalClosure (Set.range P.m) e.toMonoidHom e.surjective
    rw [P.normalClosure_m, Subgroup.map_top_of_surjective _ e.surjective] at h
    rw [h, ← Set.range_comp]
    rfl
  linking i := (P.linking i).comp e.symm.toMonoidHom
  linking_self i := by simpa using P.linking_self i
  linking_m i j h := by simpa using P.linking_m i j h
  linking_l_zero i h := by simpa using P.linking_l_zero i h
  linking_zero_l i h := by simpa using P.linking_zero_l i h
  linking_l i j hi hj := by simpa using P.linking_l i j hi hj
  word := P.word.comp e.symm.toMonoidHom
  word_surjective := P.word_surjective.comp e.symm.surjective
  ker_word x hx := by
    have h := Subgroup.mem_map_of_mem e.toMonoidHom (P.ker_word (x := e.symm x) hx)
    rw [Subgroup.map_normalClosure _ _ e.surjective] at h
    simpa [Set.image_insert_eq] using h
  word_m_zero := by simpa using P.word_m_zero
  word_m_one := by simpa using P.word_m_one
  word_m_two := by simpa using P.word_m_two
  word_m_three := by simpa using P.word_m_three
  word_m_four := by simpa using P.word_m_four
  word_l_zero := by simpa using P.word_l_zero

/-- A normal subgroup that contains an element contains its conjugates. -/
theorem mem_of_isConj {H : Subgroup N} [H.Normal] {x y : N} (h : IsConj x y) (hy : y ∈ H) :
    x ∈ H := by
  obtain ⟨u, rfl⟩ := isConj_iff.1 h.symm
  exact ‹H.Normal›.conj_mem y hy u

/-- A pattern with other meridians and longitudes in the same conjugacy classes. -/
def ofIsConj (P : Pattern N) {m l : Fin 5 → N} (hm : ∀ i, IsConj (P.m i) (m i))
    (hl : ∀ i, IsConj (P.l i) (l i)) : Pattern N where
  m := m
  l := l
  normalClosure_m := by
    rw [eq_top_iff, ← P.normalClosure_m]
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨i, rfl⟩
    exact mem_of_isConj (hm i) (Subgroup.subset_normalClosure ⟨i, rfl⟩)
  linking := P.linking
  linking_self i := isConj_iff_eq.1 ((P.linking i).map_isConj (hm i)) ▸ P.linking_self i
  linking_m i j h := isConj_iff_eq.1 ((P.linking i).map_isConj (hm j)) ▸ P.linking_m i j h
  linking_l_zero i h := isConj_iff_eq.1 ((P.linking i).map_isConj (hl 0)) ▸ P.linking_l_zero i h
  linking_zero_l i h := isConj_iff_eq.1 ((P.linking 0).map_isConj (hl i)) ▸ P.linking_zero_l i h
  linking_l i j hi hj :=
    isConj_iff_eq.1 ((P.linking i).map_isConj (hl j)) ▸ P.linking_l i j hi hj
  word := P.word
  word_surjective := P.word_surjective
  ker_word := by
    refine P.ker_word.trans (Subgroup.normalClosure_le_normal ?_)
    rintro _ (rfl | rfl | rfl) <;>
      exact mem_of_isConj (hm _) (Subgroup.subset_normalClosure (by simp))
  word_m_zero := isConj_one_right.1 (P.word_m_zero ▸ P.word.map_isConj (hm 0))
  word_m_one := (P.word.map_isConj (hm 1)).symm.trans P.word_m_one
  word_m_two := isConj_one_right.1 (P.word_m_two ▸ P.word.map_isConj (hm 2))
  word_m_three := (P.word.map_isConj (hm 3)).symm.trans P.word_m_three
  word_m_four := isConj_one_right.1 (P.word_m_four ▸ P.word.map_isConj (hm 4))
  word_l_zero := (P.word.map_isConj (hl 0)).symm.trans P.word_l_zero

end Pattern

end FurtherProofs.HaydenSundberg
