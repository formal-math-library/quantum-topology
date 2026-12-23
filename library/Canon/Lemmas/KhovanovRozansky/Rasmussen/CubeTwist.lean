import Canon.Lemmas.KhovanovRozansky.Rasmussen.CubeHomology
import Canon.Lemmas.KhovanovRozansky.Rasmussen.Gradings

/-!
# The diagonal signs of the coordinates of the cube

The coordinates of the cube of the complexes of two terms of the letters of a braid word differ
from those of Rasmussen's cube of resolutions by a sign at every vertex and every set of marks:
the parity of the number of wide edges at inverses of generators plus the number of second marks
of oriented resolutions in the set.  This file computes how that sign changes along an edge of
the cube, and the sum of the shifts of the `q`-exponent over a set of marks.

## Main definitions

* `KhovanovRozansky.Rasmussen.orientedMarks`: the second marks of the letters with the oriented
  resolution at a vertex.
* `KhovanovRozansky.Rasmussen.wideCount`: the number of wide edges at inverses of generators at
  a vertex.

## Main results

* `KhovanovRozansky.Rasmussen.twist_edge_sign`: the change of the diagonal sign along an edge.
* `KhovanovRozansky.Rasmussen.sum_wideShift`, `qShift_empty`: the `q`-exponent of a set of marks
  as a sum over its marks.
-/

namespace KhovanovRozansky

namespace Rasmussen

variable {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The second marks of the letters at which the vertex `t` of the cube has the oriented
resolution. -/
def orientedMarks (t : Fin w.length → Bool) : Finset (Mark w) :=
  (Finset.univ.filter fun j : Fin w.length => vertexRes w t j = false).image (secondMark w)

/-- The number of letters that are inverses of generators at which the vertex `t` of the cube
has a wide edge. -/
def wideCount (t : Fin w.length → Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin w.length => vertexRes w t j = true ∧ (w.get j).2 = false).card

/-- A mark is an oriented mark exactly when it is the second mark of a letter with the oriented
resolution. -/
theorem mem_orientedMarks (t : Fin w.length → Bool) (r : Mark w) :
    r ∈ orientedMarks w t ↔ ∃ l, vertexRes w t l = false ∧ secondMark w l = r := by
  simp only [orientedMarks, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The second mark of a letter is an oriented mark exactly at the oriented resolution. -/
theorem secondMark_mem_orientedMarks (t : Fin w.length → Bool) (j : Fin w.length) :
    secondMark w j ∈ orientedMarks w t ↔ vertexRes w t j = false := by
  rw [mem_orientedMarks]
  constructor
  · rintro ⟨l, h, e⟩
    rwa [← secondMark_injective w e]
  · exact fun h => ⟨j, h, rfl⟩

/-- A mark that is not a second mark is not an oriented mark. -/
theorem notMem_orientedMarks (t : Fin w.length → Bool) (r : Mark w)
    (hr : ∀ j, r ≠ secondMark w j) : r ∉ orientedMarks w t := by
  rw [mem_orientedMarks]
  rintro ⟨l, -, e⟩
  exact hr l e.symm

/-- Changing a vertex of the cube at the letter `j` does not change its resolution at the other
letters. -/
private theorem vertexRes_update_of_ne (t : Fin w.length → Bool) (j : Fin w.length) (b : Bool)
    {l : Fin w.length} (h : l ≠ j) :
    vertexRes w (Function.update t j b) l = vertexRes w t l := by
  simp only [vertexRes, Function.update_of_ne h]

/-- The resolution at the letter `j` of a vertex of the cube that has been changed at `j`. -/
private theorem vertexRes_update_self (t : Fin w.length → Bool) (j : Fin w.length) (b : Bool) :
    vertexRes w (Function.update t j b) j = (b == !(w.get j).2) := by
  simp only [vertexRes, Function.update_self]

/-- If two vertices of the cube have the same resolution at every letter except `j`, and the
first has the oriented resolution at `j`, then the oriented marks of the first are those of the
second together with the second mark of `j`. -/
theorem orientedMarks_eq_insert (t₁ t₂ : Fin w.length → Bool) (j : Fin w.length)
    (h : ∀ l, l ≠ j → vertexRes w t₁ l = vertexRes w t₂ l) (h₁ : vertexRes w t₁ j = false) :
    orientedMarks w t₁ = insert (secondMark w j) (orientedMarks w t₂) := by
  ext r
  rw [Finset.mem_insert, mem_orientedMarks, mem_orientedMarks]
  constructor
  · rintro ⟨l, hl, rfl⟩
    by_cases hlj : l = j
    · exact Or.inl (by rw [hlj])
    · exact Or.inr ⟨l, by rw [← h l hlj]; exact hl, rfl⟩
  · rintro (rfl | ⟨l, hl, rfl⟩)
    · exact ⟨j, h₁, rfl⟩
    · by_cases hlj : l = j
      · exact ⟨j, h₁, by rw [hlj]⟩
      · exact ⟨l, by rw [h l hlj]; exact hl, rfl⟩

/-- The number of elements of a set in a set with one more element. -/
private theorem card_inter_insert {α : Type*} [DecidableEq α] (I S : Finset α) (a : α)
    (ha : a ∉ S) :
    (I ∩ insert a S).card = (I ∩ S).card + if a ∈ I then 1 else 0 := by
  by_cases h : a ∈ I
  · rw [Finset.inter_insert_of_mem h, Finset.card_insert_of_notMem (by simp [ha]), if_pos h]
  · rw [Finset.inter_insert_of_notMem h, if_neg h, add_zero]

/-- The wide edges at inverses of generators of the vertex with the second summand at `j`: one
more than at the vertex with the first summand if the letter `j` is the inverse of a generator,
and as many if it is a generator. -/
theorem wideCount_update (t : Fin w.length → Bool) (j : Fin w.length) (hj : t j = false) :
    wideCount w (Function.update t j true) = wideCount w t + if (w.get j).2 then 0 else 1 := by
  unfold wideCount
  cases hb : (w.get j).2
  · have hset : (Finset.univ.filter fun l : Fin w.length =>
        vertexRes w (Function.update t j true) l = true ∧ (w.get l).2 = false) =
        insert j (Finset.univ.filter fun l : Fin w.length =>
          vertexRes w t l = true ∧ (w.get l).2 = false) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hl : l = j
      · subst hl
        exact ⟨fun _ => Or.inl rfl, fun _ => ⟨by rw [vertexRes_update_self, hb]; rfl, hb⟩⟩
      · rw [vertexRes_update_of_ne w t j true hl]
        exact ⟨fun h => Or.inr h, fun h => h.resolve_left hl⟩
    have hnot : j ∉ Finset.univ.filter fun l : Fin w.length =>
        vertexRes w t l = true ∧ (w.get l).2 = false := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      intro h
      have h' : vertexRes w t j = false := by
        unfold vertexRes
        rw [hj, hb]
        rfl
      rw [h'] at h
      exact absurd h (by decide)
    rw [hset, Finset.card_insert_of_notMem hnot]
    simp
  · have hset : (Finset.univ.filter fun l : Fin w.length =>
        vertexRes w (Function.update t j true) l = true ∧ (w.get l).2 = false) =
        Finset.univ.filter fun l : Fin w.length =>
          vertexRes w t l = true ∧ (w.get l).2 = false := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hl : l = j
      · subst hl
        rw [hb]
        simp
      · rw [vertexRes_update_of_ne w t j true hl]
    rw [hset]
    simp

/-- The sign of a sum in which two terms occur twice. -/
private theorem neg_one_pow_add_add {A : Type*} [CommRing A] (a c x y : ℕ) :
    (-1 : A) ^ (a + x + c + (a + (c + y))) = (-1) ^ (x + y) := by
  have h : a + x + c + (a + (c + y)) = 2 * (a + c) + (x + y) := by ring
  rw [h, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]

/-- The sign of a sum in which two terms occur twice, in another order. -/
private theorem neg_one_pow_add_add' {A : Type*} [CommRing A] (a c x y : ℕ) :
    (-1 : A) ^ (a + x + (c + y) + (a + c)) = (-1) ^ (x + y) := by
  have h : a + x + (c + y) + (a + c) = 2 * (a + c) + (x + y) := by ring
  rw [h, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]

/-- **The change of the diagonal sign along an edge.**  Let the vertex `t` have the first
summand at the letter `j`.  The product of the diagonal signs
`(-1) ^ (wideCount + |I ∩ orientedMarks|)` of `t` and of the vertex with the second summand at
`j`, times the diagonal entry of the map of the `j`-th complex (`(β, 1)` at the inverse of a
generator and `(1, β)` at a generator, the second entry at the sets that contain the second
mark), is `-β` at the sets of the differential `d_v` and `1` at the others. -/
theorem twist_edge_sign {A : Type*} [CommRing A] (β : A) (t : Fin w.length → Bool)
    (j : Fin w.length) (hj : t j = false) (I : Finset (Mark w)) :
    (-1 : A) ^ (wideCount w (Function.update t j true) +
          (I ∩ orientedMarks w (Function.update t j true)).card +
          (wideCount w t + (I ∩ orientedMarks w t).card)) *
        (if secondMark w j ∈ I then (if (!(w.get j).2) = true then 1 else β)
          else (if (!(w.get j).2) = true then β else 1)) =
      if decide (secondMark w j ∈ I) = (w.get j).2 then -β else 1 := by
  have hne : ∀ l, l ≠ j → vertexRes w (Function.update t j true) l = vertexRes w t l :=
    fun l hl => vertexRes_update_of_ne w t j true hl
  rw [wideCount_update w t j hj]
  cases hb : (w.get j).2
  · -- the inverse of a generator: the oriented resolution at `t`, a wide edge at the other vertex
    have h₁ : vertexRes w t j = false := by
      unfold vertexRes
      rw [hj, hb]
      rfl
    have hnot : secondMark w j ∉ orientedMarks w (Function.update t j true) := by
      rw [secondMark_mem_orientedMarks, vertexRes_update_self, hb]
      decide
    rw [orientedMarks_eq_insert w t (Function.update t j true) j (fun l hl => (hne l hl).symm) h₁,
      card_inter_insert _ _ _ hnot, neg_one_pow_add_add]
    by_cases hI : secondMark w j ∈ I <;> simp [hI]
  · -- a generator: a wide edge at `t`, the oriented resolution at the other vertex
    have h₂ : vertexRes w (Function.update t j true) j = false := by
      rw [vertexRes_update_self, hb]
      rfl
    have hnot : secondMark w j ∉ orientedMarks w t := by
      rw [secondMark_mem_orientedMarks]
      unfold vertexRes
      rw [hj, hb]
      decide
    rw [orientedMarks_eq_insert w (Function.update t j true) t j hne h₂,
      card_inter_insert _ _ _ hnot, neg_one_pow_add_add']
    by_cases hI : secondMark w j ∈ I <;> simp [hI]

/-- The sum of the shifts `wideShift` over a set of marks. -/
theorem sum_wideShift (ε : Fin w.length → Bool) (I : Finset (Mark w)) :
    ∑ r ∈ I, wideShift w ε r = qShift w ε I - qShift w ε ∅ := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert r I hr ih =>
    rw [Finset.sum_insert hr, ih, qShift_insert w ε I r hr]
    ring

/-- The `q`-exponent of the empty set. -/
theorem qShift_empty (ε : Fin w.length → Bool) :
    qShift w ε ∅ = -2 * ((Finset.univ.filter fun j : Fin w.length =>
      ε j = true ∧ (w.get j).2 = false).card : ℤ) - writhe w + m := by
  unfold qShift
  simp only [Finset.notMem_empty, and_false, Finset.filter_false, Finset.card_empty,
    Nat.cast_zero]
  ring

end Rasmussen

end KhovanovRozansky
