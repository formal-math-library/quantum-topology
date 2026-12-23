/-
A sliced planar code is carried by uprights with labels 0, 1 and 2.
-/
import Canon.Lemmas.FoamCategories.Sl2.Slicing
import Mathlib.Data.List.Perm.Basic

/-!
# Slices on uprights

A line of a slice is carried by a sequence of uprights labelled `0`, `1`, `2` in which the
strands are the uprights labelled `1`.  A rung exchanges two different labels of neighbours, turns
the labels `2, 0` into `1, 1` (a minimum) or back (a maximum), and a crossing sits on `1, 1`.
So the words of a planar code, with some rows of vertical strands added and with any number of
circles on top, are drawn by these moves on enough uprights: this is how every link diagram is
drawn as a composite of ladders.

## Main results

* `FoamCat.LadderMoves.exists_bound`: every slice is drawn on enough uprights.
* `FoamCat.exists_ladder_slice`: a planar code is drawn on `2, …, 2, 0, …, 0`.
-/

namespace FoamCat

open Diagram

variable {n : ℕ} {edge : Fin n × ZMod 4 → Fin n × ZMod 4} {isOver : Fin n × ZMod 4 → Bool}
  {P : ℕ → List (List Elementary) → List (Fin 3) → Prop}

/-- The moves on labelled uprights that draw sliced words: `P B w l` stands for "the word `w` is
drawn from `B` labels `2` and `B` labels `0` up to the labels `l`". -/
structure LadderMoves (P : ℕ → List (List Elementary) → List (Fin 3) → Prop) : Prop where
  start : ∀ B, P B [] (List.replicate B 2 ++ List.replicate B 0)
  swap : ∀ B w u v (a b : Fin 3), a ≠ b → P B w (u ++ a :: b :: v) →
    P B (List.replicate ((u ++ a :: b :: v).count 1) .id :: w) (u ++ b :: a :: v)
  birth : ∀ B w u v, P B w (u ++ 2 :: 0 :: v) →
    P B (sliceRow (u.count 1) .min (v.count 1) :: w) (u ++ 1 :: 1 :: v)
  death : ∀ B w u v, P B w (u ++ 1 :: 1 :: v) →
    P B (sliceRow (u.count 1) .max (v.count 1) :: w) (u ++ 2 :: 0 :: v)
  crossing : ∀ B w u v (b : Bool), P B w (u ++ 1 :: 1 :: v) →
    P B (sliceRow (u.count 1) (crossPiece b) (v.count 1) :: w) (u ++ 1 :: 1 :: v)

namespace LadderMoves

/-- The slices with crossings `cs` and upper line `L` whose word is drawn up to the labels `l`. -/
def Draws (edge : Fin n × ZMod 4 → Fin n × ZMod 4) (isOver : Fin n × ZMod 4 → Bool)
    (P : ℕ → List (List Elementary) → List (Fin 3) → Prop) (B : ℕ) (cs : List (Fin n))
    (L : List ((Fin n × ZMod 4) × Bool)) (l : List (Fin 3)) : Prop :=
  l.count 1 = L.length ∧ ∃ w, Slice edge isOver w cs L ∧ P B w l

variable {B : ℕ} {cs : List (Fin n)} {L : List ((Fin n × ZMod 4) × Bool)}

/-- What is drawn does not depend on the places of the labels, up to rows of vertical strands. -/
theorem perm (hP : LadderMoves P) {l l' : List (Fin 3)} (hl : l.Perm l') :
    Draws edge isOver P B cs L l → Draws edge isOver P B cs L l' := by
  suffices H : ∀ u, Draws edge isOver P B cs L (u ++ l) → Draws edge isOver P B cs L (u ++ l') from
    fun h => H [] h
  induction hl with
  | nil => exact fun _ h => h
  | cons x _ ih => exact fun u h => by simpa using ih (u ++ [x]) (by simpa using h)
  | swap x y l =>
    intro u h
    by_cases hxy : y = x
    · exact hxy ▸ h
    · obtain ⟨hl, w, hs, hw⟩ := h
      refine ⟨by rw [← hl]; exact ((List.Perm.swap y x l).append_left u).count_eq 1, _, hs.strands,
        ?_⟩
      rw [← hl]
      exact hP.swap _ _ u l y x hxy hw
  | trans _ _ ih₁ ih₂ => exact fun u h => ih₂ u (ih₁ u h)

/-- The labels `1`, `2` and `0` with given numbers, in a normal order. -/
theorem perm_of_count {l l' : List (Fin 3)} (h0 : l.count 0 = l'.count 0)
    (h1 : l.count 1 = l'.count 1) (h2 : l.count 2 = l'.count 2) : l.Perm l' :=
  List.perm_iff_count.2 fun x => by
    fin_cases x
    · exact h0
    · exact h1
    · exact h2

/-- Every slice is drawn, on enough uprights and up to every place of the labels. -/
theorem exists_bound (hP : LadderMoves P) {w : List (List Elementary)}
    (h : Slice edge isOver w cs L) : ∃ B₀, ∀ B a (l : List (Fin 3)), B₀ ≤ a →
      L.length + 2 * a = 2 * B → l.count 0 = a → l.count 2 = a → l.count 1 = L.length →
        Draws edge isOver P B cs L l := by
  induction h with
  | nil =>
    refine ⟨0, fun B a l _ hB h0 h2 h1 => hP.perm (perm_of_count ?_ ?_ ?_)
      ⟨by simp [List.count_replicate], [], Slice.nil, hP.start B⟩⟩ <;>
      simp only [List.length_nil] at hB h1 <;> simp [List.count_replicate] <;> omega
  | strands _ ih => exact ih
  | @birth w cs L₁ L₂ p _ ih =>
    obtain ⟨B₀, ih⟩ := ih
    refine ⟨B₀, fun B a l ha hB h0 h2 h1 => ?_⟩
    simp only [List.length_append, List.length_cons] at hB h1
    obtain ⟨-, w', hs, hw⟩ : Draws edge isOver P B cs (L₁ ++ L₂) (List.replicate L₁.length 1 ++
        2 :: 0 :: (List.replicate L₂.length 1 ++ List.replicate a 2 ++ List.replicate a 0)) :=
      ih B (a + 1) _ (by omega) (by simp only [List.length_append]; omega)
        (by simp [List.count_replicate]) (by simp [List.count_replicate])
        (by simp [List.count_replicate])
    have hd : Draws edge isOver P B cs (L₁ ++ (p, false) :: (edge p, false) :: L₂)
        (List.replicate L₁.length 1 ++ 1 :: 1 ::
          (List.replicate L₂.length 1 ++ List.replicate a 2 ++ List.replicate a 0)) :=
      ⟨by simp [List.count_replicate], _, hs.birth p,
        by simpa [List.count_replicate] using hP.birth B w' _ _ hw⟩
    refine hP.perm (perm_of_count ?_ ?_ ?_) hd <;> simp [List.count_replicate] <;> omega
  | @death w cs L₁ L₂ p b _ ih =>
    obtain ⟨B₀, ih⟩ := ih
    refine ⟨B₀ + 1, fun B a l ha hB h0 h2 h1 => ?_⟩
    simp only [List.length_append] at hB h1
    obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨-, w', hs, hw⟩ : Draws edge isOver P B cs (L₁ ++ (p, true) :: (edge p, b) :: L₂)
        (List.replicate L₁.length 1 ++ 1 :: 1 ::
          (List.replicate L₂.length 1 ++ List.replicate a 2 ++ List.replicate a 0)) :=
      ih B a _ (by omega) (by simp only [List.length_append, List.length_cons]; omega)
        (by simp [List.count_replicate]) (by simp [List.count_replicate])
        (by simp [List.count_replicate])
    have hd : Draws edge isOver P B cs (L₁ ++ L₂) (List.replicate L₁.length 1 ++ 2 :: 0 ::
          (List.replicate L₂.length 1 ++ List.replicate a 2 ++ List.replicate a 0)) :=
      ⟨by simp [List.count_replicate], _, hs.death p b,
        by simpa [List.count_replicate] using hP.death B w' _ _ hw⟩
    refine hP.perm (perm_of_count ?_ ?_ ?_) hd <;> simp [List.count_replicate] <;> omega
  | @crossing w cs L₁ L₂ c i b b' _ ih =>
    obtain ⟨B₀, ih⟩ := ih
    refine ⟨B₀, fun B a l ha hB h0 h2 h1 => ?_⟩
    simp only [List.length_append, List.length_cons] at hB h1
    obtain ⟨-, w', hs, hw⟩ : Draws edge isOver P B cs
        (L₁ ++ ((c, i), b) :: ((c, i + 1), b') :: L₂) (List.replicate L₁.length 1 ++ 1 :: 1 ::
          (List.replicate L₂.length 1 ++ List.replicate a 2 ++ List.replicate a 0)) :=
      ih B a _ ha (by simp only [List.length_append, List.length_cons]; omega)
        (by simp [List.count_replicate]) (by simp [List.count_replicate])
        (by simp [List.count_replicate])
    have hd : Draws edge isOver P B (c :: cs)
        (L₁ ++ (edge (c, i + 3), true) :: (edge (c, i + 2), true) :: L₂)
        (List.replicate L₁.length 1 ++ 1 :: 1 ::
          (List.replicate L₂.length 1 ++ List.replicate a 2 ++ List.replicate a 0)) :=
      ⟨by simp [List.count_replicate], _, hs.crossing c i b b',
        by simpa [List.count_replicate] using hP.crossing B w' _ _ (isOver (c, i)) hw⟩
    refine hP.perm (perm_of_count ?_ ?_ ?_) hd <;> simp [List.count_replicate] <;> omega

/-- A circle can be drawn on top of what is drawn up to `2, …, 2, 0, …, 0`. -/
theorem circle (hP : LadderMoves P) {w : List (List Elementary)}
    (h : P (B + 1) w (List.replicate (B + 1) 2 ++ List.replicate (B + 1) 0)) :
    P (B + 1) ([.max] :: [.min] :: w)
      (List.replicate (B + 1) 2 ++ List.replicate (B + 1) 0) := by
  have e : List.replicate (B + 1) (2 : Fin 3) ++ List.replicate (B + 1) 0 =
      List.replicate B 2 ++ 2 :: 0 :: List.replicate B 0 := by
    rw [List.replicate_succ' (n := B) (a := (2 : Fin 3)), List.replicate_succ,
      List.append_assoc, List.singleton_append]
  rw [e] at h ⊢
  simpa [sliceRow, List.count_replicate] using hP.death _ _ _ _ (hP.birth _ _ _ _ h)

end LadderMoves

/-- **Every planar code is drawn on uprights**: a word of it, with `k` circles on top, is drawn
from and to `B` labels `2` and `B` labels `0`, for every large `B`. -/
theorem exists_ladder_slice (D : PD) (k : ℕ) (hP : LadderMoves P) :
    ∃ B₀, ∀ B, B₀ ≤ B → ∃ (w : List (List Elementary)) (cs : List D.Crossing), cs.Nodup ∧
      (∀ c, c ∈ cs) ∧ Slice D.edge D.isOver w cs [] ∧
        P B ((fun v => [.max] :: [.min] :: v)^[k] w)
          (List.replicate B 2 ++ List.replicate B 0) := by
  obtain ⟨w₀, cs, hnd, hall, hs₀⟩ := exists_slice D
  obtain ⟨B₀, h⟩ := hP.exists_bound hs₀
  refine ⟨B₀ + 1, fun B hB => ?_⟩
  obtain ⟨-, w, hs, hw⟩ := h B B (List.replicate B 2 ++ List.replicate B 0) (by omega) (by simp)
    (by simp [List.count_replicate]) (by simp [List.count_replicate])
    (by simp [List.count_replicate])
  refine ⟨w, cs, hnd, hall, hs, ?_⟩
  obtain ⟨B, rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
  induction k with
  | zero => exact hw
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact hP.circle ih

end FoamCat
