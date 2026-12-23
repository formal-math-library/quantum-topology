/-
Colours at the ends of pieces of walls.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.PieceCycle

/-!
# Colours at the ends of pieces of walls

The cycle of a piece of a wall separates the triangles of a drawn sphere into two colours.  The
colour at the end of another piece is determined by the number of ends of the first piece that are
left of it in the same row and the same half of the sphere.

## Main results

* `FurtherNotions.RTDefect.IsLeftOf`: the order of the ends of walls in a row.
* `FurtherNotions.RTDefect.colour_end`: the colour at the end of a piece.
-/

open CategoryTheory MonoidalCategory Finset DefectTQFT DefectTQFT.StratifiedComplex TensorCat
open DefectTQFT.RTDefect FurtherTheory FurtherTheory.RTDefect

noncomputable section

universe u v

namespace FurtherNotions.RTDefect

section Lists

/-- The order of two members of a part of a list. -/
theorem mem_iff_idxOf_lt {N M₁ M₂ : List ℕ} {u t : ℕ} (hn : (M₁ ++ t :: M₂).Nodup)
    (h : N.Sublist (M₁ ++ t :: M₂)) (hu : u ∈ N) (ht : t ∈ N) :
    u ∈ M₁ ↔ N.idxOf u < N.idxOf t := by
  have hn' := List.nodup_append.1 hn
  obtain ⟨N₁, N₂, rfl, h₁, h₂⟩ := List.sublist_append_iff.1 h
  have ht₁ : t ∉ N₁ := fun h => hn'.2.2 t (h₁.subset h) t (by simp) rfl
  have ht₂ : t ∈ N₂ := (List.mem_append.1 ht).resolve_left ht₁
  obtain ⟨N₂, rfl⟩ : ∃ N, N₂ = t :: N := by
    rcases List.sublist_cons_iff.1 h₂ with h | ⟨N, rfl, -⟩
    · exact ((List.nodup_cons.1 hn'.2.1).1 (h.subset ht₂)).elim
    · exact ⟨N, rfl⟩
  rw [List.idxOf_append_of_notMem ht₁, List.idxOf_cons_self, add_zero]
  constructor
  · intro hu'
    have hu₁ : u ∈ N₁ := (List.mem_append.1 hu).resolve_right fun h =>
      hn'.2.2 u hu' u (h₂.subset h) rfl
    rw [List.idxOf_append_of_mem hu₁]
    exact List.idxOf_lt_length_iff.2 hu₁
  · intro hu'
    by_contra hu₁
    rw [List.idxOf_append_of_notMem fun h => hu₁ (h₁.subset h)] at hu'
    omega

/-- The sum of the values at two members. -/
theorem sum_map_ite {M : List ℕ} (hM : M.Nodup) (p : Prop) [Decidable p] (u : ℕ) :
    (M.map fun m => if p ∧ m = u then (1 : ZMod 2) else 0).sum = if p ∧ u ∈ M then 1 else 0 := by
  rw [← List.sum_toFinset _ hM]
  by_cases hp : p
  · simp [hp]
  · simp [hp]

end Lists

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  (d : EquatorialSphere P E)

/-- The end of a wall at the mark `i` of the row `b`, with the next vertex `u`, is left of the end
at the mark `j` of the row `c` with the next vertex `t`, in the same row. -/
def IsLeftOf (behind : Bool) {b c : Bool} (i : Fin (d.marks b).length) (u : ℕ)
    (j : Fin (d.marks c).length) (t : ℕ) : Prop :=
  b = c ∧ (i.1 < j.1 ∨ i.1 = j.1 ∧
    (nextRight d b i behind).idxOf u < (nextRight d c j behind).idxOf t)

instance (behind : Bool) {b c : Bool} (i : Fin (d.marks b).length) (u : ℕ)
    (j : Fin (d.marks c).length) (t : ℕ) : Decidable (IsLeftOf d behind i u j t) :=
  inferInstanceAs (Decidable (_ ∧ _))

variable {d} {behind b c b' : Bool} {i : Fin (d.marks b).length} {j : Fin (d.marks c).length}
  {l : List ℕ} {u t : ℕ}
  (hl : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l) (hi : [(d.marks b)[i], u] <+: l)
  (hj : [(d.marks c)[j], t] <+: l.reverse) (hu : u ∈ d.next b i behind) (ht : t ∈ d.next c j behind)
  {g : Finset ℕ → ZMod 2}
  (hg : ∀ e ∈ facesOf d.sphere 2,
    ∑ t ∈ (facesOf d.sphere 3).filter (e ⊆ ·), g t = pieceCycle i j l e)
  {i' : Fin (d.marks b').length} {u' : ℕ}
include hl hi hj

/-- The edges of the cycle at a puncture. -/
theorem sum_pieceCycle_mark {M : List ℕ}
    (hn : ((d.marks b')[i'] :: (d.left :: d.marks b')[i'.1] ::
      (M ++ [(d.marks b' ++ [d.right])[i'.1 + 1]'(by simp)])).Nodup) :
    (M.map fun m => pieceCycle i j l {(d.marks b')[i'], m}).sum =
      (if (b = b' ∧ i.1 = i'.1) ∧ u ∈ M then 1 else 0) +
        if (c = b' ∧ j.1 = i'.1) ∧ t ∈ M then 1 else 0 := by
  have hn' := List.nodup_cons.1 (List.nodup_cons.1 hn).2
  have hM := List.nodup_append.1 hn'.2
  have key {b : Bool} (i : Fin (d.marks b).length) :
      (d.marks b')[i'] = (d.marks b)[i] ↔ b = b' ∧ i.1 = i'.1 := by
    constructor
    · exact fun h => eq_of_marks_eq d h.symm
    · rintro ⟨rfl, h⟩
      exact congrArg (fun i => (d.marks b)[i]) (Fin.ext h.symm)
  rw [List.map_congr_left fun m hm => pieceCycle_mark hl hi hj (fun e => hn'.1 (by simp [← e, hm]))
    fun e => hM.2.2 m hm _ (by simp) e, List.sum_map_add, sum_map_ite hM.1, sum_map_ite hM.1]
  simp only [key]

include hg hu ht in
/-- The colour at the end of another piece of wall. -/
theorem colour_end (hu' : u' ∈ d.next b' i' behind) {t₀ : ℕ} (h₀ : 0 < (d.marks b').length)
    (ht₀ : IsTri d.sphere (if b' = behind then -1 else 1) (d.marks b')[0] d.left t₀)
    (hc : pieceCycle i j l {(d.marks b')[i'], u'} = 0) {s : Finset ℕ} (hs : s ∈ facesOf d.sphere 3)
    (hs' : {(d.marks b')[i'], u'} ⊆ s) : g s = g {(d.marks b')[0], d.left, t₀} +
      ((if IsLeftOf d behind i u i' u' then 1 else 0) +
        if IsLeftOf d behind j t i' u' then 1 else 0) := by
  have hrow (n : Fin (d.marks b').length) (M : List ℕ)
      (hn : ((d.marks b')[n] :: (d.left :: d.marks b')[n.1] ::
        (M ++ [(d.marks b' ++ [d.right])[n.1 + 1]'(by simp)])).Nodup)
      (hs : (nextRight d b' n behind).Sublist M) :
      (M.map fun m => pieceCycle i j l {(d.marks b')[n], m}).sum =
        ((if b = b' ∧ i.1 < n.1 then 1 else 0) + if c = b' ∧ j.1 < n.1 then 1 else 0) +
          ((if b = b' ∧ i.1 < n.1 + 1 then 1 else 0) +
            if c = b' ∧ j.1 < n.1 + 1 then 1 else 0) := by
    rw [sum_pieceCycle_mark hl hi hj hn]
    have aux {x : Bool} {i : Fin (d.marks x).length} {u : ℕ} (hu : u ∈ d.next x i behind) :
        (x = b' ∧ i.1 = n.1) ∧ u ∈ M ↔ x = b' ∧ i.1 = n.1 := by
      refine and_iff_left_of_imp ?_
      rintro ⟨rfl, h⟩
      obtain rfl := Fin.ext h
      exact hs.subset (mem_nextRight.2 hu)
    simp only [aux hu, aux ht]
    have aux' (x : Bool) (m : ℕ) : (if x = b' ∧ m = n.1 then 1 else 0 : ZMod 2) =
        (if x = b' ∧ m < n.1 then 1 else 0) + if x = b' ∧ m < n.1 + 1 then 1 else 0 := by
      by_cases hx : x = b'
      · rcases lt_trichotomy m n.1 with h | h | h
        · simp [hx, h, h.ne, h.trans (Nat.lt_succ_self _), CharTwo.add_self_eq_zero]
        · simp [hx, h]
        · simp [hx, h.ne', h.not_gt, h]
      · simp [hx]
    rw [aux', aux']
    abel
  obtain ⟨M₁, M₂, hn, hsub, h⟩ := colour_mark hg (κ := fun n =>
    (if b = b' ∧ i.1 < n then 1 else 0) + if c = b' ∧ j.1 < n then 1 else 0) (by simp) hrow h₀ ht₀
    hu' hc hs hs'
  have aux {x : Bool} {i : Fin (d.marks x).length} {u : ℕ} (hu : u ∈ d.next x i behind) :
      (if IsLeftOf d behind i u i' u' then 1 else 0 : ZMod 2) =
        (if x = b' ∧ i.1 < i'.1 then 1 else 0) +
          if (x = b' ∧ i.1 = i'.1) ∧ u ∈ M₁ then 1 else 0 := by
    by_cases hx : x = b'
    · subst hx
      rcases lt_trichotomy i.1 i'.1 with h | h | h
      · simp [IsLeftOf, h, h.ne]
      · obtain rfl := Fin.ext h
        simp [IsLeftOf, mem_iff_idxOf_lt (List.nodup_append.1
          (List.nodup_cons.1 (List.nodup_cons.1 hn).2).2).1 hsub (mem_nextRight.2 hu)
          (mem_nextRight.2 hu')]
      · simp [IsLeftOf, h.ne', h.not_gt]
    · simp [IsLeftOf, hx]
  rw [h, aux hu, aux ht, sum_pieceCycle_mark hl hi hj (hn.sublist (by simp))]
  abel

end FurtherNotions.RTDefect

end
