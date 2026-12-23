import Canon.Lemmas.FoundationalLemmas.RegularBimodule.Doubling
import Canon.Lemmas.InfinityCat.RegularBimodule.MirroredPair

/-!
# The cells of a double without the middle one

The cells of the double of an interval other than the middle one are two copies of the cells of the
interval, the second one read backwards.  This holds in the associative operad, naturally in the
interval.

## Main definitions

* `InfinityCat.MirroredPair.withoutMiddle`
-/

universe u

open CategoryTheory SSet Opposite FurtherTheory FoundationalLemmas.RegularBimodule

namespace InfinityCat.MirroredPair

/-- The cell of the double of `[n]` that is the cell `y` of the copy `b`. -/
def outer (n : ℕ) (b : Fin 2) (y : Fin n) : Fin (2 * n + 1) :=
  ⟨if b = 0 then y else 2 * n - y, by split_ifs <;> omega⟩

/-- Forgetting the middle cell, on cells. -/
def dropVal (n : ℕ) (i : Fin (2 * n + 1)) : Option (Fin (2 * n)) :=
  if h : (i : ℕ) < n then some (finProdFinEquiv (0, ⟨i, h⟩))
  else if h' : n < (i : ℕ) then some (finProdFinEquiv (1, ⟨2 * n - i, by omega⟩))
  else none

theorem dropVal_eq_some_iff {n : ℕ} {i : Fin (2 * n + 1)} {b : Fin 2} {y : Fin n} :
    dropVal n i = some (finProdFinEquiv (b, y)) ↔ i = outer n b y := by
  rw [dropVal, outer, Fin.ext_iff]
  split_ifs with h h' h₂ h₃ <;>
    simp only [Option.some.injEq, finProdFinEquiv.apply_eq_iff_eq, Prod.mk.injEq, Fin.ext_iff,
      false_iff] <;> omega

/-- Forgetting the middle cell. -/
def dropHom (n : ℕ) : Ass.Hom (2 * n + 1) (2 * n) where
  toFinPointed := FinPointed.ofPartial (dropVal n)
  fibre j := [outer n (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2]
  nodup _ := List.nodup_singleton _
  mem_fibre i j := by
    obtain ⟨⟨b, y⟩, rfl⟩ := finProdFinEquiv.surjective j
    rw [List.mem_singleton, Equiv.symm_apply_apply]
    exact dropVal_eq_some_iff.symm

/-- Increasing lists with the same members are equal. -/
theorem eq_of_pairwise_lt {n : ℕ} {L L' : List (Fin n)} (h : L.Pairwise (· < ·))
    (h' : L'.Pairwise (· < ·)) (hm : ∀ i, i ∈ L ↔ i ∈ L') : L = L' :=
  List.Perm.eq_of_sortedLE (h.imp le_of_lt).sortedLE (h'.imp le_of_lt).sortedLE
    ((List.perm_ext_iff_of_nodup (h.imp ne_of_lt) (h'.imp ne_of_lt)).2 hm)

/-- The cells under a double are those under the map, in both copies. -/
theorem cutMap_doubleMap {a b : SimplexCategory} (g : b ⟶ a) (c : Fin 2) (y : Fin b.len)
    (i : Fin (2 * a.len + 1)) :
    SimplexCategory.cutMap (DeltaN.doubleMap g).toOrderHom i = some (outer b.len c y) ↔
      ∃ x, SimplexCategory.cutMap g.toOrderHom x = some y ∧ outer a.len c x = i := by
  have hy := y.2
  have hi := i.2
  have h₀ := DeltaN.valFn_le g y
  have h₁ := DeltaN.valFn_le g (y + 1)
  have key (x : Fin a.len) : SimplexCategory.cutMap g.toOrderHom x = some y ↔
      DeltaN.valFn g y ≤ x ∧ (x : ℕ) + 1 ≤ DeltaN.valFn g (y + 1) := by
    rw [AssociativeCut.cutMap_eq_some_iff, Fin.le_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ]
    exact and_congr (by rw [← DeltaN.valFn_eq]; rfl) (by rw [← DeltaN.valFn_eq]; rfl)
  have key' (j : Fin (2 * b.len + 1)) : SimplexCategory.cutMap (DeltaN.doubleMap g).toOrderHom i =
      some j ↔ (if (j : ℕ) ≤ b.len then DeltaN.valFn g j
          else 2 * a.len + 1 - DeltaN.valFn g (2 * b.len + 1 - j)) ≤ i ∧
        (i : ℕ) + 1 ≤ if (j : ℕ) + 1 ≤ b.len then DeltaN.valFn g (j + 1)
          else 2 * a.len + 1 - DeltaN.valFn g (2 * b.len + 1 - (j + 1)) := by
    rw [AssociativeCut.cutMap_eq_some_iff, Fin.le_def, Fin.le_def]
    exact and_congr (by rw [DeltaN.doubleMap_val]; rfl) (by rw [DeltaN.doubleMap_val]; rfl)
  rw [key']
  simp only [key]
  obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
  · rw [show (outer b.len 0 y : ℕ) = y from rfl, if_pos (by omega), if_pos (by omega)]
    refine ⟨fun h ↦ ⟨⟨i, by omega⟩, h, rfl⟩, ?_⟩
    rintro ⟨x, h, rfl⟩
    exact h
  · rw [show (outer b.len 1 y : ℕ) = 2 * b.len - y from rfl, if_neg (by omega),
      if_neg (by omega), show 2 * b.len + 1 - (2 * b.len - (y : ℕ)) = y + 1 by omega,
      show 2 * b.len + 1 - (2 * b.len - (y : ℕ) + 1) = y by omega]
    refine ⟨fun h ↦ ⟨⟨2 * a.len - i, by omega⟩, by dsimp only; omega, Fin.ext ?_⟩, ?_⟩
    · change 2 * a.len - (2 * a.len - (i : ℕ)) = i
      omega
    · rintro ⟨x, h, rfl⟩
      have := x.2
      change 2 * a.len + 1 - DeltaN.valFn g (y + 1) ≤ 2 * a.len - (x : ℕ) ∧
        2 * a.len - (x : ℕ) + 1 ≤ 2 * a.len + 1 - DeltaN.valFn g y
      omega

/-- The cells under a map of intervals, in increasing order. -/
abbrev under {a b : SimplexCategory} (g : b ⟶ a) (y : Fin b.len) : List (Fin a.len) :=
  (show Ass.Hom a.len b.len from SimplexCategory.cutFunctor.map g.op).fibre y

theorem pairwise_under {a b : SimplexCategory} (g : b ⟶ a) (y : Fin b.len) :
    (under g y).Pairwise (· < ·) :=
  ((List.sortedLT_finRange _).pairwise).filter _

theorem mem_under {a b : SimplexCategory} {g : b ⟶ a} {y : Fin b.len} {x : Fin a.len} :
    x ∈ under g y ↔ SimplexCategory.cutMap g.toOrderHom x = some y :=
  (show Ass.Hom a.len b.len from SimplexCategory.cutFunctor.map g.op).mem_fibre x y

/-- The orders of the cells under a double. -/
theorem under_doubleMap {a b : SimplexCategory} (g : b ⟶ a) (c : Fin 2) (y : Fin b.len) :
    under (DeltaN.doubleMap g) (outer b.len c y) = (orient c (under g y)).map (outer a.len c) := by
  refine eq_of_pairwise_lt (pairwise_under _ _) ?_ fun i ↦ ?_
  · have h := pairwise_under g y
    rw [List.pairwise_map]
    obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
    · exact h
    · refine List.pairwise_reverse.2 (h.imp fun {x x'} hx ↦ ?_)
      have := x'.2
      have : (x : ℕ) < x' := hx
      change 2 * a.len - (x' : ℕ) < 2 * a.len - x
      omega
  · refine mem_under.trans ((cutMap_doubleMap g c y i).trans ?_)
    rw [List.mem_map]
    exact exists_congr fun x ↦ and_congr_left' (mem_under.symm.trans mem_orient.symm)

/-- Forgetting the middle cell is natural in the interval. -/
theorem flatMap_dropHom {a b : SimplexCategory} (g : b ⟶ a) (j : Fin (2 * b.len)) :
    ((dropHom b.len).fibre j).flatMap (under (DeltaN.doubleMap g)) =
      ((map (show Ass.Hom a.len b.len from SimplexCategory.cutFunctor.map g.op)).fibre j).flatMap
        (dropHom a.len).fibre := by
  obtain ⟨⟨c, y⟩, rfl⟩ := finProdFinEquiv.surjective j
  have h (n : ℕ) (x : Fin n) : (dropHom n).fibre (finProdFinEquiv (c, x)) = [outer n c x] := by
    change [outer n (finProdFinEquiv.symm _).1 (finProdFinEquiv.symm _).2] = _
    rw [Equiv.symm_apply_apply]
  rw [h, List.flatMap_singleton, under_doubleMap, fibre_map, List.flatMap_map, List.map_eq_flatMap]
  exact List.flatMap_congr fun x _ ↦ (h _ x).symm

/-- The cells of an interval, with their order. -/
def cells : (DeltaN.{u} 1)ᵒᵖ ⥤ Assoc :=
  AssociativeCut.toSimplexOp ⋙ SimplexCategory.cutFunctor

/-- The cells of a double other than the middle one are two copies of the cells of the interval,
the second one reversed. -/
def withoutMiddle : DeltaN.double.{u}.op ⋙ cells ⟶ cells ⋙ functor where
  app X := dropHom (X.unop.shape 0).len
  naturality _ _ f := hom_ext (flatMap_dropHom (f.unop 0))

end InfinityCat.MirroredPair
