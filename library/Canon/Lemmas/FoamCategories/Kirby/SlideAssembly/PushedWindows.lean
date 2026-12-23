/-
States of a diagram refined to the cable of a diagram with blocks in place of layers.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.CabledBlocks
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.MiddleStage

/-!
# States with blocks in place of layers

A state of a diagram, with a middle stage at one level or none, is its lowest junction followed by
pairs of a layer and the junction above.  With every layer replaced by its block it is the cable
of a diagram whose layers are the blocks one after the other, where the junctions at the ends of
the blocks agree, and the shift that comes out of the lowest junction is half the difference of
the crossings of odd multiplicities.

## Main definitions

* `FoamCat.refinedPairs`: layers with their blocks, each with the junction above.

## Main results

* `FoamCat.middleTower_eq_refinedPairs`: states as items.
* `FoamCat.isRefinable_refinedPairs`: the items fit.
* `FoamCat.stagePairs_eq_itemsFine`: **the refined items are the pairs of the blocks**.
* `FoamCat.levelTower_eq_refined`: the cable of a diagram cut at a band.
* `FoamCat.two_mul_itemsShift_refinedPairs`, `FoamCat.junctionStage_zero_eq_lowered`: the lowest
  junction.
-/

open BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {r : ℕ} (ls : List (TangleLayer r)) (base : Option (Fin r) → ℕ)

/-- Layers from `j` on, `d` of them, with their blocks, each with the junction above it. -/
def refinedPairs (μ : ℕ × ℕ → ℕ) (P : ℕ → List (ℕ × List PlanarPiece)) (q : ℕ → ℤ)
    (Bk : ℕ → List TowerStage) (j d : ℕ) : List RefinedItem :=
  (List.range' j d).flatMap fun i => (ls[i]?).elim [] fun l =>
    [.inr ([layerStage μ l i], Bk i), .inl (stateStage ls base P q (i + 1))]

variable {ls base} {μ : ℕ × ℕ → ℕ} {P P' : ℕ → List (ℕ × List PlanarPiece)} {q q' : ℕ → ℤ}
  {Bk : ℕ → List TowerStage} {γ : TowerStage}

theorem refinedPairs_add (j d e : ℕ) :
    refinedPairs ls base μ P q Bk j (d + e) =
      refinedPairs ls base μ P q Bk j d ++ refinedPairs ls base μ P q Bk (j + d) e := by
  rw [refinedPairs, ← List.range'_append_1, List.flatMap_append]
  rfl

theorem refinedPairs_succ {j d : ℕ} (hj : j + d < ls.length) :
    refinedPairs ls base μ P q Bk j (d + 1) = refinedPairs ls base μ P q Bk j d ++
      [.inr ([layerStage μ ls[j + d] (j + d)], Bk (j + d)),
        .inl (stateStage ls base P q (j + d + 1))] := by
  rw [refinedPairs_add]
  simp [refinedPairs, List.getElem?_eq_getElem hj]

/-- Consecutive levels of a state as items. -/
theorem flatMap_stateLevel_eq {j : ℕ} : ∀ {d : ℕ}, j + d ≤ ls.length →
    (List.range' j d).flatMap (stateLevel ls base μ P q) ++ [stateStage ls base P q (j + d)] =
      stateStage ls base P q j :: itemsCoarse (refinedPairs ls base μ P q Bk j d)
  | 0, _ => rfl
  | d + 1, h => by
    have ih := flatMap_stateLevel_eq (j := j) (d := d) (by omega)
    rw [refinedPairs_succ (by omega), itemsCoarse_append, ← List.cons_append, ← ih,
      List.range'_1_concat, List.flatMap_append, List.flatMap_singleton, stateLevel,
      List.getElem?_eq_getElem (by omega)]
    simp [itemsCoarse, Nat.add_assoc]

/-- **A state with a middle stage as items.** -/
theorem middleTower_eq_refinedPairs {j : ℕ} (hj : j ≤ ls.length) :
    middleTower ls base μ P q γ P' q' j = stateStage ls base P q 0 ::
      itemsCoarse (refinedPairs ls base μ P q Bk 0 j ++ (.inl γ :: .inl (stateStage ls base P' q' j)
        :: refinedPairs ls base μ P' q' Bk j (ls.length - j))) := by
  have h₁ := flatMap_stateLevel_eq (ls := ls) (base := base) (μ := μ) (P := P) (q := q) (Bk := Bk)
    (j := 0) (d := j) (by omega)
  have h₂ := flatMap_stateLevel_eq (ls := ls) (base := base) (μ := μ) (P := P') (q := q')
    (Bk := Bk) (j := j) (d := ls.length - j) (by omega)
  rw [Nat.zero_add, ← List.range_eq_range'] at h₁
  rw [Nat.add_sub_cancel' hj] at h₂
  rw [middleTower, take_stateTower hj, drop_stateTower hj, h₁,
    show ls.length + 1 - j = (ls.length - j) + 1 by omega, List.range'_1_concat,
    List.flatMap_append, List.flatMap_singleton, Nat.add_sub_cancel' hj]
  conv_lhs => rw [stateLevel, List.getElem?_eq_none le_rfl, Option.elim_none, h₂]
  simp [itemsCoarse]

/-- **The items of a state fit.** -/
theorem isRefinable_refinedPairs {j : ℕ} : ∀ {d : ℕ}, j + d ≤ ls.length →
    (∀ i, j ≤ i → i < j + d → ∀ hi : i < ls.length,
      IsStageBlock (sideTops (P i)).sum (sideBottoms (P (i + 1))).sum [layerStage μ ls[i] i]
        (Bk i) ∧ IsSide (P (i + 1))) →
    IsRefinable (sideTops (P j)).sum (refinedPairs ls base μ P q Bk j d)
      (sideTops (P (j + d))).sum
  | 0, _, _ => rfl
  | d + 1, hd, h => by
    obtain ⟨hB, hP⟩ := h (j + d) (by omega) (by omega) (by omega)
    rw [refinedPairs_succ (by omega), isRefinable_append]
    refine ⟨_, isRefinable_refinedPairs (by omega) fun i a b => h i a (by omega), ?_, ?_⟩
    · rw [hB.coarse]
      exact hB
    · change towerAfter (towerAfter _ _) [_] = _
      rw [hB.coarse]
      simp only [towerAfter, stateStage]
      exact (fits_sideWord hP).2

variable {ls' : List (TangleLayer r)} {base' : Option (Fin r) → ℕ} {μ' : ℕ × ℕ → ℕ} {a : ℕ}
  {qf : ℕ → ℤ} {u : List Bool}

/-- **The refined items are the pairs of the blocks**: the block of the layer `i` starts at the
level `o i`. -/
theorem stagePairs_eq_itemsFine (o : ℕ → ℕ) {j : ℕ} : ∀ {d : ℕ}, j + d ≤ ls.length →
    (∀ i, j ≤ i → i < j + d → o i ≤ o (i + 1) ∧
      stagePairs u ls' base' μ' a qf (o i) (o (i + 1) - o i) =
        Bk i ++ [stateStage ls base P q (i + 1)]) →
    o j ≤ o (j + d) ∧ stagePairs u ls' base' μ' a qf (o j) (o (j + d) - o j) =
      itemsFine (refinedPairs ls base μ P q Bk j d)
  | 0, _, _ => by simp [stagePairs, refinedPairs, itemsFine]
  | d + 1, hd, h => by
    obtain ⟨h₁, h₂⟩ := stagePairs_eq_itemsFine o (j := j) (d := d) (by omega)
      fun i a b => h i a (by omega)
    obtain ⟨h₃, h₄⟩ := h (j + d) (by omega) (by omega)
    refine ⟨h₁.trans h₃, ?_⟩
    rw [refinedPairs_succ (by omega), itemsFine_append, ← h₂,
      show o (j + (d + 1)) - o j = (o (j + d) - o j) + (o (j + d + 1) - o (j + d)) by
        rw [← Nat.add_assoc]; omega,
      stagePairs_add, Nat.add_sub_cancel' h₁, h₄]
    simp [itemsFine]

/-- **The cable of the blocks cut at a band**: below the level `j` the blocks start at the levels
`o i`, above it at `o' i`, and the band lies between `o j` and `o' j`. -/
theorem levelTower_eq_refined {j : ℕ} (hj : j ≤ ls.length) {o o' : ℕ → ℕ} (ho : o 0 = 0)
    (hband : o j ≤ o' j) (ho' : o' ls.length = ls'.length) {D : ℤ}
    (h0 : junctionStage u ls' base' μ' a qf 0 = loweredStage (stateStage ls base P q 0) D)
    (hlow : ∀ i < j, o i ≤ o (i + 1) ∧
      stagePairs u ls' base' μ' a qf (o i) (o (i + 1) - o i) =
        Bk i ++ [stateStage ls base P q (i + 1)])
    (hupp : ∀ i, j ≤ i → i < ls.length → o' i ≤ o' (i + 1) ∧
      stagePairs u ls' base' μ' a qf (o' i) (o' (i + 1) - o' i) =
        Bk i ++ [stateStage ls base P' q' (i + 1)]) :
    levelTower u ls' base' μ' a qf = loweredStage (stateStage ls base P q 0) D ::
      (itemsFine (refinedPairs ls base μ P q Bk 0 j) ++
        (stagePairs u ls' base' μ' a qf (o j) (o' j - o j) ++
          itemsFine (refinedPairs ls base μ P' q' Bk j (ls.length - j)))) := by
  obtain ⟨h₁, e₁⟩ := stagePairs_eq_itemsFine (μ := μ) o (j := 0) (d := j) (by omega)
    fun i _ hi => hlow i (by omega)
  obtain ⟨h₂, e₂⟩ := stagePairs_eq_itemsFine (μ := μ) o' (j := j) (d := ls.length - j) (by omega)
    fun i hi hi' => hupp i hi (by omega)
  rw [Nat.zero_add, ho] at h₁ e₁
  rw [Nat.add_sub_cancel' hj, ho'] at h₂ e₂
  rw [Nat.sub_zero] at e₁
  rw [levelTower_eq_stagePairs, h0, ← e₁, ← e₂]
  congr 1
  rw [show ls'.length = o j + ((o' j - o j) + (ls'.length - o' j)) by omega, stagePairs_add,
    stagePairs_add, Nat.zero_add, Nat.add_sub_cancel' hband]
  congr 3
  omega

/-- **The shift of the blocks**: half the difference of the crossings of odd multiplicities. -/
theorem two_mul_itemsShift_refinedPairs (C : ℕ → List (TangleLayer r)) {j : ℕ} :
    ∀ {d : ℕ}, j + d ≤ ls.length →
      (∀ i, j ≤ i → i < j + d → ∀ hi : i < ls.length,
        2 * blockShift [layerStage μ ls[i] i] (Bk i) =
          (oddCrossings base' (C i) : ℤ) - oddCrossings base [ls[i]]) →
      2 * itemsShift (refinedPairs ls base μ P q Bk j d) =
        (oddCrossings base' ((List.range' j d).flatMap C) : ℤ) -
          oddCrossings base ((ls.drop j).take d)
  | 0, _, _ => by simp [refinedPairs, itemsShift, oddCrossings]
  | d + 1, hd, h => by
    have h₁ := two_mul_itemsShift_refinedPairs C (j := j) (d := d) (by omega)
      fun i a b => h i a (by omega)
    have h₂ := h (j + d) (by omega) (by omega) (by omega)
    rw [refinedPairs_succ (by omega), itemsShift_append, List.range'_1_concat,
      List.flatMap_append, List.flatMap_singleton, oddCrossings_append, List.take_add_one,
      List.getElem?_drop, List.getElem?_eq_getElem (show j + d < ls.length by omega),
      oddCrossings_append]
    simp only [Option.toList_some, Nat.cast_add, itemsShift, List.map_cons, List.map_nil,
      Sum.elim_inl, Sum.elim_inr, List.sum_cons, List.sum_nil] at h₁ ⊢
    omega

/-- **The lowest junction gives up the shift of the blocks.** -/
theorem junctionStage_zero_eq_lowered {D : ℤ}
    (hD : 2 * D = (oddCrossings base' ls' : ℤ) - oddCrossings base ls) (hq : qf 0 = q 0)
    (hw : (junctionStage u ls' base' μ' a qf 0).word = (stateStage ls base P q 0).word) :
    junctionStage u ls' base' μ' a qf 0 = loweredStage (stateStage ls base P q 0) D := by
  have e : junctionBalance ls' base' 0 = junctionBalance ls base 0 - D := by
    simp only [junctionBalance, if_true]
    omega
  refine Prod.ext e (Prod.ext ?_ hw)
  simp only [junctionStage, stateStage, loweredStage, TowerStage.qShift, hq, e]
  ring

end FoamCat

end
