/-
A dotted unknot round a row of strands passes a maximum or a minimum of them.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.PushCap
import Canon.Lemmas.Kirby.EmbeddedTangle.Reflected

/-!
# Dotted unknots, maxima and minima

A maximum below a dotted unknot round a row of strands is pushed through the disk.  So the dotted
unknot passes the maximum.  The mirror image of this 2-deformation is the one for a minimum.

## Main results

* `Kirby.CubeTangle.related_ring_push_cap`: a dotted unknot passes a maximum.
* `Kirby.CubeTangle.related_ring_push_cup`: a dotted unknot passes a minimum.
-/

open CategoryTheory MonoidalCategory Set
open FurtherNotions.KirbyHandles FurtherNotions.KirbyHandles.Undotted

noncomputable section

namespace Kirby.CubeTangle

open KirbyDiagram

/-- The places of a maximum or a minimum and of strands on both sides of it. -/
theorem exists_areBendPlaces (a b : ℕ) : ∃ A B X Y : Finset ℝ, A.card = a ∧ B.card = b ∧
    AreBendPlaces A {7 / 16} B ∧ (∀ x, x ∈ X ↔ x ∈ Y ∨ x = 7 / 16 ∨ 1 - x = 7 / 16) ∧
      (∀ x, x ∈ Y ↔ x ∈ A ∨ x ∈ B) ∧ (∀ x ∈ X, |x - 1 / 2| < 1 / 3) ∧
      ∀ x ∈ Y, 1 / 8 ≤ |x - 1 / 2| := by
  obtain ⟨A, hA, ha⟩ := (Ioo_infinite (by norm_num : (1 / 4 : ℝ) < 5 / 16)).exists_subset_card_eq a
  obtain ⟨B, hB, hb⟩ := (Ioo_infinite (by norm_num : (11 / 16 : ℝ) < 3 / 4)).exists_subset_card_eq b
  have hY : ∀ x ∈ A ∪ B, |x - 1 / 2| < 1 / 3 ∧ 1 / 8 ≤ |x - 1 / 2| := fun x hx => by
    rcases Finset.mem_union.1 hx with h | h
    · rw [abs_of_nonpos (by linarith [(hA h).2])]
      exact ⟨by linarith [(hA h).1], by linarith [(hA h).2]⟩
    · rw [abs_of_nonneg (by linarith [(hB h).1])]
      exact ⟨by linarith [(hB h).2], by linarith [(hB h).1]⟩
  have hX : ∀ x, x ∈ A ∪ B ∪ {7 / 16, 9 / 16} ↔
      x ∈ A ∪ B ∨ x = 7 / 16 ∨ 1 - x = 7 / 16 := fun x => by
    rw [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, sub_eq_iff_eq_add',
      ← sub_eq_iff_eq_add]
    norm_num [eq_comm]
  refine ⟨A, B, _, A ∪ B, ha, hb, ⟨fun x hx => ?_, by norm_num, fun x hx => ?_⟩, hX,
    fun x => Finset.mem_union, fun x hx => ?_, fun x hx => (hY x hx).2⟩
  · have h := hA hx
    exact ⟨⟨by linarith [h.1], by linarith [h.2]⟩, by simp; linarith [h.2]⟩
  · have h := hB hx
    exact ⟨⟨by linarith [h.1], by linarith [h.2]⟩, by simp; linarith [h.1]⟩
  · obtain h | rfl | h := (hX x).1 hx
    · exact (hY x h).1
    · norm_num
    · rw [show x = 9 / 16 by linarith]
      norm_num

/-- **A maximum is pushed through the disk of a dotted unknot** round a row of strands.  The Kirby
tangle `C'` is the mirror image of the maximum. -/
theorem exists_ring_push (a b : ℕ) : ∃ (X Y : Finset ℝ) (C K K' L : CubeTangle X Y)
    (C' : CubeTangle Y X) (R : CubeTangle X X) (R' : CubeTangle Y Y) (x r z : ℝ),
      HasClass (((KirbyDiagram.id a).tensor cap).tensor (.id b)) C ∧
      HasClass (((KirbyDiagram.id a).tensor cup).tensor (.id b)) C' ∧ C.IsReflected C' ∧
      (∀ e ∈ X, |e - x| < r) ∧ (∀ e ∈ Y, |e - x| < r) ∧ R.IsRow x r z ∧ R'.IsRow x r z ∧
      R.IsStack C K ∧ C.IsStack R' K' ∧ K'.IsIsotopic L ∧ L.IsPush K := by
  obtain ⟨A, B, X, Y, rfl, rfl, h, hX, hY, hX3, hY8⟩ := exists_areBendPlaces a b
  have hY3 : ∀ e ∈ Y, |e - 1 / 2| < 1 / 3 := fun e he => hX3 e ((hX e).2 (Or.inl he))
  have key : ∀ {Z : Finset ℝ}, (∀ e ∈ Z, |e - 1 / 2| < 1 / 3) → ∀ e ∈ Z, e ∈ Ioo (0 : ℝ) 1 :=
    fun h e he => ⟨by linarith [(abs_lt.1 (h e he)).1], by linarith [(abs_lt.1 (h e he)).2]⟩
  have hX' : ∀ x, x ∈ X ↔ x ∈ A ∨ x ∈ ({7 / 16} : Finset ℝ) ∨ 1 - x ∈ ({7 / 16} : Finset ℝ) ∨
      x ∈ B := fun x => by
    rw [hX, hY, Finset.mem_singleton, Finset.mem_singleton]
    tauto
  obtain ⟨C, hC, hCu, hCc⟩ := exists_nestedCap h hX' hY
  obtain ⟨C', hC', hCu', hCc'⟩ := exists_nestedCup h hX' hY
  obtain ⟨R, hR⟩ := exists_isRow (key hX3) (x := 1 / 2) (r := 1 / 3) (z := 7 / 8) (by norm_num)
    (by norm_num) (by norm_num) fun e he => (hX3 e he).ne
  obtain ⟨R', hR'⟩ := exists_isRow (key hY3) (x := 1 / 2) (r := 1 / 3) (z := 7 / 8) (by norm_num)
    (by norm_num) (by norm_num) fun e he => (hY3 e he).ne
  obtain ⟨K, hK⟩ := exists_isStack R C
  obtain ⟨K', hK'⟩ := exists_isStack C R'
  obtain ⟨L, hL, hL'⟩ := exists_isPush_of_isRow (key hX3) hX (fun e he => ⟨hY8 e he, hY3 e he⟩) hC
    (hCu.trans (by simp)) hR hR' hK hK'
  refine ⟨X, Y, C, K, K', L, C', R, R', _, _, _, ?_, ?_, ?_, hX3, hY3, hR, hR', hK, hK', hL, hL'⟩
  · refine hCc.of_undot_eq (((isUndotted_id _).tensor (isUndotted_nestedCap _)).tensor
      (isUndotted_id _)) (((isUndotted_id _).tensor isUndotted_cap).tensor (isUndotted_id _)) ?_
    exact congrArg (fun T => (𝟙 _ ⊗ₘ T) ⊗ₘ 𝟙 _) ((undot_nestedCap 1).trans maxima_one)
  · refine hCc'.of_undot_eq (((isUndotted_id _).tensor (isUndotted_nestedCup _)).tensor
      (isUndotted_id _)) (((isUndotted_id _).tensor isUndotted_cup).tensor (isUndotted_id _)) ?_
    exact congrArg (fun T => (𝟙 _ ⊗ₘ T) ⊗ₘ 𝟙 _) ((undot_nestedCup 1).trans minima_one)
  · refine ⟨?_, by rw [hC, hC', image_empty]⟩
    rw [hCu, hCu', image_union, image_iUnion₂]
    refine congrArg₂ (· ∪ ·) (Set.ext fun p => Iff.trans ?_ mem_image_reflect.symm) rfl
    exact and_congr_right' (and_congr_right' Icc.mem_iff_one_sub_mem)

/-- **A dotted unknot round a row of strands passes a maximum.** -/
theorem related_ring_push_cap (a b : ℕ) : Related
    ((KirbyDiagram.ring (a + 2 + b)).comp (((KirbyDiagram.id a).tensor cap).tensor (.id b)))
    ((((KirbyDiagram.id a).tensor cap).tensor (.id b)).comp (.ring (a + b))) := by
  obtain ⟨X, Y, C, K, K', L, C', R, R', x, r, z, hC, hC', -, hX, hY, hR, hR', hK, hK', h, h'⟩ :=
    exists_ring_push a b
  exact ⟨X, Y, K, K', (hasClass_ring hR hX hC.card_eq.1).stack hC hK,
    hC.stack (hasClass_ring hR' hY hC.card_eq.2) hK',
    .symm _ _ (.trans _ _ _ h.twoEquivalent (.rel _ _ (Or.inr (Or.inl h'))))⟩

/-- **A dotted unknot round a row of strands passes a minimum.** -/
theorem related_ring_push_cup (a b : ℕ) : Related
    ((((KirbyDiagram.id a).tensor cup).tensor (.id b)).comp (.ring (a + 2 + b)))
    ((KirbyDiagram.ring (a + b)).comp (((KirbyDiagram.id a).tensor cup).tensor (.id b))) := by
  obtain ⟨X, Y, C, K, K', L, C', R, R', x, r, z, hC, hC', hCC', hX, hY, hR, hR', hK, hK', h, h'⟩ :=
    exists_ring_push a b
  obtain ⟨S, hS⟩ := exists_isReflected R
  obtain ⟨S', hS'⟩ := exists_isReflected R'
  obtain ⟨L', hL'⟩ := exists_isReflected L
  obtain ⟨M, hM⟩ := exists_isStack C' S
  obtain ⟨M', hM'⟩ := exists_isStack S' C'
  exact ⟨Y, X, M, M', hC'.stack (hasClass_ring (hR.isReflected hS) hX hC'.card_eq.2) hM,
    (hasClass_ring (hR'.isReflected hS') hY hC'.card_eq.1).stack hC' hM',
    .symm _ _ (.trans _ _ _ ((hK'.isReflected hCC' hS' hM').isIsotopic hL' h).twoEquivalent
      (.rel _ _ (Or.inr (Or.inl (hL'.isPush (hK.isReflected hS hCC' hM) h')))))⟩

end Kirby.CubeTangle

end
