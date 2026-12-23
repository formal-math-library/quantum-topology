import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.Arcs
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.MiddleSnake
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.Relations

/-!
# The snakes at any place

A small arc on the right of a point and one on its left cancel: regular pairs of two submanifolds
with these arcs are connected to those of the submanifolds beneath.  This is known for one point,
and the point with both arcs may be exchanged with its neighbours.

## Main results

* `SeidelSmith.sameMarked_snake`
* `SeidelSmith.sameMarked_snake_symm`: the arcs are on the other sides.
-/

open Function EmbeddedKahler SymplecticKhovanov Braid

namespace SeidelSmith

variable {n : ℕ} {A B : GradedSubmanifold n} {L M : GradedSubmanifold (n + 1)} {i : ℕ}

/-- The half twist of the points `i` and `i + 1`. -/
abbrev exchange (n : ℕ) {i : ℕ} (hi : i + 1 < 2 * n) : BraidGroup (2 * n) :=
  BraidGroup.mk (2 * n) (FreeGroup.mk [(⟨i, by omega⟩, true)])

/-- The permutation of a half twist. -/
theorem toPerm_mk_singleton {m : ℕ} (j : Fin (m - 1)) (b : Bool) :
    BraidGroup.toPerm m (BraidGroup.mk m (FreeGroup.mk [(j, b)])) =
      Equiv.swap ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩ := by
  cases b
  · exact (BraidGroup.toPerm_σ_inv j).trans (BraidGroup.toPerm_σ_eq_swap j)
  · exact BraidGroup.toPerm_σ_eq_swap j

/-- The values along a snake when its point is exchanged with its neighbour. -/
theorem snakeValue_comp_swap (hi : i + 1 < 2 * n) (v : Fin (2 * n) → Matrix (Fin 2) (Fin 2) ℂ) :
    snakeValue ⟨i + 1, hi⟩ (v ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩) ∘
      (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩ *
        (Equiv.swap ⟨i + 1, by omega⟩ ⟨i + 2, by omega⟩ *
          Equiv.swap ⟨i + 2, by omega⟩ ⟨i + 3, by omega⟩) : Equiv.Perm (Fin (2 * (n + 1)))) =
        snakeValue ⟨i, by omega⟩ v := by
  funext k
  obtain ⟨l, hl⟩ : ∃ l, (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩ *
    (Equiv.swap ⟨i + 1, by omega⟩ ⟨i + 2, by omega⟩ *
      Equiv.swap ⟨i + 2, by omega⟩ ⟨i + 3, by omega⟩) : Equiv.Perm (Fin (2 * (n + 1)))) k = l :=
    ⟨_, rfl⟩
  have h1 : l.val = if k.val = i + 3 then i else if i ≤ k.val ∧ k.val ≤ i + 2 then k.val + 1
      else k.val := by
    rw [← hl]
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> first
      | (simp_all; done)
      | (simp_all; omega)
  have h2 : ∀ (a : Fin (2 * n)) (b : ℕ) (hb : b < 2 * n), (if a.val = i then b = i + 1 else
      if a.val = i + 1 then b = i else b = a.val) →
        v (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ a) = v ⟨b, hb⟩ := fun a b hb h => by
    refine congrArg v (Fin.ext ?_)
    simp only [Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs at h ⊢ <;> simp_all
  have h3 := h2 ⟨i + 1, hi⟩ i (by omega) (by simp)
  rw [comp_apply, hl]
  unfold snakeValue
  simp only [comp_apply, h3]
  split_ifs at h1 ⊢ <;> first
    | rfl
    | omega
    | exact h2 _ _ _ (by split_ifs <;> simp_all <;> omega)

/-- The point with the two arcs is exchanged with its neighbour. -/
theorem carries_of_exchange (hi : i + 1 < 2 * n) (h : IsArc (i + 1) A L) (h' : IsArc i B M)
    {A' B' : GradedSubmanifold n} {L' M' : GradedSubmanifold (n + 1)} (hL : IsArc (i + 2) A' L')
    (hM : IsArc (i + 1) B' M') (hA : Carries (exchange n hi) A A')
    (hB : Carries (exchange n hi) B B') : ∃ β : BraidGroup (2 * (n + 1)),
      (∀ v : Fin (2 * n) → Matrix (Fin 2) (Fin 2) ℂ, snakeValue ⟨i + 1, hi⟩
        (v ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩) ∘ BraidGroup.toPerm _ β =
          snakeValue ⟨i, by omega⟩ v) ∧ Carries β L L' ∧ Carries β M M' := by
  have hn : 1 ≤ n := by omega
  obtain ⟨L₁, h₁⟩ := exists_isArc hn (show i + 2 ≤ 2 * n by omega) A
  obtain ⟨M₁, h₂⟩ := exists_isArc hn (show i ≤ 2 * n by omega) B'
  have e₁ := (h.carries_pass hn hi h₁ true).mul
    (h₁.carries_left hn (by omega) hL ⟨i, by omega⟩ le_rfl true hA)
  have e₂ := (h'.carries_right hn (by omega) h₂ ⟨i, by omega⟩ le_rfl true hB).mul
    (h₂.carries_pass hn (by omega) hM true)
  refine ⟨_, fun v => ?_, e₁, ?_⟩
  · have h1 : BraidGroup.mk (2 * (n + 1)) (FreeGroup.mk [(⟨i + 1, by omega⟩, true),
        (⟨i + 1 + 1, by omega⟩, true)]) = BraidGroup.mk (2 * (n + 1))
          (FreeGroup.mk [(⟨i + 1, by omega⟩, true)]) * BraidGroup.mk (2 * (n + 1))
            (FreeGroup.mk [(⟨i + 1 + 1, by omega⟩, true)]) := by
      rw [← map_mul, FreeGroup.mul_mk]
      rfl
    rw [h1, map_mul, map_mul, toPerm_mk_singleton, toPerm_mk_singleton, toPerm_mk_singleton]
    exact snakeValue_comp_swap hi v
  · convert e₂ using 1
    rw [← map_mul, ← map_mul, FreeGroup.mul_mk, FreeGroup.mul_mk]
    rfl

/-- The exchange of two points, for both submanifolds. -/
theorem sameMarked_exchange (hi : i + 1 < 2 * n) {A B A' B' : GradedSubmanifold n}
    (hA : Carries (exchange n hi) A A') (hB : Carries (exchange n hi) B B') :
    SameMarked A B A' B' (fun v => v ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩) 0 ∧
      SameMarked A' B' A B (fun v => v ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩) 0 := by
  have h := sameMarked_of_carries (by omega) hA hB
  have h1 : BraidGroup.toPerm (2 * n) (exchange n hi) =
    Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ := toPerm_mk_singleton _ _
  rw [h1] at h
  exact ⟨h, by simpa using h.symm⟩

/-- The snake at a point and at its neighbour. -/
theorem snake_succ_iff (hi : i + 1 < 2 * n) :
    (∀ {A B : GradedSubmanifold n} {L M : GradedSubmanifold (n + 1)}, IsArc (i + 1) A L →
      IsArc i B M → SameMarked A B L M (snakeValue ⟨i, by omega⟩) 1) ↔
    ∀ {A B : GradedSubmanifold n} {L M : GradedSubmanifold (n + 1)}, IsArc (i + 2) A L →
      IsArc (i + 1) B M → SameMarked A B L M (snakeValue ⟨i + 1, hi⟩) 1 := by
  have hn : 1 ≤ n := by omega
  refine ⟨fun H A' B' L' M' hL hM => ?_, fun H A B L M h h' => ?_⟩
  · obtain ⟨A, hA⟩ := exists_carries hn (exchange n hi)⁻¹ A'
    obtain ⟨B, hB⟩ := exists_carries hn (exchange n hi)⁻¹ B'
    replace hA := inv_inv (exchange n hi) ▸ hA.inv
    replace hB := inv_inv (exchange n hi) ▸ hB.inv
    obtain ⟨L, h⟩ := exists_isArc hn (show i + 1 ≤ 2 * n by omega) A
    obtain ⟨M, h'⟩ := exists_isArc hn (show i ≤ 2 * n by omega) B
    obtain ⟨β, hβ, h₁, h₂⟩ := carries_of_exchange hi h h' hL hM hA hB
    convert (((sameMarked_exchange hi hA hB).2.trans hn (H h h') (contDiff_snakeValue _)
      fun v hv => snakeValue_mem hv).trans (by omega) (sameMarked_of_carries (by omega) h₁ h₂)
        (contDiff_comp_perm _) (mapsTo_comp_perm _)) using 1
    · funext v
      have h := hβ (v ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩)
      rw [comp_assoc, ← Equiv.coe_trans, Equiv.swap_swap, Equiv.coe_refl, comp_id] at h
      simp only [comp_apply, ← h, comp_assoc, Equiv.self_comp_symm, comp_id]
    · norm_num
  · obtain ⟨A', hA⟩ := exists_carries hn (exchange n hi) A
    obtain ⟨B', hB⟩ := exists_carries hn (exchange n hi) B
    obtain ⟨L', hL⟩ := exists_isArc hn (show i + 2 ≤ 2 * n by omega) A'
    obtain ⟨M', hM⟩ := exists_isArc hn (show i + 1 ≤ 2 * n by omega) B'
    obtain ⟨β, hβ, h₁, h₂⟩ := carries_of_exchange hi h h' hL hM hA hB
    convert (((sameMarked_exchange hi hA hB).1.trans hn (H hL hM) (contDiff_snakeValue _)
      fun v hv => snakeValue_mem hv).trans (by omega) (sameMarked_of_carries (by omega) h₁ h₂).symm
        (contDiff_comp_perm _) (mapsTo_comp_perm _)) using 1
    · exact funext fun v => (hβ v).symm
    · norm_num

/-- **The snake.**  A small arc on the right of a point and one on its left cancel. -/
theorem sameMarked_snake (hi : i < 2 * n) (h : IsArc (i + 1) A L) (h' : IsArc i B M) :
    SameMarked A B L M (snakeValue ⟨i, hi⟩) 1 := by
  have key : ∀ i, ∀ hi : i < 2 * n, (∀ {A B : GradedSubmanifold n}
      {L M : GradedSubmanifold (n + 1)}, IsArc (i + 1) A L → IsArc i B M →
        SameMarked A B L M (snakeValue ⟨i, hi⟩) 1) ↔
      ∀ {A B : GradedSubmanifold n} {L M : GradedSubmanifold (n + 1)}, IsArc 1 A L → IsArc 0 B M →
        SameMarked A B L M (snakeValue ⟨0, by omega⟩) 1 := fun i => by
    induction i with
    | zero => exact fun _ => Iff.rfl
    | succ i ih => exact fun hi => (snake_succ_iff hi).symm.trans (ih (by omega))
  refine (key i hi).2 ((key (n - 1) (by omega)).1 fun {A B L M} h h' => ?_) h h'
  exact sameMarked_snake_middle (i := ⟨n - 1, by omega⟩) (by simp; omega) (by
    convert h using 1
    omega) h'

end SeidelSmith
