/-
A window on a strand of a drawing, away from the standing strands.
-/
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Present.BoxLoop

/-!
# The window loop

The loop of a drawing, moved away from the axis by one slot, is homotopic out of the rectangle
with holes about consecutive slots to a loop that still stands for half a turn about the angle `0`
and has a chosen strand innermost, at rest, for the angles from `2` to `4`.

## Main results

* `FieldTheoryResults.SurgeryHQFT.exists_windowLoop`: the loop and the words it reads.
-/

open Set Function
open Braid Braid.ClosedBraid FieldTheoryResults.Orbifold
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {n g : ℕ}

/-- **The window loop.**  The strand `k` rests at the radius `3/2` and the height `1` between the
angles `2` and `4`, where the others are in their slots; the words read before and after it make
a word with the same loop of a closed braid up to homotopy. -/
theorem exists_windowLoop (w : List (Fin (n - 1) × Bool)) (k : Fin n) {hi : ℝ}
    (hS : ∀ i : Fin n, ((n : ℝ) + 1 - i.val, (0 : ℝ)) ∉ holedPage g hi) :
    ∃ (A B : List (Fin (n - 1) × Bool)) (r z : Fin n → ℝ → ℝ),
      RestHomotopic (holedPage g hi) (strandPerm w)
        (fun i θ => (pagePos n (drawnPoint w i θ)).1 + 1)
        (fun i θ => (pagePos n (drawnPoint w i θ)).2) r z ∧
      strandPerm (A ++ B) = strandPerm w ∧
      ConfHomotopic (strandPerm w) (fun i θ => (strandPos w i θ).1)
        (fun i θ => (strandPos w i θ).2) (fun i θ => (strandPos (A ++ B) i θ).1)
        (fun i θ => (strandPos (A ++ B) i θ).2) ∧
      ReadsOn r z A (Equiv.refl (Fin n)) 0 2 ∧
      ReadsOn r z B (slotsAfter A (Equiv.refl (Fin n))) 4 (2 * Real.pi) ∧
      (slotsAfter A (Equiv.refl (Fin n)) k).val + 1 = n ∧
      (∀ θ ∈ Icc (2 : ℝ) 4, r k θ = 3 / 2 ∧ z k θ = 1 ∧
        ∀ i, i ≠ k → r i θ = (n : ℝ) + 1 - i.val) ∧
      (∀ θ, |θ| ≤ Real.pi / 2 → ∀ i, r i θ = (n : ℝ) + 1 - i.val ∧ z i θ = 0) ∧
      (∀ θ ∈ Icc (2 : ℝ) 4, ∀ a b, slotsAfter A (Equiv.refl (Fin n)) a <
        slotsAfter A (Equiv.refl (Fin n)) b → r b θ < r a θ) ∧
      ∀ i θ, 3 / 2 ≤ r i θ := by
  have hpi := Real.pi_gt_d2
  have hpi' := Real.pi_lt_d2
  set S : Set (ℝ × ℝ) := (fun p : ℝ × ℝ => (p.1 + 1, p.2)) ⁻¹' holedPage g hi with hSdef
  have hS0 : ∀ i : Fin n, ((n : ℝ) - i.val, (0 : ℝ)) ∉ S := fun i h => hS i (by
    rw [hSdef, mem_preimage] at h
    convert h using 2
    ring)
  obtain ⟨A, B, r, z, hom, hA, hB, hlast, hwin, hstart, hhalf⟩ :=
    exists_restHomotopic_window (S := S) w k hS0
  set e₁ := slotsAfter A (Equiv.refl (Fin n)) with he₁
  have hidle : ∀ θ ∈ Icc (1 : ℝ) 3, ∀ a b, e₁ a < e₁ b → r b θ < r a θ := fun θ hθ a b h => by
    have := hA.idle_end a b h
    rw [(hwin _ ⟨le_rfl, by norm_num⟩ a).1, (hwin _ ⟨le_rfl, by norm_num⟩ b).1] at this
    rw [(hwin θ hθ a).1, (hwin θ hθ b).1]
    exact this
  have hA2 : ReadsOn r z A (Equiv.refl (Fin n)) 0 2 :=
    hA.extend_right (by norm_num) fun θ hθ => hidle θ ⟨hθ.1, hθ.2.trans (by norm_num)⟩
  have hB2 : ReadsOn r z B e₁ 2 (2 * Real.pi) :=
    hB.extend_left (by norm_num) fun θ hθ => hidle θ ⟨by linarith [hθ.1], hθ.2⟩
  have hread : ReadsOn r z (A ++ B) (Equiv.refl (Fin n)) 0 (2 * Real.pi) := hA2.append hB2
  have hperm : strandPerm (A ++ B) = strandPerm w :=
    strandPerm_eq_of_readsOn hom.right.1 hread
  have hback := restHomotopic_strandPos_of_readsOn (S := (∅ : Set (ℝ × ℝ))) hom.right.1 hread
    fun _ _ _ => not_false
  -- one slot away from the axis
  have hm1 : StrictMono fun x : ℝ => x + 1 := strictMono_id.add_const 1
  have hsur : Surjective fun p : ℝ × ℝ => (p.1 + 1, p.2) := fun p => ⟨(p.1 - 1, p.2), by simp⟩
  have h1 := ((restHomotopic_drawnPoint w hS0).trans hom).comp_radius (h := fun x => x + 1)
    (contDiff_id.add contDiff_const) hm1 fun x hx => by linarith
  rw [image_preimage_eq _ hsur] at h1
  -- the collapse of the angles about `0`
  set φ : ℝ → ℝ := fun θ =>
    2 * step (79 / 50) 2 θ + (2 * Real.pi - 2) * step 4 (47 / 10) θ with hφ
  have hφm : Monotone φ := fun x y hxy => add_le_add
    (mul_le_mul_of_nonneg_left (monotone_step (by norm_num) hxy) two_pos.le)
    (mul_le_mul_of_nonneg_left (monotone_step (by norm_num) hxy) (by linarith))
  have hφ0 : ∀ θ ≤ 79 / 50, φ θ = 0 := fun θ h => by
    simp only [hφ]
    rw [step_of_le (by norm_num) h, step_of_le (by norm_num) (h.trans (by norm_num))]
    ring
  have hφ2 : ∀ θ ∈ Icc (2 : ℝ) 4, φ θ = 2 := fun θ h => by
    simp only [hφ]
    rw [step_of_ge (by norm_num) h.1, step_of_le (by norm_num) h.2]
    ring
  have hφ1 : ∀ θ, 47 / 10 ≤ θ → φ θ = 2 * Real.pi := fun θ h => by
    simp only [hφ]
    rw [step_of_ge (by norm_num) (le_trans (by norm_num) h), step_of_ge (by norm_num) h]
    ring
  have hφs : ContDiff ℝ ∞ φ := (contDiff_const.mul (contDiff_step _ _)).add
    (contDiff_const.mul (contDiff_step _ _))
  obtain ⟨Φ, hΦ, hΦp, hΦe⟩ := exists_reparam_extension hφs
    (fun θ hθ => hφ0 θ (hθ.trans (by norm_num))) (fun θ hθ => hφ1 θ (by linarith))
  have hΦI : ∀ θ ∈ Icc 0 (2 * Real.pi), Φ θ = φ θ := fun θ hθ => by
    rcases hθ.2.lt_or_eq with h | h
    · exact hΦe θ ⟨hθ.1, h⟩
    · have e := hΦp 0
      rw [zero_add, hΦe 0 ⟨le_rfl, by positivity⟩, hφ0 0 (by norm_num)] at e
      rw [h, e, hφ1 _ (by linarith), zero_add]
  have hΦ0 : ∀ θ, |θ| ≤ Real.pi / 2 → Φ θ = 0 := fun θ hθ => by
    obtain ⟨hl, hr⟩ := abs_le.1 hθ
    rcases le_or_gt 0 θ with h | h
    · rw [hΦI θ ⟨h, by linarith⟩, hφ0 θ (by linarith)]
    · have e := hΦp θ
      rw [hΦI _ ⟨by linarith, by linarith⟩, hφ1 _ (by linarith)] at e
      linarith
  have h2 := RestHomotopic.comp_reparam h1.right.1 h1.right.2 hΦ hΦp
    (hΦ0 0 (by rw [abs_zero]; positivity))
  have hreads : ∀ {v : List (Fin (n - 1) × Bool)} {e : Fin n ≃ Fin n} {α β : ℝ}, α < β →
      α ∈ Icc 0 (2 * Real.pi) → β ∈ Icc 0 (2 * Real.pi) → ReadsOn r z v e (φ α) (φ β) →
      ReadsOn (fun i θ => r i (Φ θ) + 1) (fun i θ => z i (Φ θ)) v e α β := by
    intro v e α β hab hα hβ h
    refine (readsOn_comp_radius hm1 (fun _ _ => rfl) (readsOn_comp_monotone
      (r' := fun i θ => r i (φ θ)) (z' := fun i θ => z i (φ θ)) hφs.continuous hφm
      (fun _ _ => rfl) (fun _ _ => rfl) hab h)).congr ?_ ?_ <;>
    · intro θ hθ i
      simp only [hΦI θ ⟨hα.1.trans hθ.1, hθ.2.trans hβ.2⟩]
  refine ⟨A, B, _, _, h1.trans h2, hperm, (hom.confHomotopic.trans hback.confHomotopic),
    ?_, ?_, hlast, fun θ hθ => ?_, fun θ hθ i => ?_, fun θ hθ a b hab => ?_, fun i θ => ?_⟩
  · refine hreads two_pos ⟨le_rfl, by positivity⟩ ⟨zero_le_two, by linarith⟩ ?_
    rwa [hφ0 0 (by norm_num), hφ2 2 ⟨le_rfl, by norm_num⟩]
  · refine hreads (by linarith) ⟨by norm_num, by linarith⟩ ⟨by positivity, le_rfl⟩ ?_
    rwa [hφ2 4 ⟨by norm_num, le_rfl⟩, hφ1 _ (by linarith)]
  · simp only [hΦI θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, hφ2 θ hθ]
    refine ⟨by rw [(hwin 2 ⟨by norm_num, by norm_num⟩ k).1, if_pos rfl]; norm_num,
      by rw [(hwin 2 ⟨by norm_num, by norm_num⟩ k).2, if_pos rfl], fun i hi' => ?_⟩
    rw [(hwin 2 ⟨by norm_num, by norm_num⟩ i).1, if_neg hi']
    ring
  · simp only [hΦ0 θ hθ, (hstart i).1, (hstart i).2]
    exact ⟨by ring, trivial⟩
  · simp only [hΦI θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, hφ2 θ hθ]
    linarith [hidle 2 ⟨by norm_num, by norm_num⟩ a b hab]
  · linarith [hhalf i (Φ θ)]

end FieldTheoryResults.SurgeryHQFT

end
