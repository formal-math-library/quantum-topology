/-
Closed webs in which all colourings of a web in a frame are seen.
-/
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.DrawnPieces
import Canon.Lemmas.FoamCategories.Sl2.Webs.RectangleClosures

/-!
# Closing off a web in a frame

The part of a closed web in a frame, at whose upper and lower rim it consists of uprights, is seen
in another closed web.  All colourings of closed webs that are the same in the frame are seen there.

* `FoamCat.Sl2.SameRows.sub_eq_of_le`: webs that are the same in a frame.
* `FoamCat.Sl2.IsStraight.exists_closure`: **the closed web.**
-/

namespace FoamCat.Sl2

open GlFoam.Brick

variable {m L a : ℕ} {H G : ℤ × ℤ →₀ ℤ}

/-- Webs with the same rows are the same as far as their uprights go straight on. -/
theorem SameRows.sub_eq_of_le (h : SameRows m L a H G) {i j : ℤ} (hi : 0 ≤ i) (hi' : i ≤ m)
    (hj : -a ≤ j) (hj' : j ≤ L + a) : H (i, j) - H (0, 0) = G (i, j) - G (0, 0) := by
  rcases le_or_gt j 0 with h0 | h0
  · rw [h.straight.above i j hi hi' hj h0, h.straight'.above i j hi hi' hj h0,
      h.sub_eq i 0 hi hi' le_rfl (by simp)]
  rcases le_or_gt (L : ℤ) j with h1 | h1
  · rw [h.straight.below i j hi hi' h1 hj', h.straight'.below i j hi hi' h1 hj',
      h.sub_eq i L hi hi' (by simp) le_rfl]
  · exact h.sub_eq i j hi hi' h0.le h1.le

/-- **Every web in a frame is seen in a closed web** to which all its colourings extend, from
wherever it is seen. -/
theorem IsStraight.exists_closure (hb : IsBounded 2 H) (h : IsStraight m L a H) :
    ∃ H₀ : ℤ × ℤ →₀ ℤ, IsBounded 2 H₀ ∧
      (∀ i j : ℤ, 0 ≤ i → i ≤ m → -a ≤ j → j ≤ L + a → H₀ (i, j) = H (i, j) - H (0, 0)) ∧
      ∀ G : ℤ × ℤ →₀ ℤ, SameRows m L a H G → ∀ b : HeightFamily G 2, ∃ b₀ : HeightFamily H₀ 2,
        ∀ x (i j : ℤ), 0 ≤ i → i ≤ m → -a ≤ j → j ≤ L + a →
          b₀.1 x (i, j) = b.1 x (i, j) - b.1 x (0, 0) := by
  obtain ⟨H₀, h1, h2, h3⟩ := exists_closure_of_rectangle (N := 2) (W := fun p => H p - H (0, 0))
    (c := (0, -(a : ℤ))) (d := ((m : ℤ), (L : ℤ) + a)) ⟨by simp, by simp; omega⟩
    (fun s _ _ => by simpa [jump] using hb s) fun p hp h0 => by
      rw [← Prod.mk.eta (p := p), show p.1 = 0 from h0, h.left _ hp.1.2 hp.2.2, sub_self]
  refine ⟨H₀, h1, fun i j hi hi' hj hj' => h2 _ ⟨⟨hi, hj⟩, hi', hj'⟩, fun G hG b => ?_⟩
  have e (p : ℤ × ℤ) (hp : p ∈ Set.Icc ((0 : ℤ), -(a : ℤ)) ((m : ℤ), (L : ℤ) + a)) :
      G p = G (0, 0) + (H p - H (0, 0)) := by
    rw [← Prod.mk.eta (p := p), hG.sub_eq_of_le hp.1.1 hp.2.1 hp.1.2 hp.2.2]
    ring
  obtain ⟨b₀, h4⟩ := h3 (fun x p => b.1 x p) (G (0, 0))
    (fun p hp => (b.2.sum_apply p).trans (e p hp)) fun x s hs hs' => by
      have := b.2.2 x s
      rwa [jump, jump, e _ hs, e _ hs', add_sub_add_left_eq_sub] at this
  exact ⟨b₀, fun x i j hi hi' hj hj' => h4 x _ ⟨⟨hi, hj⟩, hi', hj'⟩ (0, 0)
    ⟨⟨le_rfl, by simp⟩, by simp, by simp; omega⟩ rfl⟩

end FoamCat.Sl2
