/-
Closed webs in which all colourings of a web in a strip are seen.
-/
import Canon.Lemmas.FoamCategories.Sl2.Webs.RectangleClosures
import Canon.Lemmas.FoamCategories.Sl2.Webs.Strips

/-!
# Closing off a web in a strip

The ends of a web in a strip are joined to those of its mirror image.  Every pair of heights on the
web in the strip is then part of one on the closed web.

* `FoamCat.Sl2.IsPlaneWeb.exists_closure`, `FoamCat.Sl2.IsWeb.exists_closure`: **the closed web.**
-/

namespace FoamCat.Sl2

open GlFoam GlFoam.Brick

variable {m : ℕ} {ℓ ℓ' : Labels m} {W : ℤ × ℤ → ℤ}

/-- The pair of heights `b` colours the web `W` where it is seen in the square of size `n`: its sum
is the height of the web up to a constant, and across a segment each of the two heights changes by
zero or by the sign of the label. -/
def ColoursOn (n : ℕ) (W : ℤ × ℤ → ℤ) (b : Fin 2 → ℤ × ℤ → ℤ) : Prop :=
  (∃ c, ∀ p ∈ box n, ∑ x, b x p = c + W p) ∧ ∀ x s, leftBrick s ∈ box n → rightBrick s ∈ box n →
    b x (leftBrick s) - b x (rightBrick s) = 0 ∨
      b x (leftBrick s) - b x (rightBrick s) = (W (leftBrick s) - W (rightBrick s)).sign

/-- The pairs of heights of a closed web in which a web is seen colour it. -/
theorem coloursOn_of_heightFamily {n : ℕ} {H : ℤ × ℤ →₀ ℤ} {c : ℤ} (hH : ∀ p ∈ box n, H p = c + W p)
    (b : HeightFamily H 2) : ColoursOn n W fun x p => b.1 x p :=
  ⟨⟨c, fun p hp => (b.2.sum_apply p).trans (hH p hp)⟩, fun x s hl hr => by
    have h := b.2.2 x s
    rwa [jump, jump, hH _ hl, hH _ hr, add_sub_add_left_eq_sub] at h⟩

/-- **Every web that is seen in a square**, with nothing on its left, is seen there in a closed web
to which all its pairs of heights extend. -/
theorem IsPlaneWeb.exists_closure (hW : IsPlaneWeb W) {n : ℕ} (h₀ : ∀ j, W (-(n : ℤ), j) = 0) :
    ∃ H₀ : ℤ × ℤ →₀ ℤ, IsBounded 2 H₀ ∧ (∀ p ∈ box n, H₀ p = W p) ∧ ∀ b, ColoursOn n W b →
      ∃ b₀ : HeightFamily H₀ 2, ∀ x, ∀ p ∈ box n, ∀ q ∈ box n, q.1 = -n →
        b₀.1 x p = b x p - b x q := by
  have hbox : Set.Icc (-(n : ℤ), -(n : ℤ)) ((n : ℤ), (n : ℤ)) = box n :=
    Set.ext fun _ => (mem_box.trans and_and_and_comm).symm
  obtain ⟨H₀, h1, h2, h3⟩ := exists_closure_of_rectangle (N := 2) (W := W)
    (c := (-(n : ℤ), -(n : ℤ))) (d := ((n : ℤ), (n : ℤ))) ⟨by simp, by simp⟩
    (fun s _ _ => by have := hW s; omega) fun p _ hp => by
      rw [← h₀ p.2, ← Prod.mk.eta (p := p), hp]
  rw [hbox] at h2 h3
  exact ⟨H₀, h1, h2, fun b ⟨⟨c, hc⟩, hb⟩ => h3 b c hc hb⟩

/-- **Every web in a strip is seen in a closed web** to which all its pairs of heights extend. -/
theorem IsWeb.exists_closure (hW : IsWeb ℓ ℓ' W) : ∃ r : ℕ, ∀ n ≥ r, ∃ H₀ : ℤ × ℤ →₀ ℤ,
    IsBounded 2 H₀ ∧ (∀ p ∈ box n, H₀ p = W p) ∧ ∀ b : Fin 2 → ℤ × ℤ → ℤ, ColoursOn n W b →
      ∃ (b₀ : HeightFamily H₀ 2) (d : Fin 2 → ℤ), ∀ x, ∀ p ∈ box n, b x p = d x + b₀.1 x p := by
  obtain ⟨r, hr⟩ := hW.straight
  refine ⟨r + 1, fun n hn => ?_⟩
  obtain ⟨H₀, h1, h2, h3⟩ := hW.isPlaneWeb.exists_closure (n := n) fun j => by
    rw [hr _ fun h => by have := mem_box.1 h; omega]
    simp [labelSum]
  refine ⟨H₀, h1, h2, fun b hb => ?_⟩
  obtain ⟨b₀, h4⟩ := h3 b hb
  exact ⟨b₀, fun x => b x (-(n : ℤ), -(n : ℤ)), fun x p hp => by
    rw [h4 x p hp (-(n : ℤ), -(n : ℤ)) (mem_box.2 (by simp)) rfl, add_sub_cancel]⟩

end FoamCat.Sl2
