/-
A cap or a dot behind a nest of cups.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandNests

/-!
# Caps and dots behind a nest of cups

A dot on one leg of a cup of a nest is a dot on the other leg.  A cap on two neighbouring left
legs of a nest joins their cups into one on the other side of the nest of two fewer.

## Main results

* `FoamCat.ShiftedDottedTL.cupNest_dot`: a dot changes legs.
* `FoamCat.ShiftedDottedTL.cupNest_cap_legs`: a cap joins two cups of a nest.
* `FoamCat.ShiftedDottedTL.cupNest_dot_cap`: a cap on a dotted leg gives a dotted cup.
-/

noncomputable section

open CategoryTheory

namespace FoamCat.ShiftedDottedTL

variable {k : Type} [CommRing k]

/-- **A dot on a leg of a nest of cups is a dot on the other leg** of the same cup. -/
theorem cupNest_dot : ∀ (j : ℕ) {o b q q' a a' c c' n N : ℕ} {t s : ℤ} (hn : o + b = n)
    (hN : n + 2 * j = N) (_ : q + q' + 1 = 2 * j) (_ : q < j) (_ : a = o + q) (_ : a' = o + q')
    (h₁ : a + DottedTLGen.dot.dom + c = N) (h₂ : a + DottedTLGen.dot.cod + c = N)
    (h₃ : a' + DottedTLGen.dot.dom + c' = N) (h₄ : a' + DottedTLGen.dot.cod + c' = N)
    (hd : DottedTLGen.dot.degree = t - s),
    cupNest (k := k) t o b j hn hN ≫ gen .dot a c h₁ h₂ hd =
      cupNest t o b j hn hN ≫ gen .dot a' c' h₃ h₄ hd
  | 0, o, b, q, q', _, _, _, _, _, _, _, _, _, _, _, hq, _, _, _, _, _, _, _ =>
    absurd hq (by omega)
  | j + 1, o, b, q, q', a, a', c, c', n, N, t, s, hn, hN, hqq, hq, ha, ha', h₁, h₂, h₃, h₄,
      hd => by
    have d₁ := h₁
    have d₃ := h₃
    simp only [DottedTLGen.dom] at d₁ d₃
    rw [cupNest_succ t j o b hn hN (M := n + 2 * j) rfl, Category.assoc, Category.assoc]
    rcases Nat.lt_or_ge q j with hqj | hqj
    · rw [← gen_exchange .dot .cup (a := a) (b := c - 2) (a' := o + j) (b' := b + j) (c := o + j)
          (d := b + j) (c' := a) (d' := c) (n := n + 2 * j) (m := n + 2 * j) (m' := N) (u := s)
          (h₁ := by simp only [DottedTLGen.dom]; omega)
          (h₂ := by simp only [DottedTLGen.cod]; omega)
          (h₃ := by simp only [DottedTLGen.dom]; omega)
          (h₄ := by simp only [DottedTLGen.cod]; omega)
          (e₁ := hd) (e₂ := degree_cup s) (by simp only [DottedTLGen.dom]; omega) rfl rfl,
        gen_exchange .cup .dot (a := o + j) (b := b + j) (a' := a') (b' := c') (c := a' - 2)
          (d := c') (c' := o + j) (d' := b + j) (m' := n + 2 * j) (u' := s) (h₅ := by simp only [DottedTLGen.dom]; omega)
          (h₆ := by simp only [DottedTLGen.cod]; omega)
          (h₇ := by simp only [DottedTLGen.dom]; omega)
          (h₈ := by simp only [DottedTLGen.cod]; omega)
          (e₃ := hd) (e₄ := degree_cup s) (by simp only [DottedTLGen.dom]; omega) rfl rfl,
        ← Category.assoc, ← Category.assoc, cupNest_dot j (q' := q' - 2) (a' := a' - 2) (c' := c')
          hn rfl (by omega) hqj ha (by omega) _ _ (by simp only [DottedTLGen.dom]; omega)
          (by simp only [DottedTLGen.cod]; omega) hd]
    · congr 1
      exact Subtype.ext (DottedTL.dot_slide_cup (by omega) (by omega) (by omega) (by omega)
        h₁ h₂ h₃ h₄ (by simp only [DottedTLGen.dom]; omega)
        (by simp only [DottedTLGen.cod]; omega))

/-- **A cap on two neighbouring left legs of a nest joins their cups** into one on the right of
the middle of the nest of two fewer. -/
theorem cupNest_cap_legs : ∀ (d : ℕ) {p w o b a c a' c' n N M W : ℕ} {t : ℤ} (hn : o + b = n)
    (hN : n + 2 * (w + 2) = N) (hW : n + 2 * w = W) (_ : p + d = w) (_ : a = o + p)
    (_ : a' = o + w + d) (h₁ : a + DottedTLGen.cap.dom + c = N)
    (h₂ : a + DottedTLGen.cap.cod + c = M) (h₃ : a' + DottedTLGen.cup.dom + c' = W)
    (h₄ : a' + DottedTLGen.cup.cod + c' = M),
    cupNest (k := k) t o b (w + 2) hn hN ≫ gen .cap a c h₁ h₂ (degree_cap t) =
      cupNest t o b w hn hW ≫ gen .cup a' c' h₃ h₄ (degree_cup t)
  | 0, p, w, o, b, a, c, a', c', n, N, M, W, t, hn, hN, hW, hw, ha, ha', h₁, h₂, h₃, h₄ => by
    have d₁ := h₁
    have d₂ := h₂
    have d₃ := h₃
    simp only [DottedTLGen.dom] at d₁ d₃
    simp only [DottedTLGen.cod] at d₂
    subst hW
    obtain rfl : M = n + 2 * (w + 1) := by omega
    have zz : gen (k := k) (t := t) (s := t) .cup (o + (w + 1)) (b + (w + 1))
        (show o + (w + 1) + DottedTLGen.cup.dom + (b + (w + 1)) = n + 2 * (w + 1) by
          simp only [DottedTLGen.dom]; omega)
        (show o + (w + 1) + DottedTLGen.cup.cod + (b + (w + 1)) = N by
          simp only [DottedTLGen.cod]; omega) (degree_cup t) ≫
        gen .cap a c h₁ h₂ (degree_cap t) = 𝟙 _ :=
      Subtype.ext (DottedTL.cup_cap_right (show o + (w + 1) = a + 1 by omega)
        (show c = b + (w + 1) + 1 by omega) (by simp only [DottedTLGen.dom]; omega)
        (by simp only [DottedTLGen.cod]; omega) h₁ h₂)
    rw [cupNest_succ t (w + 1) o b hn hN (M := n + 2 * (w + 1)) rfl, Category.assoc, zz,
      Category.comp_id, cupNest_succ t w o b hn rfl (M := n + 2 * w) rfl]
    congr 1
    exact gen_congr (by omega) (by omega)
  | d + 1, p, w, o, b, a, c, a', c', n, N, M, W, t, hn, hN, hW, hw, ha, ha', h₁, h₂, h₃, h₄ => by
    have d₁ := h₁
    have d₂ := h₂
    have d₃ := h₃
    simp only [DottedTLGen.dom] at d₁ d₃
    simp only [DottedTLGen.cod] at d₂
    obtain rfl : w = p + d + 1 := by omega
    rw [cupNest_succ t (p + d + 2) o b hn hN (M := n + 2 * (p + d + 2)) rfl, Category.assoc,
      ← gen_exchange .cap .cup (a := a) (b := c - 2) (m := n + 2 * (p + d + 1))
        (a' := o + (p + d)) (b' := b + (p + d + 2)) (u := t)
        (h₁ := by simp only [DottedTLGen.dom]; omega)
        (h₂ := by simp only [DottedTLGen.cod]; omega)
        (h₃ := by simp only [DottedTLGen.dom]; omega)
        (h₄ := by simp only [DottedTLGen.cod]; omega)
        (e₁ := degree_cap t) (e₂ := degree_cup t) (by simp only [DottedTLGen.dom]; omega) rfl rfl,
      ← Category.assoc, cupNest_cap_legs d (p := p) (w := p + d) (a' := o + (p + d) + d)
        (c' := b + p) hn rfl rfl rfl ha rfl _ _ (by simp only [DottedTLGen.dom]; omega)
        (by simp only [DottedTLGen.cod]; omega),
      cupNest_succ t (p + d) o b hn hW (M := n + 2 * (p + d)) rfl, Category.assoc, Category.assoc]
    congr 1
    refine (gen_exchange .cup .cup (by simp only [DottedTLGen.dom]; omega) ?_ ?_).symm <;> omega

/-- **A cap on two left legs of a nest, one of them dotted, gives a dotted cup.** -/
theorem cupNest_dot_cap {p d w o b a c a' c' x y z v n N M W : ℕ} {t s : ℤ} (hn : o + b = n)
    (hN : n + 2 * (w + 2) = N) (hW : n + 2 * w = W) (hp : p + d = w) (ha : a = o + p)
    (ha' : a' = o + w + d) (hx : x = a ∧ z = a' + 1 ∨ x = a + 1 ∧ z = a')
    (h₁ : x + DottedTLGen.dot.dom + y = N) (h₂ : x + DottedTLGen.dot.cod + y = N)
    (hd : DottedTLGen.dot.degree = t - s) (h₃ : a + DottedTLGen.cap.dom + c = N)
    (h₄ : a + DottedTLGen.cap.cod + c = M) (h₅ : a' + DottedTLGen.cup.dom + c' = W)
    (h₆ : a' + DottedTLGen.cup.cod + c' = M) (h₇ : z + DottedTLGen.dot.dom + v = M)
    (h₈ : z + DottedTLGen.dot.cod + v = M) :
    cupNest (k := k) t o b (w + 2) hn hN ≫ gen .dot x y h₁ h₂ hd ≫
        gen .cap a c h₃ h₄ (degree_cap s) =
      cupNest t o b w hn hW ≫ gen .cup a' c' h₅ h₆ (degree_cup t) ≫ gen .dot z v h₇ h₈ hd := by
  have d₁ := h₁
  have d₃ := h₃
  have d₄ := h₄
  have d₇ := h₇
  simp only [DottedTLGen.dom] at d₁ d₃ d₇
  simp only [DottedTLGen.cod] at d₄
  obtain ⟨q, q', hq, hq', hqq, hqw⟩ :
      ∃ q q', x = o + q ∧ z + 2 = o + q' ∧ q + q' + 1 = 2 * (w + 2) ∧ q < w + 2 := by
    rcases hx with ⟨e, e'⟩ | ⟨e, e'⟩
    · exact ⟨p, p + 2 * d + 3, by omega, by omega, by omega, by omega⟩
    · exact ⟨p + 1, p + 2 * d + 2, by omega, by omega, by omega, by omega⟩
  have hza : a + 2 ≤ z + 2 := by omega
  rw [← Category.assoc, cupNest_dot (w + 2) (a' := z + 2) (c' := v) hn hN hqq hqw hq hq' h₁ h₂
      (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega) hd,
    Category.assoc,
    ← gen_exchange .cap .dot (a := a) (b := c) (a' := z) (b' := v) (c := z + 2) (d := v)
      (c' := a) (d' := c) (m' := N) (h₁ := h₃) (h₂ := h₄)
      (h₃ := h₇) (h₄ := h₈) (u := t) (e₁ := degree_cap t) (e₂ := hd)
      (by simp only [DottedTLGen.dom]; omega) rfl rfl,
    ← Category.assoc, cupNest_cap_legs d hn hN hW hp ha ha' h₃ h₄ h₅ h₆, Category.assoc]

end FoamCat.ShiftedDottedTL

end
