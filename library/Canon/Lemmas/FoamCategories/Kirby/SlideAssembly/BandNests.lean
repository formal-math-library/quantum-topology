/-
Nests of cups and caps in the shifted dotted Temperley–Lieb category.
-/
import Canon.Lemmas.FoamCategories.Kirby.DottedTLMoves

/-!
# Nests of cups and caps

A band of `j` caps and cups closes the first `2 * j` strands by a nest.  Generators on one side
pass a nest of cups, and a nest of cups against a nest of caps, shifted by half its width, is the
identity.

## Main definitions

* `FoamCat.ShiftedDottedTL.cupNest`, `FoamCat.ShiftedDottedTL.capNest`: the nests.

## Main results

* `FoamCat.ShiftedDottedTL.gen_cupNest`, `FoamCat.ShiftedDottedTL.cupNest_cap`: the exchanges.
* `FoamCat.ShiftedDottedTL.cupNest_capNest`: the zigzag.
-/

noncomputable section

open CategoryTheory

namespace FoamCat.ShiftedDottedTL

variable {k : Type} [CommRing k]

/-- A cup changes no shift. -/
theorem degree_cup (t : ℤ) : DottedTLGen.cup.degree = t - t := (sub_self t).symm

/-- A cap changes no shift. -/
theorem degree_cap (t : ℤ) : DottedTLGen.cap.degree = t - t := (sub_self t).symm

/-- `j` nested cups with `o` strands on their left and `b` on their right, the innermost one
last. -/
def cupNest (t : ℤ) (o b : ℕ) :
    ∀ (j : ℕ) {n m : ℕ}, o + b = n → n + 2 * j = m → (obj k t n ⟶ obj k t m)
  | 0, _, _, _, hm => eqToHom (by rw [← hm, Nat.mul_zero, Nat.add_zero])
  | j + 1, n, _, hn, hm =>
    cupNest t o b j (m := n + 2 * j) hn rfl ≫
      gen .cup (o + j) (b + j) (by simp only [DottedTLGen.dom]; omega)
        (by simp only [DottedTLGen.cod]; omega) (degree_cup t)

/-- `j` nested caps on the first `2 * j` strands, with `m` strands on their right, the innermost
one first. -/
def capNest (t : ℤ) : ∀ (j : ℕ) {n m : ℕ}, 2 * j + m = n → (obj k t n ⟶ obj k t m)
  | 0, n, m, h => eqToHom (by rw [show n = m by omega])
  | j + 1, n, m, h =>
    gen .cap j (j + m) (by simp only [DottedTLGen.dom]; omega)
        (m := 2 * j + m) (by simp only [DottedTLGen.cod]; omega) (degree_cap t) ≫
      capNest t j rfl

/-- Two generators apart commute in each degree: `g` on the left, `g'` on the right. -/
theorem gen_exchange {t u u' s : ℤ} {n m m' p a b a' b' c d c' d' : ℕ} (g g' : DottedTLGen)
    {h₁ : a + g.dom + b = n} {h₂ : a + g.cod + b = m} {h₃ : a' + g'.dom + b' = m}
    {h₄ : a' + g'.cod + b' = p} {h₅ : c + g'.dom + d = n} {h₆ : c + g'.cod + d = m'}
    {h₇ : c' + g.dom + d' = m'} {h₈ : c' + g.cod + d' = p} {e₁ : g.degree = t - u}
    {e₂ : g'.degree = u - s} {e₃ : g'.degree = t - u'} {e₄ : g.degree = u' - s}
    (ha : a + g.dom ≤ c) (hc' : c' = a) (hd : d = b') :
    gen (k := k) g a b h₁ h₂ e₁ ≫ gen g' a' b' h₃ h₄ e₂ =
      gen g' c d h₅ h₆ e₃ ≫ gen g c' d' h₇ h₈ e₄ :=
  Subtype.ext (DottedTL.gen_interchange g g' (c - (a + g.dom)) b' (by omega) (by omega) rfl
    (by omega) hd hc' (by omega) h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈)

/-- Generators at equal places are equal in each degree. -/
theorem gen_congr {t s : ℤ} {n m a b a' b' : ℕ} {g : DottedTLGen} {h₁ : a + g.dom + b = n}
    {h₂ : a + g.cod + b = m} {h₁' : a' + g.dom + b' = n} {h₂' : a' + g.cod + b' = m}
    {e e' : g.degree = t - s} (ha : a = a') (hb : b = b') :
    gen (k := k) g a b h₁ h₂ e = gen g a' b' h₁' h₂' e' := by
  subst ha hb
  rfl

/-- A nest of cups ends with its innermost one. -/
theorem cupNest_succ (t : ℤ) (j o b : ℕ) {n M m : ℕ} (hn : o + b = n)
    (hm : n + 2 * (j + 1) = m) (hM : n + 2 * j = M) :
    cupNest (k := k) t o b (j + 1) hn hm =
      cupNest t o b j hn hM ≫ gen .cup (o + j) (b + j)
        (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
        (degree_cup t) := by
  subst hM
  rfl

/-- A nest of cups begins with its outermost one. -/
theorem cupNest_succ_left (t : ℤ) : ∀ (j o b : ℕ) {n n₁ m : ℕ} (hn : o + b = n)
    (hm : n + 2 * (j + 1) = m) (hn₁ : n + 2 = n₁),
    cupNest (k := k) t o b (j + 1) hn hm =
      gen .cup o b (by simp only [DottedTLGen.dom]; omega)
          (by simp only [DottedTLGen.cod]; omega) (degree_cup t) ≫
        cupNest t (o + 1) (b + 1) j (n := n₁) (by omega) (by omega)
  | 0, o, b, n, n₁, m, hn, hm, hn₁ => by
    obtain rfl : m = n₁ := by omega
    simp [cupNest]
  | j + 1, o, b, n, n₁, m, hn, hm, hn₁ => by
    rw [cupNest, cupNest_succ_left t j o b hn rfl hn₁,
      cupNest_succ t j (o + 1) (b + 1) _ _ (M := n + 2 * (j + 1)) (by omega), Category.assoc]
    congr 2
    exact gen_congr (by omega) (by omega)

/-- A generator on the right of a nest of cups passes it. -/
theorem gen_cupNest : ∀ (j o : ℕ) {b b' a a' c n m N M : ℕ} {t s : ℤ} (g : DottedTLGen)
    (hn : a + g.dom + c = n) (hm : a + g.cod + c = m) (hd : g.degree = t - s)
    (hb : o + b = m) (hM : m + 2 * j = M) (hb' : o + b' = n) (hN : n + 2 * j = N)
    (_ : a' = a + 2 * j) (h₁ : a' + g.dom + c = N) (h₂ : a' + g.cod + c = M), o ≤ a →
    gen (k := k) g a c hn hm hd ≫ cupNest s o b j hb hM =
      cupNest t o b' j hb' hN ≫ gen g a' c h₁ h₂ hd
  | 0, o, b, b', a, a', c, n, m, N, M, t, s, g, hn, hm, hd, hb, hM, hb', hN, ha, h₁, h₂, _ => by
    obtain rfl : a' = a := by omega
    obtain rfl : N = n := by omega
    obtain rfl : M = m := by omega
    simp [cupNest]
  | j + 1, o, b, b', a, a', c, n, m, N, M, t, s, g, hn, hm, hd, hb, hM, hb', hN, ha, h₁, h₂,
      hoa => by
    simp only [cupNest]
    rw [← Category.assoc, gen_cupNest j o g hn hm hd hb rfl hb' rfl rfl (by omega) (by omega) hoa,
      Category.assoc, Category.assoc]
    congr 1
    exact (gen_exchange .cup g (by simp only [DottedTLGen.dom]; omega) rfl rfl).symm

/-- A cap on the left of a nest of cups passes it. -/
theorem cupNest_cap : ∀ (j o b : ℕ) {o' a c c' n m N M : ℕ} {t : ℤ}
    (hn : o' + b = n) (hN : n + 2 * j = N) (h₁ : a + DottedTLGen.cap.dom + c = N)
    (h₂ : a + DottedTLGen.cap.cod + c = M) (h₃ : a + DottedTLGen.cap.dom + c' = n)
    (h₄ : a + DottedTLGen.cap.cod + c' = m) (hm : o + b = m) (hM : m + 2 * j = M),
    o' = o + 2 → a ≤ o →
    cupNest (k := k) t o' b j hn hN ≫ gen .cap a c h₁ h₂ (degree_cap t) =
      gen .cap a c' h₃ h₄ (degree_cap t) ≫ cupNest t o b j hm hM
  | 0, o, b, o', a, c, c', n, m, N, M, t, hn, hN, h₁, h₂, h₃, h₄, hm, hM, ho, hao => by
    obtain rfl : N = n := by omega
    obtain rfl : M = m := by omega
    obtain rfl : c' = c := by omega
    simp [cupNest]
  | j + 1, o, b, o', a, c, c', n, m, N, M, t, hn, hN, h₁, h₂, h₃, h₄, hm, hM, ho, hao => by
    have d₁ := h₁
    have d₂ := h₃
    have d₃ := h₄
    simp only [DottedTLGen.dom] at d₁ d₂
    simp only [DottedTLGen.cod] at d₃
    simp only [cupNest]
    rw [Category.assoc, ← Category.assoc (gen .cap a c' h₃ h₄ _), ← cupNest_cap j o b hn rfl
      (c := c - 2) (by simp only [DottedTLGen.dom]; omega)
      (by simp only [DottedTLGen.cod]; omega) h₃ h₄ hm rfl ho hao, Category.assoc]
    congr 1
    exact (gen_exchange .cap .cup (by simp only [DottedTLGen.dom]; omega) rfl rfl).symm

/-- **A nest of cups against a shifted nest of caps is the identity.** -/
theorem cupNest_capNest (t : ℤ) : ∀ (j b : ℕ) {n m : ℕ} (hn : j + b = n) (hm : n + 2 * j = m)
    (h : 2 * j + n = m), cupNest (k := k) t j b j hn hm ≫ capNest t j h = 𝟙 _
  | 0, b, n, m, hn, hm, h => by
    obtain rfl : m = n := by omega
    simp [cupNest, capNest]
  | j + 1, b, n, m, hn, hm, h => by
    rw [cupNest_succ_left t j (j + 1) b hn hm (n₁ := n + 2) rfl, capNest, Category.assoc,
      ← Category.assoc (cupNest t _ _ j _ _), cupNest_cap j j (b + 1) (n := n + 2) (m := n)
        (o' := j + 1 + 1) (c' := b + 1) (by omega) (by omega) _ _
        (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
        (by omega) (by omega) rfl le_rfl,
      Category.assoc, cupNest_capNest t j (b + 1) (by omega) (by omega) (by omega),
      Category.comp_id]
    refine Subtype.ext (DottedTL.cup_cap_right rfl rfl ?_ ?_ ?_ ?_) <;>
      simp only [DottedTLGen.dom, DottedTLGen.cod] <;> omega

end FoamCat.ShiftedDottedTL

end
