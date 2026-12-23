/-
A band of several caps and cups slides as several bands of one.
-/
import Canon.Lemmas.FoamCategories.Kirby.DottedTLMirror
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandNests
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandSlides

/-!
# Slides over several parallels from slides over one

Between the band sum and the two components lie levels, the one of `j` having `j` caps and cups in
the band, with the generators on the free parallels, the first of which is at the band.  A saddle
frees a parallel and the saddle back absorbs one.  These squares hold up to units, and back and
forth, or forth through a turnback and back, is a dot at the band plus a dot on the band.  No
relation between generators is assumed at the levels between the two ends: exchanges are made at
the ends, where they hold in the functors.  There the generators are those of the functors up to
units, the places read from the other side if the levels are mirrored.  Then the saddles out, and
a nest of cups followed by the saddles back, satisfy the identities of a band slide.

## Main definitions

* `FoamCat.BandLevels`: the levels, the saddles and their identities.
* `FoamCat.BandLevels.fwdMap`, `FoamCat.BandLevels.bwdMap`: the two maps.

## Main results

* `FoamCat.exists_bandSlides`: the band slide.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace FoamCat

open ShiftedDottedTL

variable {k : Type} [Field k] {E : Type u} [Category.{v} E] [Preadditive E]
  [Linear k E]

variable (k E) in
/-- **Levels of bands and their saddles**: `F` is the level with the band at `w` caps and `F'`
that without a band, the places of both read from the right if `mirror` is true, and `bandDot j p`
is the dot at the parallel `p` of the band's own component,
counted from the middle of the band: at the leg of the cap `p + 1` if that is still there. -/
structure BandLevels (F F' : ShiftedDottedTL k ⥤ E) (w : ℕ) where
  /-- Whether the free parallel at the band is the last one of the functors. -/
  mirror : Bool
  /-- The level of `j` caps with `n` free parallels. -/
  X : ℕ → ℤ → ℕ → E
  /-- The generators on the free parallels. -/
  gen : ∀ (j : ℕ) {n m : ℕ} {t s : ℤ} (g : DottedTLGen) (a b : ℕ),
    a + g.dom + b = n → a + g.cod + b = m → g.degree = t - s → (X j t n ⟶ X j s m)
  /-- The bottom level. -/
  bot : ∀ t n, X 0 t n ≅ F'.obj (obj k t n)
  /-- The top level. -/
  top : ∀ t n, X w t n ≅ F.obj (obj k t n)
  gen_bot : ∀ {n m : ℕ} {t s : ℤ} (g : DottedTLGen) {a b a' b' : ℕ}
    (_ : a' = bif mirror then b else a) (_ : b' = bif mirror then a else b)
    (hn : a + g.dom + b = n) (hm : a + g.cod + b = m) (hd : g.degree = t - s)
    (hn' : a' + g.dom + b' = n) (hm' : a' + g.cod + b' = m),
    ∃ c : kˣ, gen 0 g a b hn hm hd ≫ (bot s m).hom =
      (c : k) • ((bot t n).hom ≫ F'.map (ShiftedDottedTL.gen g a' b' hn' hm' hd))
  gen_top : ∀ {n m : ℕ} {t s : ℤ} (g : DottedTLGen) {a b a' b' : ℕ}
    (_ : a' = bif mirror then b else a) (_ : b' = bif mirror then a else b)
    (hn : a + g.dom + b = n) (hm : a + g.cod + b = m) (hd : g.degree = t - s)
    (hn' : a' + g.dom + b' = n) (hm' : a' + g.cod + b' = m),
    ∃ c : kˣ, gen w g a b hn hm hd ≫ (top s m).hom =
      (c : k) • ((top t n).hom ≫ F.map (ShiftedDottedTL.gen g a' b' hn' hm' hd))
  /-- The saddle out of a band, freeing a parallel. -/
  down : ∀ (j : ℕ) {t s : ℤ} {n m : ℕ}, t - s = 1 → n + 1 = m → (X (j + 1) t n ⟶ X j s m)
  /-- The saddle back, absorbing a parallel. -/
  back : ∀ (j : ℕ) {t s : ℤ} {n m : ℕ}, t - s = 1 → n + 1 = m → (X j t m ⟶ X (j + 1) s n)
  /-- A dot on the band's own component, at one of its parallels. -/
  bandDot : ∀ (j : ℕ), ℕ → ∀ {t s : ℤ} {n : ℕ}, DottedTLGen.dot.degree = t - s → (X j t n ⟶ X j s n)
  gen_down : ∀ j < w, ∀ {t s t' s' : ℤ} {n m n' m' : ℕ} (g : DottedTLGen) (a b : ℕ)
    (hn : a + g.dom + b = n) (hm : a + g.cod + b = m) (hd : g.degree = t - s)
    (ht : t - t' = 1) (hs : s - s' = 1) (hn₁ : n + 1 = n') (hm₁ : m + 1 = m')
    (hn' : a + 1 + g.dom + b = n') (hm' : a + 1 + g.cod + b = m') (hd' : g.degree = t' - s'),
    ∃ c : kˣ, gen (j + 1) g a b hn hm hd ≫ down j hs hm₁ =
      (c : k) • (down j ht hn₁ ≫ gen j g (a + 1) b hn' hm' hd')
  gen_back : ∀ j < w, ∀ {t s t' s' : ℤ} {n m n' m' : ℕ} (g : DottedTLGen), g ≠ .cap → ∀ (a b : ℕ)
    (hn : a + g.dom + b = n) (hm : a + g.cod + b = m) (hd : g.degree = t - s)
    (ht : t' - t = 1) (hs : s' - s = 1) (hn₁ : n + 1 = n') (hm₁ : m + 1 = m')
    (hn' : a + 1 + g.dom + b = n') (hm' : a + 1 + g.cod + b = m') (hd' : g.degree = t' - s'),
    ∃ c : kˣ, gen j g (a + 1) b hn' hm' hd' ≫ back j hs hm₁ =
      (c : k) • (back j ht hn₁ ≫ gen (j + 1) g a b hn hm hd)
  back_down : ∀ j < w, ∀ {t t₁ t₂ : ℤ} {n m : ℕ} (h₁ : t - t₁ = 1) (h₂ : t₁ - t₂ = 1)
    (hn : n + 1 = m) (hd₁ : 0 + DottedTLGen.dot.dom + n = m)
    (hd₂ : 0 + DottedTLGen.dot.cod + n = m) (hd : DottedTLGen.dot.degree = t - t₂),
    ∃ (c : kˣ) (e : k), back j h₁ hn ≫ down j h₂ hn =
      (c : k) • gen j .dot 0 n hd₁ hd₂ hd + e • bandDot j j hd
  cap_cup : ∀ j < w, ∀ {t t₁ t₂ : ℤ} {n m l : ℕ} (h₁ : t - t₁ = 1) (h₂ : t₁ - t₂ = 1)
    (hn : n + 1 = m) (hc₁ : 0 + DottedTLGen.cap.dom + l = m)
    (hc₂ : 0 + DottedTLGen.cap.cod + l = l) (hu₁ : 0 + DottedTLGen.cup.dom + l = l)
    (hu₂ : 0 + DottedTLGen.cup.cod + l = m) (hd₁ : 0 + DottedTLGen.dot.dom + l = n)
    (hd₂ : 0 + DottedTLGen.dot.cod + l = n) (hd : DottedTLGen.dot.degree = t - t₂),
    ∃ (c : kˣ) (e : k), down j h₁ hn ≫ gen j .cap 0 l hc₁ hc₂ (degree_cap t₁) ≫
        gen j .cup 0 l hu₁ hu₂ (degree_cup t₁) ≫ back j h₂ hn =
      (c : k) • gen (j + 1) .dot 0 l hd₁ hd₂ hd + e • bandDot (j + 1) j hd
  cap_dot : ∀ j < w, ∀ {t s : ℤ} {n m a b : ℕ} (hc₁ : 0 + DottedTLGen.cap.dom + m = n)
    (hc₂ : 0 + DottedTLGen.cap.cod + m = m) (hd₁ : a + DottedTLGen.dot.dom + b = m)
    (hd₂ : a + DottedTLGen.dot.cod + b = m) (hd₃ : a + 2 + DottedTLGen.dot.dom + b = n)
    (hd₄ : a + 2 + DottedTLGen.dot.cod + b = n) (hd : DottedTLGen.dot.degree = t - s),
    ∃ c : kˣ, gen j .cap 0 m hc₁ hc₂ (degree_cap t) ≫ gen j .dot a b hd₁ hd₂ hd =
      (c : k) • (gen j .dot (a + 2) b hd₃ hd₄ hd ≫ gen j .cap 0 m hc₁ hc₂ (degree_cap s))
  bandDot_back : ∀ j < w, ∀ p < w, ∀ {t s t' s' : ℤ} {n m : ℕ} (ht : t - t' = 1)
    (hs : s - s' = 1) (hn : n + 1 = m) (hd : DottedTLGen.dot.degree = t - s)
    (hd' : DottedTLGen.dot.degree = t' - s'),
    ∃ e : k, back j ht hn ≫ bandDot (j + 1) p hd' = e • (bandDot j p hd ≫ back j hs hn)
  bandDot_down : ∀ j < w, ∀ p < w, ∀ {t s t' s' : ℤ} {n m : ℕ} (ht : t - t' = 1)
    (hs : s - s' = 1) (hn : n + 1 = m) (hd : DottedTLGen.dot.degree = t - s)
    (hd' : DottedTLGen.dot.degree = t' - s'),
    ∃ e : k, down j ht hn ≫ bandDot j p hd' = e • (bandDot (j + 1) p hd ≫ down j hs hn)
  bandDot_cap : ∀ j < w, ∀ p < w, ∀ {t s : ℤ} {n m : ℕ} (hc₁ : 0 + DottedTLGen.cap.dom + m = n)
    (hc₂ : 0 + DottedTLGen.cap.cod + m = m) (hd : DottedTLGen.dot.degree = t - s),
    ∃ e : k, gen j .cap 0 m hc₁ hc₂ (degree_cap t) ≫ bandDot j p hd =
      e • (bandDot j p hd ≫ gen j .cap 0 m hc₁ hc₂ (degree_cap s))
  bandDot_cup : ∀ j, j = 0 ∨ j = w → ∀ p < w, ∀ {t s : ℤ} {n m a b : ℕ}
    (hn : a + DottedTLGen.cup.dom + b = n) (hm : a + DottedTLGen.cup.cod + b = m)
    (hd : DottedTLGen.dot.degree = t - s),
    ∃ e : k, gen j .cup a b hn hm (degree_cup t) ≫ bandDot j p hd =
      e • (bandDot j p hd ≫ gen j .cup a b hn hm (degree_cup s))
  bandDot_dot : ∀ p < w, ∀ {t u u' s : ℤ} {n a b : ℕ} (hn : a + DottedTLGen.dot.dom + b = n)
    (hm : a + DottedTLGen.dot.cod + b = n) (h₁ : DottedTLGen.dot.degree = t - u)
    (h₂ : DottedTLGen.dot.degree = u - s) (h₃ : DottedTLGen.dot.degree = t - u')
    (h₄ : DottedTLGen.dot.degree = u' - s),
    ∃ e : k, gen w .dot a b hn hm h₁ ≫ bandDot w p h₂ =
      e • (bandDot w p h₃ ≫ gen w .dot a b hn hm h₄)

namespace BandLevels

variable {F F' : ShiftedDottedTL k ⥤ E} {w : ℕ} (L : BandLevels k E F F' w)

/-- All the saddles out of the level `j`. -/
def downs : ∀ (j : ℕ) {t s : ℤ} {n m : ℕ}, t - s = j → n + j = m → (L.X j t n ⟶ L.X 0 s m)
  | 0, t, s, n, m, ht, hn => eqToHom (by rw [show s = t by omega, show m = n by omega])
  | j + 1, t, s, n, m, ht, hn =>
    L.down j (s := t - 1) (m := n + 1) (sub_sub_cancel t 1) rfl ≫
      downs j (by push_cast at ht ⊢; omega) (by omega)

/-- All the saddles back up to the level `j`. -/
def backs : ∀ (j : ℕ) {t s : ℤ} {n m : ℕ}, t - s = j → n + j = m → (L.X 0 t m ⟶ L.X j s n)
  | 0, t, s, n, m, ht, hn => eqToHom (by rw [show s = t by omega, show m = n by omega])
  | j + 1, t, s, n, m, ht, hn =>
    backs j (s := s + 1) (n := n + 1) (by push_cast at ht ⊢; omega) (by omega) ≫
      L.back j (add_sub_cancel_left s 1) rfl

/-- The saddles out begin with any form of the first. -/
theorem downs_succ (j : ℕ) {t t₁ s : ℤ} {n n₁ m : ℕ} (ht : t - s = (j + 1 : ℕ))
    (hn : n + (j + 1) = m) (ht₁ : t - t₁ = 1) (hn₁ : n + 1 = n₁) :
    L.downs (j + 1) ht hn =
      L.down j ht₁ hn₁ ≫ L.downs j (by push_cast at ht ⊢; omega) (by omega) := by
  obtain rfl : t₁ = t - 1 := by omega
  subst hn₁
  rfl

/-- The saddles back end with any form of the last. -/
theorem backs_succ (j : ℕ) {t t₁ s : ℤ} {n n₁ m : ℕ} (ht : t - s = (j + 1 : ℕ))
    (hn : n + (j + 1) = m) (ht₁ : t₁ - s = 1) (hn₁ : n + 1 = n₁) :
    L.backs (j + 1) ht hn =
      L.backs j (by push_cast at ht ⊢; omega) (by omega) ≫ L.back j ht₁ hn₁ := by
  obtain rfl : t₁ = s + 1 := by omega
  subst hn₁
  rfl

/-- **Generators pass all the saddles out** up to units. -/
theorem gen_downs : ∀ (j : ℕ), j ≤ w → ∀ {t s t' s' : ℤ} {n m n' m' : ℕ} (g : DottedTLGen)
    (a a' b : ℕ) (hn : a + g.dom + b = n) (hm : a + g.cod + b = m) (hd : g.degree = t - s)
    (ht : t - t' = j) (hs : s - s' = j) (hn₁ : n + j = n') (hm₁ : m + j = m') (_ : a' = a + j)
    (hn' : a' + g.dom + b = n') (hm' : a' + g.cod + b = m') (hd' : g.degree = t' - s'),
    ∃ c : kˣ, L.gen j g a b hn hm hd ≫ L.downs j hs hm₁ =
      (c : k) • (L.downs j ht hn₁ ≫ L.gen 0 g a' b hn' hm' hd')
  | 0, _, t, s, t', s', n, m, n', m', g, a, a', b, hn, hm, hd, ht, hs, hn₁, hm₁, ha, _, _, _ => by
    obtain rfl : t' = t := by omega
    obtain rfl : s' = s := by omega
    obtain rfl : n' = n := by omega
    obtain rfl : m' = m := by omega
    obtain rfl : a' = a := by omega
    exact ⟨1, by simp [downs]⟩
  | j + 1, hj, t, s, t', s', n, m, n', m', g, a, a', b, hn, hm, hd, ht, hs, hn₁, hm₁, ha, hn', hm',
      hd' => by
    obtain ⟨c, hc⟩ := L.gen_down j (by omega) g a b hn hm hd (sub_sub_cancel t 1)
      (sub_sub_cancel s 1) (n' := n + 1) (m' := m + 1) rfl rfl (by omega) (by omega) (by omega)
    obtain ⟨c', eq⟩ := gen_downs j (by omega) g (a + 1) a' b (n := n + 1) (m := m + 1)
      (t := t - 1) (s := s - 1) (t' := t') (s' := s') (n' := n') (m' := m') (by omega) (by omega)
      (by omega) (by push_cast at ht; omega) (by push_cast at hs; omega) (by omega) (by omega)
      (by omega) hn' hm' hd'
    refine ⟨c * c', ?_⟩
    simp only [downs]
    rw [← Category.assoc, hc, Linear.smul_comp, Category.assoc, eq, Linear.comp_smul, smul_smul,
      Units.val_mul, Category.assoc]

/-- **Dots and cups pass all the saddles back** up to units. -/
theorem gen_backs : ∀ (j : ℕ), j ≤ w → ∀ {t s t' s' : ℤ} {n m n' m' : ℕ} (g : DottedTLGen),
    g ≠ .cap → ∀ (a a' b : ℕ) (hn : a + g.dom + b = n) (hm : a + g.cod + b = m)
    (hd : g.degree = t - s) (ht : t' - t = j) (hs : s' - s = j) (hn₁ : n + j = n')
    (hm₁ : m + j = m') (_ : a' = a + j) (hn' : a' + g.dom + b = n') (hm' : a' + g.cod + b = m')
    (hd' : g.degree = t' - s'),
    ∃ c : kˣ, L.gen 0 g a' b hn' hm' hd' ≫ L.backs j hs hm₁ =
      (c : k) • (L.backs j ht hn₁ ≫ L.gen j g a b hn hm hd)
  | 0, _, t, s, t', s', n, m, n', m', g, _, a, a', b, _, _, _, ht, hs, hn₁, hm₁, ha, _, _, _ => by
    obtain rfl : t' = t := by omega
    obtain rfl : s' = s := by omega
    obtain rfl : n' = n := by omega
    obtain rfl : m' = m := by omega
    obtain rfl : a' = a := by omega
    exact ⟨1, by simp [backs]⟩
  | j + 1, hj, t, s, t', s', n, m, n', m', g, hg, a, a', b, hn, hm, hd, ht, hs, hn₁, hm₁, ha, hn',
      hm', hd' => by
    obtain ⟨c, hc⟩ := L.gen_back j (by omega) g hg a b hn hm hd (add_sub_cancel_left t 1)
      (add_sub_cancel_left s 1) (n' := n + 1) (m' := m + 1) rfl rfl (by omega) (by omega)
      (by omega)
    obtain ⟨c', eq⟩ := gen_backs j (by omega) g hg (a + 1) a' b (n := n + 1) (m := m + 1)
      (t := t + 1) (s := s + 1) (t' := t') (s' := s') (n' := n') (m' := m') (by omega) (by omega)
      (by omega) (by push_cast at ht; omega) (by push_cast at hs; omega) (by omega) (by omega)
      (by omega) hn' hm' hd'
    refine ⟨c' * c, ?_⟩
    simp only [backs]
    rw [← Category.assoc, eq, Linear.smul_comp, Category.assoc, hc, Linear.comp_smul, smul_smul,
      Units.val_mul, Category.assoc]

/-- The dot on the band passes all the saddles back up to a scalar. -/
theorem bandDot_backs : ∀ (j : ℕ), j ≤ w → ∀ p < w, ∀ {t s t' s' : ℤ} {n m : ℕ} (ht : t - t' = j)
    (hs : s - s' = j) (hn : n + j = m) (hd : DottedTLGen.dot.degree = t - s)
    (hd' : DottedTLGen.dot.degree = t' - s'),
    ∃ e : k, L.backs j ht hn ≫ L.bandDot j p hd' = e • (L.bandDot 0 p hd ≫ L.backs j hs hn)
  | 0, _, p, _, t, s, t', s', n, m, ht, hs, hn, hd, _ => by
    obtain rfl : t' = t := by omega
    obtain rfl : s' = s := by omega
    obtain rfl : m = n := by omega
    exact ⟨1, by simp [backs]⟩
  | j + 1, hj, p, hp, t, s, t', s', n, m, ht, hs, hn, hd, hd' => by
    obtain ⟨e, he⟩ := L.bandDot_back j (by omega) p hp (t' := t') (s' := s') (t := t' + 1)
      (s := s' + 1) (add_sub_cancel_left t' 1) (add_sub_cancel_left s' 1) (n := n) rfl
      (by omega) hd'
    obtain ⟨e', eq⟩ := bandDot_backs j (by omega) p hp (t := t) (s := s)
      (t' := t' + 1) (s' := s' + 1)
      (by push_cast at ht; omega) (by push_cast at hs; omega) (n := n + 1) (m := m) (by omega) hd
      (by omega)
    refine ⟨e * e', ?_⟩
    simp only [backs]
    rw [Category.assoc, he, Linear.comp_smul, ← Category.assoc, eq, Linear.smul_comp, smul_smul,
      Category.assoc]

/-- A map between powers at the bottom level. -/
def low {n m : ℕ} {t s : ℤ} (f : obj k t n ⟶ obj k s m) : L.X 0 t n ⟶ L.X 0 s m :=
  (L.bot t n).hom ≫ F'.map (flipMap L.mirror f) ≫ (L.bot s m).inv

/-- A map between powers at the top level. -/
def high {n m : ℕ} {t s : ℤ} (f : obj k t n ⟶ obj k s m) : L.X w t n ⟶ L.X w s m :=
  (L.top t n).hom ≫ F.map (flipMap L.mirror f) ≫ (L.top s m).inv

/-- Composites at the bottom level. -/
theorem low_comp {n m p : ℕ} {t s u : ℤ} (f : obj k t n ⟶ obj k s m) (g : obj k s m ⟶ obj k u p) :
    L.low (f ≫ g) = L.low f ≫ L.low g := by
  simp only [low, Category.assoc, Iso.inv_hom_id_assoc]
  rw [flipMap_comp L.mirror f g, F'.map_comp, Category.assoc]

/-- Composites at the top level. -/
theorem high_comp {n m p : ℕ} {t s u : ℤ} (f : obj k t n ⟶ obj k s m) (g : obj k s m ⟶ obj k u p) :
    L.high (f ≫ g) = L.high f ≫ L.high g := by
  simp only [high, Category.assoc, Iso.inv_hom_id_assoc]
  rw [flipMap_comp L.mirror f g, F.map_comp, Category.assoc]

/-- The identities at the bottom level. -/
theorem low_id (t : ℤ) (n : ℕ) : L.low (𝟙 (obj k t n)) = 𝟙 _ := by
  rw [low, flipMap_id L.mirror t n, F'.map_id, Category.id_comp, Iso.hom_inv_id]

/-- The identities at the top level. -/
theorem high_id (t : ℤ) (n : ℕ) : L.high (𝟙 (obj k t n)) = 𝟙 _ := by
  rw [high, flipMap_id L.mirror t n, F.map_id, Category.id_comp, Iso.hom_inv_id]

/-- The sum of the numbers of strands at the two sides, read from either side. -/
theorem places_add (g : DottedTLGen) {a b n : ℕ} (mirror : Bool) (h : a + g.dom + b = n) :
    (bif mirror then b else a) + g.dom + (bif mirror then a else b) = n := by
  cases mirror <;> simp only [cond_true, cond_false] <;> omega

/-- The same above a generator. -/
theorem places_add' (g : DottedTLGen) {a b n : ℕ} (mirror : Bool) (h : a + g.cod + b = n) :
    (bif mirror then b else a) + g.cod + (bif mirror then a else b) = n := by
  cases mirror <;> simp only [cond_true, cond_false] <;> omega

/-- The generators at the bottom level, up to units. -/
theorem exists_low_gen {n m : ℕ} {t s : ℤ} (g : DottedTLGen) (a b : ℕ) (hn : a + g.dom + b = n)
    (hm : a + g.cod + b = m) (hd : g.degree = t - s) :
    ∃ c : kˣ, L.low (ShiftedDottedTL.gen g a b hn hm hd) = (c : k) • L.gen 0 g a b hn hm hd := by
  obtain ⟨c, hc⟩ := L.gen_bot g rfl rfl hn hm hd (places_add g L.mirror hn)
    (places_add' g L.mirror hm)
  refine ⟨c⁻¹, ?_⟩
  rw [low, flipMap_gen L.mirror g rfl rfl hn hm hd (places_add g L.mirror hn)
      (places_add' g L.mirror hm), Units.val_inv_eq_inv_val, ← Category.assoc, Iso.comp_inv_eq,
    Linear.smul_comp, hc, smul_smul, inv_mul_cancel₀ c.ne_zero, one_smul]

/-- The generators at the top level, up to units. -/
theorem exists_high_gen {n m : ℕ} {t s : ℤ} (g : DottedTLGen) (a b : ℕ) (hn : a + g.dom + b = n)
    (hm : a + g.cod + b = m) (hd : g.degree = t - s) :
    ∃ c : kˣ, L.high (ShiftedDottedTL.gen g a b hn hm hd) = (c : k) • L.gen w g a b hn hm hd := by
  obtain ⟨c, hc⟩ := L.gen_top g rfl rfl hn hm hd (places_add g L.mirror hn)
    (places_add' g L.mirror hm)
  refine ⟨c⁻¹, ?_⟩
  rw [high, flipMap_gen L.mirror g rfl rfl hn hm hd (places_add g L.mirror hn)
      (places_add' g L.mirror hm), Units.val_inv_eq_inv_val, ← Category.assoc, Iso.comp_inv_eq,
    Linear.smul_comp, hc, smul_smul, inv_mul_cancel₀ c.ne_zero, one_smul]

end BandLevels

variable [CharZero k]

/-- Before compatible maps a cup dotted at either end is a step. -/
theorem IsStepCocone.cup_dot_either {F : ShiftedDottedTL k ⥤ E} [F.Additive]
    [F.Linear k] {Z : E} {h : ∀ n, F.obj (strandPower k n) ⟶ Z} (hh : IsStepCocone F h)
    {n m a b a₁ b₁ : ℕ} {t s : ℤ} (hn : a + DottedTLGen.cup.dom + b = n)
    (hm : a + DottedTLGen.cup.cod + b = m) (hd : a₁ + DottedTLGen.dot.dom + b₁ = m)
    (hd' : a₁ + DottedTLGen.dot.cod + b₁ = m) (ht : t = -(n : ℤ)) (hs : s = -(m : ℤ))
    (h₁ : DottedTLGen.dot.degree = t - s) (ha : a₁ = a ∨ a₁ = a + 1)
    (e₁ : obj k t n = strandPower k n) (e₂ : strandPower k m = obj k s m) :
    F.map (gen (t := t) (s := t) .cup a b hn hm (sub_self t).symm ≫ gen .dot a₁ b₁ hd hd' h₁) ≫
        eqToHom (congrArg F.obj e₂.symm) ≫ h m =
      eqToHom (congrArg F.obj e₁) ≫ h n := by
  subst ht hs
  have e : a + 2 + b = m := by simpa [DottedTLGen.cod] using hm
  have e' : a + b = n := by simpa [DottedTLGen.dom] using hn
  obtain rfl : m = n + 2 := by omega
  simp only [eqToHom_refl, Category.id_comp]
  rcases ha with rfl | rfl
  · have hb : b₁ = b + 1 := by simp [DottedTLGen.dom] at hd; omega
    have slide : gen (k := k) (t := -(n : ℤ)) (s := -(n : ℤ)) .cup a₁ b hn hm (sub_self _).symm ≫
        gen .dot a₁ b₁ hd hd' h₁ = gen .cup a₁ b hn hm (sub_self _).symm ≫
          gen .dot (a₁ + 1) b (by simp [DottedTLGen.dom]; omega)
            (by simp [DottedTLGen.cod]; omega) h₁ :=
      Subtype.ext (DottedTL.dot_slide_cup rfl hb rfl rfl hd hd'
        (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega) hn hm)
    rw [slide]
    exact hh.cup_dot_comp hn hm _ _
  · obtain rfl : b₁ = b := by simp [DottedTLGen.dom] at hd; omega
    exact hh.cup_dot_comp hn hm _ _

namespace BandLevels

variable {F F' : ShiftedDottedTL k ⥤ E} {w : ℕ} (L : BandLevels k E F F' w)

/-- Compatible maps kill the cups at the bottom level. -/
theorem gen_bot_cup [F'.Additive] {Z : E}
    {h : ∀ n, F'.obj (strandPower k n) ⟶ Z} (hh : IsStepCocone F' h) {l m a b : ℕ}
    (hl : a + DottedTLGen.cup.dom + b = l) (hm : a + DottedTLGen.cup.cod + b = m) :
    L.gen 0 .cup a b hl hm (degree_cup (-(m : ℤ))) ≫ (L.bot _ m).hom ≫ h m = 0 := by
  have hl' := places_add _ L.mirror hl
  have hm' := places_add' _ L.mirror hm
  obtain ⟨c, hc⟩ := L.gen_bot .cup rfl rfl hl hm (degree_cup (-(m : ℤ))) hl' hm'
  rw [reassoc_of% hc]
  simp only [Linear.smul_comp, Category.assoc, hh.cup_comp hl' hm', comp_zero, smul_zero]

/-- Compatible maps take dotted cups at the bottom level to steps up to units. -/
theorem exists_gen_bot_cup_dot [F'.Additive] [F'.Linear k] {n m a b a₁ b₁ : ℕ}
    (hn : a + DottedTLGen.cup.dom + b = n) (hm : a + DottedTLGen.cup.cod + b = m)
    (hd : a₁ + DottedTLGen.dot.dom + b₁ = m) (hd' : a₁ + DottedTLGen.dot.cod + b₁ = m)
    (ha : a₁ = a ∨ a₁ = a + 1) (h₁ : DottedTLGen.dot.degree = -(n : ℤ) - -(m : ℤ)) :
    ∃ c : kˣ, ∀ {Z : E} {h : ∀ n, F'.obj (strandPower k n) ⟶ Z}, IsStepCocone F' h →
      L.gen 0 .cup a b hn hm (degree_cup (-(n : ℤ))) ≫ L.gen 0 .dot a₁ b₁ hd hd' h₁ ≫
        (L.bot _ m).hom ≫ h m = (c : k) • ((L.bot _ n).hom ≫ h n) := by
  have hn₀ := places_add _ L.mirror hn
  have hm₀ := places_add' _ L.mirror hm
  have hd₀ := places_add _ L.mirror hd
  have hd₀' := places_add' _ L.mirror hd'
  obtain ⟨c, hc⟩ := L.gen_bot .cup rfl rfl hn hm (degree_cup (-(n : ℤ))) hn₀ hm₀
  obtain ⟨c', hc'⟩ := L.gen_bot .dot rfl rfl hd hd' h₁ hd₀ hd₀'
  refine ⟨c * c', fun {Z h} hh => ?_⟩
  have eh := hh.cup_dot_either hn₀ hm₀ hd₀ hd₀' rfl rfl h₁ (by
    simp only [DottedTLGen.dom, DottedTLGen.cod] at hm hd
    cases L.mirror <;> simp only [cond_true, cond_false] <;> omega) rfl rfl
  simp only [F'.map_comp, eqToHom_refl, Category.assoc, Category.id_comp] at eh
  simp only [reassoc_of% hc', Linear.smul_comp, Linear.comp_smul, Category.assoc,
    reassoc_of% hc, smul_smul, eh, Units.val_mul, mul_comm (c : k)]

/-- A cup at the band is killed by the saddles back and out. -/
theorem cup_backs_downs [F'.Additive] {Z : E}
    {h : ∀ n, F'.obj (strandPower k n) ⟶ Z} (hh : IsStepCocone F' h) {j : ℕ} (hj : j ≤ w)
    {l M p b : ℕ} {t s : ℤ} (hl : j + DottedTLGen.cup.dom + b = l)
    (hM : j + DottedTLGen.cup.cod + b = M) (hp : p + j = M) (ht : t - s = j)
    (hs : s - -(M : ℤ) = j) :
    L.gen 0 .cup j b hl hM (degree_cup t) ≫ L.backs j ht hp ≫ L.downs j hs hp ≫
      (L.bot _ M).hom ≫ h M = 0 := by
  have d₁ : j + 0 + b = l := hl
  have d₂ : j + 2 + b = M := hM
  obtain ⟨c, hc⟩ := L.gen_backs j hj (t' := t) (s' := t) (t := s) (s := s) (n' := l)
    (m' := M) .cup (by simp) 0 j b (n := b) (m := p) (by simp only [DottedTLGen.dom]; omega)
    (by simp only [DottedTLGen.cod]; omega) (degree_cup _) ht ht (by omega) hp (by omega) hl hM
    (degree_cup _)
  obtain ⟨c', hc'⟩ := L.gen_downs j hj (t := s) (s := s) (t' := -(M : ℤ))
    (s' := -(M : ℤ)) (n' := l) (m' := M) .cup 0 j b (n := b) (m := p)
    (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
    (degree_cup _) hs hs (by omega) hp (by omega) hl hM (degree_cup _)
  simp only [reassoc_of% hc, Linear.smul_comp, Category.assoc]
  simp only [reassoc_of% hc', Linear.smul_comp, Category.assoc, L.gen_bot_cup hh, comp_zero,
    smul_zero]

/-- **A nest of cups, the saddles back and the saddles out are a unit** at the bottom level. -/
theorem exists_nest_backs_downs [F'.Additive] [F'.Linear k] : ∀ (j : ℕ), j ≤ w →
    ∀ (n p M : ℕ) (hp : n + j = p) (hM : n + 2 * j = M),
    ∃ c : kˣ, ∀ {Z : E} {h : ∀ n, F'.obj (strandPower k n) ⟶ Z}, IsStepCocone F' h →
      L.low (cupNest (-(n : ℤ)) 0 n j (Nat.zero_add n) hM) ≫
          L.backs j (s := -(p : ℤ)) (n := p) (by omega) (by omega) ≫
          L.downs j (s := -(M : ℤ)) (m := M) (by omega) (by omega) ≫ (L.bot _ M).hom ≫ h M =
        (c : k) • ((L.bot _ n).hom ≫ h n)
  | 0, _, n, p, M, hp, hM => by
    obtain rfl : p = n := by omega
    obtain rfl : M = p := by omega
    exact ⟨1, fun _ => by simp [cupNest, backs, downs]; rw [L.low_id, Category.id_comp]⟩
  | j + 1, hj, n, p, M, hp, hM => by
    obtain rfl : p = n + j + 1 := by omega
    obtain rfl : M = n + 2 * j + 2 := by omega
    obtain ⟨c, e, he⟩ := L.back_down j (by omega) (t := -((n + j : ℕ) : ℤ))
      (t₁ := -((n + j + 1 : ℕ) : ℤ)) (t₂ := -((n + j : ℕ) : ℤ) - 2) (by omega) (by omega)
      (n := n + j + 1) (m := n + j + 2) rfl (by simp only [DottedTLGen.dom]; omega)
      (by simp only [DottedTLGen.cod]; omega) (by simp only [DottedTLGen.degree]; omega)
    obtain ⟨e', he'⟩ := L.bandDot_backs j (by omega) j (by omega) (t := -(n : ℤ))
      (s := -(n : ℤ) - 2) (t' := -((n + j : ℕ) : ℤ)) (s' := -((n + j : ℕ) : ℤ) - 2)
      (by omega) (by omega)
      (n := n + j + 2) (m := n + 2 * j + 2) (by omega)
      (by simp only [DottedTLGen.degree]; omega) (by simp only [DottedTLGen.degree]; omega)
    obtain ⟨u₁, hu₁⟩ := L.gen_downs j (by omega) (t := -((n + j : ℕ) : ℤ))
      (s := -((n + j : ℕ) : ℤ) - 2)
      (t' := -((n + 2 * j : ℕ) : ℤ)) (s' := -((n + 2 * j + 2 : ℕ) : ℤ)) (n' := n + 2 * j + 2)
      (m' := n + 2 * j + 2) .dot 0 j (n + j + 1) (n := n + j + 2) (m := n + j + 2)
      (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
      (by simp only [DottedTLGen.degree]; omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
      (by simp only [DottedTLGen.degree]; omega)
    obtain ⟨u₂, hu₂⟩ := L.gen_downs j (by omega) (t := -((n + j : ℕ) : ℤ)) (s := -((n + j : ℕ) : ℤ))
      (t' := -((n + 2 * j : ℕ) : ℤ)) (s' := -((n + 2 * j : ℕ) : ℤ)) (n' := n + 2 * j)
      (m' := n + 2 * j + 2) .cup 0 j (n + j) (n := n + j) (m := n + j + 2)
      (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
      (degree_cup _) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
      (degree_cup _)
    obtain ⟨u₃, hu₃⟩ := L.gen_backs j (by omega) (t' := -(n : ℤ)) (s' := -(n : ℤ))
      (t := -((n + j : ℕ) : ℤ)) (s := -((n + j : ℕ) : ℤ)) (n' := n + 2 * j) (m' := n + 2 * j + 2)
      .cup
      (by simp) 0 j (n + j) (n := n + j) (m := n + j + 2)
      (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
      (degree_cup _) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
      (degree_cup _)
    obtain ⟨cN, hN⟩ := exists_nest_backs_downs j (by omega) n (n + j) (n + 2 * j) rfl rfl
    obtain ⟨e'', he''⟩ := L.bandDot_cup 0 (Or.inl rfl) j (by omega)
      (t := -(n : ℤ)) (s := -(n : ℤ) - 2)
      (n := n + 2 * j) (m := n + 2 * j + 2) (a := j) (b := n + j)
      (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
      (by simp only [DottedTLGen.degree]; omega)
    obtain ⟨v, hv⟩ := L.exists_low_gen .cup (0 + j) (n + j) (n := n + 2 * j) (m := n + 2 * j + 2)
      (t := -(n : ℤ)) (s := -(n : ℤ)) (by simp only [DottedTLGen.dom]; omega)
      (by simp only [DottedTLGen.cod]; omega) (degree_cup _)
    obtain ⟨v', hv'⟩ := L.exists_gen_bot_cup_dot (n := n + 2 * j) (m := n + 2 * j + 2) (a := j)
      (b := n + j) (a₁ := j) (b₁ := n + j + 1) (by simp only [DottedTLGen.dom]; omega)
      (by simp only [DottedTLGen.cod]; omega) (by simp only [DottedTLGen.dom]; omega)
      (by simp only [DottedTLGen.cod]; omega) (Or.inl rfl)
      (by simp only [DottedTLGen.degree]; omega)
    refine ⟨v * c * u₁ * u₂ * u₃ * v' * cN, fun {Z h} hh => ?_⟩
    rw [cupNest_succ (-(n : ℤ)) j 0 n _ _ (M := n + 2 * j) rfl, L.low_comp, hv,
      L.backs_succ j _ _ (t₁ := -((n + j : ℕ) : ℤ)) (n₁ := n + j + 2) (by omega) (by omega),
      L.downs_succ j _ _ (t₁ := -((n + j : ℕ) : ℤ) - 2) (n₁ := n + j + 2) (by omega) (by omega)]
    simp only [Category.assoc]
    rw [reassoc_of% he]
    simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul,
      Nat.zero_add]
    simp only [reassoc_of% hu₁, reassoc_of% he', Linear.smul_comp, Linear.comp_smul,
      Category.assoc, reassoc_of% he'']
    simp only [reassoc_of% hu₃, Linear.smul_comp, Linear.comp_smul, Category.assoc]
    simp only [reassoc_of% hu₂, Linear.smul_comp, Linear.comp_smul, Category.assoc,
      L.cup_backs_downs hh (Nat.le_of_succ_le hj), comp_zero, smul_zero, add_zero]
    rw [hv' hh]
    simp only [Linear.comp_smul, smul_smul, hN hh]
    congr 1
    push_cast
    ring

/-- Compatible maps kill the cups at the top level. -/
theorem gen_top_cup [F.Additive] {Z : E}
    {h : ∀ n, F.obj (strandPower k n) ⟶ Z} (hh : IsStepCocone F h) {l m a b : ℕ}
    (hl : a + DottedTLGen.cup.dom + b = l) (hm : a + DottedTLGen.cup.cod + b = m) :
    L.gen w .cup a b hl hm (degree_cup (-(m : ℤ))) ≫ (L.top _ m).hom ≫ h m = 0 := by
  have hl' := places_add _ L.mirror hl
  have hm' := places_add' _ L.mirror hm
  obtain ⟨c, hc⟩ := L.gen_top .cup rfl rfl hl hm (degree_cup (-(m : ℤ))) hl' hm'
  rw [reassoc_of% hc]
  simp only [Linear.smul_comp, Category.assoc, hh.cup_comp hl' hm', comp_zero, smul_zero]

/-- Compatible maps take dotted cups at the top level to steps up to units. -/
theorem exists_gen_top_cup_dot [F.Additive] [F.Linear k] {n m a b a₁ b₁ : ℕ}
    (hn : a + DottedTLGen.cup.dom + b = n) (hm : a + DottedTLGen.cup.cod + b = m)
    (hd : a₁ + DottedTLGen.dot.dom + b₁ = m) (hd' : a₁ + DottedTLGen.dot.cod + b₁ = m)
    (ha : a₁ = a ∨ a₁ = a + 1) (h₁ : DottedTLGen.dot.degree = -(n : ℤ) - -(m : ℤ)) :
    ∃ c : kˣ, ∀ {Z : E} {h : ∀ n, F.obj (strandPower k n) ⟶ Z}, IsStepCocone F h →
      L.gen w .cup a b hn hm (degree_cup (-(n : ℤ))) ≫ L.gen w .dot a₁ b₁ hd hd' h₁ ≫
        (L.top _ m).hom ≫ h m = (c : k) • ((L.top _ n).hom ≫ h n) := by
  have hn₀ := places_add _ L.mirror hn
  have hm₀ := places_add' _ L.mirror hm
  have hd₀ := places_add _ L.mirror hd
  have hd₀' := places_add' _ L.mirror hd'
  obtain ⟨c, hc⟩ := L.gen_top .cup rfl rfl hn hm (degree_cup (-(n : ℤ))) hn₀ hm₀
  obtain ⟨c', hc'⟩ := L.gen_top .dot rfl rfl hd hd' h₁ hd₀ hd₀'
  refine ⟨c * c', fun {Z h} hh => ?_⟩
  have eh := hh.cup_dot_either hn₀ hm₀ hd₀ hd₀' rfl rfl h₁ (by
    simp only [DottedTLGen.dom, DottedTLGen.cod] at hm hd
    cases L.mirror <;> simp only [cond_true, cond_false] <;> omega) rfl rfl
  simp only [F.map_comp, eqToHom_refl, Category.assoc, Category.id_comp] at eh
  simp only [reassoc_of% hc', Linear.smul_comp, Linear.comp_smul, Category.assoc,
    reassoc_of% hc, smul_smul, eh, Units.val_mul, mul_comm (c : k)]

omit [CharZero k] in
/-- Generators on the right of a nest of cups at the bottom level pass it up to units. -/
theorem exists_gen_low_nest {j n m N M a a' c : ℕ} {t s : ℤ} (g : DottedTLGen)
    (hn : a + g.dom + c = n) (hm : a + g.cod + c = m) (hd : g.degree = t - s)
    (hM : m + 2 * j = M) (hN : n + 2 * j = N) (ha : a' = a + 2 * j)
    (h₁ : a' + g.dom + c = N) (h₂ : a' + g.cod + c = M) :
    ∃ e : kˣ, L.gen 0 g a c hn hm hd ≫ L.low (cupNest s 0 m j (Nat.zero_add m) hM) =
      (e : k) • (L.low (cupNest t 0 n j (Nat.zero_add n) hN) ≫ L.gen 0 g a' c h₁ h₂ hd) := by
  obtain ⟨x, hx⟩ := L.exists_low_gen g a c hn hm hd
  obtain ⟨y, hy⟩ := L.exists_low_gen g a' c h₁ h₂ hd
  refine ⟨x⁻¹ * y, ?_⟩
  rw [← (inv_smul_eq_iff₀ x.ne_zero).2 hx, Linear.smul_comp, ← L.low_comp,
    gen_cupNest j 0 g hn hm hd (Nat.zero_add m) hM (Nat.zero_add n) hN ha h₁ h₂ (Nat.zero_le a),
    L.low_comp, hy, Linear.comp_smul, smul_smul, Units.val_mul, Units.val_inv_eq_inv_val]

/-- Sums of a dot beside the band and a dot on it, the dots going down from `lo + d - 1` to
`lo`. -/
inductive IsDotSums (j lo : ℕ) : ℕ → ∀ {t s : ℤ} {n : ℕ}, (L.X j t n ⟶ L.X j s n) → Prop
  /-- No sum. -/
  | refl {t : ℤ} {n : ℕ} : IsDotSums j lo 0 (𝟙 (L.X j t n))
  /-- One more sum. -/
  | cons {d a b n : ℕ} {t u s : ℤ} (ha : a = lo + d) (h₁ : a + DottedTLGen.dot.dom + b = n)
      (h₂ : a + DottedTLGen.dot.cod + b = n) (hd : DottedTLGen.dot.degree = t - u) (c : kˣ) (e : k)
      {p : ℕ} (hp : p < w) {f : L.X j u n ⟶ L.X j s n} (hf : IsDotSums j lo d f) :
      IsDotSums j lo (d + 1) (((c : k) • L.gen j .dot a b h₁ h₂ hd + e • L.bandDot j p hd) ≫ f)

omit [CharZero k] in
variable {L} in
/-- A sum at the lower end lengthens. -/
theorem IsDotSums.comp_sum {j lo lo' d n : ℕ} {t s : ℤ} {f : L.X j t n ⟶ L.X j s n}
    (hf : L.IsDotSums j lo' d f) (hlo : lo' = lo + 1) {u : ℤ} {b : ℕ}
    (h₁ : lo + DottedTLGen.dot.dom + b = n) (h₂ : lo + DottedTLGen.dot.cod + b = n)
    (hd : DottedTLGen.dot.degree = s - u) (c : kˣ) (e : k) {p : ℕ} (hp : p < w) :
    L.IsDotSums j lo (d + 1)
      (f ≫ ((c : k) • L.gen j .dot lo b h₁ h₂ hd + e • L.bandDot j p hd)) := by
  induction hf with
  | refl =>
    simpa using IsDotSums.cons (L := L) (j := j) (lo := lo) (d := 0) (by omega) h₁ h₂ hd c e hp
      .refl
  | @cons d a b' n t v s ha k₁ k₂ hd' c' e' p' hp' f _ ih =>
    rw [Category.assoc]
    exact .cons (by omega) k₁ k₂ hd' c' e' hp' (ih h₁ h₂ hd)

omit [CharZero k] in
variable {L} in
/-- Sums move out through a saddle and a cap at the band. -/
theorem IsDotSums.exists_down_cap {j lo d l : ℕ} (hj : j < w) {t s : ℤ}
    {f : L.X j t l ⟶ L.X j s l} (hf : L.IsDotSums j lo d f) :
    ∀ {t' s' : ℤ} {n m : ℕ} (ht : t' - t = 1) (hs : s' - s = 1) (hn : n + 1 = m)
      (hc₁ : 0 + DottedTLGen.cap.dom + l = m) (hc₂ : 0 + DottedTLGen.cap.cod + l = l),
    ∃ f' : L.X (j + 1) t' n ⟶ L.X (j + 1) s' n, L.IsDotSums (j + 1) (lo + 1) d f' ∧
      L.down j ht hn ≫ L.gen j .cap 0 l hc₁ hc₂ (degree_cap t) ≫ f =
        f' ≫ L.down j hs hn ≫ L.gen j .cap 0 l hc₁ hc₂ (degree_cap s) := by
  induction hf with
  | refl =>
    intro t' s' n m ht hs hn hc₁ hc₂
    obtain rfl : s' = t' := by omega
    exact ⟨𝟙 _, .refl, by simp⟩
  | @cons d a b l t u s ha h₁ h₂ hd c e p hp f _ ih =>
    intro t' s' n m ht hs hn hc₁ hc₂
    have d₁ := hc₁
    have d₂ := h₁
    simp only [DottedTLGen.dom] at d₁ d₂
    obtain ⟨f', hf', ef⟩ := ih (t' := u + 1) (add_sub_cancel_left u 1) hs hn hc₁ hc₂
    obtain ⟨c₁, hc₁'⟩ := L.cap_dot j hj hc₁ hc₂ h₁ h₂ (n := m)
      (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega) hd
    obtain ⟨c₂, hc₂'⟩ := L.gen_down j hj .dot (a + 1) b (n := n) (m := n) (t := t') (s := u + 1)
      (t' := t) (s' := u) (n' := m) (m' := m) (by simp only [DottedTLGen.dom]; omega)
      (by simp only [DottedTLGen.cod]; omega) (by omega) ht (add_sub_cancel_left u 1) hn hn
      (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega) hd
    obtain ⟨e₁, he₁⟩ := L.bandDot_cap j hj p hp hc₁ hc₂ (t := t) (s := u) hd
    obtain ⟨e₂, he₂⟩ := L.bandDot_down j hj p hp (t := t') (s := u + 1) ht
      (add_sub_cancel_left u 1) hn
      (by omega) hd
    have hd₂ := (inv_smul_eq_iff₀ (Units.ne_zero c₂)).2 hc₂'
    refine ⟨_, .cons (a := a + 1) (b := b) (by omega) (by simp only [DottedTLGen.dom]; omega)
      (by simp only [DottedTLGen.cod]; omega) (by omega) (c * c₁ * c₂⁻¹) (e * e₁ * e₂) hp hf', ?_⟩
    simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul,
      Category.assoc, reassoc_of% hc₁', reassoc_of% he₁, reassoc_of% he₂, reassoc_of% hd₂.symm,
      ← ef, smul_smul, Units.val_mul, Units.val_inv_eq_inv_val]

omit [CharZero k] in
/-- **The saddles out, the caps and cups of the band and the saddles back are sums of dots.** -/
theorem exists_isDotSums : ∀ (j : ℕ), j ≤ w → ∀ {t u s : ℤ} {n m l : ℕ} (ht : t - u = j)
    (hu : u - s = j) (hn : n + j = m) (hl : 2 * j + l = m),
    ∃ (c : kˣ) (f : L.X j t n ⟶ L.X j s n), L.IsDotSums j 0 j f ∧
      L.downs j ht hn ≫ L.low (capNest u j hl) ≫
        L.low (cupNest u 0 l j (Nat.zero_add l) (show l + 2 * j = m by omega)) ≫
          L.backs j hu hn = (c : k) • f
  | 0, _, t, u, s, n, m, l, ht, hu, hn, hl => by
    obtain rfl : u = t := by omega
    obtain rfl : s = u := by omega
    obtain rfl : m = n := by omega
    obtain rfl : l = m := by omega
    exact ⟨1, 𝟙 _, .refl, by simp [downs, backs, capNest, cupNest]; rw [L.low_id, Category.id_comp]⟩
  | j + 1, hj, t, u, s, n, m, l, ht, hu, hn, hl => by
    obtain rfl : n = j + 1 + l := by omega
    obtain rfl : m = 2 * j + l + 2 := by omega
    obtain ⟨c₁, hc₁⟩ := L.gen_downs j (by omega) (t := t - 1) (s := t - 1) (t' := u) (s' := u)
      (n' := 2 * j + l + 2) (m' := 2 * j + l) .cap 0 j (j + l) (n := j + l + 2) (m := j + l)
      (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
      (degree_cap _) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
      (degree_cap _)
    obtain ⟨c₂, hc₂⟩ := L.gen_backs j (by omega) (t' := u) (s' := u) (t := s + 1) (s := s + 1)
      (n' := 2 * j + l) (m' := 2 * j + l + 2) .cup (by simp) 0 j (j + l) (n := j + l)
      (m := j + l + 2)
      (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
      (degree_cup _) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
      (degree_cup _)
    obtain ⟨c, f, hf, ef⟩ := exists_isDotSums j (by omega) (t := t - 1) (u := u) (s := s + 1)
      (n := j + l) (m := 2 * j + l) (by omega) (by omega) (by omega) rfl
    obtain ⟨f', hf', ef'⟩ := hf.exists_down_cap hj (t' := t) (s' := s + 2)
      (n := j + 1 + l) (m := j + l + 2) (sub_sub_cancel t 1) (by omega) (by omega)
      (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
    obtain ⟨c', e', he'⟩ := L.cap_cup j (by omega) (t := s + 2) (t₁ := s + 1) (t₂ := s)
      (by omega) (by omega) (n := j + 1 + l) (m := j + l + 2) (l := j + l) (by omega)
      (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
      (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
      (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
      (by simp only [DottedTLGen.degree]; omega)
    obtain ⟨x, hx⟩ := L.exists_low_gen .cap j (j + l) (n := 2 * j + l + 2) (m := 2 * j + l)
      (t := u) (s := u) (by simp only [DottedTLGen.dom]; omega)
      (by simp only [DottedTLGen.cod]; omega) (degree_cap _)
    obtain ⟨y, hy⟩ := L.exists_low_gen .cup j (j + l) (n := 2 * j + l) (m := 2 * j + l + 2)
      (t := u) (s := u) (by simp only [DottedTLGen.dom]; omega)
      (by simp only [DottedTLGen.cod]; omega) (degree_cup _)
    refine ⟨x * y * c₁⁻¹ * c₂ * c, _, hf'.comp_sum (lo := 0) (b := j + l) rfl
      (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
      (by simp only [DottedTLGen.degree]; omega) c' e' (show j < w by omega), ?_⟩
    rw [L.downs_succ j _ _ (t₁ := t - 1) (n₁ := j + l + 2) (by omega) (by omega), capNest,
      cupNest_succ u j 0 l _ _ (M := 2 * j + l) (by omega),
      L.backs_succ j _ _ (t₁ := s + 1) (n₁ := j + l + 2) (by omega) (by omega)]
    have hd := (inv_smul_eq_iff₀ (Units.ne_zero c₁)).2 hc₁
    simp only [L.low_comp, Nat.zero_add, Nat.add_comm l j, Category.assoc, hx, hy,
      Linear.smul_comp, Linear.comp_smul, reassoc_of% hd.symm,
      reassoc_of% hc₂, reassoc_of% ef, reassoc_of% ef', he',
      smul_smul, Units.val_mul, Units.val_inv_eq_inv_val]
    congr 1
    ring

omit [CharZero k] in
/-- The dot on the band passes dots and cups at the top level up to a scalar. -/
theorem exists_bandDot_gen {g : DottedTLGen} (hg : g ≠ .cap) {p : ℕ} (hp : p < w)
    {t u u' s : ℤ} {n m a b : ℕ}
    (hn : a + g.dom + b = n) (hm : a + g.cod + b = m) (h₁ : g.degree = t - u)
    (h₂ : DottedTLGen.dot.degree = u - s) (h₃ : DottedTLGen.dot.degree = t - u')
    (h₄ : g.degree = u' - s) :
    ∃ e : k, L.gen w g a b hn hm h₁ ≫ L.bandDot w p h₂ =
      e • (L.bandDot w p h₃ ≫ L.gen w g a b hn hm h₄) := by
  match g, hg with
  | .dot, _ =>
    simp only [DottedTLGen.dom, DottedTLGen.cod] at hn hm
    obtain rfl : m = n := by omega
    exact L.bandDot_dot p hp _ _ h₁ h₂ h₃ h₄
  | .cup, _ =>
    obtain rfl : u = t := by simp only [DottedTLGen.degree] at h₁; omega
    obtain rfl : s = u' := by simp only [DottedTLGen.degree] at h₄; omega
    exact L.bandDot_cup w (Or.inr rfl) p hp hn hm h₂
  | .cap, hg => exact absurd rfl hg

omit [CharZero k] in
/-- Equal pairs of generators are equal up to units at the top level. -/
theorem exists_gen_top_comm {n m p m' : ℕ} {t u u' s : ℤ} {g g' h h' : DottedTLGen}
    {a b a' b' c d c' d' : ℕ} {e₁ : a + g.dom + b = n} {e₂ : a + g.cod + b = m}
    {e₃ : a' + g'.dom + b' = m} {e₄ : a' + g'.cod + b' = p} {e₅ : c + h.dom + d = n}
    {e₆ : c + h.cod + d = m'} {e₇ : c' + h'.dom + d' = m'} {e₈ : c' + h'.cod + d' = p}
    {f₁ : g.degree = t - u} {f₂ : g'.degree = u - s} {f₃ : h.degree = t - u'}
    {f₄ : h'.degree = u' - s}
    (eq : ShiftedDottedTL.gen (k := k) g a b e₁ e₂ f₁ ≫
        ShiftedDottedTL.gen g' a' b' e₃ e₄ f₂ =
      ShiftedDottedTL.gen h c d e₅ e₆ f₃ ≫ ShiftedDottedTL.gen h' c' d' e₇ e₈ f₄) :
    ∃ x : kˣ, L.gen w g a b e₁ e₂ f₁ ≫ L.gen w g' a' b' e₃ e₄ f₂ =
      (x : k) • (L.gen w h c d e₅ e₆ f₃ ≫ L.gen w h' c' d' e₇ e₈ f₄) := by
  obtain ⟨c₁, h₁⟩ := L.exists_high_gen g a b e₁ e₂ f₁
  obtain ⟨c₂, h₂⟩ := L.exists_high_gen g' a' b' e₃ e₄ f₂
  obtain ⟨c₃, h₃⟩ := L.exists_high_gen h c d e₅ e₆ f₃
  obtain ⟨c₄, h₄⟩ := L.exists_high_gen h' c' d' e₇ e₈ f₄
  refine ⟨c₁⁻¹ * c₂⁻¹ * c₃ * c₄, ?_⟩
  have e := congrArg L.high eq
  rw [L.high_comp, L.high_comp, h₁, h₂, h₃, h₄] at e
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul] at e
  rw [← (inv_smul_eq_iff₀ (mul_ne_zero c₂.ne_zero c₁.ne_zero)).2 e.symm, smul_smul,
    Units.val_mul, Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val,
    Units.val_inv_eq_inv_val]
  congr 1
  rw [mul_inv]
  ring

omit [CharZero k] in
variable {L} in
/-- Dots and cups on the right of the sums at the top level pass them. -/
theorem IsDotSums.exists_gen_comp {d m : ℕ} {u s : ℤ} {f : L.X w u m ⟶ L.X w s m}
    (hf : L.IsDotSums w 0 d f) {g : DottedTLGen} (hg : g ≠ .cap) :
    ∀ {t u' : ℤ} {n a b : ℕ} (hn : a + g.dom + b = n) (hm : a + g.cod + b = m)
      (h₁ : g.degree = t - u) (h₂ : g.degree = u' - s), d ≤ a →
    ∃ f' : L.X w t n ⟶ L.X w u' n, L.IsDotSums w 0 d f' ∧
      L.gen w g a b hn hm h₁ ≫ f = f' ≫ L.gen w g a b hn hm h₂ := by
  induction hf with
  | refl =>
    intro t u' n a b hn hm h₁ h₂ _
    obtain rfl : t = u' := by omega
    exact ⟨𝟙 _, .refl, by simp⟩
  | @cons d a₁ b₁ m v u s ha k₁ k₂ hd c e p hp f _ ih =>
    intro t u' n a b hn hm h₁ h₂ hda
    have dd : a₁ + 1 + b₁ = m := k₁
    have hv : DottedTLGen.dot.degree = t - (t - 2) := by simp only [DottedTLGen.degree]; omega
    obtain ⟨f', hf', ef⟩ := ih (t := t - 2) hn hm
      (by simp only [DottedTLGen.degree] at hd; omega) h₂ (by omega)
    obtain ⟨e', he'⟩ := L.exists_bandDot_gen hg hp hn hm h₁ hd hv
      (by simp only [DottedTLGen.degree] at hd; omega)
    obtain ⟨cx, hx⟩ := L.exists_gen_top_comm (e₁ := hn) (e₂ := hm) (e₃ := k₁) (e₄ := k₂)
      (c := a₁) (d := n - (a₁ + 1)) (c' := a) (d' := b) (f₁ := h₁) (f₂ := hd) (f₃ := hv)
      (f₄ := show g.degree = t - 2 - u by simp only [DottedTLGen.degree] at hd; omega)
      (e₅ := by simp only [DottedTLGen.dom]; omega) (e₆ := by simp only [DottedTLGen.cod]; omega)
      (e₇ := hn) (e₈ := hm)
      (gen_exchange .dot g (by simp only [DottedTLGen.dom]; omega) rfl rfl).symm
    refine ⟨_, .cons (b := n - (a₁ + 1)) ha (by simp only [DottedTLGen.dom]; omega)
      (by simp only [DottedTLGen.cod]; omega) hv (c * cx) (e * e') hp hf', ?_⟩
    simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul,
      Category.assoc, reassoc_of% hx, reassoc_of% he', ← ef, smul_smul, Units.val_mul]

/-- **A nest of cups and the sums of dots are a unit** at the top level. -/
theorem exists_nest_dotSums [F.Additive] [F.Linear k] : ∀ (d : ℕ) (n N : ℕ)
    (hN : n + 2 * d = N) {f : L.X w (-(n : ℤ)) N ⟶ L.X w (-(N : ℤ)) N}, L.IsDotSums w 0 d f →
    ∃ c : kˣ, ∀ {Z : E} {h : ∀ n, F.obj (strandPower k n) ⟶ Z}, IsStepCocone F h →
      L.high (cupNest (-(n : ℤ)) 0 n d (Nat.zero_add n) hN) ≫ f ≫ (L.top _ N).hom ≫ h N =
        (c : k) • ((L.top _ n).hom ≫ h n)
  | 0, n, N, hN, f, hf => by
    obtain rfl : N = n := by omega
    cases hf
    exact ⟨1, fun _ => by simp [cupNest]; rw [L.high_id, Category.id_comp]⟩
  | d + 1, n, N, hN, f, hf => by
    obtain rfl : N = n + 2 * d + 2 := by omega
    cases hf with
    | @cons _ a b _ _ u _ ha k₁ k₂ hd c e p hp f hf =>
    obtain rfl : d = a := by omega
    have hcu : d + DottedTLGen.cup.dom + (n + d) = n + 2 * d := by
      simp only [DottedTLGen.dom]; omega
    have hcv : d + DottedTLGen.cup.cod + (n + d) = n + 2 * d + 2 := by
      simp only [DottedTLGen.cod]; omega
    have hd₀ : DottedTLGen.dot.degree =
        -((n + 2 * d : ℕ) : ℤ) - -((n + 2 * d + 2 : ℕ) : ℤ) := by
      simp only [DottedTLGen.degree]; omega
    obtain ⟨f₁, hf₁, ef₁⟩ := hf.exists_gen_comp (g := .dot) (by simp) k₁ k₂ hd hd₀ le_rfl
    obtain ⟨f₂, hf₂, ef₂⟩ := hf₁.exists_gen_comp (g := .cup) (by simp) hcu hcv (degree_cup _)
      (degree_cup _) le_rfl
    obtain ⟨f₃, hf₃, ef₃⟩ := hf.exists_gen_comp (g := .cup) (by simp) hcu hcv (degree_cup _)
      (degree_cup _) le_rfl
    obtain ⟨e', he'⟩ := L.bandDot_cup w (Or.inr rfl) p hp hcu hcv hd
    obtain ⟨c', hc'⟩ := exists_nest_dotSums d n (n + 2 * d) rfl hf₂
    obtain ⟨x, hx⟩ := L.exists_high_gen .cup d (n + d) (n := n + 2 * d) (m := n + 2 * d + 2)
      (t := -(n : ℤ)) (s := -(n : ℤ)) hcu hcv (degree_cup _)
    obtain ⟨y, hy⟩ := L.exists_gen_top_cup_dot hcu hcv k₁ k₂ (Or.inl rfl) hd₀
    refine ⟨x * c * y * c', fun {Z h} hh => ?_⟩
    rw [cupNest_succ (-(n : ℤ)) d 0 n _ _ (M := n + 2 * d) rfl]
    simp only [L.high_comp, hx, Nat.zero_add, Category.assoc, Preadditive.add_comp,
      Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul, reassoc_of% ef₁, reassoc_of% ef₂,
      reassoc_of% he', reassoc_of% ef₃, L.gen_top_cup hh, hy hh,
      comp_zero, smul_zero, add_zero, hc' hh, smul_smul, Units.val_mul]
    congr 1
    ring

omit [CharZero k] in
/-- A nest of cups at the top level moves out, shifted by the band. -/
theorem exists_nest_downs : ∀ (d : ℕ) {t u : ℤ} {n n₁ N N₁ : ℕ} (ht : t - u = w)
    (hn : n + w = n₁) (hN : n + 2 * d = N) (hN₁ : N + w = N₁),
    ∃ c : kˣ, L.high (cupNest t 0 n d (Nat.zero_add n) hN) ≫ L.downs w ht hN₁ =
      (c : k) • (L.downs w ht hn ≫
        L.low (cupNest u w n d (show w + n = n₁ by omega) (show n₁ + 2 * d = N₁ by omega)))
  | 0, t, u, n, n₁, N, N₁, ht, hn, hN, hN₁ => by
    obtain rfl : N = n := by omega
    obtain rfl : N₁ = n₁ := by omega
    exact ⟨1, by simp [cupNest]; rw [L.high_id, L.low_id, Category.id_comp, Category.comp_id]⟩
  | d + 1, t, u, n, n₁, N, N₁, ht, hn, hN, hN₁ => by
    subst hn
    obtain rfl : N = n + 2 * d + 2 := by omega
    subst hN₁
    obtain ⟨c, hc⟩ := L.gen_downs w le_rfl (t := t) (s := t) (t' := u) (s' := u) .cup d (w + d)
      (n + d) (n := n + 2 * d) (m := n + 2 * d + 2) (n' := n + 2 * d + w)
      (m' := n + 2 * d + 2 + w) (by simp only [DottedTLGen.dom]; omega)
      (by simp only [DottedTLGen.cod]; omega) (degree_cup _) ht ht rfl rfl (by omega)
      (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
      (degree_cup _)
    obtain ⟨c', hc'⟩ := exists_nest_downs d ht (n := n) (N := n + 2 * d) rfl rfl rfl
    obtain ⟨x, hx⟩ := L.exists_high_gen .cup d (n + d) (n := n + 2 * d) (m := n + 2 * d + 2)
      (t := t) (s := t) (by simp only [DottedTLGen.dom]; omega)
      (by simp only [DottedTLGen.cod]; omega) (degree_cup _)
    obtain ⟨y, hy⟩ := L.exists_low_gen .cup (w + d) (n + d) (n := n + 2 * d + w)
      (m := n + 2 * d + 2 + w) (t := u) (s := u) (by simp only [DottedTLGen.dom]; omega)
      (by simp only [DottedTLGen.cod]; omega) (degree_cup _)
    refine ⟨x * c * c' * y⁻¹, ?_⟩
    rw [cupNest_succ t d 0 n _ _ (M := n + 2 * d) rfl,
      cupNest_succ u d w n _ _ (M := n + 2 * d + w) (by omega)]
    simp only [L.high_comp, L.low_comp, Nat.zero_add, Category.assoc, hx, hy, hc,
      Linear.comp_smul, reassoc_of% hc', Linear.smul_comp, smul_smul, Units.val_mul,
      Units.val_inv_eq_inv_val]
    congr 1
    field_simp

/-- The composite of the saddles out, from the stage of `m` strands. -/
def fwdMap (m : ℕ) : F.obj (strandPower k m) ⟶ F'.obj (strandPower k (m + w)) :=
  (L.top _ _).inv ≫ L.downs w (by push_cast; omega) rfl ≫ (L.bot _ _).hom

/-- A nest of cups and the saddles back, from the stage of `m` strands. -/
def bwdMap (m : ℕ) : F'.obj (strandPower k m) ⟶ F.obj (strandPower k (m + w)) :=
  (L.bot _ _).inv ≫
    L.low (cupNest (-(m : ℤ)) 0 m w (Nat.zero_add m) (show m + 2 * w = m + w + w by omega)) ≫
      L.backs w (n := m + w) (by push_cast; omega) rfl ≫ (L.top _ _).hom

omit [CharZero k] in
/-- A generator moves through the iso of the top level up to a unit. -/
theorem exists_map_top_inv {n m : ℕ} {t s : ℤ} (g : DottedTLGen) {a b a' b' : ℕ}
    (ha : a' = bif L.mirror then b else a) (hb : b' = bif L.mirror then a else b)
    (hn' : a' + g.dom + b' = n) (hm' : a' + g.cod + b' = m) (hd : g.degree = t - s)
    (hn : a + g.dom + b = n) (hm : a + g.cod + b = m) :
    ∃ c : kˣ, F.map (ShiftedDottedTL.gen g a' b' hn' hm' hd) ≫ (L.top s m).inv =
      (c : k) • ((L.top t n).inv ≫ L.gen w g a b hn hm hd) := by
  obtain ⟨c, hc⟩ := L.gen_top g ha hb hn hm hd hn' hm'
  refine ⟨c⁻¹, ?_⟩
  rw [Iso.comp_inv_eq, Linear.smul_comp, Category.assoc, hc, Linear.comp_smul,
    Iso.inv_hom_id_assoc, smul_smul, Units.inv_mul, one_smul]

omit [CharZero k] in
/-- A generator moves through the iso of the bottom level up to a unit. -/
theorem exists_map_bot_inv {n m : ℕ} {t s : ℤ} (g : DottedTLGen) {a b a' b' : ℕ}
    (ha : a' = bif L.mirror then b else a) (hb : b' = bif L.mirror then a else b)
    (hn' : a' + g.dom + b' = n) (hm' : a' + g.cod + b' = m) (hd : g.degree = t - s)
    (hn : a + g.dom + b = n) (hm : a + g.cod + b = m) :
    ∃ c : kˣ, F'.map (ShiftedDottedTL.gen g a' b' hn' hm' hd) ≫ (L.bot s m).inv =
      (c : k) • ((L.bot t n).inv ≫ L.gen 0 g a b hn hm hd) := by
  obtain ⟨c, hc⟩ := L.gen_bot g ha hb hn hm hd hn' hm'
  refine ⟨c⁻¹, ?_⟩
  rw [Iso.comp_inv_eq, Linear.smul_comp, Category.assoc, hc, Linear.comp_smul,
    Iso.inv_hom_id_assoc, smul_smul, Units.inv_mul, one_smul]

omit [CharZero k] in
/-- The places at the levels of a dotted cup. -/
theorem exists_dottedCup_places (m : ℕ) : ∃ a b a₁ b₁ : ℕ,
    (m = bif L.mirror then b else a) ∧ (0 = bif L.mirror then a else b) ∧
    (m + 1 = bif L.mirror then b₁ else a₁) ∧ (0 = bif L.mirror then a₁ else b₁) ∧
    a + b = m ∧ a₁ + b₁ = m + 1 ∧ (a₁ = a ∨ a₁ = a + 1) := by
  refine ⟨bif L.mirror then 0 else m, bif L.mirror then m else 0,
    bif L.mirror then 0 else m + 1, bif L.mirror then m + 1 else 0, ?_⟩
  cases L.mirror <;> simp

/-- The composite of the saddles kills cups. -/
theorem fwdMap_cup [F'.Additive] {Z : E}
    {h : ∀ n, F'.obj (strandPower k n) ⟶ Z} (hh : IsStepCocone F' h) {l m a b : ℕ}
    (hl : a + DottedTLGen.cup.dom + b = l) (hm : a + DottedTLGen.cup.cod + b = m) :
    F.map (ShiftedDottedTL.gen (s := -(m : ℤ)) .cup a b hl hm (sub_self _).symm) ≫ L.fwdMap m ≫
      h (m + w) = 0 := by
  obtain ⟨a₀, b₀, ha, hb⟩ : ∃ a₀ b₀, (a = bif L.mirror then b₀ else a₀) ∧
      (b = bif L.mirror then a₀ else b₀) :=
    ⟨bif L.mirror then b else a, bif L.mirror then a else b,
      by cases L.mirror <;> rfl, by cases L.mirror <;> rfl⟩
  have d : a₀ + b₀ = a + b := by rw [ha, hb]; cases L.mirror <;> simp [add_comm]
  have d₁ : a + 0 + b = l := hl
  have d₂ : a + 2 + b = m := hm
  obtain ⟨e, he⟩ := L.exists_map_top_inv .cup ha hb hl hm (degree_cup (-(m : ℤ)))
    (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
  obtain ⟨c, hc⟩ := L.gen_downs w le_rfl (t := -(m : ℤ)) (s := -(m : ℤ)) (t' := -((m + w : ℕ) : ℤ))
    (s' := -((m + w : ℕ) : ℤ)) .cup a₀ (a₀ + w) b₀
    (n := l) (m := m) (by simp only [DottedTLGen.dom]; omega)
    (by simp only [DottedTLGen.cod]; omega) (degree_cup _)
    (by omega) (by omega) (n' := l + w) (m' := m + w) rfl rfl rfl
    (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega) (degree_cup _)
  simp only [fwdMap, Category.assoc]
  rw [reassoc_of% he]
  simp only [Linear.smul_comp, Category.assoc, reassoc_of% hc,
    L.gen_bot_cup hh, comp_zero, smul_zero]

/-- The finger kills cups. -/
theorem bwdMap_cup [F.Additive] {Z : E}
    {h : ∀ n, F.obj (strandPower k n) ⟶ Z} (hh : IsStepCocone F h) {l m a b : ℕ}
    (hl : a + DottedTLGen.cup.dom + b = l) (hm : a + DottedTLGen.cup.cod + b = m) :
    F'.map (ShiftedDottedTL.gen (s := -(m : ℤ)) .cup a b hl hm (sub_self _).symm) ≫ L.bwdMap m ≫
      h (m + w) = 0 := by
  obtain ⟨a₀, b₀, ha, hb⟩ : ∃ a₀ b₀, (a = bif L.mirror then b₀ else a₀) ∧
      (b = bif L.mirror then a₀ else b₀) :=
    ⟨bif L.mirror then b else a, bif L.mirror then a else b,
      by cases L.mirror <;> rfl, by cases L.mirror <;> rfl⟩
  have d : a₀ + b₀ = a + b := by rw [ha, hb]; cases L.mirror <;> simp [add_comm]
  have d₁ : a + 0 + b = l := hl
  have d₂ : a + 2 + b = m := hm
  obtain ⟨e, he⟩ := L.exists_map_bot_inv .cup ha hb hl hm (degree_cup (-(m : ℤ)))
    (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
  obtain ⟨e', he'⟩ := L.exists_gen_low_nest (j := w) (a := a₀) (c := b₀) (a' := a₀ + w + w)
    (n := l) (m := m) (M := m + w + w) (N := l + w + w) .cup (by simp only [DottedTLGen.dom]; omega)
    (by simp only [DottedTLGen.cod]; omega) (degree_cup (-(m : ℤ))) (by omega) (by omega) (by omega)
    (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
  obtain ⟨c, hc⟩ := L.gen_backs w le_rfl (t' := -(m : ℤ)) (s' := -(m : ℤ))
    (t := -((m + w : ℕ) : ℤ)) (s := -((m + w : ℕ) : ℤ)) .cup (by simp) (a₀ + w) (a₀ + w + w) b₀
    (n := l + w) (m := m + w) (n' := l + w + w) (m' := m + w + w)
    (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
    (degree_cup _) (by omega) (by omega) rfl rfl rfl (by simp only [DottedTLGen.dom]; omega)
    (by simp only [DottedTLGen.cod]; omega) (degree_cup _)
  simp only [bwdMap, Category.assoc]
  rw [reassoc_of% he]
  simp only [Linear.smul_comp, Category.assoc, reassoc_of% he', Linear.comp_smul]
  rw [reassoc_of% hc]
  simp only [Linear.smul_comp, Category.assoc, L.gen_top_cup hh, comp_zero, smul_zero]

/-- The composite of the saddles takes a dotted cup to a step up to a unit. -/
theorem exists_fwdMap_dottedCup [F'.Additive] [F'.Linear k] (m : ℕ) :
    ∃ c : kˣ, ∀ {Z : E} {h : ∀ n, F'.obj (strandPower k n) ⟶ Z}, IsStepCocone F' h →
      F.map (dottedCup m (by push_cast; ring)) ≫ L.fwdMap (m + 2) ≫ h (m + 2 + w) =
        (c : k) • (L.fwdMap m ≫ h (m + w)) := by
  obtain ⟨a, b, a₁, b₁, ha, hb, ha₁, hb₁, hab, hab₁, hadj⟩ := L.exists_dottedCup_places m
  obtain ⟨c, hc⟩ := L.gen_downs w le_rfl (t := -(m : ℤ)) (s := -(m : ℤ))
    (t' := -((m + w : ℕ) : ℤ)) (s' := -((m + w : ℕ) : ℤ)) .cup a (a + w) b
    (n := m) (m := m + 2) (n' := m + w) (m' := m + 2 + w) (by simp only [DottedTLGen.dom]; omega)
    (by simp only [DottedTLGen.cod]; omega) (degree_cup _) (by omega) (by omega) rfl rfl rfl
    (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega) (degree_cup _)
  obtain ⟨c₁, hc₁⟩ := L.gen_downs w le_rfl (t := -(m : ℤ)) (s := -((m + 2 : ℕ) : ℤ))
    (t' := -((m + w : ℕ) : ℤ)) (s' := -((m + 2 + w : ℕ) : ℤ)) .dot a₁ (a₁ + w) b₁
    (n := m + 2) (m := m + 2) (n' := m + 2 + w) (m' := m + 2 + w)
    (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
    (by simp only [DottedTLGen.degree]; omega) (by omega) (by omega) rfl rfl rfl
    (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
    (by simp only [DottedTLGen.degree]; omega)
  obtain ⟨e, he⟩ := L.exists_map_top_inv .cup ha hb (n := m) (m := m + 2)
    (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]) (degree_cup (-(m : ℤ)))
    (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
  obtain ⟨e₁, he₁⟩ := L.exists_map_top_inv .dot ha₁ hb₁ (n := m + 2) (m := m + 2)
    (t := -(m : ℤ)) (s := -((m + 2 : ℕ) : ℤ)) (by simp only [DottedTLGen.dom])
    (by simp only [DottedTLGen.cod]) (by simp only [DottedTLGen.degree]; omega)
    (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
  obtain ⟨v, hv⟩ := L.exists_gen_bot_cup_dot (n := m + w) (m := m + 2 + w) (a := a + w) (b := b)
    (a₁ := a₁ + w) (b₁ := b₁) (by simp only [DottedTLGen.dom]; omega)
    (by simp only [DottedTLGen.cod]; omega)
    (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
    (by omega) (by simp only [DottedTLGen.degree]; omega)
  refine ⟨e * e₁ * c₁ * c * v, fun {Z h} hh => ?_⟩
  simp only [fwdMap, dottedCup, F.map_comp, Category.assoc]
  erw [reassoc_of% he₁]
  simp only [Linear.smul_comp, Category.assoc]
  erw [Linear.comp_smul, reassoc_of% he]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, reassoc_of% hc₁]
  rw [reassoc_of% hc]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, smul_smul, Units.val_mul]
  erw [hv hh]
  simp only [Linear.comp_smul, smul_smul]
  congr 1
  ring

/-- The finger takes a dotted cup to a step up to a unit. -/
theorem exists_bwdMap_dottedCup [F.Additive] [F.Linear k] (m : ℕ) :
    ∃ c : kˣ, ∀ {Z : E} {h : ∀ n, F.obj (strandPower k n) ⟶ Z}, IsStepCocone F h →
      F'.map (dottedCup m (by push_cast; ring)) ≫ L.bwdMap (m + 2) ≫ h (m + 2 + w) =
        (c : k) • (L.bwdMap m ≫ h (m + w)) := by
  obtain ⟨a, b, a₁, b₁, ha, hb, ha₁, hb₁, hab, hab₁, hadj⟩ := L.exists_dottedCup_places m
  obtain ⟨c, hc⟩ := L.gen_backs w le_rfl (t' := -(m : ℤ)) (s' := -(m : ℤ))
    (t := -((m + w : ℕ) : ℤ)) (s := -((m + w : ℕ) : ℤ)) .cup (by simp) (a + w) (a + w + w) b
    (n := m + w) (m := m + 2 + w) (n' := m + w + w) (m' := m + 2 + w + w)
    (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega) (degree_cup _)
    (by omega) (by omega) rfl rfl rfl (by simp only [DottedTLGen.dom]; omega)
    (by simp only [DottedTLGen.cod]; omega) (degree_cup _)
  obtain ⟨c₁, hc₁⟩ := L.gen_backs w le_rfl (t' := -(m : ℤ)) (s' := -((m + 2 : ℕ) : ℤ))
    (t := -((m + w : ℕ) : ℤ)) (s := -((m + 2 + w : ℕ) : ℤ)) .dot (by simp) (a₁ + w)
    (a₁ + w + w) b₁ (n := m + 2 + w) (m := m + 2 + w) (n' := m + 2 + w + w)
    (m' := m + 2 + w + w) (by simp only [DottedTLGen.dom]; omega)
    (by simp only [DottedTLGen.cod]; omega)
    (by simp only [DottedTLGen.degree]; omega) (by omega) (by omega) rfl rfl rfl
    (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
    (by simp only [DottedTLGen.degree]; omega)
  obtain ⟨e, he⟩ := L.exists_map_bot_inv .cup ha hb (n := m) (m := m + 2)
    (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]) (degree_cup (-(m : ℤ)))
    (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
  obtain ⟨e₁, he₁⟩ := L.exists_map_bot_inv .dot ha₁ hb₁ (n := m + 2) (m := m + 2)
    (t := -(m : ℤ)) (s := -((m + 2 : ℕ) : ℤ)) (by simp only [DottedTLGen.dom])
    (by simp only [DottedTLGen.cod]) (by simp only [DottedTLGen.degree]; omega)
    (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
  obtain ⟨p, hp⟩ := L.exists_gen_low_nest (j := w) (a := a₁) (c := b₁) (a' := a₁ + w + w)
    (n := m + 2) (m := m + 2) (t := -(m : ℤ)) (s := -((m + 2 : ℕ) : ℤ)) (M := m + 2 + w + w)
    (N := m + 2 + w + w) .dot (by simp only [DottedTLGen.dom]; omega)
    (by simp only [DottedTLGen.cod]; omega) (by simp only [DottedTLGen.degree]; omega) (by omega)
    (by omega)
    (by omega) (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
  obtain ⟨p', hp'⟩ := L.exists_gen_low_nest (j := w) (a := a) (c := b) (a' := a + w + w)
    (n := m) (m := m + 2) (M := m + 2 + w + w) (N := m + w + w) .cup
    (by simp only [DottedTLGen.dom]; omega)
    (by simp only [DottedTLGen.cod]; omega) (degree_cup (-(m : ℤ))) (by omega) (by omega)
    (by omega) (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
  obtain ⟨v, hv⟩ := L.exists_gen_top_cup_dot (n := m + w) (m := m + 2 + w) (a := a + w) (b := b)
    (a₁ := a₁ + w) (b₁ := b₁) (by simp only [DottedTLGen.dom]; omega)
    (by simp only [DottedTLGen.cod]; omega)
    (by simp only [DottedTLGen.dom]; omega) (by simp only [DottedTLGen.cod]; omega)
    (by omega) (by simp only [DottedTLGen.degree]; omega)
  refine ⟨e * e₁ * p * p' * c₁ * c * v, fun {Z h} hh => ?_⟩
  simp only [bwdMap, dottedCup, F'.map_comp, Category.assoc]
  erw [reassoc_of% he₁]
  simp only [Linear.smul_comp, Category.assoc]
  erw [Linear.comp_smul, reassoc_of% he]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, reassoc_of% hp,
    reassoc_of% hc₁, reassoc_of% hp', reassoc_of% hc, smul_smul, Units.val_mul]
  erw [hv hh]
  simp only [Linear.comp_smul, smul_smul]
  congr 1
  ring

/-- The finger followed by the saddles out is a unit. -/
theorem exists_bwdMap_fwdMap [F'.Additive] [F'.Linear k] (m : ℕ) :
    ∃ c : kˣ, ∀ {Z : E} {h : ∀ n, F'.obj (strandPower k n) ⟶ Z}, IsStepCocone F' h →
      L.bwdMap m ≫ L.fwdMap (m + w) ≫ h (m + w + w) = (c : k) • h m := by
  obtain ⟨c, hc⟩ := L.exists_nest_backs_downs w le_rfl m (m + w) (m + w + w) rfl (by omega)
  refine ⟨c, fun {Z h} hh => ?_⟩
  simp only [bwdMap, fwdMap, Category.assoc, Iso.hom_inv_id_assoc]
  rw [hc hh, Linear.comp_smul, Iso.inv_hom_id_assoc]

/-- **The saddles out followed by the finger are a unit.** -/
theorem exists_fwdMap_bwdMap [F.Additive] [F.Linear k] (m : ℕ) :
    ∃ c : kˣ, ∀ {Z : E} {h : ∀ n, F.obj (strandPower k n) ⟶ Z}, IsStepCocone F h →
      L.fwdMap m ≫ L.bwdMap (m + w) ≫ h (m + w + w) = (c : k) • h m := by
  obtain ⟨c₁, hc₁⟩ := L.exists_nest_downs w (t := -(m : ℤ)) (u := -((m + w : ℕ) : ℤ))
    (n := m) (n₁ := m + w) (N := m + w + w) (N₁ := m + w + w + w) (by omega) rfl (by omega) rfl
  obtain ⟨c₂, f, hf, ef⟩ := L.exists_isDotSums w le_rfl (t := -(m : ℤ))
    (u := -((m + w : ℕ) : ℤ)) (s := -((m + w + w : ℕ) : ℤ)) (n := m + w + w)
    (m := m + w + w + w) (l := m + w) (by omega) (by omega) rfl (by omega)
  obtain ⟨c₃, hc₃⟩ := L.exists_nest_dotSums w m (m + w + w) (by omega) hf
  refine ⟨c₁⁻¹ * c₂ * c₃, fun {Z h} hh => ?_⟩
  have zz : L.low (cupNest (-((m + w : ℕ) : ℤ)) w m w (show w + m = m + w by omega)
      (show m + w + 2 * w = m + w + w + w by omega)) ≫
        L.low (capNest _ w (show 2 * w + (m + w) = m + w + w + w by omega)) = 𝟙 _ := by
    rw [← L.low_comp, cupNest_capNest, L.low_id]
  have hd := (inv_smul_eq_iff₀ (Units.ne_zero c₁)).2 hc₁
  simp only [fwdMap, bwdMap, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.id_comp (L.low (cupNest _ 0 _ _ _ _)), ← zz]
  simp only [Category.assoc, reassoc_of% hd.symm, Linear.smul_comp, Linear.comp_smul,
    reassoc_of% ef, hc₃ hh, smul_smul, Iso.inv_hom_id_assoc, Units.val_mul,
    Units.val_inv_eq_inv_val]
  congr 1
  ring

end BandLevels

section Slides

variable {n : ℕ} {D : Type 1} [Category.{0} D] [Preadditive D] [Linear k D]
  [HasFiniteBiproducts D] {i : Fin (n + 1)} {Φ Φ' : (Fin (n + 1) → ShiftedDottedTL k) ⥤ D}
  {w : (Fin n → ℕ) → ℕ}

attribute [local instance] FoamCat.Indization.preadditive FoamCat.Indization.linear

/-- The saddles out at a tuple of the others and a stage, as a map of the functor's category. -/
def bandFwd
    (L : ∀ t μ, BandLevels k (Ind D) (indLine i Φ t μ) (indLine i Φ' t μ) (w μ))
    (t : Fin n → ℤ) (μ : Fin n → ℕ) (m : ℕ) :
    ((insertPowers i Φ).obj (strandPower k m)).obj ((otherPlaces _ i).obj (powerTuple k t μ)) ⟶
    ((insertPowers i Φ').obj (strandPower k (m + w μ))).obj
      ((otherPlaces _ i).obj (powerTuple k t μ)) :=
  Ind.yoneda.preimage ((L t μ).fwdMap m)

omit [HasFiniteBiproducts D] in
/-- **Levels of bands at all tuples of the other places give a band slide**, if the saddles out
commute with the generators there up to units. -/
theorem exists_bandSlides (hΦ : LinearInEach Φ) (hΦ' : LinearInEach Φ')
   
    (L : ∀ t μ, BandLevels k (Ind D) (indLine i Φ t μ) (indLine i Φ' t μ) (w μ))
    (δ : ℕ → Fin n → (Fin n → ℕ) → kˣ)
    (hgen : ∀ (g : DottedTLGen) (t : Fin n → ℤ) (μ : Fin n → ℕ) (j : Fin n) (a b : ℕ)
      (hn : a + g.dom + b = μ j) (m : ℕ), ∃ c : kˣ, (g = .dot → c = δ (m % 2) j μ) ∧
      ∀ {Z : Ind D} (h : ∀ l, (indLine i Φ' (Function.update t j (t j - g.degree))
          (Function.update μ j (a + g.cod + b))).obj (strandPower k l) ⟶ Z),
        IsStepCocone (indLine i Φ' (Function.update t j (t j - g.degree))
          (Function.update μ j (a + g.cod + b))) h →
      Ind.yoneda.map (((insertPowers i Φ).obj (strandPower k m)).map
          ((otherPlaces _ i).map (tupleGen g t μ j a b hn)) ≫ bandFwd L _ _ m) ≫
          h (m + w (Function.update μ j (a + g.cod + b))) =
        (c : k) • (Ind.yoneda.map (bandFwd L t μ m ≫
          ((insertPowers i Φ').obj (strandPower k (m + w μ))).map
            ((otherPlaces _ i).map (tupleGen g t μ j a b hn))) ≫ h (m + w μ))) :
    Nonempty (BandSlides i Φ Φ' w) := by
  have hya := Indization.yoneda_additive (A := D)
  have hyl := Indization.yoneda_linear (k := k) (A := D)
  have hline : ∀ {Φ : (Fin (n + 1) → ShiftedDottedTL k) ⥤ D}, LinearInEach Φ → ∀ t μ,
      (indLine i Φ t μ).Additive ∧ (indLine i Φ t μ).Linear k := fun {Φ} hΦ t μ => by
    have : ((insertPowers i Φ).flip.obj ((otherPlaces _ i).obj (powerTuple k t μ))).Additive :=
      (hΦ i _).1
    have : ((insertPowers i Φ).flip.obj ((otherPlaces _ i).obj (powerTuple k t μ))).Linear k :=
      (hΦ i _).2
    exact ⟨inferInstanceAs ((insertPowers i Φ).flip.obj _ ⋙ Ind.yoneda).Additive,
      inferInstanceAs (((insertPowers i Φ).flip.obj _ ⋙ Ind.yoneda).Linear k)⟩
  have hσ : ∀ t μ m, ∃ c : kˣ, ∀ {Z : Ind D}
      {h : ∀ l, (indLine i Φ' t μ).obj (strandPower k l) ⟶ Z}, IsStepCocone (indLine i Φ' t μ) h →
      (indLine i Φ t μ).map (dottedCup m (by push_cast; ring)) ≫ (L t μ).fwdMap (m + 2) ≫
          h (m + 2 + w μ) = (c : k) • ((L t μ).fwdMap m ≫ h (m + w μ)) := fun t μ m => by
    obtain ⟨_, _⟩ := hline hΦ' t μ
    exact (L t μ).exists_fwdMap_dottedCup m
  choose σ hσ using hσ
  refine ⟨{
    fwd := bandFwd L
    bwd := fun t μ m => Ind.yoneda.preimage ((L t μ).bwdMap m)
    σ := σ
    δ := δ
    fwd_cup := fun t μ m Z h hh l a b hl hm => ?_
    fwd_dottedCup := fun t μ m Z h hh => ?_
    bwd_cup := fun t μ m Z h hh l a b hl hm => ?_
    bwd_dottedCup := fun t μ m => ?_
    bwd_fwd := fun t μ m => ?_
    exists_factor := fun t μ m => ?_
    fwd_gen := hgen }⟩
  · obtain ⟨_, _⟩ := hline hΦ' t μ
    rw [bandFwd, Functor.map_preimage]
    exact (L t μ).fwdMap_cup hh hl hm
  · simp only [bandFwd, Functor.map_preimage]
    exact hσ t μ m hh
  · obtain ⟨_, _⟩ := hline hΦ t μ
    rw [Functor.map_preimage]
    exact (L t μ).bwdMap_cup hh hl hm
  · obtain ⟨_, _⟩ := hline hΦ t μ
    obtain ⟨c, hc⟩ := (L t μ).exists_bwdMap_dottedCup m
    refine ⟨c, fun {Z} h hh => ?_⟩
    simp only [Functor.map_preimage]
    exact hc hh
  · obtain ⟨_, _⟩ := hline hΦ' t μ
    obtain ⟨c, hc⟩ := (L t μ).exists_bwdMap_fwdMap m
    refine ⟨c, fun {Z} h hh => ?_⟩
    simp only [bandFwd, Functor.map_comp, Functor.map_preimage, Category.assoc]
    exact hc hh
  · obtain ⟨_, _⟩ := hline hΦ t μ
    obtain ⟨c, hc⟩ := (L t μ).exists_fwdMap_bwdMap m
    refine ⟨m + w μ, by omega, bandFwd L t μ m, c, fun {Z} h hh => ?_⟩
    simp only [bandFwd, Functor.map_comp, Functor.map_preimage, Category.assoc]
    exact hc hh

end Slides

end FoamCat

end
