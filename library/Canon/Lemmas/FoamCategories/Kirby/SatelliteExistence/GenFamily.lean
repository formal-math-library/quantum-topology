import Canon.Lemmas.FoamCategories.Kirby.SatelliteUniqueness.Lines

/-!
# Values for the generators in each place of a tuple

An object for every tuple of shifts and numbers of strands and a map for every generator in one
place, with the laws that make them a functor of tuples.

## Main definitions

* `FoamCat.GenFamily`: the values.
* `FoamCat.GenFamily.IsExact`: the laws.
-/

noncomputable section

open CategoryTheory

namespace FoamCat

/-- An object for each tuple of shifts and numbers of strands and a map for each generator in one
place of a tuple. -/
structure GenFamily (C : Type*) [Category C] (r : ℕ) where
  /-- The object of a tuple. -/
  obj : (Fin r → ℤ) → (Fin r → ℕ) → C
  /-- The map of a generator with `a` strands on its left and `b` on its right in one place. -/
  gen (i : Fin r) (g : DottedTLGen) (a b : ℕ) {t t' : Fin r → ℤ} {m m' : Fin r → ℕ}
    (hn : a + g.dom + b = m i) (hm : a + g.cod + b = m' i) (hd : g.degree = t i - t' i)
    (ho : ∀ j, j ≠ i → t j = t' j ∧ m j = m' j) : obj t m ⟶ obj t' m'

namespace GenFamily

variable {k : Type} [CommRing k] {C : Type*} [Category C] {r : ℕ}

variable (k) [Preadditive C] [Linear k C]

/-- The interchange law and the local relations hold in each place, and generators in different
places commute. -/
structure IsExact (F : GenFamily C r) : Prop where
  /-- Generators side by side in one place commute. -/
  interchange : ∀ (i : Fin r) (g g' : DottedTLGen) (a q b : ℕ) {t t₁ t₂ t₃ : Fin r → ℤ}
    {m m₁ m₂ m₃ : Fin r → ℕ} (hn hm hd ho hn₁ hm₁ hd₁ ho₁ hn' hm' hd' ho' hn₂ hm₂ hd₂ ho₂),
    F.gen (t := t) (t' := t₁) (m := m) (m' := m₁) i g a (q + g'.dom + b) hn hm hd ho ≫
        F.gen (t' := t₃) (m' := m₃) i g' (a + g.cod + q) b hn₁ hm₁ hd₁ ho₁ =
      F.gen (t' := t₂) (m' := m₂) i g' (a + g.dom + q) b hn' hm' hd' ho' ≫
        F.gen i g a (q + g'.cod + b) hn₂ hm₂ hd₂ ho₂
  /-- Generators in different places commute. -/
  comm : ∀ {i j : Fin r}, i ≠ j → ∀ (g g' : DottedTLGen) (a b c d : ℕ) {t t₁ t₂ t₃ : Fin r → ℤ}
    {m m₁ m₂ m₃ : Fin r → ℕ} (hn hm hd ho hn₁ hm₁ hd₁ ho₁ hn' hm' hd' ho' hn₂ hm₂ hd₂ ho₂),
    F.gen (t := t) (t' := t₁) (m := m) (m' := m₁) i g a b hn hm hd ho ≫
        F.gen (t' := t₃) (m' := m₃) j g' c d hn₁ hm₁ hd₁ ho₁ =
      F.gen (t' := t₂) (m' := m₂) j g' c d hn' hm' hd' ho' ≫ F.gen i g a b hn₂ hm₂ hd₂ ho₂
  /-- The first zigzag. -/
  zigzag : ∀ (i : Fin r) (a b : ℕ) {t : Fin r → ℤ} {m m' : Fin r → ℕ} (hn hm hd ho hn' hm' hd'
    ho'), F.gen (t := t) (t' := t) (m := m) (m' := m') i .cup a (1 + b) hn hm hd ho ≫
      F.gen (t' := t) (m' := m) i .cap (a + 1) b hn' hm' hd' ho' = 𝟙 _
  /-- The second zigzag. -/
  zigzag' : ∀ (i : Fin r) (a b : ℕ) {t : Fin r → ℤ} {m m' : Fin r → ℕ} (hn hm hd ho hn' hm' hd'
    ho'), F.gen (t := t) (t' := t) (m := m) (m' := m') i .cup (a + 1) b hn hm hd ho ≫
      F.gen (t' := t) (m' := m) i .cap a (1 + b) hn' hm' hd' ho' = 𝟙 _
  /-- A circle is `2`. -/
  circle : ∀ (i : Fin r) (a b : ℕ) {t : Fin r → ℤ} {m m' : Fin r → ℕ} (hn hm hd ho hn' hm' hd'
    ho'), F.gen (t := t) (t' := t) (m := m) (m' := m') i .cup a b hn hm hd ho ≫
      F.gen (t' := t) (m' := m) i .cap a b hn' hm' hd' ho' = (2 : k) • 𝟙 _
  /-- A dot slides along a cap. -/
  dotCap : ∀ (i : Fin r) (a b : ℕ) {t t' : Fin r → ℤ} {m m' : Fin r → ℕ}
    (hn hm hd ho hn' hm' hd' ho' hn₃ hm₃ hd₃ ho₃),
    F.gen (t := t) (t' := t') (m := m) (m' := m) i .dot a (1 + b) hn hm hd ho ≫
        F.gen (t' := t') (m' := m') i .cap a b hn₃ hm₃ hd₃ ho₃ =
      F.gen (t := t) (t' := t') (m := m) (m' := m) i .dot (a + 1) b hn' hm' hd' ho' ≫
        F.gen i .cap a b hn₃ hm₃ hd₃ ho₃
  /-- A dot slides along a cup. -/
  dotCup : ∀ (i : Fin r) (a b : ℕ) {t t' : Fin r → ℤ} {m m' : Fin r → ℕ}
    (hn hm hd ho hn' hm' hd' ho' hn₃ hm₃ hd₃ ho₃),
    F.gen (t := t) (t' := t) (m := m) (m' := m') i .cup a b hn₃ hm₃ hd₃ ho₃ ≫
        F.gen (t' := t') (m' := m') i .dot a (1 + b) hn hm hd ho =
      F.gen (t := t) (t' := t) (m := m) (m' := m') i .cup a b hn₃ hm₃ hd₃ ho₃ ≫
        F.gen i .dot (a + 1) b hn' hm' hd' ho'
  /-- Two dots on a strand vanish. -/
  dotSq : ∀ (i : Fin r) (a b : ℕ) {t t' t'' : Fin r → ℤ} {m : Fin r → ℕ}
    (hn hm hd ho hn' hm' hd' ho'),
    F.gen (t := t) (t' := t') (m := m) (m' := m) i .dot a b hn hm hd ho ≫
      F.gen (t' := t'') (m' := m) i .dot a b hn' hm' hd' ho' = 0
  /-- The dots on two neighbouring strands. -/
  neck : ∀ (i : Fin r) (a b : ℕ) {t t' : Fin r → ℤ} {m m' : Fin r → ℕ}
    (hn hm hd ho hn' hm' hd' ho' hn₃ hm₃ hd₃ ho₃ hn₄ hm₄ hd₄ ho₄ hn₅ hm₅ hd₅ ho₅ hn₆ hm₆ hd₆
      ho₆),
    F.gen (t := t) (t' := t') (m := m) (m' := m) i .dot a (1 + b) hn hm hd ho +
        F.gen i .dot (a + 1) b hn' hm' hd' ho' =
      F.gen (t := t) (t' := t') (m := m) (m' := m) i .dot a (1 + b) hn hm hd ho ≫
          F.gen (t' := t') (m' := m') i .cap a b hn₃ hm₃ hd₃ ho₃ ≫
            F.gen i .cup a b hn₄ hm₄ hd₄ ho₄ +
        F.gen (t := t) (t' := t) (m := m) (m' := m') i .cap a b hn₅ hm₅ hd₅ ho₅ ≫
          F.gen (t' := t) (m' := m) i .cup a b hn₆ hm₆ hd₆ ho₆ ≫
            F.gen i .dot a (1 + b) hn hm hd ho

end GenFamily

end FoamCat
