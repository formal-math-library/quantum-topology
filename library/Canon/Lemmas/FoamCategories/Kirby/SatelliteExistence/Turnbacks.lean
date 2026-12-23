import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.GenFamily

/-!
# Cups, caps and dots of a family of values

For an algebra with the values on generators it is convenient to name a cup, a cap or a dot by the
place and by the strands on its left alone, the numbers of strands at the two ends being any that
differ as they should.

## Main definitions

* `FoamCat.GenFamily.cup`, `FoamCat.GenFamily.cap`, `FoamCat.GenFamily.dot`: the values.
* `FoamCat.GenFamily.rescale`: the family with the values multiplied by units.
-/

noncomputable section

open CategoryTheory

namespace FoamCat

variable {r : ℕ}

/-- `m'` has two strands more than `m` in the place `i`. -/
structure IsTurnStep (i : Fin r) (m m' : Fin r → ℕ) : Prop where
  /-- Two more in the place. -/
  self : m' i = m i + 2
  /-- The same elsewhere. -/
  other : ∀ j, j ≠ i → m' j = m j

/-- The shift `t'` is lower by two than `t` in the place `i`. -/
structure IsDotStep (i : Fin r) (t t' : Fin r → ℤ) : Prop where
  /-- Two less in the place. -/
  self : t i - t' i = 2
  /-- The same elsewhere. -/
  other : ∀ j, j ≠ i → t' j = t j

/-- Adding two strands is a step. -/
theorem isTurnStep_addTwo (m : Fin r → ℕ) (i : Fin r) : IsTurnStep i m (addTwo m i) :=
  ⟨Function.update_self .., fun _ h => Function.update_of_ne h ..⟩

/-- A step determines its upper end. -/
theorem IsTurnStep.eq_addTwo {i : Fin r} {m m' : Fin r → ℕ} (h : IsTurnStep i m m') :
    m' = addTwo m i :=
  funext fun j => by
    rcases eq_or_ne j i with rfl | hj
    · rw [h.self, (isTurnStep_addTwo m j).self]
    · rw [h.other j hj, (isTurnStep_addTwo m i).other j hj]

/-- A shift of both ends keeps a step of a dot. -/
theorem IsDotStep.translate {i : Fin r} {t t' : Fin r → ℤ} (h : IsDotStep i t t')
    (d : Fin r → ℤ) : IsDotStep i (t + d) (t' + d) :=
  ⟨by have := h.self; simp only [Pi.add_apply]; omega,
    fun j hj => by rw [Pi.add_apply, Pi.add_apply, h.other j hj]⟩

/-- The place of a strand after a turnback at `a` in the place `i` has been put below it. -/
def pastTurn (i j : Fin r) (a p : ℕ) : ℕ := if j = i ∧ a ≤ p then p + 2 else p

namespace GenFamily

variable {C : Type*} [Category C]

/-- The cup with `a` strands on its left. -/
def cup (F : GenFamily C r) {i : Fin r} {a : ℕ} {m m' : Fin r → ℕ} (t : Fin r → ℤ)
    (h : a ≤ m i) (hs : IsTurnStep i m m') : F.obj t m ⟶ F.obj t m' :=
  F.gen i .cup a (m i - a) (by simp [DottedTLGen.dom]; omega)
    (by have := hs.self; simp [DottedTLGen.cod]; omega) (by simp [DottedTLGen.degree])
    fun j hj => ⟨rfl, (hs.other j hj).symm⟩

/-- The cap with `a` strands on its left. -/
def cap (F : GenFamily C r) {i : Fin r} {a : ℕ} {m m' : Fin r → ℕ} (t : Fin r → ℤ)
    (h : a ≤ m i) (hs : IsTurnStep i m m') : F.obj t m' ⟶ F.obj t m :=
  F.gen i .cap a (m i - a) (by have := hs.self; simp [DottedTLGen.dom]; omega)
    (by simp [DottedTLGen.cod]; omega) (by simp [DottedTLGen.degree])
    fun j hj => ⟨rfl, hs.other j hj⟩

/-- The dot on the strand `p`. -/
def dot (F : GenFamily C r) {j : Fin r} {p : ℕ} {t t' : Fin r → ℤ} (m : Fin r → ℕ)
    (h : p < m j) (hs : IsDotStep j t t') : F.obj t m ⟶ F.obj t' m :=
  F.gen j .dot p (m j - (p + 1)) (by simp [DottedTLGen.dom]; omega)
    (by simp [DottedTLGen.cod]; omega) (by simp [DottedTLGen.degree, hs.self])
    fun l hl => ⟨(hs.other l hl).symm, rfl⟩

/-- The units by which the values of a family are multiplied: for a place, a generator, the number
of strands on its left and the source. -/
abbrev Scalars (k : Type) [CommRing k] (r : ℕ) : Type :=
  Fin r → DottedTLGen → ℕ → (Fin r → ℤ) → (Fin r → ℕ) → kˣ

variable {k : Type} [CommRing k] [Preadditive C] [Linear k C]

/-- The values multiplied by units. -/
abbrev rescale (F : GenFamily C r) (w : Scalars k r) : GenFamily C r where
  obj := F.obj
  gen i g a b {t _ m _} hn hm hd ho := (w i g a t m : k) • F.gen i g a b hn hm hd ho

variable (k) in
/-- The laws hold up to units on turnbacks: generators side by side commute up to a unit, exactly
when one is a dot; dots slide exactly; a circle is twice a unit, a zigzag a unit, with the same
product for the two zigzags as for the two circles; the neck relation holds with two weights. -/
structure IsExactUpToUnits (F : GenFamily C r) : Prop where
  /-- Generators side by side in one place commute up to a unit. -/
  interchange : ∀ (i : Fin r) (g g' : DottedTLGen) (a q b : ℕ) {t t₁ t₂ t₃ : Fin r → ℤ}
    {m m₁ m₂ m₃ : Fin r → ℕ} (hn hm hd ho hn₁ hm₁ hd₁ ho₁ hn' hm' hd' ho' hn₂ hm₂ hd₂ ho₂),
    ∃ c : kˣ, (g = .dot ∨ g' = .dot → c = 1) ∧
      F.gen (t := t) (t' := t₁) (m := m) (m' := m₁) i g a (q + g'.dom + b) hn hm hd ho ≫
          F.gen (t' := t₃) (m' := m₃) i g' (a + g.cod + q) b hn₁ hm₁ hd₁ ho₁ =
        (c : k) • (F.gen (t' := t₂) (m' := m₂) i g' (a + g.dom + q) b hn' hm' hd' ho' ≫
          F.gen i g a (q + g'.cod + b) hn₂ hm₂ hd₂ ho₂)
  /-- Generators in different places commute up to a unit. -/
  comm : ∀ {i j : Fin r}, i ≠ j → ∀ (g g' : DottedTLGen) (a b c d : ℕ) {t t₁ t₂ t₃ : Fin r → ℤ}
    {m m₁ m₂ m₃ : Fin r → ℕ} (hn hm hd ho hn₁ hm₁ hd₁ ho₁ hn' hm' hd' ho' hn₂ hm₂ hd₂ ho₂),
    ∃ x : kˣ, (g = .dot ∨ g' = .dot → x = 1) ∧
      F.gen (t := t) (t' := t₁) (m := m) (m' := m₁) i g a b hn hm hd ho ≫
          F.gen (t' := t₃) (m' := m₃) j g' c d hn₁ hm₁ hd₁ ho₁ =
        (x : k) • (F.gen (t' := t₂) (m' := m₂) j g' c d hn' hm' hd' ho' ≫
          F.gen i g a b hn₂ hm₂ hd₂ ho₂)
  /-- A circle is twice a unit. -/
  circle : ∀ (i : Fin r) (a : ℕ) {t : Fin r → ℤ} {m m' : Fin r → ℕ} (h : a ≤ m i)
    (hs : IsTurnStep i m m'),
    ∃ u : kˣ, F.cup t h hs ≫ F.cap t h hs = (2 * u : k) • 𝟙 _
  /-- The zigzags between two neighbouring circles. -/
  zigzags : ∀ (i : Fin r) (a : ℕ) {t : Fin r → ℤ} {m m' : Fin r → ℕ} (h : a + 1 ≤ m i)
    (hs : IsTurnStep i m m'),
    ∃ u u' z z' : kˣ, z * z' = u * u' ∧
      F.cup t (Nat.le_of_succ_le h) hs ≫ F.cap t (Nat.le_of_succ_le h) hs = (2 * u : k) • 𝟙 _ ∧
      F.cup t h hs ≫ F.cap t h hs = (2 * u' : k) • 𝟙 _ ∧
      F.cup t (Nat.le_of_succ_le h) hs ≫ F.cap t h hs = (z : k) • 𝟙 _ ∧
      F.cup t h hs ≫ F.cap t (Nat.le_of_succ_le h) hs = (z' : k) • 𝟙 _
  /-- A dot slides along a cap. -/
  dotCap : ∀ (i : Fin r) (a : ℕ) {t t' : Fin r → ℤ} {m m' : Fin r → ℕ} (h : a ≤ m i)
    (hs : IsTurnStep i m m') (hd : IsDotStep i t t'),
    F.dot m' (Nat.lt_of_le_of_lt h (by rw [hs.self]; omega)) hd ≫ F.cap t' h hs =
      F.dot m' (show a + 1 < m' i by rw [hs.self]; omega) hd ≫ F.cap t' h hs
  /-- A dot slides along a cup. -/
  dotCup : ∀ (i : Fin r) (a : ℕ) {t t' : Fin r → ℤ} {m m' : Fin r → ℕ} (h : a ≤ m i)
    (hs : IsTurnStep i m m') (hd : IsDotStep i t t'),
    F.cup t h hs ≫ F.dot m' (Nat.lt_of_le_of_lt h (by rw [hs.self]; omega)) hd =
      F.cup t h hs ≫ F.dot m' (show a + 1 < m' i by rw [hs.self]; omega) hd
  /-- Two dots on a strand vanish. -/
  dotSq : ∀ (i : Fin r) (p : ℕ) {t t' t'' : Fin r → ℤ} {m : Fin r → ℕ} (h : p < m i)
    (hd : IsDotStep i t t') (hd' : IsDotStep i t' t''), F.dot m h hd ≫ F.dot m h hd' = 0
  /-- The dots on two neighbouring strands. -/
  neck : ∀ (i : Fin r) (a : ℕ) {t t' : Fin r → ℤ} {m m' : Fin r → ℕ} (h : a ≤ m i)
    (hs : IsTurnStep i m m') (hd : IsDotStep i t t'),
    ∃ α β : k, F.dot m' (Nat.lt_of_le_of_lt h (by rw [hs.self]; omega)) hd +
        F.dot m' (show a + 1 < m' i by rw [hs.self]; omega) hd =
      α • (F.dot m' (Nat.lt_of_le_of_lt h (by rw [hs.self]; omega)) hd ≫ F.cap t' h hs ≫
          F.cup t' h hs) +
        β • (F.cap t h hs ≫ F.cup t h hs ≫
          F.dot m' (Nat.lt_of_le_of_lt h (by rw [hs.self]; omega)) hd)

variable (k) in
/-- The laws hold with zigzags and circles exact, turnbacks side by side commuting up to a unit
and two weights in the neck relation. -/
structure IsNormalised (F : GenFamily C r) : Prop where
  /-- A circle is `2`. -/
  circle : ∀ {i : Fin r} {a : ℕ} (t : Fin r → ℤ) {m m' : Fin r → ℕ} (h : a ≤ m i)
    (hs : IsTurnStep i m m'), F.cup t h hs ≫ F.cap t h hs = (2 : k) • 𝟙 _
  /-- The first zigzag. -/
  zigzag : ∀ {i : Fin r} {a : ℕ} (t : Fin r → ℤ) {m m' : Fin r → ℕ} (h : a + 1 ≤ m i)
    (hs : IsTurnStep i m m'), F.cup t (Nat.le_of_succ_le h) hs ≫ F.cap t h hs = 𝟙 _
  /-- The second zigzag. -/
  zigzag' : ∀ {i : Fin r} {a : ℕ} (t : Fin r → ℤ) {m m' : Fin r → ℕ} (h : a + 1 ≤ m i)
    (hs : IsTurnStep i m m'), F.cup t h hs ≫ F.cap t (Nat.le_of_succ_le h) hs = 𝟙 _
  /-- A dot slides along a cap. -/
  dotCap : ∀ {i : Fin r} {a : ℕ} {t t' : Fin r → ℤ} {m m' : Fin r → ℕ} (h : a ≤ m i)
    (hs : IsTurnStep i m m') (hd : IsDotStep i t t') (h₁ : a < m' i) (h₂ : a + 1 < m' i),
    F.dot m' h₁ hd ≫ F.cap t' h hs = F.dot m' h₂ hd ≫ F.cap t' h hs
  /-- A dot slides along a cup. -/
  dotCup : ∀ {i : Fin r} {a : ℕ} {t t' : Fin r → ℤ} {m m' : Fin r → ℕ} (h : a ≤ m i)
    (hs : IsTurnStep i m m') (hd : IsDotStep i t t') (h₁ : a < m' i) (h₂ : a + 1 < m' i),
    F.cup t h hs ≫ F.dot m' h₁ hd = F.cup t h hs ≫ F.dot m' h₂ hd
  /-- Two dots on a strand vanish. -/
  dotSq : ∀ {i : Fin r} {p : ℕ} {t t' t'' : Fin r → ℤ} {m : Fin r → ℕ} (h : p < m i)
    (hd : IsDotStep i t t') (hd' : IsDotStep i t' t''), F.dot m h hd ≫ F.dot m h hd' = 0
  /-- Dots commute. -/
  dot_dot : ∀ {i j : Fin r} {p q : ℕ} {t t₁ t₂ t₃ : Fin r → ℤ} {m : Fin r → ℕ} (h : p < m i)
    (h' : q < m j) (hd : IsDotStep i t t₁) (hd₁ : IsDotStep j t₁ t₃) (hd' : IsDotStep j t t₂)
    (hd₂ : IsDotStep i t₂ t₃), F.dot m h hd ≫ F.dot m h' hd₁ = F.dot m h' hd' ≫ F.dot m h hd₂
  /-- A dot passes a cup. -/
  dot_cup : ∀ {i j : Fin r} {a p p' : ℕ} {t t' : Fin r → ℤ} {m m' : Fin r → ℕ}
    (_ : p' = pastTurn i j a p) (h : a ≤ m i) (hs : IsTurnStep i m m') (hp : p < m j)
    (hp' : p' < m' j) (hd : IsDotStep j t t'),
    F.dot m hp hd ≫ F.cup t' h hs = F.cup t h hs ≫ F.dot m' hp' hd
  /-- A dot passes a cap. -/
  cap_dot : ∀ {i j : Fin r} {a p p' : ℕ} {t t' : Fin r → ℤ} {m m' : Fin r → ℕ}
    (_ : p' = pastTurn i j a p) (h : a ≤ m i) (hs : IsTurnStep i m m') (hp : p < m j)
    (hp' : p' < m' j) (hd : IsDotStep j t t'),
    F.cap t h hs ≫ F.dot m hp hd = F.dot m' hp' hd ≫ F.cap t' h hs
  /-- Cups side by side commute up to a unit. -/
  cup_cup : ∀ {i : Fin r} {a c c' : ℕ} (t : Fin r → ℤ) {m m₁ m₃ : Fin r → ℕ} (_ : c' = c + 2)
    (_ : a ≤ c) (ha : a ≤ m i) (hc : c ≤ m i) (hs : IsTurnStep i m m₁)
    (ha' : a ≤ m₁ i) (hc' : c' ≤ m₁ i) (hs' : IsTurnStep i m₁ m₃),
    ∃ x : kˣ, F.cup t ha hs ≫ F.cup t hc' hs' = (x : k) • (F.cup t hc hs ≫ F.cup t ha' hs')
  /-- A cup on the left of a cap commutes with it up to a unit. -/
  cup_cap : ∀ {i : Fin r} {a c c' : ℕ} (t : Fin r → ℤ) {m m₁ m₃ : Fin r → ℕ} (_ : c' = c + 2)
    (_ : a ≤ c) (ha : a ≤ m i) (hc : c ≤ m i) (hs : IsTurnStep i m m₁)
    (ha' : a ≤ m₁ i) (hc' : c' ≤ m₁ i) (hs' : IsTurnStep i m₁ m₃),
    ∃ x : kˣ, F.cup t ha' hs' ≫ F.cap t hc' hs' = (x : k) • (F.cap t hc hs ≫ F.cup t ha hs)
  /-- A cap on the left of a cup commutes with it up to a unit. -/
  cap_cup : ∀ {i : Fin r} {a c c' : ℕ} (t : Fin r → ℤ) {m m₁ m₃ : Fin r → ℕ} (_ : c' = c + 2)
    (_ : a ≤ c) (ha : a ≤ m i) (hc : c ≤ m i) (hs : IsTurnStep i m m₁)
    (ha' : a ≤ m₁ i) (hc' : c' ≤ m₁ i) (hs' : IsTurnStep i m₁ m₃),
    ∃ x : kˣ, F.cap t ha hs ≫ F.cup t hc hs = (x : k) • (F.cup t hc' hs' ≫ F.cap t ha' hs')
  /-- Caps side by side commute up to a unit. -/
  cap_cap : ∀ {i : Fin r} {a c c' : ℕ} (t : Fin r → ℤ) {m m₁ m₃ : Fin r → ℕ} (_ : c' = c + 2)
    (_ : a ≤ c) (ha : a ≤ m i) (hc : c ≤ m i) (hs : IsTurnStep i m m₁)
    (ha' : a ≤ m₁ i) (hc' : c' ≤ m₁ i) (hs' : IsTurnStep i m₁ m₃),
    ∃ x : kˣ, F.cap t ha' hs' ≫ F.cap t hc hs = (x : k) • (F.cap t hc' hs' ≫ F.cap t ha hs)
  /-- Cups in two places commute up to a unit. -/
  cup_cup_comm : ∀ {i j : Fin r} {a c : ℕ} (t : Fin r → ℤ) {m m₁ m₂ m₃ : Fin r → ℕ} (_ : i ≠ j)
    (ha : a ≤ m i) (hc : c ≤ m j) (hi : IsTurnStep i m m₁) (hj : IsTurnStep j m m₂)
    (ha' : a ≤ m₂ i) (hc' : c ≤ m₁ j) (hi' : IsTurnStep i m₂ m₃) (hj' : IsTurnStep j m₁ m₃),
    ∃ x : kˣ, F.cup t ha hi ≫ F.cup t hc' hj' = (x : k) • (F.cup t hc hj ≫ F.cup t ha' hi')
  /-- A cup and a cap in two places commute up to a unit. -/
  cup_cap_comm : ∀ {i j : Fin r} {a c : ℕ} (t : Fin r → ℤ) {m m₁ m₂ m₃ : Fin r → ℕ} (_ : i ≠ j)
    (ha : a ≤ m i) (hc : c ≤ m j) (hi : IsTurnStep i m m₁) (hj : IsTurnStep j m m₂)
    (ha' : a ≤ m₂ i) (hc' : c ≤ m₁ j) (hi' : IsTurnStep i m₂ m₃) (hj' : IsTurnStep j m₁ m₃),
    ∃ x : kˣ, F.cup t ha' hi' ≫ F.cap t hc' hj' = (x : k) • (F.cap t hc hj ≫ F.cup t ha hi)
  /-- Caps in two places commute up to a unit. -/
  cap_cap_comm : ∀ {i j : Fin r} {a c : ℕ} (t : Fin r → ℤ) {m m₁ m₂ m₃ : Fin r → ℕ} (_ : i ≠ j)
    (ha : a ≤ m i) (hc : c ≤ m j) (hi : IsTurnStep i m m₁) (hj : IsTurnStep j m m₂)
    (ha' : a ≤ m₂ i) (hc' : c ≤ m₁ j) (hi' : IsTurnStep i m₂ m₃) (hj' : IsTurnStep j m₁ m₃),
    ∃ x : kˣ, F.cap t ha' hi' ≫ F.cap t hc hj = (x : k) • (F.cap t hc' hj' ≫ F.cap t ha hi)
  /-- The dots on two neighbouring strands, with two weights. -/
  neck : ∀ {i : Fin r} {a : ℕ} {t t' : Fin r → ℤ} {m m' : Fin r → ℕ} (h : a ≤ m i)
    (hs : IsTurnStep i m m') (hd : IsDotStep i t t') (h₁ : a < m' i) (h₂ : a + 1 < m' i),
    ∃ α β : k, F.dot m' h₁ hd + F.dot m' h₂ hd =
      α • (F.dot m' h₁ hd ≫ F.cap t' h hs ≫ F.cup t' h hs) +
        β • (F.cap t h hs ≫ F.cup t h hs ≫ F.dot m' h₁ hd)

end GenFamily

end FoamCat
