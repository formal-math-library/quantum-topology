/-
The commutation laws of a family from those of named pairs of cups, caps and dots.
-/
import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.Normalisation
import Canon.Lemmas.FoamCategories.Kirby.Windows.UnitMultiple

/-!
# Commutation from pairs

Two turnbacks, of one place or of two, are a left one and a right one; the right one moves past
the parallels of the left one if the places are equal.  Named in this way, four laws of two
turnbacks and three with a dot give the interchange law and the commutation of different places.

## Main definitions

* `FoamCat.GenFamily.TurnPair`: two turnbacks side by side.
* `FoamCat.GenFamily.HasPairLaws`: the named laws.

## Main results

* `FoamCat.GenFamily.HasPairLaws.interchange`, `FoamCat.GenFamily.HasPairLaws.comm`.
-/

noncomputable section

open CategoryTheory

namespace FoamCat.GenFamily

/-- Two turnbacks side by side, at `a` in the place `i` and at `c` in the place `j`, where the
second is on the right if the places are equal: `m₁` and `m₂` have one of them, `m₃` both. -/
structure TurnPair {r : ℕ} (i j : Fin r) (a c c' : ℕ) (m m₁ m₂ m₃ : Fin r → ℕ) : Prop where
  /-- The order in one place. -/
  order : i = j → a ≤ c
  /-- The second place past the first turnback. -/
  moved : c' = if i = j then c + 2 else c
  /-- The first alone. -/
  left : IsTurnStep i m m₁
  /-- The second alone. -/
  right : IsTurnStep j m m₂
  /-- The first after the second. -/
  left' : IsTurnStep i m₂ m₃
  /-- The second after the first. -/
  right' : IsTurnStep j m₁ m₃
  /-- The first has room. -/
  left_le : a ≤ m i
  /-- The second has room. -/
  right_le : c ≤ m j

namespace TurnPair

variable {r : ℕ} {i j : Fin r} {a c c' : ℕ} {m m₁ m₂ m₃ : Fin r → ℕ}
  (P : TurnPair i j a c c' m m₁ m₂ m₃)

include P

/-- The first has room after the second. -/
theorem left_le' : a ≤ m₂ i := by
  rcases eq_or_ne i j with h | h
  · subst h
    rw [P.right.self]
    exact P.left_le.trans (Nat.le_add_right _ _)
  · rw [P.right.other i h]
    exact P.left_le

/-- The second has room after the first. -/
theorem right_le' : c' ≤ m₁ j := by
  have h₂ := P.right_le
  rcases eq_or_ne i j with h | h
  · subst h
    rw [P.left.self, P.moved, if_pos rfl]
    omega
  · rw [P.left.other j (Ne.symm h), P.moved, if_neg h]
    exact h₂

end TurnPair

variable {k : Type} [Field k] {r : ℕ} {C : Type*} [Category C] [Preadditive C] [Linear k C]

variable (k) in
/-- The laws of named pairs: turnbacks commute up to units and dots pass everything exactly. -/
structure HasPairLaws (F : GenFamily C r) : Prop where
  /-- Two cups. -/
  cup_cup : ∀ (t : Fin r → ℤ) {i j a c c'} {m m₁ m₂ m₃ : Fin r → ℕ}
    (P : TurnPair i j a c c' m m₁ m₂ m₃),
    EqUpToUnit k (F.cup t P.left_le P.left ≫ F.cup t P.right_le' P.right')
      (F.cup t P.right_le P.right ≫ F.cup t P.left_le' P.left')
  /-- A cup on the left of a cap. -/
  cup_cap : ∀ (t : Fin r → ℤ) {i j a c c'} {m m₁ m₂ m₃ : Fin r → ℕ}
    (P : TurnPair i j a c c' m m₁ m₂ m₃),
    EqUpToUnit k (F.cup t P.left_le' P.left' ≫ F.cap t P.right_le' P.right')
      (F.cap t P.right_le P.right ≫ F.cup t P.left_le P.left)
  /-- A cap on the left of a cup. -/
  cap_cup : ∀ (t : Fin r → ℤ) {i j a c c'} {m m₁ m₂ m₃ : Fin r → ℕ}
    (P : TurnPair i j a c c' m m₁ m₂ m₃),
    EqUpToUnit k (F.cap t P.left_le P.left ≫ F.cup t P.right_le P.right)
      (F.cup t P.right_le' P.right' ≫ F.cap t P.left_le' P.left')
  /-- Two caps. -/
  cap_cap : ∀ (t : Fin r → ℤ) {i j a c c'} {m m₁ m₂ m₃ : Fin r → ℕ}
    (P : TurnPair i j a c c' m m₁ m₂ m₃),
    EqUpToUnit k (F.cap t P.left_le' P.left' ≫ F.cap t P.right_le P.right)
      (F.cap t P.right_le' P.right' ≫ F.cap t P.left_le P.left)
  /-- Two dots. -/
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

omit [Category C] [Preadditive C] [Linear k C] in
/-- What the numbers of a dot say. -/
theorem dot_spec {i : Fin r} {a b : ℕ} {t t' : Fin r → ℤ} {m m' : Fin r → ℕ}
    (hn : a + DottedTLGen.dot.dom + b = m i) (hm : a + DottedTLGen.dot.cod + b = m' i)
    (hd : DottedTLGen.dot.degree = t i - t' i) (ho : ∀ j, j ≠ i → t j = t' j ∧ m j = m' j) :
    a < m i ∧ IsDotStep i t t' ∧ m' = m := by
  simp only [DottedTLGen.dom, DottedTLGen.cod, DottedTLGen.degree] at hn hm hd
  refine ⟨by omega, ⟨hd.symm, fun j hj => (ho j hj).1.symm⟩, funext fun j => ?_⟩
  rcases eq_or_ne j i with rfl | hj
  exacts [by omega, (ho j hj).2.symm]

omit [Category C] [Preadditive C] [Linear k C] in
/-- What the numbers of a cup say. -/
theorem cup_spec {i : Fin r} {a b : ℕ} {t t' : Fin r → ℤ} {m m' : Fin r → ℕ}
    (hn : a + DottedTLGen.cup.dom + b = m i) (hm : a + DottedTLGen.cup.cod + b = m' i)
    (hd : DottedTLGen.cup.degree = t i - t' i) (ho : ∀ j, j ≠ i → t j = t' j ∧ m j = m' j) :
    a ≤ m i ∧ IsTurnStep i m m' ∧ t' = t := by
  simp only [DottedTLGen.dom, DottedTLGen.cod, DottedTLGen.degree] at hn hm hd
  refine ⟨by omega, ⟨by omega, fun j hj => (ho j hj).2.symm⟩, funext fun j => ?_⟩
  rcases eq_or_ne j i with rfl | hj
  exacts [by omega, (ho j hj).1.symm]

omit [Category C] [Preadditive C] [Linear k C] in
/-- What the numbers of a cap say. -/
theorem cap_spec {i : Fin r} {a b : ℕ} {t t' : Fin r → ℤ} {m m' : Fin r → ℕ}
    (hn : a + DottedTLGen.cap.dom + b = m i) (hm : a + DottedTLGen.cap.cod + b = m' i)
    (hd : DottedTLGen.cap.degree = t i - t' i) (ho : ∀ j, j ≠ i → t j = t' j ∧ m j = m' j) :
    a ≤ m' i ∧ IsTurnStep i m' m ∧ t' = t := by
  simp only [DottedTLGen.dom, DottedTLGen.cod, DottedTLGen.degree] at hn hm hd
  refine ⟨by omega, ⟨by omega, fun j hj => (ho j hj).2⟩, funext fun j => ?_⟩
  rcases eq_or_ne j i with rfl | hj
  exacts [by omega, (ho j hj).1.symm]

variable {F : GenFamily C r}

/-- A pair of composites up to a unit, as the laws up to units read them. -/
theorem exists_unit_of_eqUpToUnit {X Y : C} {f f' g g' : X ⟶ Y} {p : Prop} (hp : ¬ p)
    (h : EqUpToUnit k f' g') (hf : f' = f) (hg : g' = g) :
    ∃ x : kˣ, (p → x = 1) ∧ f = (x : k) • g := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, fun e => absurd e hp, by rw [← hf, ← hg, hx]⟩

/-- A pair of composites that agree, as the laws up to units read them. -/
theorem exists_unit_of_eq {X Y : C} {f f' g g' : X ⟶ Y} {p : Prop} (h : f' = g') (hf : f' = f)
    (hg : g' = g) : ∃ x : kˣ, (p → x = 1) ∧ f = (x : k) • g :=
  ⟨1, fun _ => rfl, by rw [← hf, ← hg, h, Units.val_one, one_smul]⟩

namespace HasPairLaws

variable (hF : F.HasPairLaws k)

include hF

/-- **The interchange law up to units.** -/
theorem interchange (i : Fin r) (g g' : DottedTLGen) (a q b : ℕ) {t t₁ t₂ t₃ : Fin r → ℤ}
    {m m₁ m₂ m₃ : Fin r → ℕ} (hn hm hd ho hn₁ hm₁ hd₁ ho₁ hn' hm' hd' ho' hn₂ hm₂ hd₂ ho₂) :
    ∃ c : kˣ, (g = .dot ∨ g' = .dot → c = 1) ∧
      F.gen (t := t) (t' := t₁) (m := m) (m' := m₁) i g a (q + g'.dom + b) hn hm hd ho ≫
          F.gen (t' := t₃) (m' := m₃) i g' (a + g.cod + q) b hn₁ hm₁ hd₁ ho₁ =
        (c : k) • (F.gen (t' := t₂) (m' := m₂) i g' (a + g.dom + q) b hn' hm' hd' ho' ≫
          F.gen i g a (q + g'.cod + b) hn₂ hm₂ hd₂ ho₂) := by
  match g, g' with
  | .dot, .dot =>
    obtain ⟨A, s, rfl⟩ := dot_spec hn hm hd ho
    obtain ⟨A₁, s₁, rfl⟩ := dot_spec hn₁ hm₁ hd₁ ho₁
    obtain ⟨A', s', rfl⟩ := dot_spec hn' hm' hd' ho'
    obtain ⟨A₂, s₂, -⟩ := dot_spec hn₂ hm₂ hd₂ ho₂
    exact exists_unit_of_eq (hF.dot_dot A A' s s₁ s' s₂)
      (congrArg₂ (· ≫ ·) (dot_eq A s rfl _ _ _ _) (dot_eq A' s₁ rfl _ _ _ _))
      (congrArg₂ (· ≫ ·) (dot_eq A' s' rfl _ _ _ _) (dot_eq A s₂ rfl _ _ _ _))
  | .dot, .cup =>
    obtain ⟨A, s, rfl⟩ := dot_spec hn hm hd ho
    obtain ⟨A₁, s₁, rfl⟩ := cup_spec hn₁ hm₁ hd₁ ho₁
    obtain ⟨A', s', rfl⟩ := cup_spec hn' hm' hd' ho'
    obtain ⟨A₂, s₂, rfl⟩ := dot_spec hn₂ hm₂ hd₂ ho₂
    exact exists_unit_of_eq (hF.dot_cup (p' := a)
        (by simp [pastTurn, DottedTLGen.dom]; omega) A' s' A A₂ s)
      (congrArg₂ (· ≫ ·) (dot_eq A s rfl _ _ _ _) (cup_eq A' s' rfl _ _ _ _))
      (congrArg₂ (· ≫ ·) (cup_eq A' s' rfl _ _ _ _) (dot_eq A₂ s rfl _ _ _ _))
  | .dot, .cap =>
    obtain ⟨A, s, rfl⟩ := dot_spec hn hm hd ho
    obtain ⟨A₁, s₁, rfl⟩ := cap_spec hn₁ hm₁ hd₁ ho₁
    obtain ⟨A', s', rfl⟩ := cap_spec hn' hm' hd' ho'
    obtain ⟨A₂, s₂, rfl⟩ := dot_spec hn₂ hm₂ hd₂ ho₂
    exact exists_unit_of_eq (hF.cap_dot (p' := a)
        (by simp [pastTurn, DottedTLGen.dom]; omega) A' s' A₂ A s).symm
      (congrArg₂ (· ≫ ·) (dot_eq A s rfl _ _ _ _) (cap_eq A' s' rfl _ _ _ _))
      (congrArg₂ (· ≫ ·) (cap_eq A' s' rfl _ _ _ _) (dot_eq A₂ s rfl _ _ _ _))
  | .cup, .dot =>
    obtain ⟨A, s, rfl⟩ := cup_spec hn hm hd ho
    obtain ⟨A₁, s₁, rfl⟩ := dot_spec hn₁ hm₁ hd₁ ho₁
    obtain ⟨A', s', rfl⟩ := dot_spec hn' hm' hd' ho'
    obtain ⟨A₂, s₂, rfl⟩ := cup_spec hn₂ hm₂ hd₂ ho₂
    exact exists_unit_of_eq (hF.dot_cup (p' := a + DottedTLGen.cup.cod + q)
        (by simp [pastTurn, DottedTLGen.dom, DottedTLGen.cod]; omega) A s A' A₁ s₁).symm
      (congrArg₂ (· ≫ ·) (cup_eq A s rfl _ _ _ _) (dot_eq A₁ s₁ rfl _ _ _ _))
      (congrArg₂ (· ≫ ·) (dot_eq A' s₁ rfl _ _ _ _) (cup_eq A s rfl _ _ _ _))
  | .cup, .cup =>
    obtain ⟨A, s, rfl⟩ := cup_spec hn hm hd ho
    obtain ⟨A₁, s₁, rfl⟩ := cup_spec hn₁ hm₁ hd₁ ho₁
    obtain ⟨A', s', rfl⟩ := cup_spec hn' hm' hd' ho'
    obtain ⟨A₂, s₂, -⟩ := cup_spec hn₂ hm₂ hd₂ ho₂
    have P : TurnPair i i a (a + DottedTLGen.cup.dom + q) (a + DottedTLGen.cup.cod + q) m m₁ m₂
        m₃ := ⟨fun _ => by omega, by simp [DottedTLGen.dom, DottedTLGen.cod]; omega, s, s', s₂, s₁,
      A, A'⟩
    exact exists_unit_of_eqUpToUnit (by simp [DottedTLGen.dot, DottedTLGen.cup]) (hF.cup_cup _ P)
      (congrArg₂ (· ≫ ·) (cup_eq A s rfl _ _ _ _) (cup_eq A₁ s₁ rfl _ _ _ _))
      (congrArg₂ (· ≫ ·) (cup_eq A' s' rfl _ _ _ _) (cup_eq A₂ s₂ rfl _ _ _ _))
  | .cup, .cap =>
    obtain ⟨A, s, rfl⟩ := cup_spec hn hm hd ho
    obtain ⟨A₁, s₁, rfl⟩ := cap_spec hn₁ hm₁ hd₁ ho₁
    obtain ⟨A', s', rfl⟩ := cap_spec hn' hm' hd' ho'
    obtain ⟨A₂, s₂, -⟩ := cup_spec hn₂ hm₂ hd₂ ho₂
    have P : TurnPair i i a (a + DottedTLGen.cup.dom + q) (a + DottedTLGen.cup.cod + q) m₂ m₃ m
        m₁ := ⟨fun _ => by omega, by simp [DottedTLGen.dom, DottedTLGen.cod]; omega, s₂, s', s, s₁,
      A₂, A'⟩
    exact exists_unit_of_eqUpToUnit (by simp [DottedTLGen.dot]) (hF.cup_cap _ P)
      (congrArg₂ (· ≫ ·) (cup_eq A s rfl _ _ _ _) (cap_eq A₁ s₁ rfl _ _ _ _))
      (congrArg₂ (· ≫ ·) (cap_eq A' s' rfl _ _ _ _) (cup_eq A₂ s₂ rfl _ _ _ _))
  | .cap, .dot =>
    obtain ⟨A, s, rfl⟩ := cap_spec hn hm hd ho
    obtain ⟨A₁, s₁, rfl⟩ := dot_spec hn₁ hm₁ hd₁ ho₁
    obtain ⟨A', s', rfl⟩ := dot_spec hn' hm' hd' ho'
    obtain ⟨A₂, s₂, rfl⟩ := cap_spec hn₂ hm₂ hd₂ ho₂
    exact exists_unit_of_eq (hF.cap_dot (p' := a + DottedTLGen.cap.dom + q)
        (by simp [pastTurn, DottedTLGen.dom, DottedTLGen.cod]; omega) A s A₁ A' s₁)
      (congrArg₂ (· ≫ ·) (cap_eq A s rfl _ _ _ _) (dot_eq A₁ s₁ rfl _ _ _ _))
      (congrArg₂ (· ≫ ·) (dot_eq A' s₁ rfl _ _ _ _) (cap_eq A s rfl _ _ _ _))
  | .cap, .cup =>
    obtain ⟨A, s, rfl⟩ := cap_spec hn hm hd ho
    obtain ⟨A₁, s₁, rfl⟩ := cup_spec hn₁ hm₁ hd₁ ho₁
    obtain ⟨A', s', rfl⟩ := cup_spec hn' hm' hd' ho'
    obtain ⟨A₂, s₂, -⟩ := cap_spec hn₂ hm₂ hd₂ ho₂
    have P : TurnPair i i a (a + DottedTLGen.cap.cod + q) (a + DottedTLGen.cap.dom + q) m₁ m m₃
        m₂ := ⟨fun _ => by omega, by simp [DottedTLGen.dom, DottedTLGen.cod]; omega, s, s₁, s₂, s',
      A, A₁⟩
    exact exists_unit_of_eqUpToUnit (by simp [DottedTLGen.dot]) (hF.cap_cup _ P)
      (congrArg₂ (· ≫ ·) (cap_eq A s rfl _ _ _ _) (cup_eq A₁ s₁ rfl _ _ _ _))
      (congrArg₂ (· ≫ ·) (cup_eq A' s' rfl _ _ _ _) (cap_eq A₂ s₂ rfl _ _ _ _))
  | .cap, .cap =>
    obtain ⟨A, s, rfl⟩ := cap_spec hn hm hd ho
    obtain ⟨A₁, s₁, rfl⟩ := cap_spec hn₁ hm₁ hd₁ ho₁
    obtain ⟨A', s', rfl⟩ := cap_spec hn' hm' hd' ho'
    obtain ⟨A₂, s₂, -⟩ := cap_spec hn₂ hm₂ hd₂ ho₂
    have P : TurnPair i i a (a + DottedTLGen.cap.cod + q) (a + DottedTLGen.cap.dom + q) m₃ m₂ m₁
        m := ⟨fun _ => by omega, by simp [DottedTLGen.dom, DottedTLGen.cod]; omega, s₂, s₁, s, s',
      A₂, A₁⟩
    exact exists_unit_of_eqUpToUnit (by simp [DottedTLGen.dot]) (hF.cap_cap _ P)
      (congrArg₂ (· ≫ ·) (cap_eq A s rfl _ _ _ _) (cap_eq A₁ s₁ rfl _ _ _ _))
      (congrArg₂ (· ≫ ·) (cap_eq A' s' rfl _ _ _ _) (cap_eq A₂ s₂ rfl _ _ _ _))

/-- **Generators in different places commute up to units.** -/
theorem comm {i j : Fin r} (hij : i ≠ j) (g g' : DottedTLGen) (a b c d : ℕ)
    {t t₁ t₂ t₃ : Fin r → ℤ} {m m₁ m₂ m₃ : Fin r → ℕ}
    (hn hm hd ho hn₁ hm₁ hd₁ ho₁ hn' hm' hd' ho' hn₂ hm₂ hd₂ ho₂) :
    ∃ x : kˣ, (g = .dot ∨ g' = .dot → x = 1) ∧
      F.gen (t := t) (t' := t₁) (m := m) (m' := m₁) i g a b hn hm hd ho ≫
          F.gen (t' := t₃) (m' := m₃) j g' c d hn₁ hm₁ hd₁ ho₁ =
        (x : k) • (F.gen (t' := t₂) (m' := m₂) j g' c d hn' hm' hd' ho' ≫
          F.gen i g a b hn₂ hm₂ hd₂ ho₂) := by
  have hji := hij.symm
  match g, g' with
  | .dot, .dot =>
    obtain ⟨A, s, rfl⟩ := dot_spec hn hm hd ho
    obtain ⟨A₁, s₁, rfl⟩ := dot_spec hn₁ hm₁ hd₁ ho₁
    obtain ⟨A', s', rfl⟩ := dot_spec hn' hm' hd' ho'
    obtain ⟨A₂, s₂, -⟩ := dot_spec hn₂ hm₂ hd₂ ho₂
    exact exists_unit_of_eq (hF.dot_dot A A' s s₁ s' s₂)
      (congrArg₂ (· ≫ ·) (dot_eq A s rfl _ _ _ _) (dot_eq A' s₁ rfl _ _ _ _))
      (congrArg₂ (· ≫ ·) (dot_eq A' s' rfl _ _ _ _) (dot_eq A s₂ rfl _ _ _ _))
  | .dot, .cup =>
    obtain ⟨A, s, rfl⟩ := dot_spec hn hm hd ho
    obtain ⟨A₁, s₁, rfl⟩ := cup_spec hn₁ hm₁ hd₁ ho₁
    obtain ⟨A', s', rfl⟩ := cup_spec hn' hm' hd' ho'
    obtain ⟨A₂, s₂, rfl⟩ := dot_spec hn₂ hm₂ hd₂ ho₂
    exact exists_unit_of_eq (hF.dot_cup (p' := a) (by simp [pastTurn, hij]) A' s' A A₂ s)
      (congrArg₂ (· ≫ ·) (dot_eq A s rfl _ _ _ _) (cup_eq A' s' rfl _ _ _ _))
      (congrArg₂ (· ≫ ·) (cup_eq A' s' rfl _ _ _ _) (dot_eq A₂ s rfl _ _ _ _))
  | .dot, .cap =>
    obtain ⟨A, s, rfl⟩ := dot_spec hn hm hd ho
    obtain ⟨A₁, s₁, rfl⟩ := cap_spec hn₁ hm₁ hd₁ ho₁
    obtain ⟨A', s', rfl⟩ := cap_spec hn' hm' hd' ho'
    obtain ⟨A₂, s₂, rfl⟩ := dot_spec hn₂ hm₂ hd₂ ho₂
    exact exists_unit_of_eq (hF.cap_dot (p' := a) (by simp [pastTurn, hij]) A' s' A₂ A s).symm
      (congrArg₂ (· ≫ ·) (dot_eq A s rfl _ _ _ _) (cap_eq A' s' rfl _ _ _ _))
      (congrArg₂ (· ≫ ·) (cap_eq A' s' rfl _ _ _ _) (dot_eq A₂ s rfl _ _ _ _))
  | .cup, .dot =>
    obtain ⟨A, s, rfl⟩ := cup_spec hn hm hd ho
    obtain ⟨A₁, s₁, rfl⟩ := dot_spec hn₁ hm₁ hd₁ ho₁
    obtain ⟨A', s', rfl⟩ := dot_spec hn' hm' hd' ho'
    obtain ⟨A₂, s₂, rfl⟩ := cup_spec hn₂ hm₂ hd₂ ho₂
    exact exists_unit_of_eq (hF.dot_cup (p' := c) (by simp [pastTurn, hji]) A s A' A₁ s₁).symm
      (congrArg₂ (· ≫ ·) (cup_eq A s rfl _ _ _ _) (dot_eq A₁ s₁ rfl _ _ _ _))
      (congrArg₂ (· ≫ ·) (dot_eq A' s₁ rfl _ _ _ _) (cup_eq A s rfl _ _ _ _))
  | .cup, .cup =>
    obtain ⟨A, s, rfl⟩ := cup_spec hn hm hd ho
    obtain ⟨A₁, s₁, rfl⟩ := cup_spec hn₁ hm₁ hd₁ ho₁
    obtain ⟨A', s', rfl⟩ := cup_spec hn' hm' hd' ho'
    obtain ⟨A₂, s₂, -⟩ := cup_spec hn₂ hm₂ hd₂ ho₂
    have P : TurnPair i j a c c m m₁ m₂ m₃ :=
      ⟨fun e => absurd e hij, (if_neg hij).symm, s, s', s₂, s₁,
      A, A'⟩
    exact exists_unit_of_eqUpToUnit (by simp [DottedTLGen.dot]) (hF.cup_cup _ P)
      (congrArg₂ (· ≫ ·) (cup_eq A s rfl _ _ _ _) (cup_eq A₁ s₁ rfl _ _ _ _))
      (congrArg₂ (· ≫ ·) (cup_eq A' s' rfl _ _ _ _) (cup_eq A₂ s₂ rfl _ _ _ _))
  | .cup, .cap =>
    obtain ⟨A, s, rfl⟩ := cup_spec hn hm hd ho
    obtain ⟨A₁, s₁, rfl⟩ := cap_spec hn₁ hm₁ hd₁ ho₁
    obtain ⟨A', s', rfl⟩ := cap_spec hn' hm' hd' ho'
    obtain ⟨A₂, s₂, -⟩ := cup_spec hn₂ hm₂ hd₂ ho₂
    have P : TurnPair i j a c c m₂ m₃ m m₁ :=
      ⟨fun e => absurd e hij, (if_neg hij).symm, s₂, s', s, s₁,
      A₂, A'⟩
    exact exists_unit_of_eqUpToUnit (by simp [DottedTLGen.dot]) (hF.cup_cap _ P)
      (congrArg₂ (· ≫ ·) (cup_eq A s rfl _ _ _ _) (cap_eq A₁ s₁ rfl _ _ _ _))
      (congrArg₂ (· ≫ ·) (cap_eq A' s' rfl _ _ _ _) (cup_eq A₂ s₂ rfl _ _ _ _))
  | .cap, .dot =>
    obtain ⟨A, s, rfl⟩ := cap_spec hn hm hd ho
    obtain ⟨A₁, s₁, rfl⟩ := dot_spec hn₁ hm₁ hd₁ ho₁
    obtain ⟨A', s', rfl⟩ := dot_spec hn' hm' hd' ho'
    obtain ⟨A₂, s₂, rfl⟩ := cap_spec hn₂ hm₂ hd₂ ho₂
    exact exists_unit_of_eq (hF.cap_dot (p' := c) (by simp [pastTurn, hji]) A s A₁ A' s₁)
      (congrArg₂ (· ≫ ·) (cap_eq A s rfl _ _ _ _) (dot_eq A₁ s₁ rfl _ _ _ _))
      (congrArg₂ (· ≫ ·) (dot_eq A' s₁ rfl _ _ _ _) (cap_eq A s rfl _ _ _ _))
  | .cap, .cup =>
    obtain ⟨A, s, rfl⟩ := cap_spec hn hm hd ho
    obtain ⟨A₁, s₁, rfl⟩ := cup_spec hn₁ hm₁ hd₁ ho₁
    obtain ⟨A', s', rfl⟩ := cup_spec hn' hm' hd' ho'
    obtain ⟨A₂, s₂, -⟩ := cap_spec hn₂ hm₂ hd₂ ho₂
    have P : TurnPair i j a c c m₁ m m₃ m₂ :=
      ⟨fun e => absurd e hij, (if_neg hij).symm, s, s₁, s₂, s',
      A, A₁⟩
    exact exists_unit_of_eqUpToUnit (by simp [DottedTLGen.dot]) (hF.cap_cup _ P)
      (congrArg₂ (· ≫ ·) (cap_eq A s rfl _ _ _ _) (cup_eq A₁ s₁ rfl _ _ _ _))
      (congrArg₂ (· ≫ ·) (cup_eq A' s' rfl _ _ _ _) (cap_eq A₂ s₂ rfl _ _ _ _))
  | .cap, .cap =>
    obtain ⟨A, s, rfl⟩ := cap_spec hn hm hd ho
    obtain ⟨A₁, s₁, rfl⟩ := cap_spec hn₁ hm₁ hd₁ ho₁
    obtain ⟨A', s', rfl⟩ := cap_spec hn' hm' hd' ho'
    obtain ⟨A₂, s₂, -⟩ := cap_spec hn₂ hm₂ hd₂ ho₂
    have P : TurnPair i j a c c m₃ m₂ m₁ m :=
      ⟨fun e => absurd e hij, (if_neg hij).symm, s₂, s₁, s, s',
      A₂, A₁⟩
    exact exists_unit_of_eqUpToUnit (by simp [DottedTLGen.dot]) (hF.cap_cap _ P)
      (congrArg₂ (· ≫ ·) (cap_eq A s rfl _ _ _ _) (cap_eq A₁ s₁ rfl _ _ _ _))
      (congrArg₂ (· ≫ ·) (cap_eq A' s' rfl _ _ _ _) (cap_eq A₂ s₂ rfl _ _ _ _))

end HasPairLaws

end FoamCat.GenFamily

end
