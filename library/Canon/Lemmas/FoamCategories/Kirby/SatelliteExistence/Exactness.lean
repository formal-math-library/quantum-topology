import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.Normalisation
import Mathlib.Tactic.LinearCombination

/-!
# What exact circles and zigzags force

With exact circles and zigzags a dotted circle vanishes and the neck relation becomes exact,
turnbacks side by side in one place commute exactly, and in two places they do so up to one unit
for each square of numbers of strands.

## Main results

* `FoamCat.GenFamily.IsNormalised.neck_exact`.
* `FoamCat.GenFamily.IsNormalised.cup_cup_exact` and its three companions.
* `FoamCat.GenFamily.IsNormalised.exists_square`.
-/

noncomputable section

open CategoryTheory

namespace FoamCat.GenFamily.IsNormalised

variable {k : Type} [Field k] [CharZero k] {r : ℕ} {C : Type*} [Category C] [Preadditive C]
  [Linear k C] {F : GenFamily C r} (hF : F.IsNormalised k) {i j : Fin r} {a c c' : ℕ}
  {t t' : Fin r → ℤ} {m m' m₁ m₂ m₃ : Fin r → ℕ}

include hF

/-- A cup does not kill what comes before it. -/
theorem eq_zero_of_comp_cup {X : C} {f : X ⟶ F.obj t m} (h : a ≤ m i) (hs : IsTurnStep i m m')
    (h0 : f ≫ F.cup t h hs = 0) : f = 0 := by
  have := congrArg (· ≫ F.cap t h hs) h0
  simp only [Category.assoc, hF.circle t h hs, Linear.comp_smul, Category.comp_id,
    Limits.zero_comp, smul_eq_zero] at this
  exact this.resolve_left two_ne_zero

/-- A cup at an object that is not zero is not zero. -/
theorem cup_ne_zero (hne : 𝟙 (F.obj t m) ≠ 0) (h : a ≤ m i) (hs : IsTurnStep i m m') :
    F.cup t h hs ≠ 0 :=
  fun h0 => hne (hF.eq_zero_of_comp_cup h hs ((Category.id_comp _).trans h0))

omit [CharZero k] in
/-- Between two neighbouring strands a dotted circle is a multiple of the dot on the strand. -/
theorem bubble_succ (h : a + 1 ≤ m i) (hs : IsTurnStep i m m') (hd : IsDotStep i t t')
    (h₁ : a < m' i) (h₂ : a + 1 < m' i) (hx : a < m i) {α β : k}
    (e : F.dot m' h₁ hd + F.dot m' h₂ hd =
      α • (F.dot m' h₁ hd ≫ F.cap t' (Nat.le_of_succ_le h) hs ≫
          F.cup t' (Nat.le_of_succ_le h) hs) +
        β • (F.cap t (Nat.le_of_succ_le h) hs ≫ F.cup t (Nat.le_of_succ_le h) hs ≫
          F.dot m' h₁ hd)) :
    F.cup t h hs ≫ F.dot m' h₂ hd ≫ F.cap t' h hs = (α + β - 2) • F.dot m hx hd := by
  have hm := hs.self
  have p₁ : F.cup t h hs ≫ F.dot m' h₁ hd = F.dot m hx hd ≫ F.cup t' h hs :=
    (hF.dot_cup (if_neg fun h => by omega).symm h hs hx h₁ hd).symm
  have p₂ : F.cup t (Nat.le_of_succ_le h) hs ≫ F.dot m' h₁ hd ≫ F.cap t' h hs =
      F.dot m hx hd := by
    have h₃ : a + 2 < m' i := by omega
    rw [← Category.assoc, hF.dotCup (Nat.le_of_succ_le h) hs hd h₁ h₂, Category.assoc,
      hF.dotCap h hs hd h₂ h₃, ← Category.assoc,
      ← hF.dot_cup (if_pos ⟨rfl, le_rfl⟩).symm (Nat.le_of_succ_le h) hs hx h₃ hd, Category.assoc,
      hF.zigzag t' h hs, Category.comp_id]
  have e' := congrArg (fun f => F.cup t h hs ≫ f ≫ F.cap t' h hs) e
  simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul,
    Category.assoc] at e'
  rw [reassoc_of% p₁, hF.circle t' h hs, reassoc_of% p₁, hF.zigzag t' h hs,
    reassoc_of% (hF.zigzag' t h hs), p₂, Category.comp_id,
    hF.zigzag' t' h hs, Category.comp_id] at e'
  simp only [Linear.comp_smul, Category.comp_id] at e'
  rw [eq_sub_of_add_eq' e', sub_smul, add_smul]

omit [CharZero k] in
/-- The same for the circle on the left of the strand. -/
theorem bubble_self (h : a + 1 ≤ m i) (hs : IsTurnStep i m m') (hd : IsDotStep i t t')
    (h₁ : a < m' i) (h₂ : a + 1 < m' i) (h₃ : a + 2 < m' i) (hx : a < m i) {α β : k}
    (e : F.dot m' h₂ hd + F.dot m' h₃ hd =
      α • (F.dot m' h₂ hd ≫ F.cap t' h hs ≫ F.cup t' h hs) +
        β • (F.cap t h hs ≫ F.cup t h hs ≫ F.dot m' h₂ hd)) :
    F.cup t (Nat.le_of_succ_le h) hs ≫ F.dot m' h₁ hd ≫ F.cap t' (Nat.le_of_succ_le h) hs =
      (α + β - 2) • F.dot m hx hd := by
  have ha := Nat.le_of_succ_le h
  have p₁ : F.cup t ha hs ≫ F.dot m' h₂ hd = F.cup t ha hs ≫ F.dot m' h₁ hd :=
    (hF.dotCup ha hs hd h₁ h₂).symm
  have p₂ : F.cup t ha hs ≫ F.dot m' h₃ hd = F.dot m hx hd ≫ F.cup t' ha hs :=
    (hF.dot_cup (if_pos ⟨rfl, le_rfl⟩).symm ha hs hx h₃ hd).symm
  have p₃ : F.cup t ha hs ≫ F.dot m' h₂ hd ≫ F.cap t' h hs = F.dot m hx hd := by
    rw [hF.dotCap h hs hd h₂ h₃, reassoc_of% p₂, hF.zigzag t' h hs, Category.comp_id]
  have p₄ : F.cup t h hs ≫ F.dot m' h₂ hd ≫ F.cap t' ha hs = F.dot m hx hd := by
    rw [← hF.dotCap ha hs hd h₁ h₂, ← Category.assoc,
      ← hF.dot_cup (if_neg fun h => by omega).symm h hs hx h₁ hd, Category.assoc,
      hF.zigzag' t' h hs, Category.comp_id]
  have e' := congrArg (fun f => F.cup t ha hs ≫ f ≫ F.cap t' ha hs) e
  simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp, Linear.comp_smul,
    Category.assoc] at e'
  rw [reassoc_of% p₁, reassoc_of% p₂, hF.circle t' ha hs, reassoc_of% (hF.zigzag t h hs),
    hF.zigzag' t' h hs, p₄] at e'
  simp only [Linear.comp_smul, Category.comp_id, p₃] at e'
  rw [eq_sub_of_add_eq e', sub_smul, add_smul]

omit [CharZero k] in
/-- A dot before a cup gives the dotted circle followed by the cup, by the weights of the neck. -/
theorem cup_dot_eq (h : a ≤ m i) (hs : IsTurnStep i m m') (hd : IsDotStep i t t')
    (h₁ : a < m' i) (h₂ : a + 1 < m' i) {α β : k}
    (e : F.dot m' h₁ hd + F.dot m' h₂ hd =
      α • (F.dot m' h₁ hd ≫ F.cap t' h hs ≫ F.cup t' h hs) +
        β • (F.cap t h hs ≫ F.cup t h hs ≫ F.dot m' h₁ hd)) :
    ((2 - 2 * β : k) • (F.cup t h hs ≫ F.dot m' h₁ hd) =
        α • ((F.cup t h hs ≫ F.dot m' h₁ hd ≫ F.cap t' h hs) ≫ F.cup t' h hs)) ∧
      ((2 - 2 * α : k) • (F.dot m' h₁ hd ≫ F.cap t' h hs) =
        β • (F.cap t h hs ≫ F.cup t h hs ≫ F.dot m' h₁ hd ≫ F.cap t' h hs)) := by
  constructor
  · have e' := congrArg (F.cup t h hs ≫ ·) e
    simp only [Preadditive.comp_add, Linear.comp_smul, ← hF.dotCup h hs hd h₁ h₂] at e'
    rw [reassoc_of% (hF.circle t h hs), Linear.smul_comp, Category.id_comp, smul_smul] at e'
    rw [sub_smul, two_smul, e', Category.assoc, Category.assoc, mul_comm β, add_sub_cancel_right]
  · have e' := congrArg (· ≫ F.cap t' h hs) e
    simp only [Preadditive.add_comp, Linear.smul_comp, Category.assoc, hF.circle t' h hs,
      Linear.comp_smul, Category.comp_id, smul_smul, ← hF.dotCap h hs hd h₁ h₂] at e'
    rw [sub_smul, two_smul, e', mul_comm α, add_sub_cancel_left]

/-- A dotted circle next to a strand vanishes. -/
theorem bubble_eq_zero_pos (h : a + 1 ≤ m i) (hs : IsTurnStep i m m') (hd : IsDotStep i t t')
    (h₁ : a < m' i) (h₂ : a + 1 < m' i) :
    F.cup t (Nat.le_of_succ_le h) hs ≫ F.dot m' h₁ hd ≫ F.cap t' (Nat.le_of_succ_le h) hs = 0 ∧
      F.cup t h hs ≫ F.dot m' h₂ hd ≫ F.cap t' h hs = 0 := by
  have ha := Nat.le_of_succ_le h
  have hx : a < m i := h
  have h₃ : a + 2 < m' i := by rw [hs.self]; omega
  obtain ⟨α, β, e⟩ := hF.neck ha hs hd h₁ h₂
  obtain ⟨α', β', e'⟩ := hF.neck h hs hd h₂ h₃
  obtain ⟨L₁, L₂⟩ := hF.cup_dot_eq ha hs hd h₁ h₂ e
  obtain ⟨L₁', -⟩ := hF.cup_dot_eq h hs hd h₂ h₃ e'
  have hc := hF.bubble_self h hs hd h₁ h₂ h₃ hx e'
  have hc' := hF.bubble_succ h hs hd h₁ h₂ hx e
  -- a dotted circle that is not zero has weights with sum one
  have sum_one : ∀ {b : ℕ} (hb : b ≤ m i) (hb₁ : b < m' i) {γ δ : k},
      (2 - 2 * δ : k) • (F.cup t hb hs ≫ F.dot m' hb₁ hd) =
        γ • ((F.cup t hb hs ≫ F.dot m' hb₁ hd ≫ F.cap t' hb hs) ≫ F.cup t' hb hs) →
      F.cup t hb hs ≫ F.dot m' hb₁ hd ≫ F.cap t' hb hs ≠ 0 → γ + δ = 1 := by
    intro b hb hb₁ γ δ L hne
    have L' := congrArg (· ≫ F.cap t' hb hs) L
    simp only [Linear.smul_comp, Category.assoc, hF.circle t' hb hs, Linear.comp_smul,
      Category.comp_id, smul_smul] at L'
    linear_combination (-(1 : k) / 2) * smul_left_injective k hne L'
  have first : F.cup t ha hs ≫ F.dot m' h₁ hd ≫ F.cap t' ha hs = 0 := by
    by_contra hne
    have hsum := sum_one ha h₁ L₁ hne
    have hX : F.dot m hx hd ≠ 0 := fun h0 => hne (by rw [hc, h0, smul_zero])
    rw [hsum, show (1 : k) - 2 = -1 by norm_num] at hc'
    have hne' : F.cup t h hs ≫ F.dot m' h₂ hd ≫ F.cap t' h hs ≠ 0 := by
      rw [hc', neg_smul, one_smul, neg_ne_zero]
      exact hX
    rw [sum_one h h₂ L₁' hne', show (1 : k) - 2 = -1 by norm_num, neg_smul, one_smul] at hc
    rw [hc] at L₁ L₂
    have p₁ : F.cup t ha hs ≫ F.dot m' h₁ hd ≫ F.cap t' h hs = F.dot m hx hd := by
      rw [← Category.assoc, hF.dotCup ha hs hd h₁ h₂, Category.assoc,
        hF.dotCap h hs hd h₂ h₃, ← Category.assoc,
        ← hF.dot_cup (if_pos ⟨rfl, le_rfl⟩).symm ha hs hx h₃ hd, Category.assoc,
        hF.zigzag t' h hs, Category.comp_id]
    have p₂ : F.cup t h hs ≫ F.dot m' h₁ hd ≫ F.cap t' ha hs = F.dot m hx hd := by
      rw [← Category.assoc, ← hF.dot_cup (if_neg fun h => by omega).symm h hs hx h₁ hd,
        Category.assoc, hF.zigzag' t' h hs, Category.comp_id]
    have A := congrArg (· ≫ F.cap t' h hs) L₁
    simp only [Linear.smul_comp, Category.assoc, Preadditive.neg_comp, hF.zigzag t' h hs,
      Category.comp_id, p₁, ← neg_smul, smul_neg] at A
    have B := congrArg (F.cup t h hs ≫ ·) L₂
    simp only [Linear.comp_smul, p₂, Preadditive.comp_neg, reassoc_of% (hF.zigzag' t h hs),
      ← neg_smul, smul_neg] at B
    have A' := smul_left_injective k hX A
    have B' := smul_left_injective k hX B
    exact one_ne_zero
      (by linear_combination (1 / 3 : k) * A' + (1 / 3 : k) * B' + (1 / 3 : k) * hsum : (1 : k) = 0)
  refine ⟨first, ?_⟩
  by_contra hne
  have hX : F.dot m hx hd ≠ 0 := fun h0 => hne (by rw [hc', h0, smul_zero])
  rw [sum_one h h₂ L₁' hne, first, eq_comm, smul_eq_zero, or_iff_left hX] at hc
  norm_num at hc

/-- **A dotted circle vanishes.** -/
theorem bubble_eq_zero (h : a ≤ m i) (hs : IsTurnStep i m m') (hd : IsDotStep i t t')
    (h₁ : a < m' i) : F.cup t h hs ≫ F.dot m' h₁ hd ≫ F.cap t' h hs = 0 := by
  have hm := hs.self
  rcases Nat.lt_or_ge a (m i) with hlt | hge
  · exact (hF.bubble_eq_zero_pos hlt hs hd h₁ (by omega)).1
  rcases Nat.eq_zero_or_pos a with rfl | hpos
  · -- no strand: one more cup moves the circle next to two
    have hs' := isTurnStep_addTwo m' i
    have h2 : 2 ≤ m' i := by omega
    obtain ⟨x, hx⟩ := hF.cap_cup (c' := 2) t' rfl le_rfl h h hs (Nat.zero_le _) h2 hs'
    obtain ⟨y, hy⟩ := hF.cup_cup (c' := 2) t rfl le_rfl h h hs (Nat.zero_le _) h2 hs'
    have h1' : 0 < addTwo m' i i := by rw [hs'.self]; omega
    refine hF.eq_zero_of_comp_cup h hs ?_
    rw [Category.assoc, Category.assoc, hx]
    simp only [Linear.comp_smul]
    rw [reassoc_of% (hF.dot_cup (p := 0) (if_neg fun h => by omega).symm h2 hs' h₁ h1' hd),
      reassoc_of% hy]
    simp only [Linear.smul_comp, Category.assoc,
      (hF.bubble_eq_zero_pos (show 0 + 1 ≤ m' i by omega) hs' hd h1'
        (by rw [hs'.self]; omega)).1, Limits.comp_zero, smul_zero]
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hpos
    exact (hF.bubble_eq_zero_pos (a := b) h hs hd (by omega) h₁).2

/-- **The neck relation is exact.** -/
theorem neck_exact (h : a ≤ m i) (hs : IsTurnStep i m m') (hd : IsDotStep i t t')
    (h₁ : a < m' i) (h₂ : a + 1 < m' i) :
    F.dot m' h₁ hd + F.dot m' h₂ hd =
      F.dot m' h₁ hd ≫ F.cap t' h hs ≫ F.cup t' h hs +
        F.cap t h hs ≫ F.cup t h hs ≫ F.dot m' h₁ hd := by
  obtain ⟨α, β, e⟩ := hF.neck h hs hd h₁ h₂
  obtain ⟨L₁, L₂⟩ := hF.cup_dot_eq h hs hd h₁ h₂ e
  rw [hF.bubble_eq_zero h hs hd h₁, Limits.zero_comp, smul_zero,
    show (2 - 2 * β : k) = 2 * (1 - β) by ring, mul_smul, smul_eq_zero,
    or_iff_right two_ne_zero, sub_smul, one_smul, sub_eq_zero] at L₁
  rw [hF.bubble_eq_zero h hs hd h₁, Limits.comp_zero, smul_zero,
    show (2 - 2 * α : k) = 2 * (1 - α) by ring, mul_smul, smul_eq_zero,
    or_iff_right two_ne_zero, sub_smul, one_smul, sub_eq_zero] at L₂
  rw [e, ← Category.assoc (F.dot m' h₁ hd), ← Linear.smul_comp, ← L₂, ← Linear.comp_smul,
    ← L₁]

/-- Cups side by side in one place commute exactly, and so a cup on the left of a cap with it. -/
theorem cup_cup_and_cup_cap (hne : 𝟙 (F.obj t m) ≠ 0) (hc₀ : c' = c + 2) (hac : a ≤ c)
    (ha : a ≤ m i) (hc : c ≤ m i) (hs : IsTurnStep i m m₁) (ha' : a ≤ m₁ i) (hc' : c' ≤ m₁ i)
    (hs' : IsTurnStep i m₁ m₃) :
    F.cup t ha hs ≫ F.cup t hc' hs' = F.cup t hc hs ≫ F.cup t ha' hs' ∧
      F.cup t ha' hs' ≫ F.cap t hc' hs' = F.cap t hc hs ≫ F.cup t ha hs := by
  have hm := hs.self
  have hb := hF.cup_ne_zero hne ha hs
  -- the unit of a cap follows from that of the cups
  have mixed : ∀ {c c' : ℕ} (hc₀ : c' = c + 2) (hac : a ≤ c) (hc : c ≤ m i) (hc' : c' ≤ m₁ i),
      F.cup t ha hs ≫ F.cup t hc' hs' = F.cup t hc hs ≫ F.cup t ha' hs' →
        F.cup t ha' hs' ≫ F.cap t hc' hs' = F.cap t hc hs ≫ F.cup t ha hs := by
    intro c c' hc₀ hac hc hc' e
    obtain ⟨x, hx⟩ := hF.cup_cap t hc₀ hac ha hc hs ha' hc' hs'
    have h := congrArg (· ≫ F.cap t hc' hs') e
    simp only [Category.assoc, hF.circle t hc' hs', hx, Linear.comp_smul, Category.comp_id,
      reassoc_of% (hF.circle t hc hs), Linear.smul_comp, Category.id_comp, smul_smul] at h
    have h1 : (x : k) * 2 = 2 := smul_left_injective k hb h.symm
    rw [hx, mul_right_cancel₀ two_ne_zero (h1.trans (one_mul 2).symm), one_smul]
  suffices key : ∀ q (hc : a + q ≤ m i) (hc' : a + q + 2 ≤ m₁ i),
      F.cup t ha hs ≫ F.cup t hc' hs' = F.cup t hc hs ≫ F.cup t ha' hs' by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hac
    subst hc₀
    exact ⟨key q hc hc', mixed rfl hac hc hc' (key q hc hc')⟩
  intro q
  induction q with
  | zero =>
    intro hc hc'
    obtain ⟨x, hx⟩ := hF.cup_cup t (c := a) rfl le_rfl ha ha hs ha' hc' hs'
    have h₁ : a + 1 ≤ m₁ i := by omega
    have h := congrArg (· ≫ F.cap t h₁ hs') hx
    simp only [Category.assoc, Linear.smul_comp, hF.zigzag t h₁ hs',
      hF.zigzag' t (show a + 1 + 1 ≤ m₁ i from hc') hs', Category.comp_id] at h
    have h1 : (x : k) = 1 := smul_left_injective k hb ((one_smul k _).trans h).symm
    refine hx.trans ?_
    rw [h1, one_smul]
  | succ q ih =>
    intro hc hc'
    obtain ⟨x, hx⟩ := hF.cup_cup t (c := a + (q + 1)) rfl (by omega) ha hc hs ha' hc' hs'
    have h₁ : a + q + 2 ≤ m₁ i := by omega
    have h₂ : a + q + 2 + 1 ≤ m₁ i := by omega
    have h := congrArg (· ≫ F.cap t h₁ hs') hx
    simp only [Category.assoc, Linear.smul_comp,
      mixed rfl (by omega) (show a + q ≤ m i by omega) h₁ (ih (by omega) h₁)] at h
    have z : F.cup t hc' hs' ≫ F.cap t h₁ hs' = 𝟙 _ :=
      (hF.zigzag' t h₂ hs' : _)
    have z' : F.cup t hc hs ≫ F.cap t (show a + q ≤ m i by omega) hs = 𝟙 _ := hF.zigzag' t hc hs
    rw [z, reassoc_of% z', Category.comp_id] at h
    have h1 : (x : k) = 1 := smul_left_injective k hb ((one_smul k _).trans h).symm
    rw [hx, h1, one_smul]

/-- Cups side by side in one place commute exactly. -/
theorem cup_cup_exact (hc₀ : c' = c + 2) (hac : a ≤ c)
    (ha : a ≤ m i) (hc : c ≤ m i) (hs : IsTurnStep i m m₁) (ha' : a ≤ m₁ i) (hc' : c' ≤ m₁ i)
    (hs' : IsTurnStep i m₁ m₃) :
    F.cup t ha hs ≫ F.cup t hc' hs' = F.cup t hc hs ≫ F.cup t ha' hs' := by
  by_cases hne : 𝟙 (F.obj t m) = 0
  · rw [← Category.id_comp (F.cup t ha hs), ← Category.id_comp (F.cup t hc hs), hne]
    simp
  · exact (hF.cup_cup_and_cup_cap hne hc₀ hac ha hc hs ha' hc' hs').1

/-- A cup on the left of a cap commutes with it exactly. -/
theorem cup_cap_exact (hc₀ : c' = c + 2) (hac : a ≤ c)
    (ha : a ≤ m i) (hc : c ≤ m i) (hs : IsTurnStep i m m₁) (ha' : a ≤ m₁ i) (hc' : c' ≤ m₁ i)
    (hs' : IsTurnStep i m₁ m₃) :
    F.cup t ha' hs' ≫ F.cap t hc' hs' = F.cap t hc hs ≫ F.cup t ha hs := by
  by_cases hne : 𝟙 (F.obj t m) = 0
  · obtain ⟨x, hx⟩ := hF.cup_cap t hc₀ hac ha hc hs ha' hc' hs'
    rw [hx, ← Category.comp_id (F.cap t hc hs), hne]
    simp
  · exact (hF.cup_cup_and_cup_cap hne hc₀ hac ha hc hs ha' hc' hs').2

/-- A cap on the left of a cup commutes with it exactly. -/
theorem cap_cup_exact (hc₀ : c' = c + 2) (hac : a ≤ c)
    (ha : a ≤ m i) (hc : c ≤ m i) (hs : IsTurnStep i m m₁) (ha' : a ≤ m₁ i) (hc' : c' ≤ m₁ i)
    (hs' : IsTurnStep i m₁ m₃) :
    F.cap t ha hs ≫ F.cup t hc hs = F.cup t hc' hs' ≫ F.cap t ha' hs' := by
  obtain ⟨x, hx⟩ := hF.cap_cup t hc₀ hac ha hc hs ha' hc' hs'
  by_cases hne : 𝟙 (F.obj t m) = 0
  · rw [← Category.comp_id (F.cap t ha hs), hne, Limits.comp_zero, Limits.zero_comp] at hx ⊢
    rw [eq_comm, smul_eq_zero, or_iff_right (Units.ne_zero x)] at hx
    exact hx.symm
  have h := congrArg (F.cup t ha hs ≫ ·) hx
  simp only [Linear.comp_smul, reassoc_of% (hF.circle t ha hs),
    reassoc_of% (hF.cup_cup_exact hc₀ hac ha hc hs ha' hc' hs' (t := t)),
    hF.circle t ha' hs', Linear.smul_comp, Category.id_comp, Category.comp_id, smul_smul] at h
  have h1 : (x : k) * 2 = 2 := smul_left_injective k (hF.cup_ne_zero hne hc hs) h.symm
  rw [hx, mul_right_cancel₀ two_ne_zero (h1.trans (one_mul 2).symm), one_smul]

/-- Caps side by side in one place commute exactly. -/
theorem cap_cap_exact (hc₀ : c' = c + 2) (hac : a ≤ c)
    (ha : a ≤ m i) (hc : c ≤ m i) (hs : IsTurnStep i m m₁) (ha' : a ≤ m₁ i) (hc' : c' ≤ m₁ i)
    (hs' : IsTurnStep i m₁ m₃) :
    F.cap t ha' hs' ≫ F.cap t hc hs = F.cap t hc' hs' ≫ F.cap t ha hs := by
  by_cases hne : 𝟙 (F.obj t m) = 0
  · rw [← Category.comp_id (F.cap t hc hs), ← Category.comp_id (F.cap t ha hs), hne]
    simp
  obtain ⟨x, hx⟩ := hF.cap_cap t hc₀ hac ha hc hs ha' hc' hs'
  have h := congrArg (fun f => F.cup t hc hs ≫ F.cup t ha' hs' ≫ f) hx
  simp only [Linear.comp_smul, reassoc_of% (hF.circle t ha' hs'), Linear.smul_comp,
    Category.id_comp, reassoc_of% (hF.cup_cap_exact hc₀ hac ha hc hs ha' hc' hs' (t := t)),
    hF.circle t hc hs, reassoc_of% (hF.circle t hc hs), hF.circle t ha hs, smul_smul] at h
  have h1 : (x : k) * (2 * 2) = 2 * 2 :=
    (mul_assoc _ _ _).symm.trans (smul_left_injective k hne h.symm)
  rw [hx, mul_right_cancel₀ (mul_ne_zero two_ne_zero two_ne_zero)
    (h1.trans (one_mul _).symm), one_smul]

/-- In two places a unit that serves for cups at one pair of strands serves for all. -/
theorem cup_cup_step (hne : 𝟙 (F.obj t m) ≠ 0) (hij : i ≠ j) (ha : a ≤ m i) (hc : c + 1 ≤ m j)
    (hi : IsTurnStep i m m₁) (hj : IsTurnStep j m m₂) (ha' : a ≤ m₂ i) (hc' : c + 1 ≤ m₁ j)
    (hi' : IsTurnStep i m₂ m₃) (hj' : IsTurnStep j m₁ m₃) {x : k}
    (hx : F.cup t ha hi ≫ F.cup t (Nat.le_of_succ_le hc') hj' =
      x • (F.cup t (Nat.le_of_succ_le hc) hj ≫ F.cup t ha' hi')) :
    F.cup t ha hi ≫ F.cup t hc' hj' = x • (F.cup t hc hj ≫ F.cup t ha' hi') := by
  obtain ⟨y, hy⟩ := hF.cup_cap_comm t hij ha (Nat.le_of_succ_le hc) hi hj ha'
    (Nat.le_of_succ_le hc') hi' hj'
  obtain ⟨x', hx'⟩ := hF.cup_cup_comm t hij ha hc hi hj ha' hc' hi' hj'
  have hb := hF.cup_ne_zero hne ha hi
  have h := congrArg (· ≫ F.cap t (Nat.le_of_succ_le hc') hj') hx
  simp only [Category.assoc, Linear.smul_comp, hy, hF.circle t (Nat.le_of_succ_le hc') hj',
    Linear.comp_smul, reassoc_of% (hF.circle t (Nat.le_of_succ_le hc) hj), Category.id_comp,
    Category.comp_id, smul_smul] at h
  have h' := congrArg (· ≫ F.cap t (Nat.le_of_succ_le hc') hj') hx'
  simp only [Category.assoc, Linear.smul_comp, hy, hF.zigzag' t hc' hj', Linear.comp_smul,
    reassoc_of% (hF.zigzag' t hc hj), Category.comp_id, smul_smul] at h'
  have h₁ : (2 : k) = x * (y * 2) := by
    refine smul_left_injective k hb (h.trans ?_)
    simp
  have h₂ : (1 : k) = x' * y := smul_left_injective k hb ((one_smul k _).trans h')
  have h3 : (x' : k) = x := by
    refine mul_right_cancel₀ (Units.ne_zero y) ?_
    linear_combination -h₂ + (1 / 2 : k) * h₁
  rw [hx', h3]

/-- **In two places one unit for each square serves for all cups.** -/
theorem exists_square (t : Fin r → ℤ) (m : Fin r → ℕ) (hij : i ≠ j) :
    ∃ K : kˣ, ∀ {a c : ℕ} {m₁ m₂ m₃ : Fin r → ℕ} (ha : a ≤ m i) (hc : c ≤ m j)
      (hi : IsTurnStep i m m₁) (hj : IsTurnStep j m m₂) (ha' : a ≤ m₂ i) (hc' : c ≤ m₁ j)
      (hi' : IsTurnStep i m₂ m₃) (hj' : IsTurnStep j m₁ m₃),
      F.cup t ha hi ≫ F.cup t hc' hj' = (K : k) • (F.cup t hc hj ≫ F.cup t ha' hi') := by
  by_cases hne : 𝟙 (F.obj t m) = 0
  · refine ⟨1, fun {a c m₁ m₂ m₃} ha hc hi hj ha' hc' hi' hj' => ?_⟩
    rw [← Category.id_comp (F.cup t ha hi), ← Category.id_comp (F.cup t hc hj), hne]
    simp
  have h₁ := isTurnStep_addTwo m i
  have h₂ := isTurnStep_addTwo m j
  have h₁' : IsTurnStep i (addTwo m j) (addTwo (addTwo m i) j) := by
    constructor
    · rw [(isTurnStep_addTwo (addTwo m i) j).other i hij, h₁.self, h₂.other i hij]
    · intro l hl
      rcases eq_or_ne l j with rfl | hlj
      · rw [(isTurnStep_addTwo (addTwo m i) l).self, h₂.self, h₁.other l hl]
      · rw [(isTurnStep_addTwo (addTwo m i) j).other l hlj, h₁.other l hl, h₂.other l hlj]
  obtain ⟨K, hK⟩ := hF.cup_cup_comm t hij (Nat.zero_le _) (Nat.zero_le _) h₁ h₂ (Nat.zero_le _)
    (Nat.zero_le _) h₁' (isTurnStep_addTwo (addTwo m i) j)
  refine ⟨K, fun {a c m₁ m₂ m₃} ha hc hi hj ha' hc' hi' hj' => ?_⟩
  obtain rfl := hi.eq_addTwo
  obtain rfl := hj.eq_addTwo
  obtain rfl := hj'.eq_addTwo
  -- first the strands in the place of `i`, then those in the place of `j`
  have first : F.cup t ha hi ≫ F.cup t (Nat.zero_le _) hj' =
      (K : k) • (F.cup t (Nat.zero_le _) hj ≫ F.cup t ha' hi') := by
    induction a with
    | zero => exact hK
    | succ a ih =>
      have e := ih (Nat.le_of_succ_le ha) (Nat.le_of_succ_le ha')
      have e' : F.cup t (Nat.zero_le _) hj ≫ F.cup t (Nat.le_of_succ_le ha') hi' =
          ((K⁻¹ : kˣ) : k) • (F.cup t (Nat.le_of_succ_le ha) hi ≫ F.cup t (Nat.zero_le _) hj') := by
        rw [e, smul_smul, Units.inv_mul, one_smul]
      rw [hF.cup_cup_step hne (Ne.symm hij) (Nat.zero_le _) ha hj hi (Nat.zero_le _) ha' hj' hi' e',
        smul_smul, Units.mul_inv, one_smul]
  induction c with
  | zero => exact first
  | succ c ih =>
    exact hF.cup_cup_step hne hij ha hc hi hj ha' hc' hi' hj'
      (ih (Nat.le_of_succ_le hc) (Nat.le_of_succ_le hc'))

/-- The unit of a cup and a cap in two places is inverse to that of the cups. -/
theorem cup_cap_of_square (hij : i ≠ j) (ha : a ≤ m i) (hc : c ≤ m j)
    (hi : IsTurnStep i m m₁) (hj : IsTurnStep j m m₂) (ha' : a ≤ m₂ i) (hc' : c ≤ m₁ j)
    (hi' : IsTurnStep i m₂ m₃) (hj' : IsTurnStep j m₁ m₃) {K : kˣ}
    (hK : F.cup t ha hi ≫ F.cup t hc' hj' = (K : k) • (F.cup t hc hj ≫ F.cup t ha' hi')) :
    F.cup t ha' hi' ≫ F.cap t hc' hj' =
      ((K⁻¹ : kˣ) : k) • (F.cap t hc hj ≫ F.cup t ha hi) := by
  obtain ⟨y, hy⟩ := hF.cup_cap_comm t hij ha hc hi hj ha' hc' hi' hj'
  by_cases hne : 𝟙 (F.obj t m) = 0
  · rw [hy, ← Category.comp_id (F.cap t hc hj), hne]
    simp
  have h := congrArg (· ≫ F.cap t hc' hj') hK
  simp only [Category.assoc, Linear.smul_comp, hy, hF.circle t hc' hj', Linear.comp_smul,
    reassoc_of% (hF.circle t hc hj), Category.id_comp, Category.comp_id, smul_smul] at h
  have := smul_left_injective k (hF.cup_ne_zero hne ha hi) h
  have h1 : (K * y : kˣ) = 1 := Units.ext (mul_right_cancel₀ (two_ne_zero (α := k)) (by
    rw [Units.val_mul, Units.val_one]
    linear_combination -this))
  rw [hy, eq_inv_of_mul_eq_one_right h1]

/-- The unit of caps in two places is that of the cups. -/
theorem cap_cap_of_square (hij : i ≠ j) (ha : a ≤ m i) (hc : c ≤ m j)
    (hi : IsTurnStep i m m₁) (hj : IsTurnStep j m m₂) (ha' : a ≤ m₂ i) (hc' : c ≤ m₁ j)
    (hi' : IsTurnStep i m₂ m₃) (hj' : IsTurnStep j m₁ m₃) {K : kˣ}
    (hK : F.cup t ha hi ≫ F.cup t hc' hj' = (K : k) • (F.cup t hc hj ≫ F.cup t ha' hi')) :
    F.cap t ha' hi' ≫ F.cap t hc hj = (K : k) • (F.cap t hc' hj' ≫ F.cap t ha hi) := by
  by_cases hne : 𝟙 (F.obj t m) = 0
  · rw [← Category.comp_id (F.cap t hc hj), ← Category.comp_id (F.cap t ha hi), hne]
    simp
  obtain ⟨y, hy⟩ := hF.cap_cap_comm t hij ha hc hi hj ha' hc' hi' hj'
  have hK' : F.cup t hc hj ≫ F.cup t ha' hi' =
      ((K⁻¹ : kˣ) : k) • (F.cup t ha hi ≫ F.cup t hc' hj') := by
    rw [hK, smul_smul, Units.inv_mul, one_smul]
  have h := congrArg (fun f => F.cup t hc hj ≫ F.cup t ha' hi' ≫ f) hy
  simp only [reassoc_of% (hF.circle t ha' hi'), Linear.comp_smul, Linear.smul_comp,
    Category.id_comp, hF.circle t hc hj, smul_smul] at h
  rw [reassoc_of% hK'] at h
  simp only [Linear.smul_comp, Category.assoc, reassoc_of% (hF.circle t hc' hj'), Linear.comp_smul,
    Category.id_comp, hF.circle t ha hi, smul_smul] at h
  have h1 : (y : k) = K := by
    refine mul_right_cancel₀ (Units.ne_zero K⁻¹) ?_
    have := smul_left_injective k hne h
    rw [Units.mul_inv]
    linear_combination (-1 / 4 : k) * this
  rw [hy, h1]

end FoamCat.GenFamily.IsNormalised
