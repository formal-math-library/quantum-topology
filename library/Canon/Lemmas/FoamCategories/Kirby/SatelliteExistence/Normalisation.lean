import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.Turnbacks
import Mathlib.Algebra.CharZero.Defs

/-!
# Normalising circles and zigzags

A family whose laws hold up to units becomes one with exact circles and zigzags: the scalar of a
cup is the product of the ratios of zigzag and circle along the places to its left, the scalar of
a cap is fixed by the circle. A dot that is not zero forces these scalars to agree at its two ends.

## Main results

* `FoamCat.GenFamily.IsExactUpToUnits.exists_isNormalised`.
-/

noncomputable section

open CategoryTheory

namespace FoamCat.GenFamily

variable {k : Type} [Field k] {r : ℕ} {C : Type*} [Category C]
  {F : GenFamily C r}

section Congr

variable {i : Fin r} {a A B : ℕ} {t : Fin r → ℤ} {m m' : Fin r → ℕ}

/-- The cup, by any names of the strands at its sides. -/
theorem cup_eq (h : a ≤ m i) (hs : IsTurnStep i m m') (hA : A = a) (hn hm hd ho) :
    F.cup t h hs = F.gen (t := t) (t' := t) (m := m) (m' := m') i .cup A B hn hm hd ho := by
  subst hA
  obtain rfl : B = m i - A := by simp [DottedTLGen.dom] at hn; omega
  rfl

/-- The cap, by any names of the strands at its sides. -/
theorem cap_eq (h : a ≤ m i) (hs : IsTurnStep i m m') (hA : A = a) (hn hm hd ho) :
    F.cap t h hs = F.gen (t := t) (t' := t) (m := m') (m' := m) i .cap A B hn hm hd ho := by
  subst hA
  obtain rfl : B = m i - A := by simp [DottedTLGen.cod] at hm; omega
  rfl

/-- The dot, by any names of the strands at its sides. -/
theorem dot_eq {t' : Fin r → ℤ} (h : a < m i) (hs : IsDotStep i t t') (hA : A = a)
    (hn hm hd ho) :
    F.dot m h hs = F.gen (t := t) (t' := t') (m := m) (m' := m) i .dot A B hn hm hd ho := by
  subst hA
  obtain rfl : B = m i - (A + 1) := by simp [DottedTLGen.dom] at hn; omega
  rfl

end Congr

variable [Preadditive C] [Linear k C]

/-- Endomorphisms of a zero object are equal. -/
theorem endo_eq_of_id_eq_zero {X : C} (h : 𝟙 X = 0) (f g : X ⟶ X) : f = g := by
  rw [← Category.comp_id f, ← Category.comp_id g, h, Limits.comp_zero, Limits.comp_zero]

omit [Category C] [Preadditive C] [Linear k C] in
/-- Maps related by a unit stay so when multiplied by units. -/
theorem exists_unit_smul_comp {D : Type*} [Category D] [Preadditive D] [Linear k D] {X Y Y' Z : D}
    {A : X ⟶ Y} {B : Y ⟶ Z} {A' : X ⟶ Y'} {B' : Y' ⟶ Z}
    (h : ∃ x : kˣ, A ≫ B = (x : k) • (A' ≫ B')) (c₁ c₂ c₃ c₄ : kˣ) :
    ∃ x : kˣ, ((c₁ : k) • A) ≫ ((c₂ : k) • B) = (x : k) • (((c₃ : k) • A') ≫ ((c₄ : k) • B')) := by
  obtain ⟨x, hx⟩ := h
  refine ⟨c₁ * c₂ * x * (c₃ * c₄)⁻¹, ?_⟩
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, hx, ← Units.val_mul]
  congr 2
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

namespace IsExactUpToUnits

variable (hF : F.IsExactUpToUnits k)

include hF

/-- A dot passes a cup exactly. -/
theorem dot_cup {i j : Fin r} {a p p' : ℕ} {t t' : Fin r → ℤ} {m m' : Fin r → ℕ}
    (hp₀ : p' = pastTurn i j a p) (h : a ≤ m i) (hs : IsTurnStep i m m') (hp : p < m j)
    (hp' : p' < m' j) (hd : IsDotStep j t t') :
    F.dot m hp hd ≫ F.cup t' h hs = F.cup t h hs ≫ F.dot m' hp' hd := by
  have hs' := hs.self
  subst hp₀
  by_cases hij : j = i
  · subst hij
    by_cases hap : a ≤ p
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hap
      have e : pastTurn j j a (a + q) = a + DottedTLGen.cup.cod + q := by
        simp [pastTurn, DottedTLGen.cod]; omega
      obtain ⟨x, hx, ex⟩ := hF.interchange j .cup .dot a q (m j - (a + q + 1))
        (t := t) (t₁ := t) (t₂ := t') (t₃ := t') (m := m) (m₁ := m') (m₂ := m) (m₃ := m')
        (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.dom, DottedTLGen.cod]; omega)
        (by simp [DottedTLGen.degree]) (fun l hl => ⟨rfl, (hs.other l hl).symm⟩)
        (by simp [DottedTLGen.dom, DottedTLGen.cod]; omega)
        (by simp [DottedTLGen.cod]; omega)
        (by simp [DottedTLGen.degree, hd.self]) (fun l hl => ⟨(hd.other l hl).symm, rfl⟩)
        (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.dom, DottedTLGen.cod]; omega)
        (by simp [DottedTLGen.degree, hd.self]) (fun l hl => ⟨(hd.other l hl).symm, rfl⟩)
        (by simp [DottedTLGen.dom, DottedTLGen.cod]; omega) (by simp [DottedTLGen.cod]; omega)
        (by simp [DottedTLGen.degree]) (fun l hl => ⟨rfl, (hs.other l hl).symm⟩)
      rw [hx (Or.inr rfl), Units.val_one, one_smul] at ex
      refine Eq.trans (congrArg₂ (· ≫ ·) (dot_eq hp hd (by simp [DottedTLGen.dom]) _ _ _ _)
        (cup_eq h hs rfl _ _ _ _)) (ex.symm.trans (congrArg₂ (· ≫ ·)
          (cup_eq h hs rfl _ _ _ _) (dot_eq hp' hd e.symm _ _ _ _)).symm)
    · obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_lt (not_le.1 hap)
      have e : pastTurn j j a p = p := if_neg fun h => hap h.2
      obtain ⟨x, hx, ex⟩ := hF.interchange j .dot .cup p q (m j - a)
        (t := t) (t₁ := t') (t₂ := t) (t₃ := t') (m := m) (m₁ := m) (m₂ := m') (m₃ := m')
        (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.dom, DottedTLGen.cod]; omega)
        (by simp [DottedTLGen.degree, hd.self]) (fun l hl => ⟨(hd.other l hl).symm, rfl⟩)
        (by simp [DottedTLGen.dom, DottedTLGen.cod]; omega) (by simp [DottedTLGen.cod]; omega)
        (by simp [DottedTLGen.degree]) (fun l hl => ⟨rfl, (hs.other l hl).symm⟩)
        (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.dom, DottedTLGen.cod]; omega)
        (by simp [DottedTLGen.degree]) (fun l hl => ⟨rfl, (hs.other l hl).symm⟩)
        (by simp [DottedTLGen.dom, DottedTLGen.cod]; omega) (by simp [DottedTLGen.cod]; omega)
        (by simp [DottedTLGen.degree, hd.self]) (fun l hl => ⟨(hd.other l hl).symm, rfl⟩)
      rw [hx (Or.inl rfl), Units.val_one, one_smul] at ex
      refine Eq.trans (congrArg₂ (· ≫ ·) (dot_eq hp hd rfl _ _ _ _)
        (cup_eq h hs (by simp [DottedTLGen.cod]; omega) _ _ _ _)) (ex.trans (congrArg₂ (· ≫ ·)
          (cup_eq h hs (by simp [DottedTLGen.dom]; omega) _ _ _ _)
            (dot_eq hp' hd e.symm _ _ _ _)).symm)
  · have e : pastTurn i j a p = p := if_neg fun h => hij h.1
    have hmj := hs.other j hij
    obtain ⟨x, hx, ex⟩ := hF.comm hij .dot .cup p (m j - (p + 1)) a (m i - a)
      (t := t) (t₁ := t') (t₂ := t) (t₃ := t') (m := m) (m₁ := m) (m₂ := m') (m₃ := m')
      (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)
      (by simp [DottedTLGen.degree, hd.self]) (fun l hl => ⟨(hd.other l hl).symm, rfl⟩)
      (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)
      (by simp [DottedTLGen.degree]) (fun l hl => ⟨rfl, (hs.other l hl).symm⟩)
      (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)
      (by simp [DottedTLGen.degree]) (fun l hl => ⟨rfl, (hs.other l hl).symm⟩)
      (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)
      (by simp [DottedTLGen.degree, hd.self]) (fun l hl => ⟨(hd.other l hl).symm, rfl⟩)
    rw [hx (Or.inl rfl), Units.val_one, one_smul] at ex
    refine Eq.trans (congrArg₂ (· ≫ ·) (dot_eq hp hd rfl _ _ _ _)
      (cup_eq h hs rfl _ _ _ _)) (ex.trans (congrArg₂ (· ≫ ·)
        (cup_eq h hs rfl _ _ _ _) (dot_eq hp' hd e.symm _ _ _ _)).symm)

/-- A dot passes a cap exactly. -/
theorem cap_dot {i j : Fin r} {a p p' : ℕ} {t t' : Fin r → ℤ} {m m' : Fin r → ℕ}
    (hp₀ : p' = pastTurn i j a p) (h : a ≤ m i) (hs : IsTurnStep i m m') (hp : p < m j)
    (hp' : p' < m' j) (hd : IsDotStep j t t') :
    F.cap t h hs ≫ F.dot m hp hd = F.dot m' hp' hd ≫ F.cap t' h hs := by
  have hs' := hs.self
  subst hp₀
  by_cases hij : j = i
  · subst hij
    by_cases hap : a ≤ p
    · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hap
      have e : pastTurn j j a (a + q) = a + DottedTLGen.cap.dom + q := by
        simp [pastTurn, DottedTLGen.dom]; omega
      obtain ⟨x, hx, ex⟩ := hF.interchange j .cap .dot a q (m j - (a + q + 1))
        (t := t) (t₁ := t) (t₂ := t') (t₃ := t') (m := m') (m₁ := m) (m₂ := m') (m₃ := m)
        (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.dom, DottedTLGen.cod]; omega)
        (by simp [DottedTLGen.degree]) (fun l hl => ⟨rfl, hs.other l hl⟩)
        (by simp [DottedTLGen.dom, DottedTLGen.cod]; omega)
        (by simp [DottedTLGen.cod]; omega)
        (by simp [DottedTLGen.degree, hd.self]) (fun l hl => ⟨(hd.other l hl).symm, rfl⟩)
        (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.dom, DottedTLGen.cod]; omega)
        (by simp [DottedTLGen.degree, hd.self]) (fun l hl => ⟨(hd.other l hl).symm, rfl⟩)
        (by simp [DottedTLGen.dom, DottedTLGen.cod]; omega) (by simp [DottedTLGen.cod]; omega)
        (by simp [DottedTLGen.degree]) (fun l hl => ⟨rfl, hs.other l hl⟩)
      rw [hx (Or.inr rfl), Units.val_one, one_smul] at ex
      refine Eq.trans (congrArg₂ (· ≫ ·) (cap_eq h hs rfl _ _ _ _)
        (dot_eq hp hd (by simp [DottedTLGen.cod]) _ _ _ _)) (ex.trans (congrArg₂ (· ≫ ·)
          (dot_eq hp' hd e.symm _ _ _ _) (cap_eq h hs rfl _ _ _ _)).symm)
    · obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_lt (not_le.1 hap)
      have e : pastTurn j j a p = p := if_neg fun h => hap h.2
      obtain ⟨x, hx, ex⟩ := hF.interchange j .dot .cap p q (m j - a)
        (t := t) (t₁ := t') (t₂ := t) (t₃ := t') (m := m') (m₁ := m') (m₂ := m) (m₃ := m)
        (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.dom, DottedTLGen.cod]; omega)
        (by simp [DottedTLGen.degree, hd.self]) (fun l hl => ⟨(hd.other l hl).symm, rfl⟩)
        (by simp [DottedTLGen.dom, DottedTLGen.cod]; omega) (by simp [DottedTLGen.cod]; omega)
        (by simp [DottedTLGen.degree]) (fun l hl => ⟨rfl, hs.other l hl⟩)
        (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.dom, DottedTLGen.cod]; omega)
        (by simp [DottedTLGen.degree]) (fun l hl => ⟨rfl, hs.other l hl⟩)
        (by simp [DottedTLGen.dom, DottedTLGen.cod]; omega) (by simp [DottedTLGen.cod]; omega)
        (by simp [DottedTLGen.degree, hd.self]) (fun l hl => ⟨(hd.other l hl).symm, rfl⟩)
      rw [hx (Or.inl rfl), Units.val_one, one_smul] at ex
      refine Eq.trans (congrArg₂ (· ≫ ·) (cap_eq h hs (by simp [DottedTLGen.dom]; omega) _ _ _ _)
        (dot_eq hp hd rfl _ _ _ _)) (ex.symm.trans (congrArg₂ (· ≫ ·)
          (dot_eq hp' hd e.symm _ _ _ _)
          (cap_eq h hs (by simp [DottedTLGen.cod]; omega) _ _ _ _)).symm)
  · have e : pastTurn i j a p = p := if_neg fun h => hij h.1
    have hmj := hs.other j hij
    obtain ⟨x, hx, ex⟩ := hF.comm (Ne.symm hij) .cap .dot a (m i - a) p (m j - (p + 1))
      (t := t) (t₁ := t) (t₂ := t') (t₃ := t') (m := m') (m₁ := m) (m₂ := m') (m₃ := m)
      (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)
      (by simp [DottedTLGen.degree]) (fun l hl => ⟨rfl, hs.other l hl⟩)
      (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)
      (by simp [DottedTLGen.degree, hd.self]) (fun l hl => ⟨(hd.other l hl).symm, rfl⟩)
      (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)
      (by simp [DottedTLGen.degree, hd.self]) (fun l hl => ⟨(hd.other l hl).symm, rfl⟩)
      (by simp [DottedTLGen.dom]; omega) (by simp [DottedTLGen.cod]; omega)
      (by simp [DottedTLGen.degree]) (fun l hl => ⟨rfl, hs.other l hl⟩)
    rw [hx (Or.inr rfl), Units.val_one, one_smul] at ex
    refine Eq.trans (congrArg₂ (· ≫ ·) (cap_eq h hs rfl _ _ _ _)
      (dot_eq hp hd rfl _ _ _ _)) (ex.trans (congrArg₂ (· ≫ ·)
        (dot_eq hp' hd e.symm _ _ _ _) (cap_eq h hs rfl _ _ _ _)).symm)

omit hF in
/-- A family of dots that pass turnbacks, on the two sides of a closed composite. -/
theorem dot_comm_loop {i j : Fin r} {a c p p' : ℕ} {t t' : Fin r → ℤ} {m m' : Fin r → ℕ}
    {ha : a ≤ m i} {hc : c ≤ m i} {hs : IsTurnStep i m m'} {hp : p < m j} {hp' : p' < m' j}
    {hd : IsDotStep j t t'} (h₁ : F.dot m hp hd ≫ F.cup t' ha hs = F.cup t ha hs ≫ F.dot m' hp' hd)
    (h₂ : F.cup t ha hs ≫ F.dot m' hp' hd ≫ F.cap t' hc hs =
      F.cup t ha hs ≫ F.cap t hc hs ≫ F.dot m hp hd) {x x' : k}
    (hx : F.cup t ha hs ≫ F.cap t hc hs = x • 𝟙 _)
    (hx' : F.cup t' ha hs ≫ F.cap t' hc hs = x' • 𝟙 _) :
    x' • F.dot m hp hd = x • F.dot m hp hd := by
  calc x' • F.dot m hp hd = F.dot m hp hd ≫ F.cup t' ha hs ≫ F.cap t' hc hs := by
        rw [hx', Linear.comp_smul, Category.comp_id]
    _ = (F.cup t ha hs ≫ F.cap t hc hs) ≫ F.dot m hp hd := by
        rw [← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]
    _ = x • F.dot m hp hd := by rw [hx, Linear.smul_comp, Category.id_comp]

/-- A dot that is not zero forces equal circles at its two ends. -/
theorem circle_unique {i j : Fin r} {a p : ℕ} {t t' : Fin r → ℤ} {m m' : Fin r → ℕ}
    (h : a ≤ m i) (hs : IsTurnStep i m m') (hp : p < m j) (hd : IsDotStep j t t')
    (hne : F.dot m hp hd ≠ 0) {x x' : k} (hx : F.cup t h hs ≫ F.cap t h hs = x • 𝟙 _)
    (hx' : F.cup t' h hs ≫ F.cap t' h hs = x' • 𝟙 _) : x' = x := by
  have hp' : pastTurn i j a p < m' j := by
    unfold pastTurn
    split_ifs with h'
    · obtain ⟨rfl, -⟩ := h'; rw [hs.self]; omega
    · rcases eq_or_ne j i with rfl | hij
      · rw [hs.self]; omega
      · rw [hs.other j hij]; omega
  refine smul_left_injective k hne (dot_comm_loop (hF.dot_cup rfl h hs hp hp' hd) ?_ hx hx')
  rw [← hF.cap_dot rfl h hs hp hp' hd]

/-- A dot that is not zero forces equal zigzags at its two ends. -/
theorem zigzag_unique {i j : Fin r} {a p : ℕ} {t t' : Fin r → ℤ} {m m' : Fin r → ℕ}
    (h : a + 1 ≤ m i) (hs : IsTurnStep i m m') (hp : p < m j) (hd : IsDotStep j t t')
    (hne : F.dot m hp hd ≠ 0) {x x' : k}
    (hx : F.cup t (Nat.le_of_succ_le h) hs ≫ F.cap t h hs = x • 𝟙 _)
    (hx' : F.cup t' (Nat.le_of_succ_le h) hs ≫ F.cap t' h hs = x' • 𝟙 _) : x' = x := by
  have hp' : ∀ b, pastTurn i j b p < m' j := fun b => by
    unfold pastTurn
    split_ifs with h'
    · obtain ⟨rfl, -⟩ := h'; rw [hs.self]; omega
    · rcases eq_or_ne j i with rfl | hij
      · rw [hs.self]; omega
      · rw [hs.other j hij]; omega
  refine smul_left_injective k hne
    (dot_comm_loop (hF.dot_cup rfl (Nat.le_of_succ_le h) hs hp (hp' a) hd) ?_ hx hx')
  rw [hF.cap_dot rfl h hs hp (hp' (a + 1)) hd]
  by_cases hpa : j = i ∧ p = a
  · obtain ⟨rfl, rfl⟩ := hpa
    have e₁ : pastTurn j j p p = p + 2 := if_pos ⟨rfl, le_rfl⟩
    have e₂ : pastTurn j j (p + 1) p = p := if_neg fun h => by omega
    have hm := hs.self
    simp only [e₁, e₂]
    rw [← hF.dotCap j (p + 1) h hs hd, ← Category.assoc,
      ← hF.dotCup j p (Nat.le_of_succ_le h) hs hd, Category.assoc]
  · have e : pastTurn i j (a + 1) p = pastTurn i j a p := by
      unfold pastTurn
      by_cases hij : j = i
      · have : p ≠ a := fun h => hpa ⟨hij, h⟩
        simp only [hij, true_and]
        split_ifs <;> omega
      · simp [hij]
    simp only [e]

/-- Cups side by side commute up to a unit. -/
theorem cup_cup {i : Fin r} {a c c' : ℕ} (t : Fin r → ℤ) {m m₁ m₃ : Fin r → ℕ}
    (hc₀ : c' = c + 2)
    (hac : a ≤ c) (ha : a ≤ m i) (hc : c ≤ m i) (hs : IsTurnStep i m m₁)
    (ha' : a ≤ m₁ i) (hc' : c' ≤ m₁ i) (hs' : IsTurnStep i m₁ m₃) :
    ∃ x : kˣ, F.cup t ha hs ≫ F.cup t hc' hs' = (x : k) • (F.cup t hc hs ≫ F.cup t ha' hs') := by
  have := hs.self
  have := hs'.self
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hac
  obtain ⟨x, -, ex⟩ := hF.interchange i .cup .cup a q (m i - (a + q))
    (t := t) (t₁ := t) (t₂ := t) (t₃ := t) (m := m) (m₁ := m₁) (m₂ := m₁) (m₃ := m₃)
    (by simp [DottedTLGen.dom]; omega)
    (by simp [DottedTLGen.dom, DottedTLGen.cod]; omega) (by simp [DottedTLGen.degree])
    (fun l hl => ⟨rfl, (hs.other l hl).symm⟩)
    (by simp [DottedTLGen.dom, DottedTLGen.cod]; omega)
    (by simp [DottedTLGen.cod]; omega) (by simp [DottedTLGen.degree])
    (fun l hl => ⟨rfl, (hs'.other l hl).symm⟩)
    (by simp [DottedTLGen.dom]; omega)
    (by simp [DottedTLGen.dom, DottedTLGen.cod]; omega) (by simp [DottedTLGen.degree])
    (fun l hl => ⟨rfl, (hs.other l hl).symm⟩)
    (by simp [DottedTLGen.dom, DottedTLGen.cod]; omega)
    (by simp [DottedTLGen.cod]; omega) (by simp [DottedTLGen.degree])
    (fun l hl => ⟨rfl, (hs'.other l hl).symm⟩)
  exact ⟨x, (congrArg₂ (· ≫ ·) (cup_eq ha hs rfl _ _ _ _)
      (cup_eq hc' hs' (by simp [DottedTLGen.cod]; omega) _ _ _ _)).trans
    (ex.trans (congrArg ((x : k) • ·) (congrArg₂ (· ≫ ·)
      (cup_eq hc hs (by simp [DottedTLGen.dom]) _ _ _ _) (cup_eq ha' hs' rfl _ _ _ _)).symm))⟩

/-- A cup on the left of a cap commutes with it up to a unit. -/
theorem cup_cap {i : Fin r} {a c c' : ℕ} (t : Fin r → ℤ) {m m₁ m₃ : Fin r → ℕ}
    (hc₀ : c' = c + 2)
    (hac : a ≤ c) (ha : a ≤ m i) (hc : c ≤ m i) (hs : IsTurnStep i m m₁)
    (ha' : a ≤ m₁ i) (hc' : c' ≤ m₁ i) (hs' : IsTurnStep i m₁ m₃) :
    ∃ x : kˣ, F.cup t ha' hs' ≫ F.cap t hc' hs' = (x : k) • (F.cap t hc hs ≫ F.cup t ha hs) := by
  have := hs.self
  have := hs'.self
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hac
  obtain ⟨x, -, ex⟩ := hF.interchange i .cup .cap a q (m i - (a + q))
    (t := t) (t₁ := t) (t₂ := t) (t₃ := t) (m := m₁) (m₁ := m₃) (m₂ := m) (m₃ := m₁)
    (by simp [DottedTLGen.dom]; omega)
    (by simp [DottedTLGen.dom, DottedTLGen.cod]; omega) (by simp [DottedTLGen.degree])
    (fun l hl => ⟨rfl, (hs'.other l hl).symm⟩)
    (by simp [DottedTLGen.dom, DottedTLGen.cod]; omega)
    (by simp [DottedTLGen.cod]; omega) (by simp [DottedTLGen.degree])
    (fun l hl => ⟨rfl, hs'.other l hl⟩)
    (by simp [DottedTLGen.dom]; omega)
    (by simp [DottedTLGen.dom, DottedTLGen.cod]; omega) (by simp [DottedTLGen.degree])
    (fun l hl => ⟨rfl, hs.other l hl⟩)
    (by simp [DottedTLGen.dom, DottedTLGen.cod]; omega)
    (by simp [DottedTLGen.cod]; omega) (by simp [DottedTLGen.degree])
    (fun l hl => ⟨rfl, (hs.other l hl).symm⟩)
  exact ⟨x, (congrArg₂ (· ≫ ·) (cup_eq ha' hs' rfl _ _ _ _)
      (cap_eq hc' hs' (by simp [DottedTLGen.cod]; omega) _ _ _ _)).trans
    (ex.trans (congrArg ((x : k) • ·) (congrArg₂ (· ≫ ·)
      (cap_eq hc hs (by simp [DottedTLGen.dom]) _ _ _ _) (cup_eq ha hs rfl _ _ _ _)).symm))⟩

/-- A cap on the left of a cup commutes with it up to a unit. -/
theorem cap_cup {i : Fin r} {a c c' : ℕ} (t : Fin r → ℤ) {m m₁ m₃ : Fin r → ℕ}
    (hc₀ : c' = c + 2)
    (hac : a ≤ c) (ha : a ≤ m i) (hc : c ≤ m i) (hs : IsTurnStep i m m₁)
    (ha' : a ≤ m₁ i) (hc' : c' ≤ m₁ i) (hs' : IsTurnStep i m₁ m₃) :
    ∃ x : kˣ, F.cap t ha hs ≫ F.cup t hc hs = (x : k) • (F.cup t hc' hs' ≫ F.cap t ha' hs') := by
  have := hs.self
  have := hs'.self
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hac
  obtain ⟨x, -, ex⟩ := hF.interchange i .cap .cup a q (m i - (a + q))
    (t := t) (t₁ := t) (t₂ := t) (t₃ := t) (m := m₁) (m₁ := m) (m₂ := m₃) (m₃ := m₁)
    (by simp [DottedTLGen.dom]; omega)
    (by simp [DottedTLGen.dom, DottedTLGen.cod]; omega) (by simp [DottedTLGen.degree])
    (fun l hl => ⟨rfl, hs.other l hl⟩)
    (by simp [DottedTLGen.dom, DottedTLGen.cod]; omega)
    (by simp [DottedTLGen.cod]; omega) (by simp [DottedTLGen.degree])
    (fun l hl => ⟨rfl, (hs.other l hl).symm⟩)
    (by simp [DottedTLGen.dom]; omega)
    (by simp [DottedTLGen.dom, DottedTLGen.cod]; omega) (by simp [DottedTLGen.degree])
    (fun l hl => ⟨rfl, (hs'.other l hl).symm⟩)
    (by simp [DottedTLGen.dom, DottedTLGen.cod]; omega)
    (by simp [DottedTLGen.cod]; omega) (by simp [DottedTLGen.degree])
    (fun l hl => ⟨rfl, hs'.other l hl⟩)
  exact ⟨x, (congrArg₂ (· ≫ ·) (cap_eq ha hs rfl _ _ _ _)
      (cup_eq hc hs (by simp [DottedTLGen.cod]) _ _ _ _)).trans
    (ex.trans (congrArg ((x : k) • ·) (congrArg₂ (· ≫ ·)
      (cup_eq hc' hs' (by simp [DottedTLGen.dom]; omega) _ _ _ _)
      (cap_eq ha' hs' rfl _ _ _ _)).symm))⟩

/-- Caps side by side commute up to a unit. -/
theorem cap_cap {i : Fin r} {a c c' : ℕ} (t : Fin r → ℤ) {m m₁ m₃ : Fin r → ℕ}
    (hc₀ : c' = c + 2)
    (hac : a ≤ c) (ha : a ≤ m i) (hc : c ≤ m i) (hs : IsTurnStep i m m₁)
    (ha' : a ≤ m₁ i) (hc' : c' ≤ m₁ i) (hs' : IsTurnStep i m₁ m₃) :
    ∃ x : kˣ, F.cap t ha' hs' ≫ F.cap t hc hs = (x : k) • (F.cap t hc' hs' ≫ F.cap t ha hs) := by
  have := hs.self
  have := hs'.self
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hac
  obtain ⟨x, -, ex⟩ := hF.interchange i .cap .cap a q (m i - (a + q))
    (t := t) (t₁ := t) (t₂ := t) (t₃ := t) (m := m₃) (m₁ := m₁) (m₂ := m₁) (m₃ := m)
    (by simp [DottedTLGen.dom]; omega)
    (by simp [DottedTLGen.dom, DottedTLGen.cod]; omega) (by simp [DottedTLGen.degree])
    (fun l hl => ⟨rfl, hs'.other l hl⟩)
    (by simp [DottedTLGen.dom, DottedTLGen.cod]; omega)
    (by simp [DottedTLGen.cod]; omega) (by simp [DottedTLGen.degree])
    (fun l hl => ⟨rfl, hs.other l hl⟩)
    (by simp [DottedTLGen.dom]; omega)
    (by simp [DottedTLGen.dom, DottedTLGen.cod]; omega) (by simp [DottedTLGen.degree])
    (fun l hl => ⟨rfl, hs'.other l hl⟩)
    (by simp [DottedTLGen.dom, DottedTLGen.cod]; omega)
    (by simp [DottedTLGen.cod]; omega) (by simp [DottedTLGen.degree])
    (fun l hl => ⟨rfl, hs.other l hl⟩)
  exact ⟨x, (congrArg₂ (· ≫ ·) (cap_eq ha' hs' rfl _ _ _ _)
      (cap_eq hc hs (by simp [DottedTLGen.cod]) _ _ _ _)).trans
    (ex.trans (congrArg ((x : k) • ·) (congrArg₂ (· ≫ ·)
      (cap_eq hc' hs' (by simp [DottedTLGen.dom]; omega) _ _ _ _)
      (cap_eq ha hs rfl _ _ _ _)).symm))⟩

/-- Cups in two places commute up to a unit. -/
theorem cup_cup_comm {i j : Fin r} {a c : ℕ} (t : Fin r → ℤ) {m m₁ m₂ m₃ : Fin r → ℕ} (hij : i ≠ j)
    (ha : a ≤ m i) (hc : c ≤ m j) (hi : IsTurnStep i m m₁) (hj : IsTurnStep j m m₂)
    (ha' : a ≤ m₂ i) (hc' : c ≤ m₁ j) (hi' : IsTurnStep i m₂ m₃) (hj' : IsTurnStep j m₁ m₃) :
    ∃ x : kˣ, F.cup t ha hi ≫ F.cup t hc' hj' = (x : k) • (F.cup t hc hj ≫ F.cup t ha' hi') := by
  have := hi.self
  have := hi'.self
  have := hj.self
  have := hj'.self
  have := hi.other j (Ne.symm hij)
  have := hj.other i hij
  obtain ⟨x, -, ex⟩ := hF.comm hij .cup .cup a (m i - a) c (m j - c)
    (t := t) (t₁ := t) (t₂ := t) (t₃ := t) (m := m) (m₁ := m₁) (m₂ := m₂) (m₃ := m₃)
    (by simp [DottedTLGen.dom]; omega)
    (by simp [DottedTLGen.cod]; omega) (by simp [DottedTLGen.degree])
    (fun l hl => ⟨rfl, (hi.other l hl).symm⟩)
    (by simp [DottedTLGen.dom]; omega)
    (by simp [DottedTLGen.cod]; omega) (by simp [DottedTLGen.degree])
    (fun l hl => ⟨rfl, (hj'.other l hl).symm⟩)
    (by simp [DottedTLGen.dom]; omega)
    (by simp [DottedTLGen.cod]; omega) (by simp [DottedTLGen.degree])
    (fun l hl => ⟨rfl, (hj.other l hl).symm⟩)
    (by simp [DottedTLGen.dom]; omega)
    (by simp [DottedTLGen.cod]; omega) (by simp [DottedTLGen.degree])
    (fun l hl => ⟨rfl, (hi'.other l hl).symm⟩)
  exact ⟨x, (congrArg₂ (· ≫ ·) (cup_eq ha hi rfl _ _ _ _) (cup_eq hc' hj' rfl _ _ _ _)).trans
    (ex.trans (congrArg ((x : k) • ·) (congrArg₂ (· ≫ ·)
      (cup_eq hc hj rfl _ _ _ _) (cup_eq ha' hi' rfl _ _ _ _)).symm))⟩

/-- A cup and a cap in two places commute up to a unit. -/
theorem cup_cap_comm {i j : Fin r} {a c : ℕ} (t : Fin r → ℤ) {m m₁ m₂ m₃ : Fin r → ℕ} (hij : i ≠ j)
    (ha : a ≤ m i) (hc : c ≤ m j) (hi : IsTurnStep i m m₁) (hj : IsTurnStep j m m₂)
    (ha' : a ≤ m₂ i) (hc' : c ≤ m₁ j) (hi' : IsTurnStep i m₂ m₃) (hj' : IsTurnStep j m₁ m₃) :
    ∃ x : kˣ, F.cup t ha' hi' ≫ F.cap t hc' hj' = (x : k) • (F.cap t hc hj ≫ F.cup t ha hi) := by
  have := hi.self
  have := hi'.self
  have := hj.self
  have := hj'.self
  have := hi.other j (Ne.symm hij)
  have := hj.other i hij
  obtain ⟨x, -, ex⟩ := hF.comm hij .cup .cap a (m i - a) c (m j - c)
    (t := t) (t₁ := t) (t₂ := t) (t₃ := t) (m := m₂) (m₁ := m₃) (m₂ := m) (m₃ := m₁)
    (by simp [DottedTLGen.dom]; omega)
    (by simp [DottedTLGen.cod]; omega) (by simp [DottedTLGen.degree])
    (fun l hl => ⟨rfl, (hi'.other l hl).symm⟩)
    (by simp [DottedTLGen.dom]; omega)
    (by simp [DottedTLGen.cod]; omega) (by simp [DottedTLGen.degree])
    (fun l hl => ⟨rfl, hj'.other l hl⟩)
    (by simp [DottedTLGen.dom]; omega)
    (by simp [DottedTLGen.cod]; omega) (by simp [DottedTLGen.degree])
    (fun l hl => ⟨rfl, hj.other l hl⟩)
    (by simp [DottedTLGen.dom]; omega)
    (by simp [DottedTLGen.cod]; omega) (by simp [DottedTLGen.degree])
    (fun l hl => ⟨rfl, (hi.other l hl).symm⟩)
  exact ⟨x, (congrArg₂ (· ≫ ·) (cup_eq ha' hi' rfl _ _ _ _) (cap_eq hc' hj' rfl _ _ _ _)).trans
    (ex.trans (congrArg ((x : k) • ·) (congrArg₂ (· ≫ ·)
      (cap_eq hc hj rfl _ _ _ _) (cup_eq ha hi rfl _ _ _ _)).symm))⟩

/-- Caps in two places commute up to a unit. -/
theorem cap_cap_comm {i j : Fin r} {a c : ℕ} (t : Fin r → ℤ) {m m₁ m₂ m₃ : Fin r → ℕ} (hij : i ≠ j)
    (ha : a ≤ m i) (hc : c ≤ m j) (hi : IsTurnStep i m m₁) (hj : IsTurnStep j m m₂)
    (ha' : a ≤ m₂ i) (hc' : c ≤ m₁ j) (hi' : IsTurnStep i m₂ m₃) (hj' : IsTurnStep j m₁ m₃) :
    ∃ x : kˣ, F.cap t ha' hi' ≫ F.cap t hc hj = (x : k) • (F.cap t hc' hj' ≫ F.cap t ha hi) := by
  have := hi.self
  have := hi'.self
  have := hj.self
  have := hj'.self
  have := hi.other j (Ne.symm hij)
  have := hj.other i hij
  obtain ⟨x, -, ex⟩ := hF.comm hij .cap .cap a (m i - a) c (m j - c)
    (t := t) (t₁ := t) (t₂ := t) (t₃ := t) (m := m₃) (m₁ := m₂) (m₂ := m₁) (m₃ := m)
    (by simp [DottedTLGen.dom]; omega)
    (by simp [DottedTLGen.cod]; omega) (by simp [DottedTLGen.degree])
    (fun l hl => ⟨rfl, hi'.other l hl⟩)
    (by simp [DottedTLGen.dom]; omega)
    (by simp [DottedTLGen.cod]; omega) (by simp [DottedTLGen.degree])
    (fun l hl => ⟨rfl, hj.other l hl⟩)
    (by simp [DottedTLGen.dom]; omega)
    (by simp [DottedTLGen.cod]; omega) (by simp [DottedTLGen.degree])
    (fun l hl => ⟨rfl, hj'.other l hl⟩)
    (by simp [DottedTLGen.dom]; omega)
    (by simp [DottedTLGen.cod]; omega) (by simp [DottedTLGen.degree])
    (fun l hl => ⟨rfl, hi.other l hl⟩)
  exact ⟨x, (congrArg₂ (· ≫ ·) (cap_eq ha' hi' rfl _ _ _ _) (cap_eq hc hj rfl _ _ _ _)).trans
    (ex.trans (congrArg ((x : k) • ·) (congrArg₂ (· ≫ ·)
      (cap_eq hc' hj' rfl _ _ _ _) (cap_eq ha hi rfl _ _ _ _)).symm))⟩

/-- Dots commute. -/
theorem dot_dot {i j : Fin r} {p q : ℕ} {t t₁ t₂ t₃ : Fin r → ℤ} {m : Fin r → ℕ} (h : p < m i)
    (h' : q < m j) (hd : IsDotStep i t t₁) (hd₁ : IsDotStep j t₁ t₃) (hd' : IsDotStep j t t₂)
    (hd₂ : IsDotStep i t₂ t₃) :
    F.dot m h hd ≫ F.dot m h' hd₁ = F.dot m h' hd' ≫ F.dot m h hd₂ := by
  suffices H : ∀ {i j : Fin r} {p q : ℕ} {t t₁ t₂ t₃ : Fin r → ℤ} (h : p < m i) (h' : q < m j)
      (hd : IsDotStep i t t₁) (hd₁ : IsDotStep j t₁ t₃) (hd' : IsDotStep j t t₂)
      (hd₂ : IsDotStep i t₂ t₃), i = j → p < q →
      F.dot m h hd ≫ F.dot m h' hd₁ = F.dot m h' hd' ≫ F.dot m h hd₂ by
    by_cases hij : i = j
    · subst hij
      rcases lt_trichotomy p q with hpq | rfl | hqp
      · exact H h h' hd hd₁ hd' hd₂ rfl hpq
      · obtain rfl : t₁ = t₂ := funext fun l => by
          rcases eq_or_ne l i with rfl | hl
          · have := hd.self; have := hd'.self; omega
          · rw [hd.other l hl, hd'.other l hl]
        rfl
      · exact (H h' h hd' hd₂ hd hd₁ rfl hqp).symm
    · obtain ⟨x, hx, ex⟩ := hF.comm hij .dot .dot p (m i - (p + 1)) q (m j - (q + 1))
        (t := t) (t₁ := t₁) (t₂ := t₂) (t₃ := t₃) (m := m) (m₁ := m) (m₂ := m) (m₃ := m)
        (by simp [DottedTLGen.dom]; omega)
        (by simp [DottedTLGen.cod]; omega) (by simp [DottedTLGen.degree, hd.self])
        (fun l hl => ⟨(hd.other l hl).symm, rfl⟩)
        (by simp [DottedTLGen.dom]; omega)
        (by simp [DottedTLGen.cod]; omega) (by simp [DottedTLGen.degree, hd₁.self])
        (fun l hl => ⟨(hd₁.other l hl).symm, rfl⟩)
        (by simp [DottedTLGen.dom]; omega)
        (by simp [DottedTLGen.cod]; omega) (by simp [DottedTLGen.degree, hd'.self])
        (fun l hl => ⟨(hd'.other l hl).symm, rfl⟩)
        (by simp [DottedTLGen.dom]; omega)
        (by simp [DottedTLGen.cod]; omega) (by simp [DottedTLGen.degree, hd₂.self])
        (fun l hl => ⟨(hd₂.other l hl).symm, rfl⟩)
      rw [hx (Or.inl rfl), Units.val_one, one_smul] at ex
      exact (congrArg₂ (· ≫ ·) (dot_eq h hd rfl _ _ _ _) (dot_eq h' hd₁ rfl _ _ _ _)).trans
        (ex.trans (congrArg₂ (· ≫ ·) (dot_eq h' hd' rfl _ _ _ _)
          (dot_eq h hd₂ rfl _ _ _ _)).symm)
  intro i j p q t t₁ t₂ t₃ h h' hd hd₁ hd' hd₂ hij hpq
  subst hij
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt hpq
  obtain ⟨x, hx, ex⟩ := hF.interchange i .dot .dot p s (m i - (p + s + 1 + 1))
      (t := t) (t₁ := t₁) (t₂ := t₂) (t₃ := t₃) (m := m) (m₁ := m) (m₂ := m) (m₃ := m)
      (by simp [DottedTLGen.dom]; omega)
      (by simp [DottedTLGen.dom, DottedTLGen.cod]; omega) (by simp [DottedTLGen.degree, hd.self])
      (fun l hl => ⟨(hd.other l hl).symm, rfl⟩)
      (by simp [DottedTLGen.dom, DottedTLGen.cod]; omega)
      (by simp [DottedTLGen.cod]; omega) (by simp [DottedTLGen.degree, hd₁.self])
      (fun l hl => ⟨(hd₁.other l hl).symm, rfl⟩)
      (by simp [DottedTLGen.dom]; omega)
      (by simp [DottedTLGen.dom, DottedTLGen.cod]; omega) (by simp [DottedTLGen.degree, hd'.self])
      (fun l hl => ⟨(hd'.other l hl).symm, rfl⟩)
      (by simp [DottedTLGen.dom, DottedTLGen.cod]; omega)
      (by simp [DottedTLGen.cod]; omega) (by simp [DottedTLGen.degree, hd₂.self])
      (fun l hl => ⟨(hd₂.other l hl).symm, rfl⟩)
  rw [hx (Or.inl rfl), Units.val_one, one_smul] at ex
  exact (congrArg₂ (· ≫ ·) (dot_eq h hd rfl _ _ _ _)
    (dot_eq h' hd₁ (by simp [DottedTLGen.cod]; omega) _ _ _ _)).trans
    (ex.trans (congrArg₂ (· ≫ ·) (dot_eq h' hd' (by simp [DottedTLGen.dom]; omega) _ _ _ _)
      (dot_eq h hd₂ rfl _ _ _ _)).symm)

variable [CharZero k]

/-- **Normalisation**: units on cups and caps make circles and zigzags exact, and keep the other
laws up to units. -/
theorem exists_isNormalised :
    ∃ w : Scalars k r, (∀ i p t m, w i .dot p t m = 1) ∧ (F.rescale w).IsNormalised k := by
  classical
  have exU : ∀ i a (t : Fin r → ℤ) (m : Fin r → ℕ), ∃ u : kˣ, ∀ m' (h : a ≤ m i)
      (hs : IsTurnStep i m m'), F.cup t h hs ≫ F.cap t h hs = (2 * u : k) • 𝟙 _ := by
    intro i a t m
    by_cases h : a ≤ m i
    · obtain ⟨u, hu⟩ := hF.circle i a (t := t) h (isTurnStep_addTwo m i)
      exact ⟨u, fun m' h' hs => by obtain rfl := hs.eq_addTwo; exact hu⟩
    · exact ⟨1, fun m' h' => absurd h' h⟩
  choose u hu using exU
  have exZ : ∀ i a (t : Fin r → ℤ) (m : Fin r → ℕ), ∃ z : kˣ, ∀ m' (h : a + 1 ≤ m i)
      (hs : IsTurnStep i m m'),
      F.cup t (Nat.le_of_succ_le h) hs ≫ F.cap t h hs = (z : k) • 𝟙 _ ∧
        F.cup t h hs ≫ F.cap t (Nat.le_of_succ_le h) hs =
          ((u i a t m * u i (a + 1) t m * z⁻¹ : kˣ) : k) • 𝟙 _ := by
    intro i a t m
    by_cases h : a + 1 ≤ m i
    · obtain ⟨v, v', z, z', hz, e₁, e₂, e₃, e₄⟩ :=
        hF.zigzags i a (t := t) h (isTurnStep_addTwo m i)
      refine ⟨z, fun m' h' hs => ?_⟩
      obtain rfl := hs.eq_addTwo
      by_cases h0 : 𝟙 (F.obj t m) = 0
      · exact ⟨endo_eq_of_id_eq_zero h0 _ _, endo_eq_of_id_eq_zero h0 _ _⟩
      refine ⟨e₃, e₄.trans (congrArg (fun c : kˣ => (c : k) • 𝟙 _) ?_)⟩
      have hv : ∀ {w w' : kˣ}, (2 * w : k) • 𝟙 (F.obj t m) = (2 * w' : k) • 𝟙 _ → w = w' :=
        fun e => Units.ext (mul_left_cancel₀ two_ne_zero (smul_left_injective k h0 e))
      rw [hv ((hu i a t m _ _ hs).symm.trans e₁), hv ((hu i (a + 1) t m _ h hs).symm.trans e₂),
        eq_mul_inv_iff_mul_eq, mul_comm, hz]
    · exact ⟨1, fun m' h' => absurd h' h⟩
  choose z hz using exZ
  let cupC (i : Fin r) (a : ℕ) (t : Fin r → ℤ) (m : Fin r → ℕ) : kˣ :=
    Nat.rec (motive := fun _ => kˣ) 1 (fun n c => c * z i n t m * (u i (n + 1) t m)⁻¹) a
  let capC (i : Fin r) (a : ℕ) (t : Fin r → ℤ) (m : Fin r → ℕ) : kˣ :=
    (cupC i a t m * u i a t m)⁻¹
  let w : Scalars k r := fun i g a t m => match g with
    | .dot => 1
    | .cup => cupC i a t m
    | .cap => capC i a t (Function.update m i (m i - 2))
  refine ⟨w, fun _ _ _ _ => rfl, ?_⟩
  have cupW : ∀ {i : Fin r} {a : ℕ} {t : Fin r → ℤ} {m m' : Fin r → ℕ} (h : a ≤ m i)
      (hs : IsTurnStep i m m'),
      (F.rescale w).cup t h hs = (cupC i a t m : k) • F.cup t h hs := fun _ _ => rfl
  have capW : ∀ {i : Fin r} {a : ℕ} {t : Fin r → ℤ} {m m' : Fin r → ℕ} (h : a ≤ m i)
      (hs : IsTurnStep i m m'),
      (F.rescale w).cap t h hs = (capC i a t m : k) • F.cap t h hs := by
    intro i a t m m' h hs
    have e : Function.update m' i (m' i - 2) = m := funext fun j => by
      rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self, hs.self]; omega
      · rw [Function.update_of_ne hj, hs.other j hj]
    change (capC i a t (Function.update m' i (m' i - 2)) : k) • _ = _
    rw [e]
    rfl
  have dotW : ∀ {j : Fin r} {p : ℕ} {t t' : Fin r → ℤ} {m : Fin r → ℕ} (h : p < m j)
      (hd : IsDotStep j t t'),
      (F.rescale w).dot m h hd = F.dot m h hd := fun _ _ => one_smul k _
  have smul_one_of : ∀ {X : C} {f : X ⟶ X} {c d q : kˣ} {n : k},
      f = (n * q : k) • 𝟙 X → c * d * q = 1 →
        ((c : k) * d) • f = n • 𝟙 X := by
    intro X f c d q n hf hq
    rw [hf, smul_smul]
    congr 1
    rw [mul_left_comm, ← Units.val_mul, ← Units.val_mul, hq, Units.val_one, mul_one]
  -- a dot that is not zero does not see the scalars
  have inv : ∀ {i j : Fin r} {a p : ℕ} {t t' : Fin r → ℤ} {m : Fin r → ℕ} (_ : a ≤ m i)
      (hp : p < m j) (hd : IsDotStep j t t'), F.dot m hp hd ≠ 0 →
        cupC i a t m = cupC i a t' m ∧ capC i a t m = capC i a t' m := by
    intro i j a p t t' m h hp hd hne
    have hu' : ∀ b, b ≤ m i → u i b t m = u i b t' m := fun b hb => Units.ext
      (mul_left_cancel₀ two_ne_zero (hF.circle_unique hb (isTurnStep_addTwo m i) hp hd hne
        (hu i b t m _ hb (isTurnStep_addTwo m i))
        (hu i b t' m _ hb (isTurnStep_addTwo m i)))).symm
    have hc : ∀ b, b ≤ m i → cupC i b t m = cupC i b t' m := by
      intro b
      induction b with
      | zero => exact fun _ => rfl
      | succ b ih =>
        intro hb
        change cupC i b t m * z i b t m * (u i (b + 1) t m)⁻¹ =
          cupC i b t' m * z i b t' m * (u i (b + 1) t' m)⁻¹
        rw [ih (by omega), hu' (b + 1) hb,
          Units.ext (hF.zigzag_unique hb (isTurnStep_addTwo m i) hp hd hne
            (hz i b t m _ hb (isTurnStep_addTwo m i)).1
            (hz i b t' m _ hb (isTurnStep_addTwo m i)).1).symm]
    exact ⟨hc a h, by simp only [capC, hc a h, hu' a h]⟩
  constructor
  case circle =>
    intro i a t m m' h hs
    rw [cupW, capW, Linear.smul_comp, Linear.comp_smul, smul_smul]
    refine smul_one_of (hu i a t m m' h hs) ?_
    simp only [capC]
    rw [mul_inv_rev, mul_comm _ (cupC i a t m)⁻¹, mul_inv_cancel_left, inv_mul_cancel]
  case zigzag =>
    intro i a t m m' h hs
    rw [cupW, capW, Linear.smul_comp, Linear.comp_smul, smul_smul]
    refine (smul_one_of (n := 1) ((hz i a t m m' h hs).1.trans (by rw [one_mul])) ?_).trans
      (one_smul _ _)
    change cupC i a t m * (cupC i a t m * z i a t m * (u i (a + 1) t m)⁻¹ *
      u i (a + 1) t m)⁻¹ * z i a t m = 1
    rw [inv_mul_cancel_right, mul_inv_rev, mul_comm _ (cupC i a t m)⁻¹, mul_inv_cancel_left,
      inv_mul_cancel]
  case zigzag' =>
    intro i a t m m' h hs
    rw [cupW, capW, Linear.smul_comp, Linear.comp_smul, smul_smul]
    refine (smul_one_of (n := 1) ((hz i a t m m' h hs).2.trans (by rw [one_mul])) ?_).trans
      (one_smul _ _)
    change cupC i a t m * z i a t m * (u i (a + 1) t m)⁻¹ * (cupC i a t m * u i a t m)⁻¹ *
      (u i a t m * u i (a + 1) t m * (z i a t m)⁻¹) = 1
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_one]
    abel
  case dotCap =>
    intro i a t t' m m' h hs hd h₁ h₂
    rw [dotW, dotW, capW, Linear.comp_smul, Linear.comp_smul, hF.dotCap i a h hs hd]
  case dotCup =>
    intro i a t t' m m' h hs hd h₁ h₂
    rw [dotW, dotW, cupW, Linear.smul_comp, Linear.smul_comp, hF.dotCup i a h hs hd]
  case dotSq =>
    intro i p t t' t'' m h hd hd'
    rw [dotW, dotW, hF.dotSq i p h hd hd']
  case dot_cup =>
    intro i j a p p' t t' m m' hp₀ h hs hp hp' hd
    rw [dotW, dotW, cupW, cupW, Linear.comp_smul, Linear.smul_comp, hF.dot_cup hp₀ h hs hp hp' hd]
    by_cases h0 : F.dot m hp hd = 0
    · rw [← hF.dot_cup hp₀ h hs hp hp' hd, h0, Limits.zero_comp, smul_zero, smul_zero]
    · rw [(inv h hp hd h0).1]
  case cap_dot =>
    intro i j a p p' t t' m m' hp₀ h hs hp hp' hd
    rw [dotW, dotW, capW, capW, Linear.comp_smul, Linear.smul_comp,
      ← hF.cap_dot hp₀ h hs hp hp' hd]
    by_cases h0 : F.dot m hp hd = 0
    · rw [h0, Limits.comp_zero, smul_zero, smul_zero]
    · rw [(inv h hp hd h0).2]
  case neck =>
    intro i a t t' m m' h hs hd h₁ h₂
    obtain ⟨α, β, hσ⟩ := hF.neck i a h hs hd
    refine ⟨α * (((cupC i a t' m * capC i a t' m)⁻¹ : kˣ) : k),
      β * (((cupC i a t m * capC i a t m)⁻¹ : kˣ) : k), ?_⟩
    rw [dotW, dotW, cupW, cupW, capW, capW, hσ]
    simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, mul_assoc,
      ← Units.val_mul]
    congr 2 <;> simp [mul_comm, mul_left_comm]
  case dot_dot =>
    intro i j p q t t₁ t₂ t₃ m h h' hd hd₁ hd' hd₂
    rw [dotW, dotW, dotW, dotW, hF.dot_dot h h' hd hd₁ hd' hd₂]
  case cup_cup =>
    intro i a c c' t m m₁ m₃ hc₀ hac ha hc hs ha' hc' hs'
    simp only [cupW]
    exact exists_unit_smul_comp (hF.cup_cup t hc₀ hac ha hc hs ha' hc' hs') _ _ _ _
  case cup_cap =>
    intro i a c c' t m m₁ m₃ hc₀ hac ha hc hs ha' hc' hs'
    simp only [cupW, capW]
    exact exists_unit_smul_comp (hF.cup_cap t hc₀ hac ha hc hs ha' hc' hs') _ _ _ _
  case cap_cup =>
    intro i a c c' t m m₁ m₃ hc₀ hac ha hc hs ha' hc' hs'
    simp only [cupW, capW]
    exact exists_unit_smul_comp (hF.cap_cup t hc₀ hac ha hc hs ha' hc' hs') _ _ _ _
  case cap_cap =>
    intro i a c c' t m m₁ m₃ hc₀ hac ha hc hs ha' hc' hs'
    simp only [capW]
    exact exists_unit_smul_comp (hF.cap_cap t hc₀ hac ha hc hs ha' hc' hs') _ _ _ _
  case cup_cup_comm =>
    intro i j a c t m m₁ m₂ m₃ hij ha hc hi hj ha' hc' hi' hj'
    simp only [cupW]
    exact exists_unit_smul_comp (hF.cup_cup_comm t hij ha hc hi hj ha' hc' hi' hj') _ _ _ _
  case cup_cap_comm =>
    intro i j a c t m m₁ m₂ m₃ hij ha hc hi hj ha' hc' hi' hj'
    simp only [cupW, capW]
    exact exists_unit_smul_comp (hF.cup_cap_comm t hij ha hc hi hj ha' hc' hi' hj') _ _ _ _
  case cap_cap_comm =>
    intro i j a c t m m₁ m₂ m₃ hij ha hc hi hj ha' hc' hi' hj'
    simp only [capW]
    exact exists_unit_smul_comp (hF.cap_cap_comm t hij ha hc hi hj ha' hc' hi' hj') _ _ _ _

end IsExactUpToUnits

end FoamCat.GenFamily
