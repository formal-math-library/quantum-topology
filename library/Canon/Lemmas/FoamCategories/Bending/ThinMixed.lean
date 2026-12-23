/-
The relations of two neighbouring colours between thin ladders.
-/
import Canon.Lemmas.FoamCategories.Bending.ThinLayers
import Canon.Lemmas.KLR.BraidCorrection

/-!
# Relations of two colours between thin ladders

* `FoamCat.thinFoam_double`, `FoamCat.thinFoam_double'`: the double crossings.
* `FoamCat.thinFoam_dotSlide`: the dots slide through the crossings.
-/

universe u

open PresentedBicategory KacMoody MvPolynomial

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ} {L R : List ℕ}

/-- The word `0 1` fits exactly when its rungs stay within the labels `0, …, n`. -/
theorem wordFits_upWord {p q r : ℤ} :
    WordFits n [(0 : Fin 2), 1] (p, q, r) ↔
      0 ≤ p ∧ p + 1 ≤ n ∧ 0 ≤ q ∧ q + 1 ≤ n ∧ 1 ≤ r ∧ r ≤ n := by
  simp [WordFits, colourShift, RungFits]
  omega

/-- The word `1 0` fits exactly when its rungs stay within the labels `0, …, n`. -/
theorem wordFits_downWord {p q r : ℤ} :
    WordFits n [(1 : Fin 2), 0] (p, q, r) ↔
      0 ≤ p ∧ p + 1 ≤ n ∧ 1 ≤ q ∧ q ≤ n ∧ 1 ≤ r ∧ r ≤ n := by
  simp [WordFits, colourShift, RungFits]
  omega

variable {A b c : ℕ}

/-- The rungs and dots of the word `0 1` in natural labels. -/
theorem thin_upWord (hA : A + 1 ≤ n) (hb : b + 1 ≤ n) (hc : c + 1 ≤ n) :
    thinLabels L R ((A : ℤ), (b : ℤ), (c : ℤ) + 1) =
        some (eraseZeros (L ++ [A, b, c + 1] ++ R)) ∧
      thinWord n L [(0 : Fin 2), 1] ((A : ℤ), (b : ℤ), (c : ℤ) + 1) =
        eRung L A b 1 ++ eRung (L ++ [A]) b c 1 ∧
      thinFoam n L R k ((A : ℤ), (b : ℤ), (c : ℤ) + 1)
          (((A : ℤ), (b : ℤ), (c : ℤ) + 1) + wordShift [(0 : Fin 2), 1]) (halfDot k [] 0 [1]) =
        whisk k [] (eRung (L ++ [A]) b c 1) (dotFoam k L A b (c :: R)) ∧
      thinFoam n L R k ((A : ℤ), (b : ℤ), (c : ℤ) + 1)
          (((A : ℤ), (b : ℤ), (c : ℤ) + 1) + wordShift [(0 : Fin 2), 1]) (halfDot k [0] 1 []) =
        whisk k (eRung L A b 1) [] (dotFoam k (L ++ [A]) b c R) := by
  have h : WordFits n [(0 : Fin 2), 1] ((A : ℤ), (b : ℤ), (c : ℤ) + 1) :=
    wordFits_upWord.2 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have h' : WordFits n [(1 : Fin 2)] ((A : ℤ), (b : ℤ), (c : ℤ) + 1) := h.1
  have u₁ : thinRung n L 1 ((A : ℤ), (b : ℤ), (c : ℤ) + 1) = eRung (L ++ [A]) b c 1 :=
    thinRung_one (by simp) rfl rfl hb hc
  have u₀ : thinRung n L 0 ((A : ℤ), (b : ℤ) + 1, (c : ℤ)) = eRung L A b 1 :=
    thinRung_zero rfl rfl hA hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [thinLabels, show ((c : ℤ) + 1).toNat = c + 1 by omega]
  · simp [thinWord_two, colourShift, u₁, u₀]
  · simp [thinFoam_halfDot, h, thinWord_one, u₁, thinGenFoam, colourShift]
  · simp [thinFoam_halfDot, h', thinWord_one, u₀, thinGenFoam, colourShift]

/-- The rungs and dots of the word `1 0` in natural labels. -/
theorem thin_downWord (hA : A + 1 ≤ n) (hb : b + 1 ≤ n) (hc : c + 1 ≤ n) :
    thinWord n L [(1 : Fin 2), 0] ((A : ℤ), (b : ℤ) + 1, (c : ℤ) + 1) = downWeb L A b c ∧
      thinFoam n L R k ((A : ℤ), (b : ℤ) + 1, (c : ℤ) + 1)
          (((A : ℤ), (b : ℤ) + 1, (c : ℤ) + 1) + wordShift [(1 : Fin 2), 0]) (halfDot k [] 1 [0]) =
        downDotJ k L A b c R ∧
      thinFoam n L R k ((A : ℤ), (b : ℤ) + 1, (c : ℤ) + 1)
          (((A : ℤ), (b : ℤ) + 1, (c : ℤ) + 1) + wordShift [(1 : Fin 2), 0]) (halfDot k [1] 0 []) =
        downDotI k L A b c R := by
  have h : WordFits n [(1 : Fin 2), 0] ((A : ℤ), (b : ℤ) + 1, (c : ℤ) + 1) :=
    wordFits_downWord.2 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have h' : WordFits n [(0 : Fin 2)] ((A : ℤ), (b : ℤ) + 1, (c : ℤ) + 1) := h.1
  have d₀ : thinRung n L 0 ((A : ℤ), (b : ℤ) + 1, (c : ℤ) + 1) = eRung L A b 1 :=
    thinRung_zero rfl rfl hA hb
  have d₁ : thinRung n L 1 ((A : ℤ) + 1, (b : ℤ), (c : ℤ) + 1) = eRung (L ++ [A + 1]) b c 1 :=
    thinRung_one (by omega) rfl rfl hb hc
  have e₁ : ((A : ℤ) + 1).toNat = A + 1 := by omega
  have e₂ : ((c : ℤ) + 1).toNat = c + 1 := by omega
  have e₃ : ((b : ℤ) + 1).toNat = b + 1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · simp [thinWord_two, colourShift, d₀, d₁, downWeb]
  · simp [thinFoam_halfDot, h, thinWord_one, d₀, thinGenFoam, colourShift, e₁,
      ← dotFoam_downWeb.2]
  · simp [thinFoam_halfDot, h', thinWord_one, d₁, thinGenFoam, colourShift, e₂, e₃,
      ← dotFoam_downWeb.1]

/-- The crossings of the words `0 1` and `1 0` in natural labels. -/
theorem thin_crossWords (hA : A + 1 ≤ n) (hb : b + 2 ≤ n) (hc : c + 1 ≤ n) (d : ℤ × ℤ × ℤ) :
    thinFoam n L R k ((A : ℤ), (b : ℤ) + 1, (c : ℤ) + 1) d (halfCross k [] 0 1 []) =
        crossUpFoam k L A b c R ∧
      thinFoam n L R k ((A : ℤ), (b : ℤ) + 1, (c : ℤ) + 1) d (halfCross k [] 1 0 []) =
        crossDownFoam k L A b c R := by
  have h : WordFits n [(0 : Fin 2), 1] ((A : ℤ), (b : ℤ) + 1, (c : ℤ) + 1) :=
    wordFits_upWord.2 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  have h' : WordFits n [(1 : Fin 2), 0] ((A : ℤ), (b : ℤ) + 1, (c : ℤ) + 1) :=
    wordFits_downWord.2 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  constructor <;>
    simp [thinFoam_halfCross, h, h', thinGenFoam, whisk_nil,
      show ((b : ℤ) + 1).toNat = b + 1 by omega, show ((c : ℤ) + 1).toNat = c + 1 by omega]

/-- The double crossing on `0 1` is the difference of the dots. -/
theorem thinFoam_double {Q : MvPolynomial (Fin 2) k} (hQ : Q = X 1 - X 0) {a : ℤ × ℤ × ℤ}
    (h : WordFits n [(0 : Fin 2), 1] a) :
    FoamEq k n (thinLabels L R a) (thinWord n L [(0 : Fin 2), 1] a)
      (thinWord n L [(0 : Fin 2), 1] a)
      (thinFoam n L R k a (a + wordShift [(0 : Fin 2), 1])
        (halfCross k [] 0 1 [] * halfCross k [] 1 0 [] -
          KLRAlgebra.evalTwo Q 1 (halfDot k [] 0 [1]) (halfDot k [0] 1 []))) 0 := by
  obtain ⟨p, q, r⟩ := a
  obtain ⟨hp, hp', hq, hq', hr, hr'⟩ := wordFits_upWord.1 h
  obtain ⟨A, rfl⟩ := Int.eq_ofNat_of_zero_le hp
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, r = c + 1 := ⟨(r - 1).toNat, by omega⟩
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hq
  obtain ⟨e₀, e₁, e₂, e₃⟩ := thin_upWord (k := k) (n := n) (L := L) (R := R) (A := A) (b := b)
    (c := c) (by omega) (by omega) (by omega)
  have hQ' : KLRAlgebra.evalTwo Q (1 : PreCell k (Fin 2) (HalfGen (Fin 2))) (halfDot k [] 0 [1])
      (halfDot k [0] 1 []) = halfDot k [0] 1 [] - halfDot k [] 0 [1] := by
    rw [hQ, sub_eq_add_neg, ← neg_one_mul (X 0 : MvPolynomial (Fin 2) k), ← map_one C, ← map_neg,
      KLRAlgebra.evalTwo_add,
      KLRAlgebra.evalTwo_X_one, C_mul_X_eq_monomial, KLRAlgebra.evalTwo_monomial]
    simp [sub_eq_add_neg]
  rw [hQ', map_sub, map_mul, map_sub, e₀, e₁, e₂, e₃]
  cases b with
  | zero =>
    have hd : ¬ WordFits n [(1 : Fin 2), 0] ((A : ℤ), ((0 : ℕ) : ℤ), (c : ℤ) + 1) := fun h => by
      have := (wordFits_downWord.1 h).2.2.1
      omega
    refine FoamEq.of_eq ?_
    simp only [thinFoam_halfCross, hd, and_false, if_false, zero_mul, zero_sub, neg_eq_zero,
      sub_eq_zero]
    simp [dotFoam, placed, eRung, mergeWord, splitWord, pieceCell, whisk_whisk,
      eraseZeros, List.filter_cons]
  | succ b =>
    obtain ⟨e₄, e₅⟩ := thin_crossWords (k := k) (n := n) (L := L) (R := R) (A := A) (b := b)
      (c := c) (show A + 1 ≤ n by omega) (show b + 2 ≤ n by omega) (by omega)
      (((A : ℤ), (b : ℤ) + 1, (c : ℤ) + 1) + wordShift [(0 : Fin 2), 1])
    simp only [Nat.cast_add, Nat.cast_one, e₄, e₅, dotFoam_upWeb]
    exact ((crossUpFoam_mul_crossDownFoam (by omega) (by omega)).sub (FoamEq.refl _)).trans
      (FoamEq.of_eq (sub_self _))

/-- The double crossing on `1 0` is the difference of the dots. -/
theorem thinFoam_double' {Q : MvPolynomial (Fin 2) k} (hQ : Q = X 0 - X 1) {a : ℤ × ℤ × ℤ}
    (h : WordFits n [(1 : Fin 2), 0] a) :
    FoamEq k n (thinLabels L R a) (thinWord n L [(1 : Fin 2), 0] a)
      (thinWord n L [(1 : Fin 2), 0] a)
      (thinFoam n L R k a (a + wordShift [(1 : Fin 2), 0])
        (halfCross k [] 1 0 [] * halfCross k [] 0 1 [] -
          KLRAlgebra.evalTwo Q 1 (halfDot k [] 1 [0]) (halfDot k [1] 0 []))) 0 := by
  obtain ⟨p, q, r⟩ := a
  obtain ⟨hp, hp', hq, hq', hr, hr'⟩ := wordFits_downWord.1 h
  obtain ⟨A, rfl⟩ := Int.eq_ofNat_of_zero_le hp
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, r = c + 1 := ⟨(r - 1).toNat, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, q = b + 1 := ⟨(q - 1).toNat, by omega⟩
  obtain ⟨e₁, e₂, e₃⟩ := thin_downWord (k := k) (n := n) (L := L) (R := R) (A := A) (b := b)
    (c := c) (by omega) (by omega) (by omega)
  have e₀ : thinLabels L R ((A : ℤ), (b : ℤ) + 1, (c : ℤ) + 1) =
      some (eraseZeros (L ++ [A, b + 1, c + 1] ++ R)) := by
    simp [thinLabels, show ((b : ℤ) + 1).toNat = b + 1 by omega,
      show ((c : ℤ) + 1).toNat = c + 1 by omega]
  have hQ' : KLRAlgebra.evalTwo Q (1 : PreCell k (Fin 2) (HalfGen (Fin 2))) (halfDot k [] 1 [0])
      (halfDot k [1] 0 []) = halfDot k [] 1 [0] - halfDot k [1] 0 [] := by
    rw [hQ, sub_eq_add_neg, ← neg_one_mul (X 1 : MvPolynomial (Fin 2) k), ← map_one C, ← map_neg,
      KLRAlgebra.evalTwo_add,
      KLRAlgebra.evalTwo_X_zero, C_mul_X_eq_monomial, KLRAlgebra.evalTwo_monomial]
    simp [sub_eq_add_neg]
  rw [hQ', map_sub, map_mul, map_sub, e₀, e₁, e₂, e₃]
  by_cases hb : b + 2 ≤ n
  · obtain ⟨e₄, e₅⟩ := thin_crossWords (k := k) (n := n) (L := L) (R := R) (A := A) (b := b)
      (c := c) (show A + 1 ≤ n by omega) hb (by omega)
      (((A : ℤ), (b : ℤ) + 1, (c : ℤ) + 1) + wordShift [(1 : Fin 2), 0])
    rw [e₄, e₅]
    exact ((crossDownFoam_mul_crossUpFoam (by omega) hb).sub (FoamEq.refl _)).trans
      (FoamEq.of_eq (sub_self _))
  · have hu : ¬ WordFits n [(0 : Fin 2), 1] ((A : ℤ), (b : ℤ) + 1, (c : ℤ) + 1) := fun h => by
      have := (wordFits_upWord.1 h).2.2.2.1
      omega
    simp only [thinFoam_halfCross, hu, and_false, if_false, zero_mul]
    exact ((FoamEq.refl 0).sub (downDot_eq_of_lt (by omega) (by omega) (by omega)).symm).trans
      (FoamEq.of_eq (sub_self 0))

/-- The dots slide through the crossings of two colours. -/
theorem thinFoam_dotSlide {s t : Fin 2} (hst : s ≠ t) {a : ℤ × ℤ × ℤ}
    (h : WordFits n [s, t] a) :
    FoamEq k n (thinLabels L R a) (thinWord n L [s, t] a) (thinWord n L [t, s] a)
        (thinFoam n L R k a (a + wordShift [s, t]) (halfDot k [] s [t] * halfCross k [] s t [] -
          halfCross k [] s t [] * halfDot k [t] s [])) 0 ∧
      FoamEq k n (thinLabels L R a) (thinWord n L [s, t] a) (thinWord n L [t, s] a)
        (thinFoam n L R k a (a + wordShift [s, t]) (halfDot k [s] t [] * halfCross k [] s t [] -
          halfCross k [] s t [] * halfDot k [] t [s])) 0 := by
  classical
  by_cases h' : WordFits n [t, s] a
  swap
  · have h₀ : thinFoam n L R k a (a + wordShift [s, t]) (halfCross k [] s t []) = 0 := by
      simp [thinFoam_halfCross, h']
    simp only [map_sub, map_mul, h₀, mul_zero, zero_mul, sub_zero]
    exact ⟨FoamEq.refl 0, FoamEq.refl 0⟩
  obtain ⟨p, q, r⟩ := a
  obtain ⟨hu, hd⟩ : WordFits n [(0 : Fin 2), 1] (p, q, r) ∧
      WordFits n [(1 : Fin 2), 0] (p, q, r) := by
    rcases (show s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨h, h'⟩, ⟨h', h⟩]
  obtain ⟨hp, hp', -, hq', hr, hr'⟩ := wordFits_upWord.1 hu
  obtain ⟨-, -, hq, -⟩ := wordFits_downWord.1 hd
  obtain ⟨A, rfl⟩ := Int.eq_ofNat_of_zero_le hp
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, r = c + 1 := ⟨(r - 1).toNat, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, q = b + 1 := ⟨(q - 1).toNat, by omega⟩
  obtain ⟨eo, eu, eu₀, eu₁⟩ := thin_upWord (k := k) (n := n) (L := L) (R := R) (A := A)
    (b := b + 1) (c := c) (by omega) (by omega) (by omega)
  obtain ⟨ed, ed₁, ed₀⟩ := thin_downWord (k := k) (n := n) (L := L) (R := R) (A := A)
    (b := b) (c := c) (by omega) (by omega) (by omega)
  obtain ⟨ec, ec'⟩ := thin_crossWords (k := k) (n := n) (L := L) (R := R) (A := A) (b := b)
    (c := c) (show A + 1 ≤ n by omega) (by omega) (by omega)
    (((A : ℤ), (b : ℤ) + 1, (c : ℤ) + 1) + wordShift [(0 : Fin 2), 1])
  have es : wordShift [(1 : Fin 2), 0] = wordShift [(0 : Fin 2), 1] := by simp [add_comm]
  rw [es] at ed₁ ed₀
  simp only [Nat.cast_add, Nat.cast_one, dotFoam_upWeb] at eo eu eu₀ eu₁
  replace eu : thinWord n L [(0 : Fin 2), 1] ((A : ℤ), (b : ℤ) + 1, (c : ℤ) + 1) =
    upWeb L A b c := eu
  rcases (show s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [map_sub, map_mul, eo, eu, ed, eu₀, eu₁, ed₀, ed₁, ec]
    obtain ⟨s₁, s₂⟩ := upDot_mul_crossUpFoam (k := k) (L := L) (a := A) (c := c) (R := R)
      (n := n) (b := b) (by omega) (by omega)
    exact ⟨(s₁.sub (FoamEq.refl _)).trans (FoamEq.of_eq (sub_self _)),
      (s₂.sub (FoamEq.refl _)).trans (FoamEq.of_eq (sub_self _))⟩
  · simp only [es, map_sub, map_mul, eo, eu, ed, eu₀, eu₁, ed₀, ed₁, ec']
    obtain ⟨s₁, s₂⟩ := downDot_mul_crossDownFoam (k := k) (L := L) (a := A) (c := c) (R := R)
      (n := n) (b := b) (by omega) (by omega)
    exact ⟨(s₂.sub (FoamEq.refl _)).trans (FoamEq.of_eq (sub_self _)),
      (s₁.sub (FoamEq.refl _)).trans (FoamEq.of_eq (sub_self _))⟩

end FoamCat
