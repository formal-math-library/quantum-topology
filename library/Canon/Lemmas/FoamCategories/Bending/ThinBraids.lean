/-
The braid relations between thin ladders of two colours.
-/
import Canon.Lemmas.FoamCategories.Bending.ThinLayers
import Canon.Lemmas.FoamCategories.FoamKLR.Braid.BraidDown
import Canon.Lemmas.FoamCategories.FoamKLR.Braid.BraidUp
import Canon.Lemmas.FoamCategories.FoamKLR.Mixed.PairPastRungDown
import Canon.Lemmas.FoamCategories.FoamKLR.Mixed.PairPastRungUp
import Canon.Lemmas.KLR.BraidCorrection

/-!
# Braid relations between thin ladders of two colours

* `FoamCat.thinFoam_braid_zero_one_zero`, `FoamCat.thinFoam_braid_one_zero_one`: two rungs of
  one colour with a rung of the other between them.
* `FoamCat.thinFoam_braid_zero_zero_one`, `FoamCat.thinFoam_braid_one_zero_zero`: two rungs of
  colour `0` next to each other and a rung of colour `1`.
* `FoamCat.thinFoam_braid_one_one_zero`, `FoamCat.thinFoam_braid_zero_one_one`: the same with
  two rungs of colour `1` and a rung of colour `0`.
-/

universe u

open PresentedBicategory KacMoody MvPolynomial

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ} {L R : List ℕ}

/-- The correction of the braid relation is the coefficient of the first variable. -/
theorem divDiff_X_sub {S : Type*} [Ring S] [Algebra k S] (x y z : S) :
    KLRAlgebra.divDiff (X 1 - X 0 : MvPolynomial (Fin 2) k) 1 x y z = -1 ∧
      KLRAlgebra.divDiff (X 0 - X 1 : MvPolynomial (Fin 2) k) 1 x y z = 1 := by
  constructor
  · rw [sub_eq_add_neg, ← neg_one_mul (X 0 : MvPolynomial (Fin 2) k), ← map_one C, ← map_neg,
      KLRAlgebra.divDiff_add, KLRAlgebra.divDiff_X_one, C_mul_X_eq_monomial,
      KLRAlgebra.divDiff_monomial]
    simp
  · rw [sub_eq_add_neg, ← neg_one_mul (X 1 : MvPolynomial (Fin 2) k), ← map_one C, ← map_neg,
      KLRAlgebra.divDiff_add, KLRAlgebra.divDiff_X_zero, C_mul_X_eq_monomial,
      KLRAlgebra.divDiff_monomial]
    simp

/-- The braid relation on `0 1 0`. -/
theorem thinFoam_braid_zero_one_zero {Q : MvPolynomial (Fin 2) k} (hQ : Q = X 1 - X 0)
    {a : ℤ × ℤ × ℤ} (h : WordFits n [(0 : Fin 2), 1, 0] a) :
    FoamEq k n (thinLabels L R a) (thinWord n L [(0 : Fin 2), 1, 0] a)
      (thinWord n L [(0 : Fin 2), 1, 0] a)
      (thinFoam n L R k a (a + wordShift [(0 : Fin 2), 1, 0])
        (halfCross k [] 0 1 [0] * halfCross k [1] 0 0 [] * halfCross k [] 1 0 [0] -
          halfCross k [0] 1 0 [] * halfCross k [] 0 0 [1] * halfCross k [0] 0 1 [] -
          KLRAlgebra.divDiff Q 1 (halfDot k [] 0 [1, 0]) (halfDot k [0] 1 [0])
            (halfDot k [0, 1] 0 []))) 0 := by
  obtain ⟨p, q, r⟩ := a
  have hb := h
  simp [WordFits, RungFits, colourShift] at hb
  obtain ⟨A, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ p by omega)
  obtain ⟨e, rfl⟩ : ∃ e : ℕ, q = e + 1 := ⟨(q - 1).toNat, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, r = c + 1 := ⟨(r - 1).toNat, by omega⟩
  have hA : A + 2 ≤ n := by omega
  have he : e + 1 ≤ n := by omega
  have hc : c + 1 ≤ n := by omega
  have eo : thinLabels L R ((A : ℤ), (e : ℤ) + 1, (c : ℤ) + 1) =
      some (eraseZeros (L ++ [A, e + 1, c + 1] ++ R)) := by
    simp [thinLabels, show ((e : ℤ) + 1).toNat = e + 1 by omega,
      show ((c : ℤ) + 1).toNat = c + 1 by omega]
  have r₀ : thinRung n L 0 ((A : ℤ), (e : ℤ) + 1, (c : ℤ) + 1) = eRung L A e 1 :=
    thinRung_zero rfl rfl (by omega) he
  have r₁ : thinRung n L 1 ((A : ℤ) + 1, (e : ℤ), (c : ℤ) + 1) = eRung (L ++ [A + 1]) e c 1 :=
    thinRung_one (by omega) rfl rfl he hc
  have r₂ : thinRung n L 0 ((A : ℤ) + 1, (e : ℤ) + 1, (c : ℤ)) = eRung L (A + 1) e 1 :=
    thinRung_zero (by omega) rfl (by omega) he
  have ex : thinWord n L [(0 : Fin 2), 1, 0] ((A : ℤ), (e : ℤ) + 1, (c : ℤ) + 1) =
      braidWeb L A e c := by
    simp [thinWord, colourShift, r₀, r₁, r₂, braidWeb, downWeb]
  rw [hQ, (divDiff_X_sub _ _ _).1, sub_neg_eq_add, map_add, map_sub, map_one, map_mul, map_mul,
    map_mul, map_mul, eo, ex]
  have hsnd : e + 2 ≤ n →
      thinFoam n L R k ((A : ℤ), (e : ℤ) + 1, (c : ℤ) + 1)
          (((A : ℤ), (e : ℤ) + 1, (c : ℤ) + 1) + wordShift [(0 : Fin 2), 1, 0])
          (halfCross k [0] 1 0 []) *
        thinFoam n L R k ((A : ℤ), (e : ℤ) + 1, (c : ℤ) + 1)
          (((A : ℤ), (e : ℤ) + 1, (c : ℤ) + 1) + wordShift [(0 : Fin 2), 1, 0])
          (halfCross k [] 0 0 [1]) *
        thinFoam n L R k ((A : ℤ), (e : ℤ) + 1, (c : ℤ) + 1)
          (((A : ℤ), (e : ℤ) + 1, (c : ℤ) + 1) + wordShift [(0 : Fin 2), 1, 0])
          (halfCross k [0] 0 1 []) = braidFirst k L A e c R := fun he' => by
    have h₁ : WordFits n [(1 : Fin 2), 0] ((A : ℤ), (e : ℤ) + 1, (c : ℤ) + 1) := h.1
    have h₂ : WordFits n [(0 : Fin 2), 1] ((A : ℤ), (e : ℤ) + 1, (c : ℤ) + 1) := by
      simp [WordFits, RungFits, colourShift]
      omega
    have h₃ : WordFits n [(0 : Fin 2), 0, 1] ((A : ℤ), (e : ℤ) + 1, (c : ℤ) + 1) := by
      simp [WordFits, RungFits, colourShift]
      omega
    have s₁ : thinRung n L 1 ((A : ℤ), (e : ℤ) + 1, (c : ℤ) + 1) =
        eRung (L ++ [A]) (e + 1) c 1 :=
      thinRung_one (by simp) (by simp) rfl (by omega) hc
    simp [thinFoam_halfCross, h₁, h₂, h₃, thinWord_one, colourShift, r₂, s₁, thinGenFoam,
      crossSameFoam_eq, braidFirst, show ((e : ℤ) + 1 + 1).toNat - 2 = e by omega,
      show ((e : ℤ) + 1).toNat = e + 1 by omega, show ((c : ℤ) + 1).toNat = c + 1 by omega,
      show (A : ℤ) + 2 - 1 = A + 1 by omega]
  cases e with
  | zero =>
    have h₀ : ¬ WordFits n [(1 : Fin 2), 0, 0]
        ((A : ℤ), ((0 : ℕ) : ℤ) + 1, (c : ℤ) + 1) := by
      simp [WordFits, RungFits, colourShift]
    have z : thinFoam n L R k ((A : ℤ), ((0 : ℕ) : ℤ) + 1, (c : ℤ) + 1)
        (((A : ℤ), ((0 : ℕ) : ℤ) + 1, (c : ℤ) + 1) + wordShift [(0 : Fin 2), 1, 0])
        (halfCross k [] 1 0 [0]) = 0 := by
      rw [thinFoam_halfCross, if_neg fun hh => h₀ hh.1]
    rw [z, hsnd (by omega), mul_zero, zero_sub]
    exact (FoamEq.of_eq (by simp)).trans ((((braidUp_bottom (by omega)).smul (-1 : k)).add
      (FoamEq.refl 1)).trans (FoamEq.of_eq (by simp)))
  | succ f =>
    have h₁ : WordFits n [(0 : Fin 2), 1, 0] ((A : ℤ), ((f + 1 : ℕ) : ℤ) + 1, (c : ℤ) + 1) := h
    have h₂ : WordFits n [(1 : Fin 2), 0, 0] ((A : ℤ), ((f + 1 : ℕ) : ℤ) + 1, (c : ℤ) + 1) := by
      simp [WordFits, RungFits, colourShift]
      omega
    have h₃ : WordFits n [(0 : Fin 2), 0] ((A : ℤ), ((f + 1 : ℕ) : ℤ) + 1, (c : ℤ) + 1) := by
      simp [WordFits, RungFits, colourShift]
      omega
    have t₁ : thinRung n L 1 ((A : ℤ) + 2, (f : ℤ), (c : ℤ) + 1) =
        eRung (L ++ [A + 2]) f c 1 :=
      thinRung_one (by omega) rfl rfl (by omega) hc
    have hfst : thinFoam n L R k ((A : ℤ), ((f + 1 : ℕ) : ℤ) + 1, (c : ℤ) + 1)
          (((A : ℤ), ((f + 1 : ℕ) : ℤ) + 1, (c : ℤ) + 1) + wordShift [(0 : Fin 2), 1, 0])
          (halfCross k [] 0 1 [0]) *
        thinFoam n L R k ((A : ℤ), ((f + 1 : ℕ) : ℤ) + 1, (c : ℤ) + 1)
          (((A : ℤ), ((f + 1 : ℕ) : ℤ) + 1, (c : ℤ) + 1) + wordShift [(0 : Fin 2), 1, 0])
          (halfCross k [1] 0 0 []) *
        thinFoam n L R k ((A : ℤ), ((f + 1 : ℕ) : ℤ) + 1, (c : ℤ) + 1)
          (((A : ℤ), ((f + 1 : ℕ) : ℤ) + 1, (c : ℤ) + 1) + wordShift [(0 : Fin 2), 1, 0])
          (halfCross k [] 1 0 [0]) = braidSecond k L A f c R := by
      push_cast at r₀ t₁ h₁ h₂ h₃ ⊢
      simp [thinFoam_halfCross, h₁, h₂, h₃, thinWord_one, colourShift, r₀, t₁, thinGenFoam,
        crossSameFoam_eq, braidSecond, add_comm 1 f,
        show ((f : ℤ) + 1 + 1).toNat - 2 = f by omega,
        show ((f : ℤ) + 1).toNat = f + 1 by omega, show ((c : ℤ) + 1).toNat = c + 1 by omega,
        show ((A : ℤ) + 1).toNat = A + 1 by omega]
    rw [hfst]
    by_cases hf : f + 3 ≤ n
    · rw [hsnd (by omega)]
      exact (FoamEq.of_eq (by simp)).trans ((((braidUp hA hf).smul (-1 : k)).add
        (FoamEq.refl 1)).trans (FoamEq.of_eq (by simp)))
    · have h₀ : ¬ WordFits n [(1 : Fin 2)] ((A : ℤ), ((f + 1 : ℕ) : ℤ) + 1, (c : ℤ) + 1) := by
        simp [WordFits, RungFits]
        omega
      have z : thinFoam n L R k ((A : ℤ), ((f + 1 : ℕ) : ℤ) + 1, (c : ℤ) + 1)
          (((A : ℤ), ((f + 1 : ℕ) : ℤ) + 1, (c : ℤ) + 1) + wordShift [(0 : Fin 2), 1, 0])
          (halfCross k [] 0 0 [1]) = 0 := by
        rw [thinFoam_halfCross, if_neg fun hh => h₀ hh.1.1.1]
      rw [z, mul_zero, zero_mul, sub_zero]
      exact ((braidUp_top hA (by omega)).add (FoamEq.refl 1)).trans
        (FoamEq.of_eq (neg_add_cancel 1))

/-- The braid relation on `1 0 1`. -/
theorem thinFoam_braid_one_zero_one {Q : MvPolynomial (Fin 2) k} (hQ : Q = X 0 - X 1)
    {a : ℤ × ℤ × ℤ} (h : WordFits n [(1 : Fin 2), 0, 1] a) :
    FoamEq k n (thinLabels L R a) (thinWord n L [(1 : Fin 2), 0, 1] a)
      (thinWord n L [(1 : Fin 2), 0, 1] a)
      (thinFoam n L R k a (a + wordShift [(1 : Fin 2), 0, 1])
        (halfCross k [] 1 0 [1] * halfCross k [0] 1 1 [] * halfCross k [] 0 1 [1] -
          halfCross k [1] 0 1 [] * halfCross k [] 1 1 [0] * halfCross k [1] 1 0 [] -
          KLRAlgebra.divDiff Q 1 (halfDot k [] 1 [0, 1]) (halfDot k [1] 0 [1])
            (halfDot k [1, 0] 1 []))) 0 := by
  obtain ⟨p, q, r⟩ := a
  have hb := h
  simp [WordFits, RungFits, colourShift] at hb
  obtain ⟨A, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ p by omega)
  obtain ⟨e, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ q by omega)
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, r = c + 2 := ⟨(r - 2).toNat, by omega⟩
  have hA : A + 1 ≤ n := by omega
  have he : e + 1 ≤ n := by omega
  have hc : c + 2 ≤ n := by omega
  have eo : thinLabels L R ((A : ℤ), (e : ℤ), (c : ℤ) + 2) =
      some (eraseZeros (L ++ [A, e, c + 2] ++ R)) := by
    simp [thinLabels, show ((c : ℤ) + 2).toNat = c + 2 by omega]
  have r₀ : thinRung n L 1 ((A : ℤ), (e : ℤ), (c : ℤ) + 2) = eRung (L ++ [A]) e (1 + c) 1 :=
    thinRung_one (by simp) rfl (by omega) he (by omega)
  have r₁ : thinRung n L 0 ((A : ℤ), (e : ℤ) + 1, (c : ℤ) + 1) = eRung L A e 1 :=
    thinRung_zero rfl rfl hA he
  have r₂ : thinRung n L 1 ((A : ℤ) + 1, (e : ℤ), (c : ℤ) + 1) = eRung (L ++ [A + 1]) e c 1 :=
    thinRung_one (by omega) rfl rfl he (by omega)
  have ex : thinWord n L [(1 : Fin 2), 0, 1] ((A : ℤ), (e : ℤ), (c : ℤ) + 2) =
      braidWebDown L A e c := by
    simp [thinWord, colourShift, r₀, show (c : ℤ) + 2 + -1 = c + 1 by omega, r₁, r₂, braidWebDown,
      downWeb]
  rw [hQ, (divDiff_X_sub _ _ _).2, map_sub, map_sub, map_one, map_mul, map_mul, map_mul, map_mul,
    eo, ex]
  have hfst : e + 2 ≤ n →
      thinFoam n L R k ((A : ℤ), (e : ℤ), (c : ℤ) + 2)
          (((A : ℤ), (e : ℤ), (c : ℤ) + 2) + wordShift [(1 : Fin 2), 0, 1])
          (halfCross k [] 1 0 [1]) *
        thinFoam n L R k ((A : ℤ), (e : ℤ), (c : ℤ) + 2)
          (((A : ℤ), (e : ℤ), (c : ℤ) + 2) + wordShift [(1 : Fin 2), 0, 1])
          (halfCross k [0] 1 1 []) *
        thinFoam n L R k ((A : ℤ), (e : ℤ), (c : ℤ) + 2)
          (((A : ℤ), (e : ℤ), (c : ℤ) + 2) + wordShift [(1 : Fin 2), 0, 1])
          (halfCross k [] 0 1 [1]) = braidFirstDown k L A e c R := fun he' => by
    have h₂ : WordFits n [(0 : Fin 2), 1, 1] ((A : ℤ), (e : ℤ), (c : ℤ) + 2) := by
      simp [WordFits, RungFits, colourShift]
      omega
    have h₃ : WordFits n [(1 : Fin 2), 1] ((A : ℤ), (e : ℤ), (c : ℤ) + 2) := by
      simp [WordFits, RungFits, colourShift]
      omega
    have s₁ : thinRung n L 0 ((A : ℤ), (e : ℤ) + 2, (c : ℤ)) = eRung L A (e + 1) 1 :=
      thinRung_zero rfl (by omega) hA (by omega)
    simp [thinFoam_halfCross, h, h₂, h₃, thinWord_one, colourShift, r₀, s₁, thinGenFoam,
      crossSameFoam_eq, braidFirstDown, show ((c : ℤ) + 2).toNat = c + 2 by omega,
      show ((e : ℤ) + 1).toNat = e + 1 by omega, show (c : ℤ) + 2 + -1 = c + 1 by omega,
      show ((c : ℤ) + 1).toNat = c + 1 by omega, show (e : ℤ) + 1 + 1 = e + 2 by omega]
  cases e with
  | zero =>
    have z : thinFoam n L R k ((A : ℤ), ((0 : ℕ) : ℤ), (c : ℤ) + 2)
        (((A : ℤ), ((0 : ℕ) : ℤ), (c : ℤ) + 2) + wordShift [(1 : Fin 2), 0, 1])
        (halfCross k [1] 0 1 []) = 0 := by
      rw [thinFoam_halfCross, if_neg]
      simp [WordFits, RungFits, colourShift]
    rw [z, hfst (by omega), zero_mul, zero_mul, sub_zero]
    exact ((braidDown_bottom hA (by omega) hc).sub (FoamEq.refl 1)).trans
      (FoamEq.of_eq (sub_self 1))
  | succ f =>
    have h₁ : WordFits n [(0 : Fin 2), 1] ((A : ℤ), ((f + 1 : ℕ) : ℤ), (c : ℤ) + 2) := h.1
    have h₂ : WordFits n [(1 : Fin 2), 0] ((A : ℤ), ((f + 1 : ℕ) : ℤ), (c : ℤ) + 2) := by
      simp [WordFits, RungFits, colourShift]
      omega
    have h₃ : WordFits n [(1 : Fin 2), 1, 0] ((A : ℤ), ((f + 1 : ℕ) : ℤ), (c : ℤ) + 2) := by
      simp [WordFits, RungFits, colourShift]
      omega
    have t₀ : thinRung n L 0 ((A : ℤ), (f : ℤ) + 1, (c : ℤ) + 2) = eRung L A f 1 :=
      thinRung_zero rfl rfl hA (by omega)
    have hsnd : thinFoam n L R k ((A : ℤ), ((f + 1 : ℕ) : ℤ), (c : ℤ) + 2)
          (((A : ℤ), ((f + 1 : ℕ) : ℤ), (c : ℤ) + 2) + wordShift [(1 : Fin 2), 0, 1])
          (halfCross k [1] 0 1 []) *
        thinFoam n L R k ((A : ℤ), ((f + 1 : ℕ) : ℤ), (c : ℤ) + 2)
          (((A : ℤ), ((f + 1 : ℕ) : ℤ), (c : ℤ) + 2) + wordShift [(1 : Fin 2), 0, 1])
          (halfCross k [] 1 1 [0]) *
        thinFoam n L R k ((A : ℤ), ((f + 1 : ℕ) : ℤ), (c : ℤ) + 2)
          (((A : ℤ), ((f + 1 : ℕ) : ℤ), (c : ℤ) + 2) + wordShift [(1 : Fin 2), 0, 1])
          (halfCross k [1] 1 0 []) = braidSecondDown k L A f c R := by
      push_cast at r₂ t₀ h₁ h₂ h₃ ⊢
      simp [thinFoam_halfCross, h₁, h₂, h₃, thinWord_one, colourShift, t₀, r₂, thinGenFoam,
        crossSameFoam_eq, braidSecondDown, add_comm 1 c,
        show ((f : ℤ) + 1).toNat = f + 1 by omega, show ((c : ℤ) + 2).toNat = c + 2 by omega,
        show ((A : ℤ) + 1).toNat = A + 1 by omega, show (f : ℤ) + 1 + 1 - 1 = f + 1 by omega]
    rw [hsnd]
    by_cases hf : f + 3 ≤ n
    · rw [hfst (by omega)]
      exact ((braidDown hA hf hc).sub (FoamEq.refl 1)).trans (FoamEq.of_eq (sub_self 1))
    · have z : thinFoam n L R k ((A : ℤ), ((f + 1 : ℕ) : ℤ), (c : ℤ) + 2)
          (((A : ℤ), ((f + 1 : ℕ) : ℤ), (c : ℤ) + 2) + wordShift [(1 : Fin 2), 0, 1])
          (halfCross k [0] 1 1 []) = 0 := by
        rw [thinFoam_halfCross, if_neg]
        simp [WordFits, RungFits, colourShift]
        omega
      rw [z, mul_zero, zero_mul, zero_sub]
      exact (FoamEq.of_eq (by simp)).trans ((((braidDown_top (f := f) hA (by omega) hc).smul
        (-1 : k)).sub (FoamEq.refl 1)).trans (FoamEq.of_eq (by simp)))

/-- The rungs and crossings of the words `0 0 1` and `1 0 0` in natural labels. -/
theorem thinFoam_braid_pair {A f c : ℕ} (hA : A + 2 ≤ n) (hf : f + 3 ≤ n) (hc : c + 1 ≤ n) :
    FoamEq k n (thinLabels L R ((A : ℤ), (f : ℤ) + 2, (c : ℤ) + 1))
        (thinWord n L [(0 : Fin 2), 0, 1] ((A : ℤ), (f : ℤ) + 2, (c : ℤ) + 1))
        (thinWord n L [(1 : Fin 2), 0, 0] ((A : ℤ), (f : ℤ) + 2, (c : ℤ) + 1))
        (thinFoam n L R k ((A : ℤ), (f : ℤ) + 2, (c : ℤ) + 1)
          (((A : ℤ), (f : ℤ) + 2, (c : ℤ) + 1) + wordShift [(0 : Fin 2), 0, 1])
          (halfCross k [] 0 0 [1] * halfCross k [0] 0 1 [] * halfCross k [] 0 1 [0] -
            halfCross k [0] 0 1 [] * halfCross k [] 0 1 [0] * halfCross k [1] 0 0 [])) 0 ∧
      FoamEq k n (thinLabels L R ((A : ℤ), (f : ℤ) + 2, (c : ℤ) + 1))
        (thinWord n L [(1 : Fin 2), 0, 0] ((A : ℤ), (f : ℤ) + 2, (c : ℤ) + 1))
        (thinWord n L [(0 : Fin 2), 0, 1] ((A : ℤ), (f : ℤ) + 2, (c : ℤ) + 1))
        (thinFoam n L R k ((A : ℤ), (f : ℤ) + 2, (c : ℤ) + 1)
          (((A : ℤ), (f : ℤ) + 2, (c : ℤ) + 1) + wordShift [(1 : Fin 2), 0, 0])
          (halfCross k [] 1 0 [0] * halfCross k [0] 1 0 [] * halfCross k [] 0 0 [1] -
            halfCross k [1] 0 0 [] * halfCross k [] 1 0 [0] * halfCross k [0] 1 0 [])) 0 := by
  set a : ℤ × ℤ × ℤ := ((A : ℤ), (f : ℤ) + 2, (c : ℤ) + 1) with ha
  have hx : WordFits n [(0 : Fin 2), 0, 1] a ∧ WordFits n [(1 : Fin 2), 0, 0] a ∧
      WordFits n [(0 : Fin 2), 1, 0] a ∧ WordFits n [(0 : Fin 2), 1] a ∧
      WordFits n [(1 : Fin 2), 0] a ∧ WordFits n [(0 : Fin 2), 0] a := by
    simp [a, WordFits, RungFits, colourShift]
    omega
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hx
  have eo : thinLabels L R a = some (eraseZeros (L ++ [A, f + 2, c + 1] ++ R)) := by
    simp [a, thinLabels, show ((f : ℤ) + 2).toNat = f + 2 by omega,
      show ((c : ℤ) + 1).toNat = c + 1 by omega]
  have r₁ : thinRung n L 1 a = eRung (L ++ [A]) (f + 2) c 1 :=
    thinRung_one (by simp) (by simp) rfl (by omega) hc
  have r₀ : thinRung n L 0 a = eRung L A (1 + f) 1 :=
    thinRung_zero rfl (by omega) (by omega) (by omega)
  have u₂ : thinRung n L 0 ((A : ℤ), (f : ℤ) + 3, (c : ℤ)) = eRung L A (f + 2) 1 :=
    thinRung_zero rfl (by omega) (by omega) (by omega)
  have u₃ : thinRung n L 0 ((A : ℤ) + 1, (f : ℤ) + 2, (c : ℤ)) = eRung L (A + 1) (f + 1) 1 :=
    thinRung_zero (by omega) (by omega) (by omega) (by omega)
  have d₂ : thinRung n L 0 ((A : ℤ) + 1, (f : ℤ) + 1, (c : ℤ) + 1) = eRung L (A + 1) f 1 :=
    thinRung_zero (by omega) rfl (by omega) (by omega)
  have d₃ : thinRung n L 1 ((A : ℤ) + 2, (f : ℤ), (c : ℤ) + 1) = eRung (L ++ [A + 2]) f c 1 :=
    thinRung_one (by omega) rfl rfl (by omega) hc
  have eX : thinWord n L [(0 : Fin 2), 0, 1] a =
      eRung L (A + 1) (f + 1) 1 ++ upWeb L A (f + 1) c := by
    simp [a, thinWord, colourShift, r₁, u₂, u₃, upWeb, show (f : ℤ) + 2 + 1 = f + 3 by omega]
  have eZ : thinWord n L [(1 : Fin 2), 0, 0] a =
      downWeb L (A + 1) f c ++ eRung L A (1 + f) 1 := by
    simp [a, thinWord, colourShift, r₀, d₂, d₃, downWeb, show (f : ℤ) + 2 + -1 = f + 1 by omega]
  have es : wordShift [(1 : Fin 2), 0, 0] = wordShift [(0 : Fin 2), 0, 1] := by decide
  rw [es, map_sub, map_sub]
  simp only [map_mul, eX, eZ, eo]
  have hd : thinFoam n L R k a (a + wordShift [(0 : Fin 2), 0, 1]) (halfCross k [] 0 0 [1]) =
      whisk k [] (eRung (L ++ [A]) (f + 2) c 1) (eeCrossing k L A (f + 1) (c :: R)) := by
    simp [a, thinFoam_halfCross, h₁, thinWord_one, colourShift, r₁, thinGenFoam, crossSameFoam_eq,
      show ((f : ℤ) + 2 + 1).toNat - 2 = f + 1 by omega]
  have he : thinFoam n L R k a (a + wordShift [(0 : Fin 2), 0, 1]) (halfCross k [1] 0 0 []) =
      whisk k (eRung (L ++ [A + 2]) f c 1) [] (eeCrossing k L A f ((c + 1) :: R)) := by
    simp [a, thinFoam_halfCross, h₆, thinWord_one, colourShift, d₃, thinGenFoam, crossSameFoam_eq,
      show ((c : ℤ) + 1).toNat = c + 1 by omega, show ((f : ℤ) + 2).toNat - 2 = f by omega,
      show (A : ℤ) + 2 - 0 = A + 2 by omega, show (f : ℤ) + 2 + -1 = f + 1 by omega]
  have hp : thinFoam n L R k a (a + wordShift [(0 : Fin 2), 0, 1]) (halfCross k [0] 0 1 []) =
        whisk k (eRung L (A + 1) (f + 1) 1) [] (crossUpFoam k L A (f + 1) c R) ∧
      thinFoam n L R k a (a + wordShift [(0 : Fin 2), 0, 1]) (halfCross k [0] 1 0 []) =
        whisk k (eRung L (A + 1) (f + 1) 1) [] (crossDownFoam k L A (f + 1) c R) := by
    constructor <;>
      simp [a, thinFoam_halfCross, h₄, h₅, thinWord_one, colourShift, u₃, thinGenFoam,
        show (A : ℤ) + 2 - 1 = A + 1 by omega, show ((f : ℤ) + 2).toNat - 1 = f + 1 by omega]
  have hq : thinFoam n L R k a (a + wordShift [(0 : Fin 2), 0, 1]) (halfCross k [] 0 1 [0]) =
        whisk k [] (eRung L A (1 + f) 1) (crossUpFoam k L (A + 1) f c R) ∧
      thinFoam n L R k a (a + wordShift [(0 : Fin 2), 0, 1]) (halfCross k [] 1 0 [0]) =
        whisk k [] (eRung L A (1 + f) 1) (crossDownFoam k L (A + 1) f c R) := by
    constructor <;>
      simp [a, thinFoam_halfCross, h₂, h₃, thinWord_one, colourShift, r₀, thinGenFoam,
        show ((A : ℤ) + 1).toNat = A + 1 by omega, show ((f : ℤ) + 2 + -1).toNat - 1 = f by omega]
  rw [hd, he, hp.1, hp.2, hq.1, hq.2]
  exact ⟨((braid_iij (by omega) hf).sub (FoamEq.refl _)).trans (FoamEq.of_eq (sub_self _)),
    ((braid_jii (by omega) hf).symm.sub (FoamEq.refl _)).trans (FoamEq.of_eq (sub_self _))⟩

/-- The braid relation on `0 0 1`. -/
theorem thinFoam_braid_zero_zero_one {a : ℤ × ℤ × ℤ} (h : WordFits n [(0 : Fin 2), 0, 1] a) :
    FoamEq k n (thinLabels L R a) (thinWord n L [(0 : Fin 2), 0, 1] a)
      (thinWord n L [(1 : Fin 2), 0, 0] a)
      (thinFoam n L R k a (a + wordShift [(0 : Fin 2), 0, 1])
        (halfCross k [] 0 0 [1] * halfCross k [0] 0 1 [] * halfCross k [] 0 1 [0] -
          halfCross k [0] 0 1 [] * halfCross k [] 0 1 [0] * halfCross k [1] 0 0 [])) 0 := by
  obtain ⟨p, q, r⟩ := a
  have hb := h
  simp [WordFits, RungFits, colourShift] at hb
  by_cases h' : WordFits n [(1 : Fin 2), 0, 0] (p, q, r)
  swap
  · have z₁ : thinFoam n L R k (p, q, r) ((p, q, r) + wordShift [(0 : Fin 2), 0, 1])
        (halfCross k [] 0 1 [0]) = 0 := by
      rw [thinFoam_halfCross, if_neg fun hh => h' hh.2]
    rw [map_sub, map_mul, map_mul, map_mul, map_mul, z₁, mul_zero, mul_zero, zero_mul, sub_zero]
  simp [WordFits, RungFits, colourShift] at h'
  obtain ⟨A, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ p by omega)
  obtain ⟨f, rfl⟩ : ∃ f : ℕ, q = f + 2 := ⟨(q - 2).toNat, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, r = c + 1 := ⟨(r - 1).toNat, by omega⟩
  exact (thinFoam_braid_pair (by omega) (by omega) (by omega)).1

/-- The braid relation on `1 0 0`. -/
theorem thinFoam_braid_one_zero_zero {a : ℤ × ℤ × ℤ} (h : WordFits n [(1 : Fin 2), 0, 0] a) :
    FoamEq k n (thinLabels L R a) (thinWord n L [(1 : Fin 2), 0, 0] a)
      (thinWord n L [(0 : Fin 2), 0, 1] a)
      (thinFoam n L R k a (a + wordShift [(1 : Fin 2), 0, 0])
        (halfCross k [] 1 0 [0] * halfCross k [0] 1 0 [] * halfCross k [] 0 0 [1] -
          halfCross k [1] 0 0 [] * halfCross k [] 1 0 [0] * halfCross k [0] 1 0 [])) 0 := by
  obtain ⟨p, q, r⟩ := a
  have hb := h
  simp [WordFits, RungFits, colourShift] at hb
  obtain ⟨A, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ p by omega)
  obtain ⟨f, rfl⟩ : ∃ f : ℕ, q = f + 2 := ⟨(q - 2).toNat, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, r = c + 1 := ⟨(r - 1).toNat, by omega⟩
  by_cases hf : f + 3 ≤ n
  · exact (thinFoam_braid_pair (by omega) hf (by omega)).2
  have hn : ¬ WordFits n [(1 : Fin 2)] ((A : ℤ), (f : ℤ) + 2, (c : ℤ) + 1) := by
    simp [WordFits, RungFits]
    omega
  have z₁ : thinFoam n L R k ((A : ℤ), (f : ℤ) + 2, (c : ℤ) + 1)
      (((A : ℤ), (f : ℤ) + 2, (c : ℤ) + 1) + wordShift [(1 : Fin 2), 0, 0])
      (halfCross k [] 0 0 [1]) = 0 := by
    rw [thinFoam_halfCross, if_neg fun hh => hn hh.1.1.1]
  have z₂ : thinFoam n L R k ((A : ℤ), (f : ℤ) + 2, (c : ℤ) + 1)
      (((A : ℤ), (f : ℤ) + 2, (c : ℤ) + 1) + wordShift [(1 : Fin 2), 0, 0])
      (halfCross k [0] 1 0 []) = 0 := by
    rw [thinFoam_halfCross, if_neg fun hh => hn hh.2.1]
  rw [map_sub, map_mul, map_mul, map_mul, map_mul, z₁, z₂, mul_zero, mul_zero, sub_zero]

/-- The braid relations on `1 1 0` and `0 1 1` in natural labels. -/
theorem thinFoam_braid_pairDown {A f c : ℕ} (hA : A + 1 ≤ n) (hf : f + 3 ≤ n) (hc : c + 2 ≤ n) :
    FoamEq k n (thinLabels L R ((A : ℤ), (f : ℤ) + 1, (c : ℤ) + 2))
        (thinWord n L [(1 : Fin 2), 1, 0] ((A : ℤ), (f : ℤ) + 1, (c : ℤ) + 2))
        (thinWord n L [(0 : Fin 2), 1, 1] ((A : ℤ), (f : ℤ) + 1, (c : ℤ) + 2))
        (thinFoam n L R k ((A : ℤ), (f : ℤ) + 1, (c : ℤ) + 2)
          (((A : ℤ), (f : ℤ) + 1, (c : ℤ) + 2) + wordShift [(1 : Fin 2), 1, 0])
          (halfCross k [] 1 1 [0] * halfCross k [1] 1 0 [] * halfCross k [] 1 0 [1] -
            halfCross k [1] 1 0 [] * halfCross k [] 1 0 [1] * halfCross k [0] 1 1 [])) 0 ∧
      FoamEq k n (thinLabels L R ((A : ℤ), (f : ℤ) + 1, (c : ℤ) + 2))
        (thinWord n L [(0 : Fin 2), 1, 1] ((A : ℤ), (f : ℤ) + 1, (c : ℤ) + 2))
        (thinWord n L [(1 : Fin 2), 1, 0] ((A : ℤ), (f : ℤ) + 1, (c : ℤ) + 2))
        (thinFoam n L R k ((A : ℤ), (f : ℤ) + 1, (c : ℤ) + 2)
          (((A : ℤ), (f : ℤ) + 1, (c : ℤ) + 2) + wordShift [(0 : Fin 2), 1, 1])
          (halfCross k [] 0 1 [1] * halfCross k [1] 0 1 [] * halfCross k [] 1 1 [0] -
            halfCross k [0] 1 1 [] * halfCross k [] 0 1 [1] * halfCross k [1] 0 1 [])) 0 := by
  set a : ℤ × ℤ × ℤ := ((A : ℤ), (f : ℤ) + 1, (c : ℤ) + 2) with ha
  have hx : WordFits n [(1 : Fin 2), 1, 0] a ∧ WordFits n [(0 : Fin 2), 1, 1] a ∧
      WordFits n [(1 : Fin 2), 0, 1] a ∧ WordFits n [(0 : Fin 2), 1] a ∧
      WordFits n [(1 : Fin 2), 0] a ∧ WordFits n [(1 : Fin 2), 1] a := by
    simp [a, WordFits, RungFits, colourShift]
    omega
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hx
  have eo : thinLabels L R a = some (eraseZeros (L ++ [A, f + 1, c + 2] ++ R)) := by
    simp [a, thinLabels, show ((f : ℤ) + 1).toNat = f + 1 by omega,
      show ((c : ℤ) + 2).toNat = c + 2 by omega]
  have r₀ : thinRung n L 0 a = eRung L A f 1 :=
    thinRung_zero rfl rfl hA (by omega)
  have r₁ : thinRung n L 1 a = eRung (L ++ [A]) (f + 1) (1 + c) 1 :=
    thinRung_one (by simp) (by simp) (by omega) (by omega) (by omega)
  have d₂ : thinRung n L 1 ((A : ℤ) + 1, (f : ℤ), (c : ℤ) + 2) = eRung (L ++ [A + 1]) f (1 + c) 1 :=
    thinRung_one (by omega) rfl (by omega) (by omega) (by omega)
  have d₃ : thinRung n L 1 ((A : ℤ) + 1, (f : ℤ) + 1, (c : ℤ) + 1) =
      eRung (L ++ [A + 1]) (f + 1) c 1 :=
    thinRung_one (by omega) (by omega) rfl (by omega) (by omega)
  have u₂ : thinRung n L 1 ((A : ℤ), (f : ℤ) + 2, (c : ℤ) + 1) = eRung (L ++ [A]) (f + 2) c 1 :=
    thinRung_one (by simp) (by omega) rfl (by omega) (by omega)
  have u₃ : thinRung n L 0 ((A : ℤ), (f : ℤ) + 3, (c : ℤ)) = eRung L A (f + 2) 1 :=
    thinRung_zero rfl (by omega) hA (by omega)
  have eX : thinWord n L [(1 : Fin 2), 1, 0] a =
      eRung (L ++ [A + 1]) (f + 1) c 1 ++ downWeb L A f (1 + c) := by
    simp [a, thinWord, colourShift, r₀, d₂, d₃, downWeb, show (c : ℤ) + 2 + -1 = c + 1 by omega]
  have eZ : thinWord n L [(0 : Fin 2), 1, 1] a =
      upWeb L A (f + 1) c ++ eRung (L ++ [A]) (f + 1) (1 + c) 1 := by
    simp [a, thinWord, colourShift, r₁, u₂, u₃, upWeb, show (c : ℤ) + 2 + -1 = c + 1 by omega,
      show (c : ℤ) + 2 + -2 = c by omega, show (f : ℤ) + 1 + 1 = f + 2 by omega,
      show (f : ℤ) + 1 + 2 = f + 3 by omega]
  have es : wordShift [(0 : Fin 2), 1, 1] = wordShift [(1 : Fin 2), 1, 0] := by decide
  rw [es, map_sub, map_sub]
  simp only [map_mul, eX, eZ, eo]
  have hd : thinFoam n L R k a (a + wordShift [(1 : Fin 2), 1, 0]) (halfCross k [] 1 1 [0]) =
      whisk k [] (eRung L A f 1) (eeCrossing k (L ++ [A + 1]) f c R) := by
    simp [a, thinFoam_halfCross, h₁, thinWord_one, colourShift, r₀, thinGenFoam, crossSameFoam_eq,
      show ((A : ℤ) + 1).toNat = A + 1 by omega, show ((c : ℤ) + 2).toNat - 2 = c by omega]
  have he : thinFoam n L R k a (a + wordShift [(1 : Fin 2), 1, 0]) (halfCross k [0] 1 1 []) =
      whisk k (eRung L A (f + 2) 1) [] (eeCrossing k (L ++ [A]) (f + 1) c R) := by
    simp [a, thinFoam_halfCross, h₆, thinWord_one, colourShift, u₃, thinGenFoam, crossSameFoam_eq,
      show ((f : ℤ) + 1).toNat = f + 1 by omega, show ((c : ℤ) + 2).toNat - 2 = c by omega,
      show (f : ℤ) + 1 + 1 + 1 = f + 3 by omega]
  have hp : thinFoam n L R k a (a + wordShift [(1 : Fin 2), 1, 0]) (halfCross k [1] 1 0 []) =
        whisk k (eRung (L ++ [A + 1]) (f + 1) c 1) [] (crossDownFoam k L A f (1 + c) R) ∧
      thinFoam n L R k a (a + wordShift [(1 : Fin 2), 1, 0]) (halfCross k [1] 0 1 []) =
        whisk k (eRung (L ++ [A + 1]) (f + 1) c 1) [] (crossUpFoam k L A f (1 + c) R) := by
    constructor <;>
      simp [a, thinFoam_halfCross, h₄, h₅, thinWord_one, colourShift, d₃, thinGenFoam,
        show ((f : ℤ) + 1).toNat = f + 1 by omega, show ((c : ℤ) + 2).toNat - 1 = 1 + c by omega,
        show (f : ℤ) + 1 + 1 - 1 = f + 1 by omega]
  have hq : thinFoam n L R k a (a + wordShift [(1 : Fin 2), 1, 0]) (halfCross k [] 1 0 [1]) =
        whisk k [] (eRung (L ++ [A]) (f + 1) (1 + c) 1) (crossDownFoam k L A (f + 1) c R) ∧
      thinFoam n L R k a (a + wordShift [(1 : Fin 2), 1, 0]) (halfCross k [] 0 1 [1]) =
        whisk k [] (eRung (L ++ [A]) (f + 1) (1 + c) 1) (crossUpFoam k L A (f + 1) c R) := by
    constructor <;>
      simp [a, thinFoam_halfCross, h₂, h₃, thinWord_one, colourShift, r₁, thinGenFoam,
        show ((f : ℤ) + 1 + 1).toNat - 1 = f + 1 by omega,
        show ((c : ℤ) + 2 + -1).toNat - 1 = c by omega]
  rw [hd, he, hp.1, hp.2, hq.1, hq.2]
  exact ⟨((braid_jji hA hf hc).sub (FoamEq.refl _)).trans (FoamEq.of_eq (sub_self _)),
    ((braid_ijj hA hf hc).symm.sub (FoamEq.refl _)).trans (FoamEq.of_eq (sub_self _))⟩

/-- The braid relation on `1 1 0`. -/
theorem thinFoam_braid_one_one_zero {a : ℤ × ℤ × ℤ} (h : WordFits n [(1 : Fin 2), 1, 0] a) :
    FoamEq k n (thinLabels L R a) (thinWord n L [(1 : Fin 2), 1, 0] a)
      (thinWord n L [(0 : Fin 2), 1, 1] a)
      (thinFoam n L R k a (a + wordShift [(1 : Fin 2), 1, 0])
        (halfCross k [] 1 1 [0] * halfCross k [1] 1 0 [] * halfCross k [] 1 0 [1] -
          halfCross k [1] 1 0 [] * halfCross k [] 1 0 [1] * halfCross k [0] 1 1 [])) 0 := by
  obtain ⟨p, q, r⟩ := a
  have hb := h
  simp [WordFits, RungFits, colourShift] at hb
  obtain ⟨A, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ p by omega)
  obtain ⟨f, rfl⟩ : ∃ f : ℕ, q = f + 1 := ⟨(q - 1).toNat, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, r = c + 2 := ⟨(r - 2).toNat, by omega⟩
  by_cases hf : f + 3 ≤ n
  · exact (thinFoam_braid_pairDown (by omega) hf (by omega)).1
  have hn : ¬ WordFits n [(1 : Fin 2), 1] ((A : ℤ), (f : ℤ) + 1, (c : ℤ) + 2) := by
    simp [WordFits, RungFits, colourShift]
    omega
  have z₁ : thinFoam n L R k ((A : ℤ), (f : ℤ) + 1, (c : ℤ) + 2)
      (((A : ℤ), (f : ℤ) + 1, (c : ℤ) + 2) + wordShift [(1 : Fin 2), 1, 0])
      (halfCross k [] 1 0 [1]) = 0 := by
    rw [thinFoam_halfCross, if_neg fun hh => hn ⟨hh.2.1.1, hh.2.1.2⟩]
  have z₂ : thinFoam n L R k ((A : ℤ), (f : ℤ) + 1, (c : ℤ) + 2)
      (((A : ℤ), (f : ℤ) + 1, (c : ℤ) + 2) + wordShift [(1 : Fin 2), 1, 0])
      (halfCross k [0] 1 1 []) = 0 := by
    rw [thinFoam_halfCross, if_neg fun hh => hn hh.1]
  rw [map_sub, map_mul, map_mul, map_mul, map_mul, z₁, z₂, mul_zero, mul_zero, sub_zero]

/-- The braid relation on `0 1 1`. -/
theorem thinFoam_braid_zero_one_one {a : ℤ × ℤ × ℤ} (h : WordFits n [(0 : Fin 2), 1, 1] a) :
    FoamEq k n (thinLabels L R a) (thinWord n L [(0 : Fin 2), 1, 1] a)
      (thinWord n L [(1 : Fin 2), 1, 0] a)
      (thinFoam n L R k a (a + wordShift [(0 : Fin 2), 1, 1])
        (halfCross k [] 0 1 [1] * halfCross k [1] 0 1 [] * halfCross k [] 1 1 [0] -
          halfCross k [0] 1 1 [] * halfCross k [] 0 1 [1] * halfCross k [1] 0 1 [])) 0 := by
  obtain ⟨p, q, r⟩ := a
  have hb := h
  simp [WordFits, RungFits, colourShift] at hb
  obtain ⟨A, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ p by omega)
  obtain ⟨e, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ q by omega)
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, r = c + 2 := ⟨(r - 2).toNat, by omega⟩
  cases e with
  | succ f =>
    push_cast
    exact (thinFoam_braid_pairDown (by omega) (by omega) (by omega)).2
  | zero =>
    have hn : ¬ WordFits n [(0 : Fin 2)] ((A : ℤ), ((0 : ℕ) : ℤ), (c : ℤ) + 2) := by
      simp [WordFits, RungFits]
    have z₁ : thinFoam n L R k ((A : ℤ), ((0 : ℕ) : ℤ), (c : ℤ) + 2)
        (((A : ℤ), ((0 : ℕ) : ℤ), (c : ℤ) + 2) + wordShift [(0 : Fin 2), 1, 1])
        (halfCross k [] 1 1 [0]) = 0 := by
      rw [thinFoam_halfCross, if_neg fun hh => hn hh.1.1.1]
    have z₂ : thinFoam n L R k ((A : ℤ), ((0 : ℕ) : ℤ), (c : ℤ) + 2)
        (((A : ℤ), ((0 : ℕ) : ℤ), (c : ℤ) + 2) + wordShift [(0 : Fin 2), 1, 1])
        (halfCross k [1] 0 1 []) = 0 := by
      rw [thinFoam_halfCross, if_neg fun hh => hn hh.2.1]
    rw [map_sub, map_mul, map_mul, map_mul, map_mul, z₁, z₂, mul_zero, mul_zero, sub_zero]

end FoamCat
