/-
The relations of the nilHecke algebra between thin ladders.
-/
import Canon.Lemmas.FoamCategories.Bending.ThinLayers
import Canon.Lemmas.FoamCategories.FoamKLR.SameColour.Braid

/-!
# Relations of one colour between thin ladders

* `FoamCat.thinFoam_square`, `FoamCat.thinFoam_slide`, `FoamCat.thinFoam_slide'`: the square of
  a crossing of one colour and the two dot slides.
* `FoamCat.thinFoam_braid_same`: the braid relation of one colour.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ} {L R : List ℕ}

/-- Two rungs of one colour that fit, in natural labels, with their foams. -/
theorem exists_pairCut (c : Fin 2) {a : ℤ × ℤ × ℤ} (h : WordFits n [c, c] a) :
    ∃ (L' R' : List ℕ) (A f : ℕ), A + 2 ≤ n ∧ f + 2 ≤ n ∧
      thinLabels L R a = some (eraseZeros (L' ++ [A, f + 2] ++ R')) ∧
      thinWord n L [c, c] a = eeWeb L' A f ∧
      thinFoam n L R k a (a + wordShift [c, c]) (halfCross k [] c c []) = eeCrossing k L' A f R' ∧
      thinFoam n L R k a (a + wordShift [c, c]) (halfDot k [] c [c]) = eeLastDot k L' A f R' ∧
      thinFoam n L R k a (a + wordShift [c, c]) (halfDot k [c] c []) = eeFirstDot k L' A f R' := by
  obtain ⟨L', R', p, q, H⟩ := exists_colourCut (k := k) n L R c a
  obtain ⟨hf₀, he₀⟩ := H 0
  obtain ⟨hf₁, he₁⟩ := H 1
  simp only [List.replicate_zero, List.replicate_one, wordShift_cons, wordShift_nil, add_zero,
    Nat.cast_zero, Nat.cast_one, sub_zero] at hf₀ he₀ hf₁ he₁
  obtain ⟨⟨-, g₀⟩, g₁⟩ := (id h)
  simp only [wordShift_cons, wordShift_nil, add_zero] at g₀ g₁
  obtain ⟨hp, hp', hq, hq'⟩ := hf₀.1 g₀
  obtain ⟨hp₁, hp₁', hq₁, -⟩ := hf₁.1 g₁
  obtain ⟨A, rfl⟩ := Int.eq_ofNat_of_zero_le hp
  obtain ⟨f, rfl⟩ : ∃ f : ℕ, q = f + 2 := ⟨(q - 2).toNat, by omega⟩
  obtain ⟨l₀, r₀, d₀, x₀⟩ := he₀ A (1 + f) rfl (by omega)
  obtain ⟨-, r₁, d₁, -⟩ := he₁ (A + 1) f (by omega) (by omega)
  refine ⟨L', R', A, f, by omega, by omega, by simpa [show 1 + f + 1 = f + 2 by omega] using l₀,
    ?_, ?_, ?_, ?_⟩
  · simp [thinWord, r₀ (by omega) (by omega), r₁ (by omega) (by omega), eeWeb]
  · simp [thinFoam_halfCross, h, x₀ f (by omega), whisk_nil]
  · simp [thinFoam_halfDot, h, thinWord_one, r₀ (by omega) (by omega), d₁, eeLastDot, dotFoam,
      placed, whisk_whisk]
  · have h' : WordFits n [c] a := h.1
    simp [thinFoam_halfDot, h', thinWord_one, r₁ (by omega) (by omega), d₀, eeFirstDot, dotFoam,
      placed, whisk_whisk,
      show a + (colourShift c + colourShift c) - colourShift c = a + colourShift c by abel]

/-- The square of a crossing of one colour is zero. -/
theorem thinFoam_square (c : Fin 2) {a : ℤ × ℤ × ℤ} (h : WordFits n [c, c] a) :
    FoamEq k n (thinLabels L R a) (thinWord n L [c, c] a) (thinWord n L [c, c] a)
      (thinFoam n L R k a (a + wordShift [c, c])
        (halfCross k [] c c [] * halfCross k [] c c [])) 0 := by
  obtain ⟨L', R', A, f, hA, hf, e₀, e₁, e₂, -⟩ := exists_pairCut (k := k) (L := L) (R := R) c h
  rw [map_mul, e₀, e₁, e₂]
  exact eeCrossing_mul_self hA hf

/-- A dot on the left slides through a crossing of one colour up to the identity. -/
theorem thinFoam_slide (c : Fin 2) {a : ℤ × ℤ × ℤ} (h : WordFits n [c, c] a) :
    FoamEq k n (thinLabels L R a) (thinWord n L [c, c] a) (thinWord n L [c, c] a)
      (thinFoam n L R k a (a + wordShift [c, c]) (halfDot k [] c [c] * halfCross k [] c c [] -
        halfCross k [] c c [] * halfDot k [c] c [] - 1)) 0 := by
  obtain ⟨L', R', A, f, hA, hf, e₀, e₁, e₂, e₃, e₄⟩ :=
    exists_pairCut (k := k) (L := L) (R := R) c h
  rw [map_sub, map_sub, map_mul, map_mul, map_one, e₀, e₁, e₂, e₃, e₄]
  exact ((eeCrossing_dot hA hf).sub (FoamEq.refl 1)).trans (FoamEq.of_eq (sub_self 1))

/-- A dot on the right slides through a crossing of one colour up to minus the identity. -/
theorem thinFoam_slide' (c : Fin 2) {a : ℤ × ℤ × ℤ} (h : WordFits n [c, c] a) :
    FoamEq k n (thinLabels L R a) (thinWord n L [c, c] a) (thinWord n L [c, c] a)
      (thinFoam n L R k a (a + wordShift [c, c]) (halfDot k [c] c [] * halfCross k [] c c [] -
        halfCross k [] c c [] * halfDot k [] c [c] + 1)) 0 := by
  obtain ⟨L', R', A, f, hA, hf, e₀, e₁, e₂, e₃, e₄⟩ :=
    exists_pairCut (k := k) (L := L) (R := R) c h
  rw [map_add, map_sub, map_mul, map_mul, map_one, e₀, e₁, e₂, e₃, e₄]
  refine (FoamEq.of_eq ?_).trans
    (((FoamEq.refl 1).sub (eeCrossing_dot' hA hf)).trans (FoamEq.of_eq (sub_self 1)))
  abel

/-- The braid relation of one colour. -/
theorem thinFoam_braid_same (c : Fin 2) {a : ℤ × ℤ × ℤ} (h : WordFits n [c, c, c] a) :
    FoamEq k n (thinLabels L R a) (thinWord n L [c, c, c] a) (thinWord n L [c, c, c] a)
      (thinFoam n L R k a (a + wordShift [c, c, c])
        (halfCross k [] c c [c] * halfCross k [c] c c [] * halfCross k [] c c [c] -
          halfCross k [c] c c [] * halfCross k [] c c [c] * halfCross k [c] c c [])) 0 := by
  obtain ⟨L', R', p, q, H⟩ := exists_colourCut (k := k) n L R c a
  obtain ⟨hf₀, he₀⟩ := H 0
  obtain ⟨hf₁, he₁⟩ := H 1
  obtain ⟨hf₂, he₂⟩ := H 2
  simp only [List.replicate_zero, List.replicate_succ, wordShift_cons, wordShift_nil, add_zero,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero]
    at hf₀ he₀ hf₁ he₁ hf₂ he₂
  have h' : WordFits n [c, c] a := h.1
  obtain ⟨⟨⟨-, g₀⟩, g₁⟩, g₂⟩ := (id h)
  simp only [wordShift_cons, wordShift_nil, add_zero] at g₀ g₁ g₂
  obtain ⟨hp, hp', hq, hq'⟩ := hf₀.1 g₀
  obtain ⟨-, hp₂, hq₂, -⟩ := hf₂.1 g₂
  obtain ⟨A, rfl⟩ := Int.eq_ofNat_of_zero_le hp
  obtain ⟨f, rfl⟩ : ∃ f : ℕ, q = f + 3 := ⟨(q - 3).toNat, by omega⟩
  obtain ⟨l₀, r₀, -, x₀⟩ := he₀ A (2 + f) rfl (by omega)
  obtain ⟨-, r₁, -, x₁⟩ := he₁ (A + 1) (1 + f) (by omega) (by omega)
  obtain ⟨-, r₂, -⟩ := he₂ (A + 2) f (by omega) (by omega)
  have e₀ : thinLabels L R a = some (eraseZeros (L' ++ [A, f + 3] ++ R')) := by
    simpa [show 2 + f + 1 = f + 3 by omega] using l₀
  have e₁ : thinWord n L [c, c, c] a = eeeWeb L' A f := by
    simp [thinWord, r₀ (by omega) (by omega), r₁ (by omega) (by omega), r₂ (by omega) (by omega),
      eeeWeb]
  have u : thinFoam n L R k a (a + wordShift [c, c, c]) (halfCross k [] c c [c]) =
      eeeUpper k L' A f R' := by
    simp [thinFoam_halfCross, h, thinWord_one, r₀ (by omega) (by omega), x₁ f (by omega),
      eeeUpper]
  have l : thinFoam n L R k a (a + wordShift [c, c, c]) (halfCross k [c] c c []) =
      eeeLower k L' A f R' := by
    have e : a + wordShift [c, c, c] - wordShift [c] = a + (colourShift c + colourShift c) := by
      simp only [wordShift_cons, wordShift_nil]
      abel
    simp only [thinFoam_halfCross, h', and_self, if_true, thinWord_one, thinWord_nil, e,
      wordShift_nil, add_zero, x₀ (1 + f) (by omega), r₂ (by omega) (by omega), eeeLower]
  rw [map_sub, map_mul, map_mul, map_mul, map_mul, e₀, e₁, u, l]
  exact ((eeeBraid (by omega) (by omega)).symm.sub (FoamEq.refl _)).trans
    (FoamEq.of_eq (sub_self _))

end FoamCat
