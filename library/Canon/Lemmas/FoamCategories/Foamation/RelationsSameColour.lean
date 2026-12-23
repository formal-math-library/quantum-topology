/-
The relations of strands of one colour as foams at every weight.
-/
import Canon.Lemmas.FoamCategories.FoamKLR.SameColour.Braid
import Canon.Lemmas.FoamCategories.Foamation.RelationsMixedTwo

/-!
# The relations of strands of one colour

* `FoamCat.doubleCrossing_same`: a crossing of one colour squares to zero.
* `FoamCat.dotSlide_first_same`, `FoamCat.dotSlide_second_same`: the two dot slides.
* `FoamCat.braid_same`: the braid relation of one colour.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {m n : ℕ} {k : Type u} [CommRing k] {lam : Fin m → ℤ} {i : Fin (m - 1)}

/-- Two rungs of one colour through bounded weights, in terms of the labels. -/
theorem exists_same_pair_cut (h : WordBounded n [((1 : ℤˣ), i), (1, i)] lam) :
    ∃ L A f R, A + 2 ≤ n ∧ f + 2 ≤ n ∧ L.length = (i : ℕ) ∧
      labels lam = L ++ A :: (f + 2) :: R ∧
      weightLabels n lam = some (eraseZeros (L ++ [A, f + 2] ++ R)) ∧
      rungWord n [((1 : ℤˣ), i), (1, i)] lam = eeWeb L A f ∧
      rungWord n [((1 : ℤˣ), i)] lam = eRung L A (1 + f) 1 ∧
      crossLayer n k [] i i [] lam = eeCrossing k L A f R ∧
      dotLayer n k [] i [(1, i)] lam = eeLastDot k L A f R ∧
      dotLayer n k [(1, i)] i [] lam = eeFirstDot k L A f R := by
  obtain ⟨h₀, h₁, h₂⟩ := wordBounded_two_iff.1 h
  obtain ⟨L, A, B, R, hd, hL, hA, hB⟩ := exists_cut i h₀ h₁
  obtain ⟨w₁, d₁⟩ := rungWord_of_cut hL hd h₀ h₁
  obtain ⟨hA', hB'⟩ := (isBounded_E_iff hL d₁ h₁).1 h₂
  have := toNat_of_cut hL hd
  obtain ⟨f, rfl⟩ : ∃ f, B = f + 1 := ⟨B - 1, by omega⟩
  obtain ⟨w₂, -⟩ := rungWord_of_cut hL d₁ h₁ h₂
  have hf : f + 2 ≤ n := hB
  refine ⟨L, A, f, R, hA', hf, hL, hd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [weightLabels, if_pos h₀, hd]
    simp
  · rw [rungWord_cons, wordAct_cons, wordAct_nil, w₁, w₂, eeWeb, Nat.add_comm 1 f]
  · rw [w₁, Nat.add_comm 1 f]
  · simp [crossLayer, rungWord_nil, wordAct_nil, crossFoam_same_of_cut k hL hd, crossSameFoam_eq]
  · simp only [dotLayer, wordAct_cons, wordAct_nil, rungWord_nil, w₁, dotImage_of_cut k hL d₁,
      eeLastDot, dotFoam, placed, whisk_whisk, Nat.add_comm 1 f]
    simp
  · simp only [dotLayer, wordAct_cons, wordAct_nil, rungWord_nil, w₂, dotImage_of_cut k hL hd,
      eeFirstDot, dotFoam, placed, whisk_whisk, Nat.add_comm 1 f]
    simp

/-- A crossing of two strands of one colour squares to zero. -/
theorem doubleCrossing_same (h : WordBounded n [((1 : ℤˣ), i), (1, i)] lam) :
    FoamEq k n (weightLabels n lam) (rungWord n [((1 : ℤˣ), i), (1, i)] lam)
      (rungWord n [((1 : ℤˣ), i), (1, i)] lam)
      (diagramFoam n k lam (gen k (glRoot m) lam [] (Gen.cross i i) [] *
          gen k (glRoot m) lam [] (Gen.cross i i) [] -
        KLRAlgebra.evalTwo (glQ k m i i) 1 (gen k (glRoot m) lam [(1, i)] (Gen.dot i) [])
          (gen k (glRoot m) lam [] (Gen.dot i) [(1, i)]))) 0 := by
  obtain ⟨L, A, f, R, hA, hf, -, -, e₀, e₁, -, e₂, -⟩ := exists_same_pair_cut (k := k) h
  rw [map_sub, map_mul, diagramFoam_gen_cross, if_pos ⟨h, h⟩,
    show glQ k m i i = 0 by simp [glQ], KLRAlgebra.evalTwo_zero, map_zero, sub_zero, e₀, e₁, e₂]
  exact eeCrossing_mul_self hA hf

/-- The first dot slides through a crossing of one colour up to the identity. -/
theorem dotSlide_first_same (h : WordBounded n [((1 : ℤˣ), i), (1, i)] lam) :
    FoamEq k n (weightLabels n lam) (rungWord n [((1 : ℤˣ), i), (1, i)] lam)
      (rungWord n [((1 : ℤˣ), i), (1, i)] lam)
      (diagramFoam n k lam (gen k (glRoot m) lam [] (Gen.dot i) [(1, i)] *
          gen k (glRoot m) lam [] (Gen.cross i i) [] -
        gen k (glRoot m) lam [] (Gen.cross i i) [] *
          gen k (glRoot m) lam [(1, i)] (Gen.dot i) [] - 1)) 0 := by
  obtain ⟨L, A, f, R, hA, hf, -, -, e₀, e₁, -, e₂, e₃, e₄⟩ := exists_same_pair_cut (k := k) h
  rw [map_sub, map_sub, map_mul, map_mul, map_one, diagramFoam_gen_cross, if_pos ⟨h, h⟩,
    diagramFoam_gen_dot, if_pos h, diagramFoam_gen_dot, if_pos h.1, e₀, e₁, e₂, e₃, e₄]
  exact (eeCrossing_dot hA hf).sub_eq_zero

/-- The second dot slides through a crossing of one colour up to minus the identity. -/
theorem dotSlide_second_same (h : WordBounded n [((1 : ℤˣ), i), (1, i)] lam) :
    FoamEq k n (weightLabels n lam) (rungWord n [((1 : ℤˣ), i), (1, i)] lam)
      (rungWord n [((1 : ℤˣ), i), (1, i)] lam)
      (diagramFoam n k lam (gen k (glRoot m) lam [(1, i)] (Gen.dot i) [] *
          gen k (glRoot m) lam [] (Gen.cross i i) [] -
        gen k (glRoot m) lam [] (Gen.cross i i) [] *
          gen k (glRoot m) lam [] (Gen.dot i) [(1, i)] + 1)) 0 := by
  obtain ⟨L, A, f, R, hA, hf, -, -, e₀, e₁, -, e₂, e₃, e₄⟩ := exists_same_pair_cut (k := k) h
  rw [map_add, map_sub, map_mul, map_mul, map_one, diagramFoam_gen_cross, if_pos ⟨h, h⟩,
    diagramFoam_gen_dot, if_pos h.1, diagramFoam_gen_dot, if_pos h, e₀, e₁, e₂, e₃, e₄]
  refine (FoamEq.of_eq ?_).trans (eeCrossing_dot' hA hf).symm.sub_eq_zero
  abel

/-- Three strands of one colour satisfy the braid relation. -/
theorem braid_same (h : WordBounded n [((1 : ℤˣ), i), (1, i), (1, i)] lam) :
    FoamEq k n (weightLabels n lam) (rungWord n [((1 : ℤˣ), i), (1, i), (1, i)] lam)
      (rungWord n [((1 : ℤˣ), i), (1, i), (1, i)] lam)
      (diagramFoam n k lam (gen k (glRoot m) lam [] (Gen.cross i i) [(1, i)] *
          gen k (glRoot m) lam [(1, i)] (Gen.cross i i) [] *
          gen k (glRoot m) lam [] (Gen.cross i i) [(1, i)] -
        gen k (glRoot m) lam [(1, i)] (Gen.cross i i) [] *
          gen k (glRoot m) lam [] (Gen.cross i i) [(1, i)] *
          gen k (glRoot m) lam [(1, i)] (Gen.cross i i) [] -
        KLRAlgebra.divDiff (glQ k m i i) 1
          (gen k (glRoot m) lam [] (Gen.dot i) [(1, i), (1, i)])
          (gen k (glRoot m) lam [(1, i)] (Gen.dot i) [(1, i)])
          (gen k (glRoot m) lam [(1, i), (1, i)] (Gen.dot i) []))) 0 := by
  have h' : WordBounded n [((1 : ℤˣ), i), (1, i)] lam := h.1
  obtain ⟨L, A, g, R, hA, hg, hL, hd, e₀, e₁, r₀, e₂, -⟩ := exists_same_pair_cut (k := k) h'
  obtain ⟨h₀, h₁, h₂⟩ := wordBounded_two_iff.1 h'
  have h₃ : IsBounded n (act (glRoot m) (1, i)
      (act (glRoot m) (1, i) (act (glRoot m) (1, i) lam))) := by
    have := h.2
    simpa [wordAct_cons, wordAct_nil] using this
  obtain ⟨-, d₁⟩ := rungWord_of_cut (a := A) (b := g + 1) hL hd h₀ h₁
  obtain ⟨-, d₂⟩ := rungWord_of_cut (a := A + 1) (b := g) hL d₁ h₁ h₂
  obtain ⟨hA₃, hg₃⟩ := (isBounded_E_iff hL d₂ h₂).1 h₃
  obtain ⟨f, rfl⟩ : ∃ f, g = f + 1 := ⟨g - 1, by omega⟩
  obtain ⟨w₃, -⟩ := rungWord_of_cut hL d₂ h₂ h₃
  have hu : crossLayer n k [] i i [(1, i)] lam = eeeUpper k L A f R := by
    simp only [crossLayer, rungWord_nil, r₀, wordAct_cons, wordAct_nil,
      crossFoam_same_of_cut k (b := f) hL d₁, crossSameFoam_eq, eeeUpper,
      show 1 + (f + 1) = 2 + f by omega]
  have hl : crossLayer n k [(1, i)] i i [] lam = eeeLower k L A f R := by
    simp only [crossLayer, rungWord_nil, wordAct_cons, wordAct_nil, w₃,
      crossFoam_same_of_cut k (b := f + 1) hL hd, crossSameFoam_eq, eeeLower,
      Nat.add_comm 1 f]
  have hx : rungWord n [((1 : ℤˣ), i), (1, i), (1, i)] lam = eeeWeb L A f := by
    rw [rungWord_cons, wordAct_cons, wordAct_cons, wordAct_nil, w₃, e₁, eeWeb, eeeWeb,
      show 1 + (f + 1) = 2 + f by omega, Nat.add_comm f 1]
  rw [map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, diagramFoam_gen_cross, if_pos ⟨h, h⟩,
    diagramFoam_gen_cross, if_pos ⟨h', h'⟩, show glQ k m i i = 0 by simp [glQ],
    show ∀ p q r : GlCell k m, KLRAlgebra.divDiff (0 : MvPolynomial (Fin 2) k) 1 p q r = 0 from
      fun p q r => by simp [KLRAlgebra.divDiff], map_zero, sub_zero, e₀, hx, hu, hl]
  simpa [show f + 1 + 2 = f + 3 by omega] using
    (eeeBraid (k := k) (L := L) (R := R) (show A + 3 ≤ n by omega)
      (show f + 3 ≤ n by omega)).symm.sub_eq_zero

end FoamCat
