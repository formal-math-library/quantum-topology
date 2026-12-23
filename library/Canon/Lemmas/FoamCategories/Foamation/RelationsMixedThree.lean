/-
The braid relations of strands that are not all of one colour as foams at every weight.
-/
import Canon.Lemmas.FoamCategories.Foamation.RelationsBraidChain
import Canon.Lemmas.FoamCategories.Foamation.RelationsBraidDown
import Canon.Lemmas.FoamCategories.Foamation.RelationsBraidFar
import Canon.Lemmas.FoamCategories.Foamation.RelationsBraidUp

/-!
# The relations of three strands of different colours

* `FoamCat.braidHolds_of_ne`: for `i ≠ l` the two ways of crossing `E_i E_j E_l` agree.
* `FoamCat.braid_of_ne`: the braid relation for `i ≠ l`.
* `FoamCat.braid_sameEnds`: the braid relation on `E_i E_j E_i` for `i ≠ j`, with its correction.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {m n : ℕ} {k : Type u} [CommRing k] {lam : Fin m → ℤ} {i j l : Fin (m - 1)}

/-- The two ways of crossing three strands whose outer colours differ agree. -/
theorem braidHolds_of_ne (hil : i ≠ l)
    (hx : WordBounded n [((1 : ℤˣ), i), (1, j), (1, l)] lam)
    (hy : WordBounded n [((1 : ℤˣ), l), (1, j), (1, i)] lam) : BraidHolds n k i j l lam := by
  have hne : (i : ℕ) ≠ l := fun h => hil (Fin.ext h)
  by_cases hij : i = j
  · subst hij
    by_cases h₁ : (l : ℕ) = i + 1
    · exact (braidHolds_pair_up h₁ hx hy).1
    by_cases h₂ : (i : ℕ) = l + 1
    · exact (braidHolds_pair_down h₂ hx hy).1
    exact (braidHolds_far (by omega) (by omega) hx hy).1
  by_cases hjl : j = l
  · subst hjl
    by_cases h₁ : (i : ℕ) = j + 1
    · exact (braidHolds_pair_up h₁ hy hx).2
    by_cases h₂ : (j : ℕ) = i + 1
    · exact (braidHolds_pair_down h₂ hy hx).2
    exact (braidHolds_far (by omega) (by omega) hy hx).2.1
  have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  have hjl' : (j : ℕ) ≠ l := fun h => hjl (Fin.ext h)
  obtain ⟨hilj, hjil, hjli, hlij⟩ := wordBounded_reversed hil hx hy
  by_cases hl : ((i : ℕ) + 1 < l ∨ (l : ℕ) + 1 < i) ∧ ((j : ℕ) + 1 < l ∨ (l : ℕ) + 1 < j)
  · exact (braidHolds_far hl.1 hl.2 hx hy).1
  by_cases hi : ((j : ℕ) + 1 < i ∨ (i : ℕ) + 1 < j) ∧ ((l : ℕ) + 1 < i ∨ (i : ℕ) + 1 < l)
  · exact (braidHolds_far hi.1 hi.2 hjli hilj).2.1
  by_cases hj : ((i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) ∧ ((l : ℕ) + 1 < j ∨ (j : ℕ) + 1 < l)
  · exact (braidHolds_far hj.1 hj.2 hilj hjli).2.2
  -- now the colours are consecutive
  rcases (show ((j : ℕ) = i + 1 ∧ (l : ℕ) = j + 1) ∨ ((j : ℕ) = l + 1 ∧ (i : ℕ) = j + 1) ∨
      ((i : ℕ) = j + 1 ∧ (l : ℕ) = i + 1) ∨ ((i : ℕ) = l + 1 ∧ (j : ℕ) = i + 1) ∨
      ((l : ℕ) = i + 1 ∧ (j : ℕ) = l + 1) ∨ ((l : ℕ) = j + 1 ∧ (i : ℕ) = l + 1) by omega) with
    h | h | h | h | h | h
  · exact (braidHolds_chain h.1 h.2 hx hy).1
  · exact (braidHolds_chain h.1 h.2 hy hx).2.2.1
  · exact (braidHolds_chain h.1 h.2 hjil hlij).2.2.2.2.2
  · exact (braidHolds_chain h.1 h.2 hlij hjil).2.2.2.1
  · exact (braidHolds_chain h.1 h.2 hilj hjli).2.1
  · exact (braidHolds_chain h.1 h.2 hjli hilj).2.2.2.2.1

/-- The braid relation of three strands whose outer colours differ, at every weight. -/
theorem braid_of_ne (hil : i ≠ l)
    (hx : WordBounded n [((1 : ℤˣ), i), (1, j), (1, l)] lam)
    (hy : WordBounded n [((1 : ℤˣ), l), (1, j), (1, i)] lam) :
    FoamEq k n (weightLabels n lam) (rungWord n [((1 : ℤˣ), i), (1, j), (1, l)] lam)
      (rungWord n [((1 : ℤˣ), l), (1, j), (1, i)] lam)
      (diagramFoam n k lam (gen k (glRoot m) lam [] (Gen.cross i j) [(1, l)] *
          gen k (glRoot m) lam [(1, j)] (Gen.cross i l) [] *
          gen k (glRoot m) lam [] (Gen.cross j l) [(1, i)] -
        gen k (glRoot m) lam [(1, i)] (Gen.cross j l) [] *
          gen k (glRoot m) lam [] (Gen.cross i l) [(1, j)] *
          gen k (glRoot m) lam [(1, l)] (Gen.cross i j) [])) 0 := by
  obtain ⟨hilj, hjil, hjli, hlij⟩ := wordBounded_reversed hil hx hy
  simp only [map_sub, map_mul, diagramFoam_gen_cross]
  rw [if_pos ⟨hx, hjil⟩, if_pos ⟨hjil.1, hjli.1⟩, if_pos ⟨hjli, hy⟩, if_pos ⟨hx.1, hilj.1⟩,
    if_pos ⟨hilj, hlij⟩, if_pos ⟨hlij.1, hy.1⟩]
  exact FoamEq.sub_eq_zero (braidHolds_of_ne hil hx hy)

section Scalars

variable {A : Type*} [Ring A] [Algebra k A]

/-- The divided differences of `glQ` at neighbouring colours. -/
theorem divDiff_glQ_adjacent (hij : (j : ℕ) = i + 1) (x y z : A) :
    KLRAlgebra.divDiff (glQ k m i j) 1 x y z = -1 ∧
      KLRAlgebra.divDiff (glQ k m j i) 1 x y z = 1 := by
  have hne : i ≠ j := fun h => by subst h; omega
  have h' : ¬ (i : ℕ) = j + 1 := by omega
  have h₁ : ((glScalar k m i j : kˣ) : k) = -1 := by simp [glScalar, hij]
  have h₂ : ((glScalar k m j i : kˣ) : k) = 1 := by simp [glScalar, h']
  constructor
  · rw [glQ, if_neg hne, if_pos (Or.inl hij), h₁, h₂, MvPolynomial.C_mul_X_eq_monomial,
      MvPolynomial.C_mul_X_eq_monomial, KLRAlgebra.divDiff_add, KLRAlgebra.divDiff_monomial,
      KLRAlgebra.divDiff_monomial]
    simp
  · rw [glQ, if_neg hne.symm, if_pos (Or.inr hij), h₁, h₂, MvPolynomial.C_mul_X_eq_monomial,
      MvPolynomial.C_mul_X_eq_monomial, KLRAlgebra.divDiff_add, KLRAlgebra.divDiff_monomial,
      KLRAlgebra.divDiff_monomial]
    simp

/-- The divided differences of `glQ` at distant colours vanish. -/
theorem divDiff_glQ_far (hij : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) (x y z : A) :
    KLRAlgebra.divDiff (glQ k m i j) 1 x y z = 0 := by
  have hne : i ≠ j := fun h => by subst h; omega
  have h₁ : ¬ (j : ℕ) = i + 1 := by omega
  have h₂ : ¬ (i : ℕ) = j + 1 := by omega
  simp [glQ, glScalar, hne, h₁, h₂]

end Scalars

/-- The braid relation on `E_i E_j E_i` for different colours, at every weight. -/
theorem braid_sameEnds (hij : i ≠ j)
    (hx : WordBounded n [((1 : ℤˣ), i), (1, j), (1, i)] lam) :
    FoamEq k n (weightLabels n lam) (rungWord n [((1 : ℤˣ), i), (1, j), (1, i)] lam)
      (rungWord n [((1 : ℤˣ), i), (1, j), (1, i)] lam)
      (diagramFoam n k lam (gen k (glRoot m) lam [] (Gen.cross i j) [(1, i)] *
          gen k (glRoot m) lam [(1, j)] (Gen.cross i i) [] *
          gen k (glRoot m) lam [] (Gen.cross j i) [(1, i)] -
        gen k (glRoot m) lam [(1, i)] (Gen.cross j i) [] *
          gen k (glRoot m) lam [] (Gen.cross i i) [(1, j)] *
          gen k (glRoot m) lam [(1, i)] (Gen.cross i j) [] -
        KLRAlgebra.divDiff (glQ k m i j) 1
          (gen k (glRoot m) lam [] (Gen.dot i) [(1, j), (1, i)])
          (gen k (glRoot m) lam [(1, i)] (Gen.dot j) [(1, i)])
          (gen k (glRoot m) lam [(1, i), (1, j)] (Gen.dot i) []))) 0 := by
  classical
  have hne : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  have hleft : diagramFoam n k lam (gen k (glRoot m) lam [] (Gen.cross i j) [(1, i)] *
        gen k (glRoot m) lam [(1, j)] (Gen.cross i i) [] *
        gen k (glRoot m) lam [] (Gen.cross j i) [(1, i)]) =
      if WordBounded n [((1 : ℤˣ), j), (1, i), (1, i)] lam then braidLeft n k i j i lam
      else 0 := by
    simp only [map_mul, diagramFoam_gen_cross]
    by_cases h : WordBounded n [((1 : ℤˣ), j), (1, i), (1, i)] lam
    · rw [if_pos h, if_pos ⟨hx, h⟩, if_pos ⟨h.1, h.1⟩, if_pos ⟨h, hx⟩, braidLeft]
    · rw [if_neg h, if_neg fun c => h c.2, zero_mul, zero_mul]
  have hright : diagramFoam n k lam (gen k (glRoot m) lam [(1, i)] (Gen.cross j i) [] *
        gen k (glRoot m) lam [] (Gen.cross i i) [(1, j)] *
        gen k (glRoot m) lam [(1, i)] (Gen.cross i j) []) =
      if WordBounded n [((1 : ℤˣ), i), (1, i), (1, j)] lam then braidRight n k i j i lam
      else 0 := by
    simp only [map_mul, diagramFoam_gen_cross]
    by_cases h : WordBounded n [((1 : ℤˣ), i), (1, i), (1, j)] lam
    · rw [if_pos h, if_pos ⟨hx.1, h.1⟩, if_pos ⟨h, h⟩, if_pos ⟨h.1, hx.1⟩, braidRight]
    · rw [if_neg h, if_neg (c := _ ∧ WordBounded n ((1, i) :: (1, i) :: [(1, j)]) lam)
        (fun c => h c.2), mul_zero, zero_mul]
  rw [map_sub, map_sub, hleft, hright]
  by_cases hup : (j : ℕ) = i + 1
  · rw [(divDiff_glQ_adjacent hup _ _ _).1, map_neg, map_one]
    exact (braid_sameEnds_up hup hx).sub_eq_zero
  by_cases hdown : (i : ℕ) = j + 1
  · rw [(divDiff_glQ_adjacent hdown _ _ _).2, map_one]
    exact (braid_sameEnds_down hdown hx).sub_eq_zero
  have hfar : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i := by omega
  have h₁ : WordBounded n [((1 : ℤˣ), i), (1, i), (1, j)] lam :=
    wordBounded_swap_far (u := [(1, i)]) hfar.symm hx
  have h₂ : WordBounded n [((1 : ℤˣ), j), (1, i), (1, i)] lam :=
    wordBounded_swap_far (u := []) hfar hx
  rw [divDiff_glQ_far hfar, map_zero, sub_zero, if_pos h₁, if_pos h₂]
  exact FoamEq.sub_eq_zero (braidHolds_far hfar hfar h₁ h₂).2.2

end FoamCat
