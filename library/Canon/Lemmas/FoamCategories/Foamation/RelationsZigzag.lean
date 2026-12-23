/-
The duality of the rungs of E and F as relations of foams at every weight.
-/
import Canon.Lemmas.FoamCategories.Foamation.LayerFoams
import Canon.Lemmas.FoamCategories.Sideways.RungAdjoint

/-!
# The duality of `E_i` and `F_i` in foams

* `FoamCat.zigzag_E`, `FoamCat.zigzag_F`: the two zigzags of the cup and the cap are
  identities at every weight.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {m n : ℕ} {k : Type u} [CommRing k] {lam : Fin m → ℤ} {i : Fin (m - 1)}

/-- A scalar whose square is one disappears from a product. -/
theorem neg_one_pow_smul_mul (b : ℕ) (p q : FoamCell k) :
    ((-1 : k) ^ b • p) * ((-1 : k) ^ b • q) = p * q := by
  rw [smul_mul_smul_comm, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

/-- Raising and lowering by one colour undo each other. -/
theorem act_neg_act (lam : Fin m → ℤ) :
    act (glRoot m) (-1, i) (act (glRoot m) (1, i) lam) = lam ∧
      act (glRoot m) (1, i) (act (glRoot m) (-1, i) lam) = lam := by
  simp [KacMoody.act]

/-- The zigzag on `E_i`. -/
theorem zigzag_E (h : WordBounded n [((1 : ℤˣ), i)] lam) :
    FoamEq k n (weightLabels n lam) (rungWord n [((1 : ℤˣ), i)] lam)
      (rungWord n [((1 : ℤˣ), i)] lam)
      (diagramFoam n k lam (gen k (glRoot m) lam [(1, i)] (Gen.unit i) [] *
        gen k (glRoot m) lam [] (Gen.counit i) [(1, i)] - 1)) 0 := by
  classical
  have h₀ : IsBounded n lam := h.1
  have h₁ : IsBounded n (act (glRoot m) (1, i) lam) := h.2
  obtain ⟨L, a, b, R, hd, hL, ha, hb⟩ := exists_cut i h₀ h₁
  obtain ⟨w₁, d₁⟩ := rungWord_of_cut hL hd h₀ h₁
  have h' : WordBounded n [((-1 : ℤˣ), i), (1, i)] lam :=
    ⟨h, (by simpa [wordAct_cons, wordAct_nil, (act_neg_act lam).1] using h₀)⟩
  have h'' : WordBounded n [((1 : ℤˣ), i), (-1, i), (1, i)] lam :=
    ⟨h', (by simpa [wordAct_cons, wordAct_nil, (act_neg_act lam).1] using h₁)⟩
  have hnil : WordBounded n ([] : List (Letter (Fin (m - 1)))) lam := h₀
  have e := (isWebAdjoint_rung (k := k) (n := n) L a b R ha hb).zigzag_left
  rw [map_sub, map_mul, map_one, gen, gen, diagramFoam_ι, diagramFoam_ι]
  simp only [Gen.unit, Gen.counit, Gen.dom, Gen.cod, wordAct_cons, wordAct_nil, List.nil_append,
    List.append_nil, List.cons_append, h, h', h'', hnil, and_self, if_true]
  have eU := (cupFEImage_of_cut k hL hd).1
  have eC := (capEFImage_of_cut k hL d₁).1
  simp only [Gen.unit, Gen.counit] at eU eC
  rw [eU, eC, rungWord_nil, rungWord_nil, w₁, weightLabels, if_pos h₀, hd, map_smul, map_smul,
    neg_one_pow_smul_mul]
  simpa [cupFEFoam, capEFFoam, placed, eRung] using e.sub (FoamEq.refl 1)

/-- The zigzag on `F_i`. -/
theorem zigzag_F (h : WordBounded n [((-1 : ℤˣ), i)] lam) :
    FoamEq k n (weightLabels n lam) (rungWord n [((-1 : ℤˣ), i)] lam)
      (rungWord n [((-1 : ℤˣ), i)] lam)
      (diagramFoam n k lam (gen k (glRoot m) lam [] (Gen.unit i) [(-1, i)] *
        gen k (glRoot m) lam [(-1, i)] (Gen.counit i) [] - 1)) 0 := by
  classical
  have h₀ : IsBounded n lam := h.1
  have h₁ : IsBounded n (act (glRoot m) (-1, i) lam) := h.2
  obtain ⟨L, a, b, R, hd, hL, ha, hb⟩ := exists_cut_neg i h₀ h₁
  obtain ⟨w₁, d₁⟩ := rungWord_of_cut_neg hL hd h₀ h₁
  have h' : WordBounded n [((1 : ℤˣ), i), (-1, i)] lam :=
    ⟨h, (by simpa [wordAct_cons, wordAct_nil, (act_neg_act lam).2] using h₀)⟩
  have h'' : WordBounded n [((-1 : ℤˣ), i), (1, i), (-1, i)] lam :=
    ⟨h', (by simpa [wordAct_cons, wordAct_nil, (act_neg_act lam).2] using h₁)⟩
  have hnil : WordBounded n ([] : List (Letter (Fin (m - 1)))) lam := h₀
  have e := (isWebAdjoint_rung (k := k) (n := n) L a b R ha hb).zigzag_right
  rw [map_sub, map_mul, map_one, gen, gen, diagramFoam_ι, diagramFoam_ι]
  simp only [Gen.unit, Gen.counit, Gen.dom, Gen.cod, wordAct_cons, wordAct_nil, List.nil_append,
    List.append_nil, List.cons_append, h, h', h'', hnil, and_self, if_true]
  have eU := (cupFEImage_of_cut k hL d₁).1
  have eC := (capEFImage_of_cut k hL hd).1
  simp only [Gen.unit, Gen.counit] at eU eC
  rw [eU, eC, rungWord_nil, rungWord_nil, w₁, weightLabels, if_pos h₀, hd, map_smul, map_smul,
    neg_one_pow_smul_mul]
  simpa [cupFEFoam, capEFFoam, placed, fRung, (act_neg_act lam).2, w₁] using e.sub (FoamEq.refl 1)

end FoamCat
