/-
Dot slides and double crossings of two colours as foams at every weight.
-/
import Canon.Lemmas.FoamCategories.FoamKLR.Mixed.AdjacentColours
import Canon.Lemmas.FoamCategories.FoamKLR.Mixed.FarColour
import Canon.Lemmas.FoamCategories.Foamation.LayerFoams
import Canon.Lemmas.KLR.Basic
import Canon.Lemmas.KLR.BraidCorrection

/-!
# The relations of two strands of different colours

* `FoamCat.doubleCrossing_of_ne`: two strands `E_i E_j` that cross twice give `glQ` in their
  dots.
* `FoamCat.dotSlide_first_of_ne`, `FoamCat.dotSlide_second_of_ne`: the dots slide.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {m n : ℕ} {k : Type u} [CommRing k] {lam : Fin m → ℤ} {i j : Fin (m - 1)}
  {L K R : List ℕ} {a b c d : ℕ}

section Cuts

/-- The ladders and dots of `E_i E_{i+1}` in terms of the labels. -/
theorem pair_up_of_cut (hij : (j : ℕ) = i + 1) (hL : L.length = i)
    (hd : labels lam = L ++ a :: b :: (c + 1) :: R)
    (h : WordBounded n [((1 : ℤˣ), i), (1, j)] lam) :
    rungWord n [((1 : ℤˣ), i), (1, j)] lam = eRung L a b 1 ++ eRung (L ++ [a]) b c 1 ∧
      dotLayer n k [] i [(1, j)] lam =
        whisk k [] (eRung (L ++ [a]) b c 1) (dotFoam k L a b (c :: R)) ∧
      dotLayer n k [(1, i)] j [] lam =
        whisk k (eRung L a b 1) [] (dotFoam k (L ++ [a]) b c R) := by
  obtain ⟨h₀, hj, hij'⟩ := wordBounded_two_iff.1 h
  have hL' : (L ++ [a]).length = (j : ℕ) := by simp; omega
  have hd' : labels lam = (L ++ [a]) ++ b :: (c + 1) :: R := hd.trans (by simp)
  obtain ⟨w₂, d₂⟩ := rungWord_of_cut hL' hd' h₀ hj
  have d₂' : labels (act (glRoot m) (1, j) lam) = L ++ a :: (b + 1) :: c :: R :=
    d₂.trans (by simp)
  obtain ⟨w₁, -⟩ := rungWord_of_cut hL d₂' hj hij'
  refine ⟨by rw [rungWord_cons, wordAct_cons, wordAct_nil, w₁, w₂], ?_, ?_⟩
  · simp only [dotLayer, wordAct_cons, wordAct_nil, rungWord_nil, w₂, dotImage_of_cut k hL d₂']
  · simp only [dotLayer, wordAct_cons, wordAct_nil, rungWord_nil, w₁, dotImage_of_cut k hL' hd']

/-- The ladders and dots of `E_{i+1} E_i` in terms of the labels. -/
theorem pair_down_of_cut (hij : (j : ℕ) = i + 1) (hL : L.length = i)
    (hd : labels lam = L ++ a :: (b + 1) :: (c + 1) :: R)
    (h : WordBounded n [((1 : ℤˣ), j), (1, i)] lam) :
    rungWord n [((1 : ℤˣ), j), (1, i)] lam = downWeb L a b c ∧
      dotLayer n k [(1, j)] i [] lam = downDotI k L a b c R ∧
      dotLayer n k [] j [(1, i)] lam = downDotJ k L a b c R := by
  obtain ⟨h₀, hi, hji⟩ := wordBounded_two_iff.1 h
  obtain ⟨w₁, d₁⟩ := rungWord_of_cut hL hd h₀ hi
  have hL' : (L ++ [a + 1]).length = (j : ℕ) := by simp; omega
  have d₁' : labels (act (glRoot m) (1, i) lam) = (L ++ [a + 1]) ++ b :: (c + 1) :: R :=
    d₁.trans (by simp)
  obtain ⟨w₂, -⟩ := rungWord_of_cut hL' d₁' hi hji
  refine ⟨by rw [rungWord_cons, wordAct_cons, wordAct_nil, w₁, w₂, downWeb], ?_, ?_⟩
  · simp only [dotLayer, wordAct_cons, wordAct_nil, rungWord_nil, w₂, dotImage_of_cut k hL hd,
      ← dotFoam_downWeb.1]
  · simp only [dotLayer, wordAct_cons, wordAct_nil, rungWord_nil, w₁, dotImage_of_cut k hL' d₁',
      ← dotFoam_downWeb.2]

/-- The labels when both orders of two neighbouring colours go through bounded weights. -/
theorem exists_pair_cut (hij : (j : ℕ) = i + 1) (h : WordBounded n [((1 : ℤˣ), i), (1, j)] lam)
    (h' : WordBounded n [((1 : ℤˣ), j), (1, i)] lam) :
    ∃ L a b c R, labels lam = L ++ a :: (b + 1) :: (c + 1) :: R ∧ L.length = (i : ℕ) ∧ a + 1 ≤ n ∧
      b + 2 ≤ n := by
  obtain ⟨L, A, B, C, R, hd, hL⟩ := exists_cut_three (lam := lam) hij
  obtain ⟨h₀, hj, -⟩ := wordBounded_two_iff.1 h
  obtain ⟨-, hi, -⟩ := wordBounded_two_iff.1 h'
  have hi' := (isBounded_E_iff hL hd h₀).1 hi
  have hj' := (isBounded_E_iff (L := L ++ [A]) (a := B) (b := C) (R := R) (by simp; omega)
    (hd.trans (by simp)) h₀).1 hj
  exact ⟨L, A, B - 1, C - 1, R, by rw [hd, Nat.sub_add_cancel hi'.2, Nat.sub_add_cancel hj'.2],
    hL, hi'.1, by omega⟩

/-- The foams of two neighbouring colours in terms of the labels. -/
theorem pair_cross_of_cut (hij : (j : ℕ) = i + 1) (hL : L.length = i)
    (hd : labels lam = L ++ a :: (b + 1) :: (c + 1) :: R) :
    crossLayer n k [] i j [] lam = crossUpFoam k L a b c R ∧
      crossLayer n k [] j i [] lam = crossDownFoam k L a b c R := by
  obtain ⟨e₁, e₂⟩ := crossFoam_adjacent_of_cut k hij hL hd
  simp [crossLayer, rungWord_nil, wordAct_nil, e₁, e₂]

/-- Two colours with one between go through bounded weights in either order. -/
theorem wordBounded_far (hij : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i)
    (h : WordBounded n [((1 : ℤˣ), i), (1, j)] lam) :
    WordBounded n [((1 : ℤˣ), j), (1, i)] lam := by
  obtain ⟨h₀, hj, hij'⟩ := wordBounded_two_iff.1 h
  refine wordBounded_two_iff.2 ⟨h₀, fun p => ?_, by rwa [act_E_comm]⟩
  have := h₀ p; have := hj p; have := hij' p
  simp only [act_E_apply] at *
  split_ifs at * <;> omega

/-- The labels around two distant colours. -/
theorem exists_far_cut (hij : (i : ℕ) + 1 < j) (h₀ : IsBounded n lam)
    (hi : IsBounded n (act (glRoot m) (1, i) lam)) (hj : IsBounded n (act (glRoot m) (1, j) lam)) :
    ∃ L a b K c d R, labels lam = L ++ a :: (b + 1) :: (K ++ c :: (d + 1) :: R) ∧
      L.length = (i : ℕ) ∧ (L ++ a :: (b + 1) :: K).length = (j : ℕ) ∧ a + 1 ≤ n ∧ c + 1 ≤ n := by
  obtain ⟨L, a, b, R, hd, hL, ha, -⟩ := exists_cut i h₀ hi
  obtain ⟨L', c, d, R', hd', hL', hc, -⟩ := exists_cut j h₀ hj
  refine ⟨L, a, b, R.take (j - (i + 2)), c, d, R', ?_, hL, ?_, ha, hc⟩
  · have e := congrArg (List.drop j) (hd.symm.trans hd')
    simp [List.drop_append, hL, hL', List.drop_eq_nil_of_le (show L.length ≤ j by omega),
      show (j : ℕ) - i = j - (i + 2) + 1 + 1 by omega] at e
    rw [hd, ← e, List.take_append_drop]
  · have e := congrArg List.length hd
    have e' := congrArg List.length hd'
    simp at e e' ⊢
    omega

/-- The ladders, dots and crossings of two distant colours in terms of the labels. -/
theorem pair_far_of_cut (hL : L.length = i) (hj : (L ++ a :: (b + 1) :: K).length = j)
    (hd : labels lam = L ++ a :: (b + 1) :: (K ++ c :: (d + 1) :: R))
    (h : WordBounded n [((1 : ℤˣ), i), (1, j)] lam)
    (h' : WordBounded n [((1 : ℤˣ), j), (1, i)] lam) :
    weightLabels n lam = some (eraseZeros (L ++ [a, b + 1] ++ K ++ [c, d + 1] ++ R)) ∧
      rungWord n [((1 : ℤˣ), i), (1, j)] lam = farWeb L a b c d K ∧
      rungWord n [((1 : ℤˣ), j), (1, i)] lam = farWeb' L a b c d K ∧
      crossLayer n k [] i j [] lam = crossFarFoam k L a b c d R K ∧
      crossLayer n k [] j i [] lam = crossFarInvFoam k L a b c d R K ∧
      dotLayer n k [] i [(1, j)] lam =
        whisk k [] (eRung (L ++ [a, b + 1] ++ K) c d 1)
          (dotFoam k L a b (K ++ [c + 1, d] ++ R)) ∧
      dotLayer n k [(1, i)] j [] lam =
        whisk k (eRung L a b 1) [] (dotFoam k (L ++ [a, b + 1] ++ K) c d R) ∧
      dotLayer n k [] j [(1, i)] lam =
        whisk k [] (eRung L a b 1) (dotFoam k (L ++ [a + 1, b] ++ K) c d R) ∧
      dotLayer n k [(1, j)] i [] lam =
        whisk k (eRung (L ++ [a + 1, b] ++ K) c d 1) []
          (dotFoam k L a b (K ++ [c, d + 1] ++ R)) := by
  obtain ⟨h₀, hbj, hbij⟩ := wordBounded_two_iff.1 h
  obtain ⟨-, hbi, hbji⟩ := wordBounded_two_iff.1 h'
  have hd' : labels lam = (L ++ a :: (b + 1) :: K) ++ c :: (d + 1) :: R := hd.trans (by simp)
  obtain ⟨w₁, d₁⟩ := rungWord_of_cut hL hd h₀ hbi
  obtain ⟨w₂, d₂⟩ := rungWord_of_cut hj hd' h₀ hbj
  have d₂' : labels (act (glRoot m) (1, j) lam) = L ++ a :: (b + 1) :: (K ++ (c + 1) :: d :: R) :=
    d₂.trans (by simp)
  have d₁' : labels (act (glRoot m) (1, i) lam) = (L ++ (a + 1) :: b :: K) ++ c :: (d + 1) :: R :=
    d₁.trans (by simp)
  have hj' : (L ++ (a + 1) :: b :: K).length = (j : ℕ) := by simp at hj ⊢; omega
  obtain ⟨w₃, -⟩ := rungWord_of_cut hL d₂' hbj hbij
  obtain ⟨w₄, -⟩ := rungWord_of_cut hj' d₁' hbi hbji
  have e₁ := dotImage_of_cut k hL d₂'
  have e₂ := dotImage_of_cut k hj hd'
  have e₃ := dotImage_of_cut k hj' d₁'
  have e₄ := dotImage_of_cut k hL hd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [weightLabels, if_pos h₀, hd]; simp
  · rw [rungWord_cons, wordAct_cons, wordAct_nil, w₂, w₃]; simp [farWeb]
  · rw [rungWord_cons, wordAct_cons, wordAct_nil, w₁, w₄]; simp [farWeb']
  · simp [crossLayer, rungWord_nil, wordAct_nil, crossFoam_far_of_cut k hL hj hd]
  · simp [crossLayer, rungWord_nil, wordAct_nil, crossFoam_farInv_of_cut k hL hj hd]
  · simp only [dotLayer, wordAct_cons, wordAct_nil, rungWord_nil, w₂, e₁, List.append_assoc,
      List.cons_append, List.nil_append]
  · simp only [dotLayer, wordAct_cons, wordAct_nil, rungWord_nil, w₃, e₂, List.append_assoc,
      List.cons_append, List.nil_append]
  · simp only [dotLayer, wordAct_cons, wordAct_nil, rungWord_nil, w₁, e₃, List.append_assoc,
      List.cons_append, List.nil_append]
  · simp only [dotLayer, wordAct_cons, wordAct_nil, rungWord_nil, w₄, e₄, List.append_assoc,
      List.cons_append, List.nil_append]

end Cuts

/-- The two crossings of distant colours are inverse. -/
theorem crossLayer_mul_far (hij : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i)
    (h : WordBounded n [((1 : ℤˣ), i), (1, j)] lam) :
    FoamEq k n (weightLabels n lam) (rungWord n [((1 : ℤˣ), i), (1, j)] lam)
      (rungWord n [((1 : ℤˣ), i), (1, j)] lam)
      (crossLayer n k [] i j [] lam * crossLayer n k [] j i [] lam) 1 := by
  have h' := wordBounded_far hij h
  obtain ⟨h₀, hj, -⟩ := wordBounded_two_iff.1 h
  obtain ⟨-, hi, -⟩ := wordBounded_two_iff.1 h'
  rcases hij with hij | hij
  · obtain ⟨L, a, b, K, c, d, R, hd, hL, hjl, ha, hc⟩ := exists_far_cut hij h₀ hi hj
    obtain ⟨e₀, e₁, -, e₂, e₃, -⟩ := pair_far_of_cut (k := k) hL hjl hd h h'
    rw [e₀, e₁, e₂, e₃]
    exact (crossFarFoam_mul_inv L a b K c d R ha hc).1
  · obtain ⟨L, a, b, K, c, d, R, hd, hL, hjl, ha, hc⟩ := exists_far_cut hij h₀ hj hi
    obtain ⟨e₀, -, e₁, e₂, e₃, -⟩ := pair_far_of_cut (k := k) hL hjl hd h' h
    rw [e₀, e₁, e₂, e₃]
    exact (crossFarFoam_mul_inv L a b K c d R ha hc).2

section Scalars

variable {A : Type*} [Ring A] [Algebra k A]

/-- The entries of `glQ` at neighbouring colours, evaluated. -/
theorem evalTwo_glQ_adjacent (hij : (j : ℕ) = i + 1) (x y : A) :
    KLRAlgebra.evalTwo (glQ k m i j) 1 x y = y - x ∧
      KLRAlgebra.evalTwo (glQ k m j i) 1 x y = x - y := by
  have hne : i ≠ j := fun h => by subst h; omega
  have h' : ¬ (i : ℕ) = j + 1 := by omega
  have h₁ : ((glScalar k m i j : kˣ) : k) = -1 := by simp [glScalar, hij]
  have h₂ : ((glScalar k m j i : kˣ) : k) = 1 := by simp [glScalar, h']
  constructor
  · rw [glQ, if_neg hne, if_pos (Or.inl hij), h₁, h₂, MvPolynomial.C_mul_X_eq_monomial,
      MvPolynomial.C_mul_X_eq_monomial, KLRAlgebra.evalTwo_add, KLRAlgebra.evalTwo_monomial,
      KLRAlgebra.evalTwo_monomial]
    simp [sub_eq_add_neg, add_comm]
  · rw [glQ, if_neg hne.symm, if_pos (Or.inr hij), h₁, h₂, MvPolynomial.C_mul_X_eq_monomial,
      MvPolynomial.C_mul_X_eq_monomial, KLRAlgebra.evalTwo_add, KLRAlgebra.evalTwo_monomial,
      KLRAlgebra.evalTwo_monomial]
    simp [sub_eq_add_neg]

/-- The entries of `glQ` at distant colours, evaluated. -/
theorem evalTwo_glQ_far (hij : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) (x y : A) :
    KLRAlgebra.evalTwo (glQ k m i j) 1 x y = 1 := by
  have hne : i ≠ j := fun h => by subst h; omega
  have h₁ : ¬ (j : ℕ) = i + 1 := by omega
  have h₂ : ¬ (i : ℕ) = j + 1 := by omega
  simp [glQ, glScalar, hne, h₁, h₂]

end Scalars

/-- Equal foams differ by zero. -/
theorem FoamEq.sub_eq_zero {o : Option (List ℕ)} {x y : List WebStep} {p p' : FoamCell k}
    (h : FoamEq k n o x y p p') : FoamEq k n o x y (p - p') 0 := by
  simpa using h.sub (FoamEq.refl p')

/-- The dots slide through the crossing of two different colours. -/
theorem dotLayer_mul_crossLayer (hne : i ≠ j) (h : WordBounded n [((1 : ℤˣ), i), (1, j)] lam)
    (h' : WordBounded n [((1 : ℤˣ), j), (1, i)] lam) :
    FoamEq k n (weightLabels n lam) (rungWord n [((1 : ℤˣ), i), (1, j)] lam)
        (rungWord n [((1 : ℤˣ), j), (1, i)] lam)
        (dotLayer n k [] i [(1, j)] lam * crossLayer n k [] i j [] lam)
        (crossLayer n k [] i j [] lam * dotLayer n k [(1, j)] i [] lam) ∧
      FoamEq k n (weightLabels n lam) (rungWord n [((1 : ℤˣ), i), (1, j)] lam)
        (rungWord n [((1 : ℤˣ), j), (1, i)] lam)
        (dotLayer n k [(1, i)] j [] lam * crossLayer n k [] i j [] lam)
        (crossLayer n k [] i j [] lam * dotLayer n k [] j [(1, i)] lam) := by
  have h₀ : IsBounded n lam := h.source
  have hne' : (i : ℕ) ≠ j := fun e => hne (Fin.ext e)
  by_cases hup : (j : ℕ) = i + 1
  · obtain ⟨L, a, b, c, R, hd, hL, ha, hb⟩ := exists_pair_cut hup h h'
    obtain ⟨e₁, e₂, e₃⟩ := pair_up_of_cut (k := k) hup hL hd h
    obtain ⟨e₄, e₅, e₆⟩ := pair_down_of_cut (k := k) hup hL hd h'
    rw [e₁, e₄, e₂, e₃, e₅, e₆, (pair_cross_of_cut hup hL hd).1, dotFoam_upWeb.1,
      dotFoam_upWeb.2, weightLabels, if_pos h₀, hd]
    simpa [upWeb] using upDot_mul_crossUpFoam (k := k) (L := L) (c := c) (R := R) ha hb
  by_cases hdown : (i : ℕ) = j + 1
  · obtain ⟨L, a, b, c, R, hd, hL, ha, hb⟩ := exists_pair_cut hdown h' h
    obtain ⟨e₁, e₂, e₃⟩ := pair_up_of_cut (k := k) hdown hL hd h'
    obtain ⟨e₄, e₅, e₆⟩ := pair_down_of_cut (k := k) hdown hL hd h
    rw [e₁, e₄, e₂, e₃, e₅, e₆, (pair_cross_of_cut hdown hL hd).2, dotFoam_upWeb.1,
      dotFoam_upWeb.2, weightLabels, if_pos h₀, hd]
    simpa [upWeb, and_comm] using
      downDot_mul_crossDownFoam (k := k) (L := L) (c := c) (R := R) ha hb
  obtain ⟨-, hj, -⟩ := wordBounded_two_iff.1 h
  obtain ⟨-, hi, -⟩ := wordBounded_two_iff.1 h'
  rcases Nat.lt_or_gt_of_ne hne' with hlt | hlt
  · obtain ⟨L, a, b, K, c, d, R, hd, hL, hjl, ha, hc⟩ :=
      exists_far_cut (show (i : ℕ) + 1 < j by omega) h₀ hi hj
    obtain ⟨e₀, e₁, e₂, e₃, -, e₄, e₅, e₆, e₇⟩ := pair_far_of_cut (k := k) hL hjl hd h h'
    rw [e₀, e₁, e₂, e₃, e₄, e₅, e₆, e₇]
    exact ⟨dotFoam_mul_crossFarFoam L a b K c d R ha hc,
      dotFoam_right_mul_crossFarFoam L a b K c d R ha hc⟩
  · obtain ⟨L, a, b, K, c, d, R, hd, hL, hjl, ha, hc⟩ :=
      exists_far_cut (show (j : ℕ) + 1 < i by omega) h₀ hj hi
    have mA := dotLayer_mem (k := k) (u := []) (i := i) (v := [(1, j)]) h
    have mA' := dotLayer_mem (k := k) (u := [(1, i)]) (i := j) (v := []) h.1
    have mB := dotLayer_mem (k := k) (u := []) (i := j) (v := [(1, i)]) h'
    have mB' := dotLayer_mem (k := k) (u := [(1, j)]) (i := i) (v := []) h'.1
    have mS := crossLayer_mem (k := k) (u := []) (i := i) (j := j) (v := []) h h'
    simp only [List.nil_append, List.cons_append] at mA mA' mB mB' mS
    obtain ⟨e₀, e₁, e₂, e₃, e₃', e₄, e₅, e₆, e₇⟩ := pair_far_of_cut (k := k) hL hjl hd h' h
    simp only [e₀, e₁, e₂, e₃', e₄, e₅, e₆, e₇] at mA mA' mB mB' mS ⊢
    obtain ⟨i₁, i₂⟩ := crossFarFoam_mul_inv (k := k) L a b K c d R ha hc (n := n)
    exact ⟨FoamEq.turn_square mS mA mB' mS i₂ i₁
        (dotFoam_right_mul_crossFarFoam L a b K c d R ha hc),
      FoamEq.turn_square mS mA' mB mS i₂ i₁ (dotFoam_mul_crossFarFoam L a b K c d R ha hc)⟩

/-- The first dot slides through the crossing of two different colours at every weight. -/
theorem dotSlide_first_of_ne (hne : i ≠ j) :
    FoamEq k n (weightLabels n lam) (rungWord n [((1 : ℤˣ), i), (1, j)] lam)
      (rungWord n [((1 : ℤˣ), j), (1, i)] lam)
      (diagramFoam n k lam (gen k (glRoot m) lam [] (Gen.dot i) [(1, j)] *
          gen k (glRoot m) lam [] (Gen.cross i j) [] -
        gen k (glRoot m) lam [] (Gen.cross i j) [] *
          gen k (glRoot m) lam [(1, j)] (Gen.dot i) [])) 0 := by
  rw [map_sub, map_mul, map_mul, diagramFoam_gen_dot, diagramFoam_gen_cross, diagramFoam_gen_dot]
  by_cases h : WordBounded n [((1 : ℤˣ), i), (1, j)] lam ∧ WordBounded n [((1 : ℤˣ), j), (1, i)] lam
  · rw [if_pos h, if_pos h.1, if_pos h.2.1]
    exact (dotLayer_mul_crossLayer hne h.1 h.2).1.sub_eq_zero
  · rw [if_neg h, mul_zero, zero_mul, sub_zero]

/-- The second dot slides through the crossing of two different colours at every weight. -/
theorem dotSlide_second_of_ne (hne : i ≠ j) :
    FoamEq k n (weightLabels n lam) (rungWord n [((1 : ℤˣ), i), (1, j)] lam)
      (rungWord n [((1 : ℤˣ), j), (1, i)] lam)
      (diagramFoam n k lam (gen k (glRoot m) lam [(1, i)] (Gen.dot j) [] *
          gen k (glRoot m) lam [] (Gen.cross i j) [] -
        gen k (glRoot m) lam [] (Gen.cross i j) [] *
          gen k (glRoot m) lam [] (Gen.dot j) [(1, i)])) 0 := by
  rw [map_sub, map_mul, map_mul, diagramFoam_gen_dot, diagramFoam_gen_cross, diagramFoam_gen_dot]
  by_cases h : WordBounded n [((1 : ℤˣ), i), (1, j)] lam ∧ WordBounded n [((1 : ℤˣ), j), (1, i)] lam
  · rw [if_pos h, if_pos h.1.1, if_pos h.2]
    exact (dotLayer_mul_crossLayer hne h.1 h.2).2.sub_eq_zero
  · rw [if_neg h, mul_zero, zero_mul, sub_zero]

/-- A dot moves along the facet that two rungs form over an empty upright. -/
theorem upDots_eq_of_zero :
    whisk k [] (eRung (L ++ [a]) 0 c 1) (dotFoam k L a 0 (c :: R)) =
      whisk k (eRung L a 0 1) [] (dotFoam k (L ++ [a]) 0 c R) := by
  simp [dotFoam, placed, eRung, mergeWord, splitWord, whisk_whisk, pieceCell, eraseZeros,
    List.filter_cons]

/-- Two strands of different colours that cross twice give `glQ` in their dots at every weight. -/
theorem doubleCrossing_of_ne (hne : i ≠ j) :
    FoamEq k n (weightLabels n lam) (rungWord n [((1 : ℤˣ), i), (1, j)] lam)
      (rungWord n [((1 : ℤˣ), i), (1, j)] lam)
      (diagramFoam n k lam (gen k (glRoot m) lam [] (Gen.cross i j) [] *
          gen k (glRoot m) lam [] (Gen.cross j i) [] -
        KLRAlgebra.evalTwo (glQ k m j i) 1 (gen k (glRoot m) lam [(1, i)] (Gen.dot j) [])
          (gen k (glRoot m) lam [] (Gen.dot i) [(1, j)]))) 0 := by
  rw [map_sub, map_mul, diagramFoam_gen_cross, diagramFoam_gen_cross]
  have hne' : (i : ℕ) ≠ j := fun e => hne (Fin.ext e)
  by_cases h : WordBounded n [((1 : ℤˣ), i), (1, j)] lam
  swap
  · have m₁ := diagramFoam_ι_mem n k lam [(1, i)] [] (Gen.dot j lam) rfl
    have m₂ := diagramFoam_ι_mem n k lam [] [(1, j)]
      (Gen.dot i (wordAct (act (glRoot m)) [(1, j)] lam)) rfl
    refine FoamEq.of_wordAct_none (wordAct_rungWord_of_not h) ?_ (zero_mem _)
    rw [if_neg fun c => h c.1, zero_mul, zero_sub]
    refine neg_mem ?_
    rcases lt_trichotomy ((i : ℕ) + 1) j with hlt | heq | hgt
    · rw [evalTwo_glQ_far (.inr hlt), map_one]
      exact one_mem_cells _ _
    · rw [(evalTwo_glQ_adjacent heq.symm _ _).2, map_sub]
      exact sub_mem m₁ m₂
    · rcases Nat.lt_or_ge ((j : ℕ) + 1) i with hlt | hge
      · rw [evalTwo_glQ_far (.inl hlt), map_one]
        exact one_mem_cells _ _
      · rw [(evalTwo_glQ_adjacent (show (i : ℕ) = j + 1 by omega) _ _).1, map_sub]
        exact sub_mem m₂ m₁
  have h₀ : IsBounded n lam := h.source
  have hdot : diagramFoam n k lam (gen k (glRoot m) lam [(1, i)] (Gen.dot j) []) =
      dotLayer n k [(1, i)] j [] lam := by rw [diagramFoam_gen_dot, if_pos h.1]
  have hdot' : diagramFoam n k lam (gen k (glRoot m) lam [] (Gen.dot i) [(1, j)]) =
      dotLayer n k [] i [(1, j)] lam := by rw [diagramFoam_gen_dot, if_pos h]
  by_cases hup : (j : ℕ) = i + 1
  · rw [(evalTwo_glQ_adjacent hup _ _).2, map_sub, hdot, hdot']
    obtain ⟨L, A, B, C, R, hd, hL⟩ := exists_cut_three (lam := lam) hup
    obtain ⟨-, hj, hij⟩ := wordBounded_two_iff.1 h
    have hC := (isBounded_E_iff (L := L ++ [A]) (a := B) (b := C) (R := R) (by simp; omega)
      (hd.trans (by simp)) h₀).1 hj
    obtain ⟨c, rfl⟩ : ∃ c, C = c + 1 := ⟨C - 1, by omega⟩
    obtain ⟨e₁, e₂, e₃⟩ := pair_up_of_cut (k := k) hup hL hd h
    rw [e₁, e₂, e₃, weightLabels, if_pos h₀, hd]
    rcases B.eq_zero_or_pos with rfl | hB
    · rw [if_neg, zero_mul, upDots_eq_of_zero, sub_self, sub_zero]
      rintro ⟨-, h'⟩
      have := (isBounded_E_iff hL hd h₀).1 (wordBounded_two_iff.1 h').2.1
      omega
    · obtain ⟨b, rfl⟩ : ∃ b, B = b + 1 := ⟨B - 1, by omega⟩
      have hij' : IsBounded n (act (glRoot m) (1, i) (act (glRoot m) (1, j) lam)) := hij
      have ha := ((isBounded_E_iff (L := L) (a := A) (b := b + 2) (R := c :: R) hL
        (by rw [(rungWord_of_cut (L := L ++ [A]) (a := b + 1) (b := c) (R := R) (by simp; omega)
          (hd.trans (by simp)) h₀ hj).2]; simp) hj).1 hij').1
      have h' : WordBounded n [((1 : ℤˣ), j), (1, i)] lam :=
        wordBounded_two_iff.2 ⟨h₀, (isBounded_E_iff hL hd h₀).2 ⟨ha, by omega⟩,
          by rwa [act_E_comm]⟩
      rw [if_pos ⟨h, h'⟩, if_pos ⟨h', h⟩, (pair_cross_of_cut hup hL hd).1,
        (pair_cross_of_cut hup hL hd).2, dotFoam_upWeb.1, dotFoam_upWeb.2]
      simpa [upWeb] using (crossUpFoam_mul_crossDownFoam (k := k) (L := L) (c := c) (R := R) ha
        (show b + 2 ≤ n by omega)).sub_eq_zero
  by_cases hdown : (i : ℕ) = j + 1
  · rw [(evalTwo_glQ_adjacent hdown _ _).1, map_sub, hdot, hdot']
    obtain ⟨L, A, B, C, R, hd, hL⟩ := exists_cut_three (lam := lam) hdown
    obtain ⟨-, hj, hij⟩ := wordBounded_two_iff.1 h
    have hB := (isBounded_E_iff hL hd h₀).1 hj
    obtain ⟨b, rfl⟩ : ∃ b, B = b + 1 := ⟨B - 1, by omega⟩
    obtain ⟨w₁, d₁⟩ := rungWord_of_cut hL hd h₀ hj
    have hC := (isBounded_E_iff (L := L ++ [A + 1]) (a := b) (b := C) (R := R) (by simp; omega)
      (d₁.trans (by simp)) hj).1 hij
    obtain ⟨c, rfl⟩ : ∃ c, C = c + 1 := ⟨C - 1, by omega⟩
    have hb : b + 1 ≤ n := by omega
    obtain ⟨e₁, e₂, e₃⟩ := pair_down_of_cut (k := k) hdown hL hd h
    rw [e₁, e₂, e₃, weightLabels, if_pos h₀, hd]
    by_cases hn : b + 2 ≤ n
    · have h' : WordBounded n [((1 : ℤˣ), j), (1, i)] lam :=
        wordBounded_two_iff.2 ⟨h₀, (isBounded_E_iff (L := L ++ [A]) (a := b + 1) (b := c + 1)
          (R := R) (by simp; omega) (hd.trans (by simp)) h₀).2 ⟨hn, by omega⟩,
          by rwa [act_E_comm]⟩
      rw [if_pos ⟨h, h'⟩, if_pos ⟨h', h⟩, (pair_cross_of_cut hdown hL hd).1,
        (pair_cross_of_cut hdown hL hd).2]
      simpa using (crossDownFoam_mul_crossUpFoam (k := k) (L := L) (c := c) (R := R) hB.1 hn
        ).sub_eq_zero
    · rw [if_neg, zero_mul]
      · simpa using (downDot_eq_of_lt (k := k) (L := L) (c := c) (R := R) hB.1 hb
          (show n < b + 2 by omega)).sub_eq_zero
      rintro ⟨-, h'⟩
      have := (isBounded_E_iff (L := L ++ [A]) (a := b + 1) (b := c + 1)
          (R := R) (by simp; omega) (hd.trans (by simp)) h₀).1 (wordBounded_two_iff.1 h').2.1
      omega
  have hfar : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i := by omega
  have h' := wordBounded_far hfar h
  rw [evalTwo_glQ_far hfar.symm, map_one, if_pos ⟨h, h'⟩, if_pos ⟨h', h⟩]
  exact (crossLayer_mul_far hfar h).sub_eq_zero

end FoamCat
