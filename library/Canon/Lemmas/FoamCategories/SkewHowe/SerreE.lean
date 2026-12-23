/-
The quantum Serre relations of rungs to the left on three strands.
-/
import Canon.Lemmas.FoamCategories.SkewHowe.RungSwitch

/-!
# Rungs to the left on three strands

* `FoamCat.diagEq_serreE₁`: `E_i E_j E_i = E_i^(2) E_j + E_j E_i^(2)` for `j = i + 1`.
* `FoamCat.diagEq_serreE₂`: `E_j E_i E_j = E_j^(2) E_i + E_i E_j^(2)` for `j = i + 1`.
-/

universe u

open PresentedBicategory QuantumGroup Skein Skein.CKM Skein.PlanarWebSignature
  Skein.PlanarWebCategory

namespace FoamCat

variable {n : ℕ} {K : Type u} [CommRing K]

/-- The boundary words of a split, the sum given. -/
theorem split_mem_of_eq {a b c : ℕ} (h : a + b = c) :
    splitWeb (n := n) K a b ∈ webSpan K (strand n c) ((strand n a) ++ (strand n b)) :=
  h ▸ splitWeb_mem a b

/-- The boundary words of a merge, the sum given. -/
theorem merge_mem_of_eq {a b c : ℕ} (h : a + b = c) :
    mergeWeb (n := n) K a b ∈ webSpan K ((strand n a) ++ (strand n b)) (strand n c) :=
  h ▸ mergeWeb_mem a b

variable (v : Kˣ)

/-- `E_i E_j E_i = E_i^(2) E_j + E_j E_i^(2)` on three strands, `j` right of `i`. -/
theorem diagEq_serreE₁ {a b c : ℕ} (ha : a + 2 ≤ n) (h1 : 1 ≤ b) (hb : b ≤ n) (hc : 1 ≤ c) :
    DiagEq (relations n v) ((strand n a) ++ ((strand n b) ++ (strand n c))) ((strand n (a + 2)) ++
        ((strand n (b - 1)) ++ (strand n (c - 1))))
      (whisk K [] (strand n c) (rungE K 1 a b) * whisk K (strand n (a + 1)) [] (rungE K 1 (b - 1)
          c) *
        whisk K [] (strand n (c - 1)) (rungE K 1 (a + 1) b))
      (whisk K (strand n a) [] (rungE K 1 b c) * whisk K [] (strand n (c - 1)) (rungE K 2 a (b +
          1)) +
        whisk K [] (strand n c) (rungE K 2 a b) * whisk K (strand n (a + 2)) [] (rungE K 1 (b - 2)
            c)) := by
  have σb : splitWeb (n := n) K 1 (b - 1) ∈ webSpan K (strand n b) ((strand n 1) ++ (strand n (b -
      1))) :=
    split_mem_of_eq (by omega)
  have σc : splitWeb (n := n) K 1 (c - 1) ∈ webSpan K (strand n c) ((strand n 1) ++ (strand n (c -
      1))) :=
    split_mem_of_eq (by omega)
  have μa : mergeWeb (n := n) K a 1 ∈ webSpan K ((strand n a) ++ (strand n 1)) (strand n (a + 1))
      := mergeWeb_mem a 1
  have μm : mergeWeb (n := n) K (b - 1) 1 * splitWeb K 1 (b - 1) ∈
      webSpan K ((strand n (b - 1)) ++ (strand n 1)) ((strand n 1) ++ (strand n (b - 1))) :=
    mul_mem_cells (merge_mem_of_eq (by omega)) σb
  have e₁ := diagEq_slide (rel := relations n v) [] (strand n (b - 1)) [] μa σc
  have ea := diagEq_slide (rel := relations n v) (strand n a) [] [] σb σc
  have eb := diagEq_slide (rel := relations n v) [] [] (strand n (c - 1)) μa μm
  have ec := (mergeAssoc_diagEq v (K := K) (a := a) (b := 1) (c := 1) ha).whisk []
    ((strand n (b - 1)) ++ (strand n (c - 1)))
  have ed := (diagEq_squeezeE₁ v (K := K) h1 hb (show 2 ≤ n by omega)).whisk (strand n a) (strand n
      (c - 1))
  simp only [List.append_assoc, List.nil_append, List.append_nil, map_mul, map_add, whisk_whisk]
    at e₁ ea eb ec ed
  have hM : whisk K [] ((strand n (b - 1)) ++ (strand n (c - 1))) (mergeWeb (n := n) K (a + 1) 1) ∈
      webSpan K ((strand n (a + 1)) ++ ((strand n 1) ++ ((strand n (b - 1)) ++ (strand n (c - 1)))))
        ((strand n (a + 2)) ++ ((strand n (b - 1)) ++ (strand n (c - 1)))) :=
    whisk_mem _ _ (mergeWeb_mem (a + 1) 1) (by simp) (by simp)
  have hmid : whisk K (strand n (a + 1)) (strand n (c - 1)) (mergeWeb (n := n) K (b - 1) 1 *
      splitWeb K 1 (b - 1)) ∈
      webSpan K ((strand n (a + 1)) ++ ((strand n (b - 1)) ++ ((strand n 1) ++ (strand n (c - 1)))))
        ((strand n (a + 1)) ++ ((strand n 1) ++ ((strand n (b - 1)) ++ (strand n (c - 1))))) :=
    whisk_mem _ _ μm (by simp) (by simp)
  have hS : whisk K (strand n a) (strand n c) (splitWeb (n := n) K 1 (b - 1)) ∈
      webSpan K ((strand n a) ++ ((strand n b) ++ (strand n c))) ((strand n a) ++ ((strand n 1) ++
          ((strand n (b - 1)) ++ (strand n c)))) :=
    whisk_mem _ _ σb (by simp) (by simp)
  have h₁ := ((DiagEq.refl (rel := relations n v) hS).mul e₁).mul
    ((DiagEq.refl (rel := relations n v) hmid).mul (DiagEq.refl (rel := relations n v) hM))
  have h₂ := (ea.mul eb).mul (DiagEq.refl (rel := relations n v) hM)
  have hmid' : whisk K ((strand n a) ++ (strand n 1)) (strand n (c - 1))
      (mergeWeb (n := n) K (b - 1) 1 * splitWeb K 1 (b - 1)) ∈
      webSpan K ((strand n a) ++ ((strand n 1) ++ ((strand n (b - 1)) ++ ((strand n 1) ++ (strand n
          (c - 1))))))
        ((strand n a) ++ ((strand n 1) ++ ((strand n 1) ++ ((strand n (b - 1)) ++ (strand n (c -
            1)))))) :=
    whisk_mem _ _ μm (by simp) (by simp)
  have h₃ := (DiagEq.refl (rel := relations n v) (mul_mem_cells ea.mem_right hmid')).mul ec
  have hS2 : whisk K ((strand n a) ++ (strand n b)) [] (splitWeb (n := n) K 1 (c - 1)) ∈
      webSpan K ((strand n a) ++ ((strand n b) ++ (strand n c))) ((strand n a) ++ ((strand n b) ++
          ((strand n 1) ++ (strand n (c - 1))))) :=
    whisk_mem _ _ σc (by simp) (by simp)
  have hMa2 : whisk K [] ((strand n (b - 1)) ++ (strand n (c - 1))) (mergeWeb (n := n) K a 2) ∈
      webSpan K ((strand n a) ++ ((strand n 2) ++ ((strand n (b - 1)) ++ (strand n (c - 1)))))
        ((strand n (a + 2)) ++ ((strand n (b - 1)) ++ (strand n (c - 1)))) :=
    whisk_mem _ _ (mergeWeb_mem a 2) (by simp) (by simp)
  have h₄ := ((DiagEq.refl (rel := relations n v) hS2).mul ed).mul
    (DiagEq.refl (rel := relations n v) hMa2)
  refine (DiagEq.of_eq h₁.mem_left ?_).symm.trans (h₁.trans ?_)
  · simp only [rungE_eq h1, rungE_eq hc, map_mul, whisk_whisk, List.nil_append, List.append_nil,
      mul_assoc]
  refine (DiagEq.of_eq h₂.mem_left ?_).symm.trans (h₂.trans ?_)
  · simp only [map_mul, mul_assoc]
  refine (DiagEq.of_eq h₃.mem_left ?_).symm.trans (h₃.trans ?_)
  · simp only [map_mul, mul_assoc]
  refine (DiagEq.of_eq h₄.mem_left ?_).symm.trans (h₄.trans ?_)
  · simp only [map_mul, mul_assoc]
  rw [mul_add, add_mul]
  have hA : whisk K ((strand n a) ++ (strand n b)) [] (splitWeb (n := n) K 1 (c - 1)) *
        (whisk K (strand n a) (strand n (c - 1)) (mergeWeb K b 1) * whisk K (strand n a) (strand n
            (c - 1)) (splitWeb K 2 (b - 1))) *
        whisk K [] ((strand n (b - 1)) ++ (strand n (c - 1))) (mergeWeb K a 2) =
      whisk K (strand n a) [] (rungE K 1 b c) * whisk K [] (strand n (c - 1)) (rungE K 2 a (b + 1))
          := by
    simp only [rungE_eq hc, rungE_eq (show 2 ≤ b + 1 by omega),
      show b + 1 - 2 = b - 1 by omega, map_mul, whisk_whisk, List.nil_append, List.append_nil,
      mul_assoc]
  have hAm : whisk K (strand n a) [] (rungE (n := n) K 1 b c) * whisk K [] (strand n (c - 1))
      (rungE K 2 a (b + 1)) ∈
      webSpan K ((strand n a) ++ ((strand n b) ++ (strand n c))) ((strand n (a + 2)) ++ ((strand n
          (b - 1)) ++ (strand n (c - 1)))) :=
    mul_mem_cells (y := (strand n a) ++ ((strand n (b + 1)) ++ (strand n (c - 1))))
      (whisk_mem _ _ (rungE_mem_sub 1 b c) (by simp) (by simp))
      (whisk_mem _ _ (rungE_mem_sub 2 a (b + 1)) (by simp)
        (by simp [show b + 1 - 2 = b - 1 by omega]))
  by_cases h2 : 2 ≤ b
  · have σ2 : splitWeb (n := n) K 2 (b - 2) ∈ webSpan K (strand n b) ((strand n 2) ++ (strand n (b
        - 2))) :=
      split_mem_of_eq (by omega)
    have μ2 : mergeWeb (n := n) K (b - 2) 1 ∈ webSpan K ((strand n (b - 2)) ++ (strand n 1))
        (strand n (b - 1)) :=
      merge_mem_of_eq (by omega)
    have f₁ := diagEq_slide (rel := relations n v) [] (strand n (b - 2)) [] (mergeWeb_mem (K := K)
        (n := n) a 2) σc
    have f₂ := diagEq_slide (rel := relations n v) (strand n a) [] [] σ2 σc
    have f₃ := diagEq_slide (rel := relations n v) [] [] (strand n (c - 1))
      (mergeWeb_mem (K := K) (n := n) a 2) μ2
    simp only [List.append_assoc, List.nil_append, List.append_nil] at f₁ f₂ f₃
    have hS' : whisk K (strand n a) (strand n c) (splitWeb (n := n) K 2 (b - 2)) ∈
        webSpan K ((strand n a) ++ ((strand n b) ++ (strand n c))) ((strand n a) ++ ((strand n 2)
            ++ ((strand n (b - 2)) ++ (strand n c)))) :=
      whisk_mem _ _ σ2 (by simp) (by simp)
    have hM' : whisk K (strand n (a + 2)) (strand n (c - 1)) (mergeWeb (n := n) K (b - 2) 1) ∈
        webSpan K ((strand n (a + 2)) ++ ((strand n (b - 2)) ++ ((strand n 1) ++ (strand n (c -
            1)))))
          ((strand n (a + 2)) ++ ((strand n (b - 1)) ++ (strand n (c - 1)))) :=
      whisk_mem _ _ μ2 (by simp) (by simp)
    have g₁ := ((DiagEq.refl (rel := relations n v) hS').mul f₁).mul
      (DiagEq.refl (rel := relations n v) hM')
    have g₂ := f₂.mul f₃
    refine (DiagEq.of_eq ?_ hA).add (((DiagEq.of_eq g₁.mem_left ?_).symm.trans (g₁.trans
      ((DiagEq.of_eq g₂.mem_left ?_).symm.trans (g₂.trans (DiagEq.of_eq g₂.mem_right ?_))))).symm)
    · rw [hA]
      exact hAm
    · simp only [rungE_eq h2, rungE_eq hc, map_mul, whisk_whisk, List.nil_append, List.append_nil,
        mul_assoc]
    · simp only [mul_assoc]
    · simp only [if_pos h2, map_mul, whisk_whisk, List.nil_append, List.append_nil, mul_assoc]
  · rw [if_neg h2, rungE_eq_zero_of_lt (show b < 2 ∨ n < a + 2 by omega)]
    simp only [map_zero, mul_zero, zero_mul, add_zero]
    exact DiagEq.of_eq (hA ▸ hAm) hA

/-- `E_j E_i E_j = E_j^(2) E_i + E_i E_j^(2)` on three strands, `j` right of `i`. -/
theorem diagEq_serreE₂ {a b c : ℕ} (hb : b + 1 ≤ n) (hn : 2 ≤ n) (hc : 2 ≤ c)
    (hc' : c ≤ n) :
    DiagEq (relations n v) ((strand n a) ++ ((strand n b) ++ (strand n c))) ((strand n (a + 1)) ++
        ((strand n (b + 1)) ++ (strand n (c - 2))))
      (whisk K (strand n a) [] (rungE K 1 b c) * whisk K [] (strand n (c - 1)) (rungE K 1 a (b +
          1)) *
        whisk K (strand n (a + 1)) [] (rungE K 1 b (c - 1)))
      (whisk K (strand n a) [] (rungE K 2 b c) * whisk K [] (strand n (c - 2)) (rungE K 1 a (b +
          2)) +
        whisk K [] (strand n c) (rungE K 1 a b) * whisk K (strand n (a + 1)) [] (rungE K 2 (b - 1)
            c)) := by
  have σc : splitWeb (n := n) K 1 (c - 2) ∈ webSpan K (strand n (c - 1)) ((strand n 1) ++ (strand n
      (c - 2))) :=
    split_mem_of_eq (by omega)
  have σ0 : splitWeb (n := n) K 2 (c - 2) ∈ webSpan K (strand n c) ((strand n 2) ++ (strand n (c -
      2))) :=
    split_mem_of_eq (by omega)
  have μa : mergeWeb (n := n) K a 1 ∈ webSpan K ((strand n a) ++ (strand n 1)) (strand n (a + 1))
      := mergeWeb_mem a 1
  have μb : mergeWeb (n := n) K b 1 ∈ webSpan K ((strand n b) ++ (strand n 1)) (strand n (b + 1))
      := mergeWeb_mem b 1
  have μm : mergeWeb (n := n) K b 1 * splitWeb K 1 b ∈
      webSpan K ((strand n b) ++ (strand n 1)) ((strand n 1) ++ (strand n b)) :=
    mul_mem_cells μb (split_mem_of_eq (by omega))
  have e₁ := diagEq_slide (rel := relations n v) [] (strand n b) [] μa σc
  have eb := diagEq_slide (rel := relations n v) (strand n a) [] [] μm σc
  have ec := diagEq_slide (rel := relations n v) [] [] (strand n (c - 2)) μa μb
  have ea := ((splitAssoc_diagEq v (K := K) (a := 1) (b := 1) (c := c - 2)
    (show 1 + 1 + (c - 2) ≤ n by omega)).whisk ((strand n a) ++ (strand n b)) []).symm
  rw [show 1 + 1 + (c - 2) = c by omega, show 1 + (c - 2) = c - 1 by omega] at ea
  have ed := (diagEq_squeezeE₂ v (K := K) hb hn).whisk (strand n a) (strand n (c - 2))
  simp only [List.append_assoc, List.nil_append, List.append_nil, map_mul, map_add, whisk_whisk]
    at e₁ eb ec ea ed
  have hS : whisk K ((strand n a) ++ (strand n b)) [] (splitWeb (n := n) K 1 (c - 1)) ∈
      webSpan K ((strand n a) ++ ((strand n b) ++ (strand n c))) ((strand n a) ++ ((strand n b) ++
          ((strand n 1) ++ (strand n (c - 1))))) :=
    whisk_mem _ _ (split_mem_of_eq (show 1 + (c - 1) = c by omega)) (by simp) (by simp)
  have hmid : whisk K (strand n a) (strand n (c - 1)) (mergeWeb (n := n) K b 1 * splitWeb K 1 b) ∈
      webSpan K ((strand n a) ++ ((strand n b) ++ ((strand n 1) ++ (strand n (c - 1)))))
        ((strand n a) ++ ((strand n 1) ++ ((strand n b) ++ (strand n (c - 1))))) :=
    whisk_mem _ _ μm (by simp) (by simp)
  have hM : whisk K (strand n (a + 1)) (strand n (c - 2)) (mergeWeb (n := n) K b 1) ∈
      webSpan K ((strand n (a + 1)) ++ ((strand n b) ++ ((strand n 1) ++ (strand n (c - 2)))))
        ((strand n (a + 1)) ++ ((strand n (b + 1)) ++ (strand n (c - 2)))) :=
    whisk_mem _ _ μb (by simp) (by simp)
  have h₁ := ((DiagEq.refl (rel := relations n v) (mul_mem_cells hS hmid)).mul e₁).mul
    (DiagEq.refl (rel := relations n v) hM)
  have h₂ := ((DiagEq.refl (rel := relations n v) hS).mul eb).mul ec
  have hmid' : whisk K (strand n a) ((strand n 1) ++ (strand n (c - 2))) (mergeWeb (n := n) K b 1 *
      splitWeb K 1 b) ∈
      webSpan K ((strand n a) ++ ((strand n b) ++ ((strand n 1) ++ ((strand n 1) ++ (strand n (c -
          2))))))
        ((strand n a) ++ ((strand n 1) ++ ((strand n b) ++ ((strand n 1) ++ (strand n (c - 2))))))
            :=
    whisk_mem _ _ μm (by simp) (by simp)
  simp only [map_mul] at hmid'
  have h₃ := ea.mul (DiagEq.refl (rel := relations n v) (mul_mem_cells hmid' ec.mem_right))
  have hS0 : whisk K ((strand n a) ++ (strand n b)) [] (splitWeb (n := n) K 2 (c - 2)) ∈
      webSpan K ((strand n a) ++ ((strand n b) ++ (strand n c))) ((strand n a) ++ ((strand n b) ++
          ((strand n 2) ++ (strand n (c - 2))))) :=
    whisk_mem _ _ σ0 (by simp) (by simp)
  have hMa1 : whisk K [] ((strand n (b + 1)) ++ (strand n (c - 2))) (mergeWeb (n := n) K a 1) ∈
      webSpan K ((strand n a) ++ ((strand n 1) ++ ((strand n (b + 1)) ++ (strand n (c - 2)))))
        ((strand n (a + 1)) ++ ((strand n (b + 1)) ++ (strand n (c - 2)))) :=
    whisk_mem _ _ μa (by simp) (by simp)
  have h₄ := ((DiagEq.refl (rel := relations n v) hS0).mul ed).mul
    (DiagEq.refl (rel := relations n v) hMa1)
  refine (DiagEq.of_eq h₁.mem_left ?_).symm.trans (h₁.trans ?_)
  · simp only [rungE_eq (show 1 ≤ c by omega), rungE_eq (show 1 ≤ b + 1 by omega),
      rungE_eq (show 1 ≤ c - 1 by omega), show b + 1 - 1 = b from rfl,
      show c - 1 - 1 = c - 2 by omega, map_mul, whisk_whisk, List.nil_append, List.append_nil,
      mul_assoc]
  refine (DiagEq.of_eq h₂.mem_left ?_).symm.trans (h₂.trans ?_)
  · simp only [map_mul, mul_assoc]
  refine (DiagEq.of_eq h₃.mem_left ?_).symm.trans (h₃.trans ?_)
  · simp only [mul_assoc]
  refine (DiagEq.of_eq h₄.mem_left ?_).symm.trans (h₄.trans ?_)
  · simp only [mul_assoc]
  rw [mul_add, add_mul]
  have hA : whisk K ((strand n a) ++ (strand n b)) [] (splitWeb (n := n) K 2 (c - 2)) *
        (whisk K (strand n a) (strand n (c - 2)) (mergeWeb K b 2) * whisk K (strand n a) (strand n
            (c - 2)) (splitWeb K 1 (b + 1))) *
        whisk K [] ((strand n (b + 1)) ++ (strand n (c - 2))) (mergeWeb K a 1) =
      whisk K (strand n a) [] (rungE K 2 b c) * whisk K [] (strand n (c - 2)) (rungE K 1 a (b + 2))
          := by
    simp only [rungE_eq hc, rungE_eq (show 1 ≤ b + 2 by omega),
      show b + 2 - 1 = b + 1 by omega, map_mul, whisk_whisk, List.nil_append, List.append_nil,
      mul_assoc]
  have hAm : whisk K (strand n a) [] (rungE (n := n) K 2 b c) * whisk K [] (strand n (c - 2))
      (rungE K 1 a (b + 2)) ∈
      webSpan K ((strand n a) ++ ((strand n b) ++ (strand n c))) ((strand n (a + 1)) ++ ((strand n
          (b + 1)) ++ (strand n (c - 2)))) :=
    mul_mem_cells (y := (strand n a) ++ ((strand n (b + 2)) ++ (strand n (c - 2))))
      (whisk_mem _ _ (rungE_mem_sub 2 b c) (by simp) (by simp))
      (whisk_mem _ _ (rungE_mem_sub 1 a (b + 2)) (by simp)
        (by simp [show b + 2 - 1 = b + 1 by omega]))
  by_cases h1 : 1 ≤ b
  · have σ1 : splitWeb (n := n) K 1 (b - 1) ∈ webSpan K (strand n b) ((strand n 1) ++ (strand n (b
        - 1))) :=
      split_mem_of_eq (by omega)
    have μ2 : mergeWeb (n := n) K (b - 1) 2 ∈ webSpan K ((strand n (b - 1)) ++ (strand n 2))
        (strand n (b + 1)) :=
      merge_mem_of_eq (by omega)
    have f₁ := diagEq_slide (rel := relations n v) [] (strand n (b - 1)) [] μa σ0
    have f₂ := diagEq_slide (rel := relations n v) (strand n a) [] [] σ1 σ0
    have f₃ := diagEq_slide (rel := relations n v) [] [] (strand n (c - 2)) μa μ2
    simp only [List.append_assoc, List.nil_append, List.append_nil] at f₁ f₂ f₃
    have hS' : whisk K (strand n a) (strand n c) (splitWeb (n := n) K 1 (b - 1)) ∈
        webSpan K ((strand n a) ++ ((strand n b) ++ (strand n c))) ((strand n a) ++ ((strand n 1)
            ++ ((strand n (b - 1)) ++ (strand n c)))) :=
      whisk_mem _ _ σ1 (by simp) (by simp)
    have hM' : whisk K (strand n (a + 1)) (strand n (c - 2)) (mergeWeb (n := n) K (b - 1) 2) ∈
        webSpan K ((strand n (a + 1)) ++ ((strand n (b - 1)) ++ ((strand n 2) ++ (strand n (c -
            2)))))
          ((strand n (a + 1)) ++ ((strand n (b + 1)) ++ (strand n (c - 2)))) :=
      whisk_mem _ _ μ2 (by simp) (by simp)
    have g₁ := ((DiagEq.refl (rel := relations n v) hS').mul f₁).mul
      (DiagEq.refl (rel := relations n v) hM')
    have g₂ := f₂.mul f₃
    refine (DiagEq.of_eq ?_ hA).add (((DiagEq.of_eq g₁.mem_left ?_).symm.trans (g₁.trans
      ((DiagEq.of_eq g₂.mem_left ?_).symm.trans (g₂.trans (DiagEq.of_eq g₂.mem_right ?_))))).symm)
    · rw [hA]
      exact hAm
    · simp only [rungE_eq h1, rungE_eq hc, map_mul, whisk_whisk, List.nil_append, List.append_nil,
        mul_assoc]
    · simp only [mul_assoc]
    · simp only [if_pos h1, map_mul, whisk_whisk, List.nil_append, List.append_nil, mul_assoc]
  · rw [if_neg h1, rungE_eq_zero_of_lt (show b < 1 ∨ n < a + 1 by omega)]
    simp only [map_zero, mul_zero, zero_mul, add_zero]
    exact DiagEq.of_eq (hA ▸ hAm) hA

end FoamCat
