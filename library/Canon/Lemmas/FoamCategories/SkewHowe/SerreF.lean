/-
The quantum Serre relations of rungs to the right on three strands.
-/
import Canon.Lemmas.FoamCategories.SkewHowe.SerreE

/-!
# Rungs to the right on three strands

* `FoamCat.diagEq_serreF₁`: `F_i F_j F_i = F_j F_i^(2) + F_i^(2) F_j` for `j = i + 1`.
* `FoamCat.diagEq_serreF₂`: `F_j F_i F_j = F_j^(2) F_i + F_i F_j^(2)` for `j = i + 1`.
-/

universe u

open PresentedBicategory QuantumGroup Skein Skein.CKM Skein.PlanarWebSignature
  Skein.PlanarWebCategory

namespace FoamCat

variable {n : ℕ} {K : Type u} [CommRing K]

variable (v : Kˣ)

/-- `F_i F_j F_i = F_j F_i^(2) + F_i^(2) F_j` on three strands, `j` right of `i`. -/
theorem diagEq_serreF₁ {a b c : ℕ} (ha : 2 ≤ a) (ha' : a ≤ n) (hb : b + 1 ≤ n) :
    DiagEq (relations n v) ((strand n a) ++ ((strand n b) ++ (strand n c))) ((strand n (a - 2)) ++
        ((strand n (b + 1)) ++ (strand n (c + 1))))
      (whisk K [] (strand n c) (rungF K 1 a b) * whisk K (strand n (a - 1)) [] (rungF K 1 (b + 1)
          c) *
        whisk K [] (strand n (c + 1)) (rungF K 1 (a - 1) b))
      (whisk K [] (strand n c) (rungF K 2 a b) * whisk K (strand n (a - 2)) [] (rungF K 1 (b + 2)
          c) +
        whisk K (strand n a) [] (rungF K 1 b c) * whisk K [] (strand n (c + 1)) (rungF K 2 a (b -
            1))) := by
  have σa : splitWeb (n := n) K (a - 2) 1 ∈ webSpan K (strand n (a - 1)) ((strand n (a - 2)) ++
      (strand n 1)) :=
    split_mem_of_eq (by omega)
  have σ0 : splitWeb (n := n) K (a - 2) 2 ∈ webSpan K (strand n a) ((strand n (a - 2)) ++ (strand n
      2)) :=
    split_mem_of_eq (by omega)
  have μb : mergeWeb (n := n) K 1 b ∈ webSpan K ((strand n 1) ++ (strand n b)) (strand n (b + 1)) :=
    merge_mem_of_eq (by omega)
  have μc : mergeWeb (n := n) K 1 c ∈ webSpan K ((strand n 1) ++ (strand n c)) (strand n (c + 1)) :=
    merge_mem_of_eq (by omega)
  have μm : mergeWeb (n := n) K 1 b * splitWeb K b 1 ∈
      webSpan K ((strand n 1) ++ (strand n b)) ((strand n b) ++ (strand n 1)) :=
    mul_mem_cells μb (split_mem_of_eq rfl)
  have e₁ := (diagEq_slide (rel := relations n v) [] (strand n b) [] σa μc).symm
  have eb := (diagEq_slide (rel := relations n v) [] [] (strand n c) σa μm).symm
  have ec := (diagEq_slide (rel := relations n v) (strand n (a - 2)) [] [] μb μc).symm
  have ea := (splitAssoc_diagEq v (K := K) (a := a - 2) (b := 1) (c := 1)
    (show a - 2 + 1 + 1 ≤ n by omega)).whisk [] ((strand n b) ++ (strand n c))
  rw [show a - 2 + 1 + 1 = a by omega, show a - 2 + 1 = a - 1 by omega,
    show 1 + 1 = 2 from rfl] at ea
  have ed := (diagEq_squeezeF₁ v (K := K) hb (show 2 ≤ n by omega)).whisk (strand n (a - 2))
      (strand n c)
  simp only [List.append_assoc, List.nil_append, List.append_nil, map_mul, map_add, whisk_whisk]
    at e₁ eb ec ea ed
  have hS : whisk K [] ((strand n b) ++ (strand n c)) (splitWeb (n := n) K (a - 1) 1) ∈
      webSpan K ((strand n a) ++ ((strand n b) ++ (strand n c))) ((strand n (a - 1)) ++ ((strand n
          1) ++ ((strand n b) ++ (strand n c)))) :=
    whisk_mem _ _ (split_mem_of_eq (show a - 1 + 1 = a by omega)) (by simp) (by simp)
  have hmid : whisk K (strand n (a - 1)) (strand n c) (mergeWeb (n := n) K 1 b * splitWeb K b 1) ∈
      webSpan K ((strand n (a - 1)) ++ ((strand n 1) ++ ((strand n b) ++ (strand n c))))
        ((strand n (a - 1)) ++ ((strand n b) ++ ((strand n 1) ++ (strand n c)))) :=
    whisk_mem _ _ μm (by simp) (by simp)
  have hM : whisk K (strand n (a - 2)) (strand n (c + 1)) (mergeWeb (n := n) K 1 b) ∈
      webSpan K ((strand n (a - 2)) ++ ((strand n 1) ++ ((strand n b) ++ (strand n (c + 1)))))
        ((strand n (a - 2)) ++ ((strand n (b + 1)) ++ (strand n (c + 1)))) :=
    whisk_mem _ _ μb (by simp) (by simp)
  have h₁ := ((DiagEq.refl (rel := relations n v) (mul_mem_cells hS hmid)).mul e₁).mul
    (DiagEq.refl (rel := relations n v) hM)
  have h₂ := ((DiagEq.refl (rel := relations n v) hS).mul eb).mul ec
  have hmid' : whisk K ((strand n (a - 2)) ++ (strand n 1)) (strand n c) (mergeWeb (n := n) K 1 b *
      splitWeb K b 1) ∈
      webSpan K ((strand n (a - 2)) ++ ((strand n 1) ++ ((strand n 1) ++ ((strand n b) ++ (strand n
          c)))))
        ((strand n (a - 2)) ++ ((strand n 1) ++ ((strand n b) ++ ((strand n 1) ++ (strand n c)))))
            :=
    whisk_mem _ _ μm (by simp) (by simp)
  simp only [map_mul] at hmid'
  have h₃ := ea.mul (DiagEq.refl (rel := relations n v) (mul_mem_cells hmid' ec.mem_right))
  have hS0 : whisk K [] ((strand n b) ++ (strand n c)) (splitWeb (n := n) K (a - 2) 2) ∈
      webSpan K ((strand n a) ++ ((strand n b) ++ (strand n c))) ((strand n (a - 2)) ++ ((strand n
          2) ++ ((strand n b) ++ (strand n c)))) :=
    whisk_mem _ _ σ0 (by simp) (by simp)
  have hMc : whisk K ((strand n (a - 2)) ++ (strand n (b + 1))) [] (mergeWeb (n := n) K 1 c) ∈
      webSpan K ((strand n (a - 2)) ++ ((strand n (b + 1)) ++ ((strand n 1) ++ (strand n c))))
        ((strand n (a - 2)) ++ ((strand n (b + 1)) ++ (strand n (c + 1)))) :=
    whisk_mem _ _ μc (by simp) (by simp)
  have h₄ := ((DiagEq.refl (rel := relations n v) hS0).mul ed).mul
    (DiagEq.refl (rel := relations n v) hMc)
  refine (DiagEq.of_eq h₁.mem_left ?_).symm.trans (h₁.trans ?_)
  · simp only [rungF_eq (show 1 ≤ a by omega), rungF_eq (show 1 ≤ b + 1 by omega),
      rungF_eq (show 1 ≤ a - 1 by omega), show b + 1 - 1 = b from rfl,
      show a - 1 - 1 = a - 2 by omega, map_mul, whisk_whisk, List.nil_append, List.append_nil,
      mul_assoc]
  refine (DiagEq.of_eq h₂.mem_left ?_).symm.trans (h₂.trans ?_)
  · simp only [map_mul, mul_assoc]
  refine (DiagEq.of_eq h₃.mem_left ?_).symm.trans (h₃.trans ?_)
  · simp only [mul_assoc]
  refine (DiagEq.of_eq h₄.mem_left ?_).symm.trans (h₄.trans ?_)
  · simp only [mul_assoc]
  rw [mul_add, add_mul]
  have hA : whisk K [] ((strand n b) ++ (strand n c)) (splitWeb (n := n) K (a - 2) 2) *
        (whisk K (strand n (a - 2)) (strand n c) (mergeWeb K 2 b) * whisk K (strand n (a - 2))
            (strand n c) (splitWeb K (b + 1) 1)) *
        whisk K ((strand n (a - 2)) ++ (strand n (b + 1))) [] (mergeWeb K 1 c) =
      whisk K [] (strand n c) (rungF K 2 a b) * whisk K (strand n (a - 2)) [] (rungF K 1 (b + 2) c)
          := by
    simp only [rungF_eq ha, rungF_eq (show 1 ≤ b + 2 by omega),
      show b + 2 - 1 = b + 1 by omega, map_mul, whisk_whisk, List.nil_append, List.append_nil,
      mul_assoc]
  have hAm : whisk K [] (strand n c) (rungF (n := n) K 2 a b) * whisk K (strand n (a - 2)) []
      (rungF K 1 (b + 2) c) ∈
      webSpan K ((strand n a) ++ ((strand n b) ++ (strand n c))) ((strand n (a - 2)) ++ ((strand n
          (b + 1)) ++ (strand n (c + 1)))) :=
    mul_mem_cells (y := (strand n (a - 2)) ++ ((strand n (b + 2)) ++ (strand n c)))
      (whisk_mem _ _ (rungF_mem_sub 2 a b) (by simp) (by simp))
      (whisk_mem _ _ (rungF_mem_sub 1 (b + 2) c) (by simp)
        (by simp [show b + 2 - 1 = b + 1 by omega]))
  by_cases h1 : 1 ≤ b
  · have σ1 : splitWeb (n := n) K (b - 1) 1 ∈ webSpan K (strand n b) ((strand n (b - 1)) ++ (strand
        n 1)) :=
      split_mem_of_eq (by omega)
    have μ2 : mergeWeb (n := n) K 2 (b - 1) ∈ webSpan K ((strand n 2) ++ (strand n (b - 1)))
        (strand n (b + 1)) :=
      merge_mem_of_eq (by omega)
    have f₁ := (diagEq_slide (rel := relations n v) [] (strand n (b - 1)) [] σ0 μc).symm
    have f₂ := (diagEq_slide (rel := relations n v) [] [] (strand n c) σ0 σ1).symm
    have f₃ := (diagEq_slide (rel := relations n v) (strand n (a - 2)) [] [] μ2 μc).symm
    simp only [List.append_assoc, List.nil_append, List.append_nil] at f₁ f₂ f₃
    have hS' : whisk K (strand n a) (strand n c) (splitWeb (n := n) K (b - 1) 1) ∈
        webSpan K ((strand n a) ++ ((strand n b) ++ (strand n c))) ((strand n a) ++ ((strand n (b -
            1)) ++ ((strand n 1) ++ (strand n c)))) :=
      whisk_mem _ _ σ1 (by simp) (by simp)
    have hM' : whisk K (strand n (a - 2)) (strand n (c + 1)) (mergeWeb (n := n) K 2 (b - 1)) ∈
        webSpan K ((strand n (a - 2)) ++ ((strand n 2) ++ ((strand n (b - 1)) ++ (strand n (c +
            1)))))
          ((strand n (a - 2)) ++ ((strand n (b + 1)) ++ (strand n (c + 1)))) :=
      whisk_mem _ _ μ2 (by simp) (by simp)
    have g₁ := ((DiagEq.refl (rel := relations n v) hS').mul f₁).mul
      (DiagEq.refl (rel := relations n v) hM')
    have g₂ := f₂.mul f₃
    refine (DiagEq.of_eq ?_ hA).add (((DiagEq.of_eq g₁.mem_left ?_).symm.trans (g₁.trans
      ((DiagEq.of_eq g₂.mem_left ?_).symm.trans (g₂.trans (DiagEq.of_eq g₂.mem_right ?_))))).symm)
    · rw [hA]
      exact hAm
    · simp only [rungF_eq h1, rungF_eq ha, map_mul, whisk_whisk, List.nil_append, List.append_nil,
        mul_assoc]
    · simp only [mul_assoc]
    · simp only [if_pos h1, map_mul, whisk_whisk, List.nil_append, List.append_nil, mul_assoc]
  · rw [if_neg h1, rungF_eq_zero_of_lt (show b < 1 ∨ n < c + 1 by omega)]
    simp only [map_zero, mul_zero, zero_mul, add_zero]
    exact DiagEq.of_eq (hA ▸ hAm) hA

/-- `F_j F_i F_j = F_j^(2) F_i + F_i F_j^(2)` on three strands, `j` right of `i`. -/
theorem diagEq_serreF₂ {a b c : ℕ} (ha : 1 ≤ a) (h1 : 1 ≤ b) (hb : b ≤ n) (hc : c + 2 ≤ n) :
    DiagEq (relations n v) ((strand n a) ++ ((strand n b) ++ (strand n c))) ((strand n (a - 1)) ++
        ((strand n (b - 1)) ++ (strand n (c + 2))))
      (whisk K (strand n a) [] (rungF K 1 b c) * whisk K [] (strand n (c + 1)) (rungF K 1 a (b -
          1)) *
        whisk K (strand n (a - 1)) [] (rungF K 1 b (c + 1)))
      (whisk K [] (strand n c) (rungF K 1 a b) * whisk K (strand n (a - 1)) [] (rungF K 2 (b + 1)
          c) +
        whisk K (strand n a) [] (rungF K 2 b c) * whisk K [] (strand n (c + 2)) (rungF K 1 a (b -
            2))) := by
  have σa : splitWeb (n := n) K (a - 1) 1 ∈ webSpan K (strand n a) ((strand n (a - 1)) ++ (strand n
      1)) :=
    split_mem_of_eq (by omega)
  have σb : splitWeb (n := n) K (b - 1) 1 ∈ webSpan K (strand n b) ((strand n (b - 1)) ++ (strand n
      1)) :=
    split_mem_of_eq (by omega)
  have μc : mergeWeb (n := n) K 1 c ∈ webSpan K ((strand n 1) ++ (strand n c)) (strand n (c + 1)) :=
    merge_mem_of_eq (by omega)
  have μm : mergeWeb (n := n) K 1 (b - 1) * splitWeb K (b - 1) 1 ∈
      webSpan K ((strand n 1) ++ (strand n (b - 1))) ((strand n (b - 1)) ++ (strand n 1)) :=
    mul_mem_cells (merge_mem_of_eq (show 1 + (b - 1) = b by omega)) σb
  have e₁ := (diagEq_slide (rel := relations n v) [] (strand n (b - 1)) [] σa μc).symm
  have ea := (diagEq_slide (rel := relations n v) [] [] (strand n c) σa σb).symm
  have eb := (diagEq_slide (rel := relations n v) (strand n (a - 1)) [] [] μm μc).symm
  have ec := ((mergeAssoc_diagEq v (K := K) (a := 1) (b := 1) (c := c) (show 1 + 1 + c ≤ n by omega)
    ).whisk ((strand n (a - 1)) ++ (strand n (b - 1))) []).symm
  rw [show 1 + 1 = 2 from rfl, show 1 + c = c + 1 by omega, show 2 + c = c + 2 by omega] at ec
  have ed := (diagEq_squeezeF₂ v (K := K) h1 hb (show 2 ≤ n by omega)).whisk (strand n (a - 1))
      (strand n c)
  simp only [List.append_assoc, List.nil_append, List.append_nil, map_mul, map_add, whisk_whisk]
    at e₁ ea eb ec ed
  have hS : whisk K (strand n a) (strand n c) (splitWeb (n := n) K (b - 1) 1) ∈
      webSpan K ((strand n a) ++ ((strand n b) ++ (strand n c))) ((strand n a) ++ ((strand n (b -
          1)) ++ ((strand n 1) ++ (strand n c)))) :=
    whisk_mem _ _ σb (by simp) (by simp)
  have hmid : whisk K (strand n (a - 1)) (strand n (c + 1)) (mergeWeb (n := n) K 1 (b - 1) *
      splitWeb K (b - 1) 1) ∈
      webSpan K ((strand n (a - 1)) ++ ((strand n 1) ++ ((strand n (b - 1)) ++ (strand n (c + 1)))))
        ((strand n (a - 1)) ++ ((strand n (b - 1)) ++ ((strand n 1) ++ (strand n (c + 1))))) :=
    whisk_mem _ _ μm (by simp) (by simp)
  have hM : whisk K ((strand n (a - 1)) ++ (strand n (b - 1))) [] (mergeWeb (n := n) K 1 (c + 1)) ∈
      webSpan K ((strand n (a - 1)) ++ ((strand n (b - 1)) ++ ((strand n 1) ++ (strand n (c + 1)))))
        ((strand n (a - 1)) ++ ((strand n (b - 1)) ++ (strand n (c + 2)))) :=
    whisk_mem _ _ (merge_mem_of_eq (show 1 + (c + 1) = c + 2 by omega)) (by simp) (by simp)
  have h₁ := ((DiagEq.refl (rel := relations n v) hS).mul e₁).mul
    ((DiagEq.refl (rel := relations n v) hmid).mul (DiagEq.refl (rel := relations n v) hM))
  have h₂ := (ea.mul eb).mul (DiagEq.refl (rel := relations n v) hM)
  have hmid' : whisk K (strand n (a - 1)) ((strand n 1) ++ (strand n c))
      (mergeWeb (n := n) K 1 (b - 1) * splitWeb K (b - 1) 1) ∈
      webSpan K ((strand n (a - 1)) ++ ((strand n 1) ++ ((strand n (b - 1)) ++ ((strand n 1) ++
          (strand n c)))))
        ((strand n (a - 1)) ++ ((strand n (b - 1)) ++ ((strand n 1) ++ ((strand n 1) ++ (strand n
            c))))) :=
    whisk_mem _ _ μm (by simp) (by simp)
  have h₃ := (DiagEq.refl (rel := relations n v) (mul_mem_cells ea.mem_right hmid')).mul ec
  have hS2 : whisk K [] ((strand n b) ++ (strand n c)) (splitWeb (n := n) K (a - 1) 1) ∈
      webSpan K ((strand n a) ++ ((strand n b) ++ (strand n c))) ((strand n (a - 1)) ++ ((strand n
          1) ++ ((strand n b) ++ (strand n c)))) :=
    whisk_mem _ _ σa (by simp) (by simp)
  have hMc2 : whisk K ((strand n (a - 1)) ++ (strand n (b - 1))) [] (mergeWeb (n := n) K 2 c) ∈
      webSpan K ((strand n (a - 1)) ++ ((strand n (b - 1)) ++ ((strand n 2) ++ (strand n c))))
        ((strand n (a - 1)) ++ ((strand n (b - 1)) ++ (strand n (c + 2)))) :=
    whisk_mem _ _ (merge_mem_of_eq (show 2 + c = c + 2 by omega)) (by simp) (by simp)
  have h₄ := ((DiagEq.refl (rel := relations n v) hS2).mul ed).mul
    (DiagEq.refl (rel := relations n v) hMc2)
  refine (DiagEq.of_eq h₁.mem_left ?_).symm.trans (h₁.trans ?_)
  · simp only [rungF_eq ha, rungF_eq h1, map_mul, whisk_whisk, List.nil_append, List.append_nil,
      mul_assoc]
  refine (DiagEq.of_eq h₂.mem_left ?_).symm.trans (h₂.trans ?_)
  · simp only [map_mul, mul_assoc]
  refine (DiagEq.of_eq h₃.mem_left ?_).symm.trans (h₃.trans ?_)
  · simp only [map_mul, mul_assoc]
  refine (DiagEq.of_eq h₄.mem_left ?_).symm.trans (h₄.trans ?_)
  · simp only [map_mul, mul_assoc]
  rw [mul_add, add_mul]
  have hA : whisk K [] ((strand n b) ++ (strand n c)) (splitWeb (n := n) K (a - 1) 1) *
        (whisk K (strand n (a - 1)) (strand n c) (mergeWeb K 1 b) * whisk K (strand n (a - 1))
            (strand n c) (splitWeb K (b - 1) 2)) *
        whisk K ((strand n (a - 1)) ++ (strand n (b - 1))) [] (mergeWeb K 2 c) =
      whisk K [] (strand n c) (rungF K 1 a b) * whisk K (strand n (a - 1)) [] (rungF K 2 (b + 1) c)
          := by
    simp only [rungF_eq ha, rungF_eq (show 2 ≤ b + 1 by omega),
      show b + 1 - 2 = b - 1 by omega, map_mul, whisk_whisk, List.nil_append, List.append_nil,
      mul_assoc]
  have hAm : whisk K [] (strand n c) (rungF (n := n) K 1 a b) * whisk K (strand n (a - 1)) []
      (rungF K 2 (b + 1) c) ∈
      webSpan K ((strand n a) ++ ((strand n b) ++ (strand n c))) ((strand n (a - 1)) ++ ((strand n
          (b - 1)) ++ (strand n (c + 2)))) :=
    mul_mem_cells (y := (strand n (a - 1)) ++ ((strand n (b + 1)) ++ (strand n c)))
      (whisk_mem _ _ (rungF_mem_sub 1 a b) (by simp) (by simp))
      (whisk_mem _ _ (rungF_mem_sub 2 (b + 1) c) (by simp)
        (by simp [show b + 1 - 2 = b - 1 by omega]))
  by_cases h2 : 2 ≤ b
  · have σ2 : splitWeb (n := n) K (b - 2) 2 ∈ webSpan K (strand n b) ((strand n (b - 2)) ++ (strand
        n 2)) :=
      split_mem_of_eq (by omega)
    have μ2 : mergeWeb (n := n) K 1 (b - 2) ∈ webSpan K ((strand n 1) ++ (strand n (b - 2)))
        (strand n (b - 1)) :=
      merge_mem_of_eq (by omega)
    have μc2 : mergeWeb (n := n) K 2 c ∈ webSpan K ((strand n 2) ++ (strand n c)) (strand n (c +
        2)) :=
      merge_mem_of_eq (by omega)
    have f₁ := (diagEq_slide (rel := relations n v) [] (strand n (b - 2)) [] σa μc2).symm
    have f₂ := (diagEq_slide (rel := relations n v) [] [] (strand n c) σa σ2).symm
    have f₃ := (diagEq_slide (rel := relations n v) (strand n (a - 1)) [] [] μ2 μc2).symm
    simp only [List.append_assoc, List.nil_append, List.append_nil] at f₁ f₂ f₃
    have hS' : whisk K (strand n a) (strand n c) (splitWeb (n := n) K (b - 2) 2) ∈
        webSpan K ((strand n a) ++ ((strand n b) ++ (strand n c))) ((strand n a) ++ ((strand n (b -
            2)) ++ ((strand n 2) ++ (strand n c)))) :=
      whisk_mem _ _ σ2 (by simp) (by simp)
    have hM' : whisk K (strand n (a - 1)) (strand n (c + 2)) (mergeWeb (n := n) K 1 (b - 2)) ∈
        webSpan K ((strand n (a - 1)) ++ ((strand n 1) ++ ((strand n (b - 2)) ++ (strand n (c +
            2)))))
          ((strand n (a - 1)) ++ ((strand n (b - 1)) ++ (strand n (c + 2)))) :=
      whisk_mem _ _ μ2 (by simp) (by simp)
    have g₁ := ((DiagEq.refl (rel := relations n v) hS').mul f₁).mul
      (DiagEq.refl (rel := relations n v) hM')
    have g₂ := f₂.mul f₃
    refine (DiagEq.of_eq ?_ hA).add (((DiagEq.of_eq g₁.mem_left ?_).symm.trans (g₁.trans
      ((DiagEq.of_eq g₂.mem_left ?_).symm.trans (g₂.trans (DiagEq.of_eq g₂.mem_right ?_))))).symm)
    · rw [hA]
      exact hAm
    · simp only [rungF_eq h2, rungF_eq ha, map_mul, whisk_whisk, List.nil_append, List.append_nil,
        mul_assoc]
    · simp only [mul_assoc]
    · simp only [if_pos h2, map_mul, whisk_whisk, List.nil_append, List.append_nil, mul_assoc]
  · rw [if_neg h2, rungF_eq_zero_of_lt (show b < 2 ∨ n < c + 2 by omega)]
    simp only [map_zero, zero_mul, mul_zero, add_zero]
    exact DiagEq.of_eq (hA ▸ hAm) hA

end FoamCat
