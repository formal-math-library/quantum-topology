/-
Squares of rungs and the commutation of adjacent rungs in opposite directions.
-/
import Canon.Lemmas.FoamCategories.SkewHowe.SerreF

/-!
# Squares and mixed products of rungs

* `FoamCat.diagEq_squareE`, `FoamCat.diagEq_squareF`: `E² = [2] E^(2)`, `F² = [2] F^(2)`.
* `FoamCat.diagEq_commuteEF`, `FoamCat.diagEq_commuteFE`: `E_i F_j = F_j E_i` and
  `E_j F_i = F_i E_j` for `j = i + 1`.
-/

universe u

open PresentedBicategory QuantumGroup Skein Skein.CKM Skein.PlanarWebSignature
  Skein.PlanarWebCategory

namespace FoamCat

variable {n : ℕ} {K : Type u} [CommRing K]

variable (v : Kˣ)

/-- The Gaussian binomial coefficient two over one. -/
theorem qBinomial_two_one : qBinomial v (1 + 1) 1 = qInt v 2 := by
  rw [Skein.CKM.qBinomial_succ_self]
  rfl

/-- Two rungs to the left are the quantum two times the double rung. -/
theorem diagEq_squareE {a b : ℕ} (ha : a + 2 ≤ n) (h2 : 2 ≤ b) (hb : b ≤ n) :
    DiagEq (relations n v) ((strand n a) ++ (strand n b)) ((strand n (a + 2)) ++ (strand n (b - 2)))
      (rungE K 1 a b * rungE K 1 (a + 1) (b - 1)) (qInt v 2 • rungE K 2 a b) := by
  have μa : mergeWeb (n := n) K a 1 ∈ webSpan K ((strand n a) ++ (strand n 1)) (strand n (a + 1))
      := mergeWeb_mem a 1
  have σ' : splitWeb (n := n) K 1 (b - 2) ∈ webSpan K (strand n (b - 1)) ((strand n 1) ++ (strand n
      (b - 2))) :=
    split_mem_of_eq (by omega)
  have e₁ := diagEq_slide (rel := relations n v) [] [] [] μa σ'
  have ea := ((splitAssoc_diagEq v (K := K) (a := 1) (b := 1) (c := b - 2)
    (show 1 + 1 + (b - 2) ≤ n by omega)).whisk (strand n a) []).symm
  rw [show 1 + 1 + (b - 2) = b by omega, show 1 + (b - 2) = b - 1 by omega] at ea
  have ec := (mergeAssoc_diagEq v (K := K) (a := a) (b := 1) (c := 1) ha).whisk [] (strand n (b -
      2))
  rw [show a + 1 + 1 = a + 2 from rfl] at ec
  have ed := (bigon_diagEq v (K := K) (a := 1) (b := 1) (show 1 + 1 ≤ n by omega)).whisk
    (strand n a) (strand n (b - 2))
  rw [qBinomial_two_one] at ed
  simp only [List.append_assoc, List.nil_append, List.append_nil, map_mul, map_smul, map_one,
    whisk_whisk] at e₁ ea ec ed
  have hS : whisk K (strand n a) [] (splitWeb (n := n) K 1 (b - 1)) ∈
      webSpan K ((strand n a) ++ (strand n b)) ((strand n a) ++ ((strand n 1) ++ (strand n (b -
          1)))) :=
    whisk_mem _ _ (split_mem_of_eq (show 1 + (b - 1) = b by omega)) (by simp) (by simp)
  have hM : whisk K [] (strand n (b - 2)) (mergeWeb (n := n) K (a + 1) 1) ∈
      webSpan K ((strand n (a + 1)) ++ ((strand n 1) ++ (strand n (b - 2)))) ((strand n (a + 2)) ++
          (strand n (b - 2))) :=
    whisk_mem _ _ (mergeWeb_mem (a + 1) 1) (by simp) (by simp)
  have hS0 : whisk K (strand n a) [] (splitWeb (n := n) K 2 (b - 2)) ∈
      webSpan K ((strand n a) ++ (strand n b)) ((strand n a) ++ ((strand n (1 + 1)) ++ (strand n (b
          - 2)))) :=
    whisk_mem _ _ (split_mem_of_eq (show 2 + (b - 2) = b by omega)) (by simp) (by simp)
  have hM0 : whisk K [] (strand n (b - 2)) (mergeWeb (n := n) K a 2) ∈
      webSpan K ((strand n a) ++ ((strand n (1 + 1)) ++ (strand n (b - 2)))) ((strand n (a + 2)) ++
          (strand n (b - 2))) :=
    whisk_mem _ _ (mergeWeb_mem a 2) (by simp) (by simp)
  have h₁ := ((DiagEq.refl (rel := relations n v) hS).mul e₁).mul
    (DiagEq.refl (rel := relations n v) hM)
  have h₂ := ea.mul ec
  have h₃ := ((DiagEq.refl (rel := relations n v) hS0).mul ed).mul
    (DiagEq.refl (rel := relations n v) hM0)
  refine (DiagEq.of_eq h₁.mem_left ?_).symm.trans (h₁.trans ?_)
  · simp only [rungE_eq (show 1 ≤ b by omega), rungE_eq (show 1 ≤ b - 1 by omega),
      show b - 1 - 1 = b - 2 by omega, mul_assoc]
  refine (DiagEq.of_eq h₂.mem_left ?_).symm.trans (h₂.trans ?_)
  · simp only [mul_assoc]
  refine (DiagEq.of_eq h₃.mem_left ?_).symm.trans (h₃.trans (DiagEq.of_eq h₃.mem_right ?_))
  · simp only [mul_assoc]
  · simp only [rungE_eq h2, mul_smul_comm, smul_mul_assoc, mul_one]

/-- Two rungs to the right are the quantum two times the double rung. -/
theorem diagEq_squareF {a b : ℕ} (h2 : 2 ≤ a) (ha : a ≤ n) (hb : b + 2 ≤ n) :
    DiagEq (relations n v) ((strand n a) ++ (strand n b)) ((strand n (a - 2)) ++ (strand n (b + 2)))
      (rungF K 1 a b * rungF K 1 (a - 1) (b + 1)) (qInt v 2 • rungF K 2 a b) := by
  have e := baseRelation.squareRemoval (v := v) a b 1 1 ha h2 hb
  rw [qBinomial_two_one] at e
  exact baseRelation_diagEq v e
    (mul_mem_cells (y := (strand n (a - 1)) ++ (strand n (b + 1))) (rungF_mem (by omega) rfl)
      (rungF_mem (by omega) rfl))
    (Submodule.smul_mem _ _ (rungF_mem (by omega) rfl))

/-- `E_i F_j = F_j E_i`, `j` right of `i`. -/
theorem diagEq_commuteEF {a b c : ℕ} (h2 : 2 ≤ b) (hb : b ≤ n) :
    DiagEq (relations n v) ((strand n a) ++ ((strand n b) ++ (strand n c))) ((strand n (a + 1)) ++
        ((strand n (b - 2)) ++ (strand n (c + 1))))
      (whisk K (strand n a) [] (rungF K 1 b c) * whisk K [] (strand n (c + 1)) (rungE K 1 a (b -
          1)))
      (whisk K [] (strand n c) (rungE K 1 a b) * whisk K (strand n (a + 1)) [] (rungF K 1 (b - 1)
          c)) := by
  have μa : mergeWeb (n := n) K a 1 ∈ webSpan K ((strand n a) ++ (strand n 1)) (strand n (a + 1))
      := mergeWeb_mem a 1
  have μc : mergeWeb (n := n) K 1 c ∈ webSpan K ((strand n 1) ++ (strand n c)) (strand n (c + 1)) :=
    merge_mem_of_eq (by omega)
  have σl : splitWeb (n := n) K 1 (b - 2) ∈ webSpan K (strand n (b - 1)) ((strand n 1) ++ (strand n
      (b - 2))) :=
    split_mem_of_eq (by omega)
  have σr : splitWeb (n := n) K (b - 2) 1 ∈ webSpan K (strand n (b - 1)) ((strand n (b - 2)) ++
      (strand n 1)) :=
    split_mem_of_eq (by omega)
  have e₁ := (diagEq_slide (rel := relations n v) (strand n a) [] [] σl μc).symm
  have e₂ := diagEq_slide (rel := relations n v) [] [] (strand n c) μa σr
  have e₃ := diagEq_slide (rel := relations n v) [] (strand n (b - 2)) [] μa μc
  have ea := (splitAssoc_diagEq v (K := K) (a := 1) (b := b - 2) (c := 1)
    (show 1 + (b - 2) + 1 ≤ n by omega)).whisk (strand n a) (strand n c)
  rw [show 1 + (b - 2) + 1 = b by omega, show 1 + (b - 2) = b - 1 by omega,
    show b - 2 + 1 = b - 1 by omega] at ea
  simp only [List.append_assoc, List.nil_append, List.append_nil, map_mul, whisk_whisk]
    at e₁ e₂ e₃ ea
  have hS : whisk K (strand n a) (strand n c) (splitWeb (n := n) K (b - 1) 1) ∈
      webSpan K ((strand n a) ++ ((strand n b) ++ (strand n c))) ((strand n a) ++ ((strand n (b -
          1)) ++ ((strand n 1) ++ (strand n c)))) :=
    whisk_mem _ _ (split_mem_of_eq (show b - 1 + 1 = b by omega)) (by simp) (by simp)
  have hM : whisk K [] ((strand n (b - 2)) ++ (strand n (c + 1))) (mergeWeb (n := n) K a 1) ∈
      webSpan K ((strand n a) ++ ((strand n 1) ++ ((strand n (b - 2)) ++ (strand n (c + 1)))))
        ((strand n (a + 1)) ++ ((strand n (b - 2)) ++ (strand n (c + 1)))) :=
    whisk_mem _ _ μa (by simp) (by simp)
  have hT : whisk K (strand n a) (strand n c) (splitWeb (n := n) K 1 (b - 1)) ∈
      webSpan K ((strand n a) ++ ((strand n b) ++ (strand n c))) ((strand n a) ++ ((strand n 1) ++
          ((strand n (b - 1)) ++ (strand n c)))) :=
    whisk_mem _ _ (split_mem_of_eq (show 1 + (b - 1) = b by omega)) (by simp) (by simp)
  have hN : whisk K ((strand n (a + 1)) ++ (strand n (b - 2))) [] (mergeWeb (n := n) K 1 c) ∈
      webSpan K ((strand n (a + 1)) ++ ((strand n (b - 2)) ++ ((strand n 1) ++ (strand n c))))
        ((strand n (a + 1)) ++ ((strand n (b - 2)) ++ (strand n (c + 1)))) :=
    whisk_mem _ _ μc (by simp) (by simp)
  have h₁ := ((DiagEq.refl (rel := relations n v) hS).mul e₁).mul
    (DiagEq.refl (rel := relations n v) hM)
  have h₂ := ea.mul e₃.symm
  have h₃ := ((DiagEq.refl (rel := relations n v) hT).mul e₂.symm).mul
    (DiagEq.refl (rel := relations n v) hN)
  refine (DiagEq.of_eq h₁.mem_left ?_).symm.trans (h₁.trans ?_)
  · simp only [rungF_eq (show 1 ≤ b by omega), rungE_eq (show 1 ≤ b - 1 by omega),
      show b - 1 - 1 = b - 2 by omega, map_mul, whisk_whisk, List.nil_append, List.append_nil,
      mul_assoc]
  refine (DiagEq.of_eq h₂.mem_left ?_).symm.trans (h₂.trans ?_)
  · simp only [mul_assoc]
  refine (DiagEq.of_eq h₃.mem_left ?_).symm.trans (h₃.trans (DiagEq.of_eq h₃.mem_right ?_))
  · simp only [mul_assoc]
  · simp only [rungE_eq (show 1 ≤ b by omega), rungF_eq (show 1 ≤ b - 1 by omega),
      show b - 1 - 1 = b - 2 by omega, map_mul, whisk_whisk, List.nil_append, List.append_nil,
      mul_assoc]

/-- `E_j F_i = F_i E_j`, `j` right of `i`. -/
theorem diagEq_commuteFE {a b c : ℕ} (ha : 1 ≤ a) (hb : b + 2 ≤ n) (hc : 1 ≤ c) :
    DiagEq (relations n v) ((strand n a) ++ ((strand n b) ++ (strand n c))) ((strand n (a - 1)) ++
        ((strand n (b + 2)) ++ (strand n (c - 1))))
      (whisk K [] (strand n c) (rungF K 1 a b) * whisk K (strand n (a - 1)) [] (rungE K 1 (b + 1)
          c))
      (whisk K (strand n a) [] (rungE K 1 b c) * whisk K [] (strand n (c - 1)) (rungF K 1 a (b +
          1))) := by
  have σa : splitWeb (n := n) K (a - 1) 1 ∈ webSpan K (strand n a) ((strand n (a - 1)) ++ (strand n
      1)) :=
    split_mem_of_eq (by omega)
  have σc : splitWeb (n := n) K 1 (c - 1) ∈ webSpan K (strand n c) ((strand n 1) ++ (strand n (c -
      1))) :=
    split_mem_of_eq (by omega)
  have μl : mergeWeb (n := n) K 1 b ∈ webSpan K ((strand n 1) ++ (strand n b)) (strand n (b + 1)) :=
    merge_mem_of_eq (by omega)
  have μr : mergeWeb (n := n) K b 1 ∈ webSpan K ((strand n b) ++ (strand n 1)) (strand n (b + 1))
      := mergeWeb_mem b 1
  have e₁ := diagEq_slide (rel := relations n v) (strand n (a - 1)) [] [] μl σc
  have e₂ := diagEq_slide (rel := relations n v) [] (strand n b) [] σa σc
  have e₃ := diagEq_slide (rel := relations n v) [] [] (strand n (c - 1)) σa μr
  have ec := (mergeAssoc_diagEq v (K := K) (a := 1) (b := b) (c := 1)
    (show 1 + b + 1 ≤ n by omega)).whisk (strand n (a - 1)) (strand n (c - 1))
  rw [show 1 + b + 1 = b + 2 by omega, show 1 + b = b + 1 by omega] at ec
  simp only [List.append_assoc, List.nil_append, List.append_nil, map_mul, whisk_whisk]
    at e₁ e₂ e₃ ec
  have hS : whisk K [] ((strand n b) ++ (strand n c)) (splitWeb (n := n) K (a - 1) 1) ∈
      webSpan K ((strand n a) ++ ((strand n b) ++ (strand n c))) ((strand n (a - 1)) ++ ((strand n
          1) ++ ((strand n b) ++ (strand n c)))) :=
    whisk_mem _ _ σa (by simp) (by simp)
  have hN : whisk K (strand n (a - 1)) (strand n (c - 1)) (mergeWeb (n := n) K (b + 1) 1) ∈
      webSpan K ((strand n (a - 1)) ++ ((strand n (b + 1)) ++ ((strand n 1) ++ (strand n (c - 1)))))
        ((strand n (a - 1)) ++ ((strand n (b + 2)) ++ (strand n (c - 1)))) :=
    whisk_mem _ _ (mergeWeb_mem (b + 1) 1) (by simp) (by simp)
  have hT : whisk K ((strand n a) ++ (strand n b)) [] (splitWeb (n := n) K 1 (c - 1)) ∈
      webSpan K ((strand n a) ++ ((strand n b) ++ (strand n c))) ((strand n a) ++ ((strand n b) ++
          ((strand n 1) ++ (strand n (c - 1))))) :=
    whisk_mem _ _ σc (by simp) (by simp)
  have hQ : whisk K (strand n (a - 1)) (strand n (c - 1)) (mergeWeb (n := n) K 1 (b + 1)) ∈
      webSpan K ((strand n (a - 1)) ++ ((strand n 1) ++ ((strand n (b + 1)) ++ (strand n (c - 1)))))
        ((strand n (a - 1)) ++ ((strand n (b + 2)) ++ (strand n (c - 1)))) :=
    whisk_mem _ _ (merge_mem_of_eq (show 1 + (b + 1) = b + 2 by omega)) (by simp) (by simp)
  have h₁ := ((DiagEq.refl (rel := relations n v) hS).mul e₁).mul
    (DiagEq.refl (rel := relations n v) hN)
  have h₂ := e₂.mul ec
  have h₃ := ((DiagEq.refl (rel := relations n v) hT).mul e₃).mul
    (DiagEq.refl (rel := relations n v) hQ)
  refine (DiagEq.of_eq h₁.mem_left ?_).symm.trans (h₁.trans ?_)
  · simp only [rungF_eq ha, rungE_eq hc, map_mul, whisk_whisk, List.nil_append, List.append_nil,
      mul_assoc]
  refine (DiagEq.of_eq h₂.mem_left ?_).symm.trans (h₂.trans ?_)
  · simp only [mul_assoc]
  refine (DiagEq.of_eq h₃.mem_left ?_).symm.trans (h₃.trans (DiagEq.of_eq h₃.mem_right ?_))
  · simp only [mul_assoc]
  · simp only [rungE_eq hc, rungF_eq ha, map_mul, whisk_whisk, List.nil_append, List.append_nil,
      mul_assoc]

end FoamCat
