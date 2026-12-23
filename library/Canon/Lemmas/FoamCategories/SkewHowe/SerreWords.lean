/-
The quantum Serre relations between ladders of neighbouring nodes.
-/
import Canon.Lemmas.FoamCategories.SkewHowe.Words

/-!
# Quantum Serre relations of ladders

* `FoamCat.rungsDiagram_serre_left`: `x² y - [2] x y x + y x² = 0` for the rungs `x` at a node and
    `y`
  at its right neighbour, both to the left or both to the right.
* `FoamCat.rungsDiagram_serre_right`: the same with `y` at the left neighbour.
-/

universe u

open PresentedBicategory QuantumGroup Skein Skein.CKM Skein.PlanarWebSignature
  Skein.PlanarWebCategory

namespace FoamCat

variable {n : ℕ} {K : Type u} [CommRing K]

/-- A double rung out of range vanishes with the square of rungs. -/
theorem diagEq_squareE' (v : Kˣ) {a b : ℕ} (hb : b ≤ n) :
    DiagEq (relations n v) ((strand n a) ++ (strand n b)) ((strand n (a + 2)) ++ (strand n (b - 2)))
      (rungE K 1 a b * rungE K 1 (a + 1) (b - 1)) (qInt v 2 • rungE K 2 a b) := by
  by_cases h : a + 2 ≤ n ∧ 2 ≤ b
  · exact diagEq_squareE v h.1 h.2 hb
  · rw [rungE_eq_zero_of_lt (r := 2) (a := a) (b := b) (by omega),
      rungE_eq_zero_of_lt (n := n) (r := 1) (a := a + 1) (b := b - 1) (by omega), mul_zero,
          smul_zero]
    exact DiagEq.refl (zero_mem _)

/-- A double rung out of range vanishes with the square of rungs. -/
theorem diagEq_squareF' (v : Kˣ) {a b : ℕ} (ha : a ≤ n) :
    DiagEq (relations n v) ((strand n a) ++ (strand n b)) ((strand n (a - 2)) ++ (strand n (b + 2)))
      (rungF K 1 a b * rungF K 1 (a - 1) (b + 1)) (qInt v 2 • rungF K 2 a b) := by
  by_cases h : 2 ≤ a ∧ b + 2 ≤ n
  · exact diagEq_squareF v h.1 ha h.2
  · rw [rungF_eq_zero_of_lt (r := 2) (a := a) (b := b) (by omega),
      rungF_eq_zero_of_lt (n := n) (r := 1) (a := a - 1) (b := b + 1) (by omega), mul_zero,
          smul_zero]
    exact DiagEq.refl (zero_mem _)

/-- Two of the three products are twice the third in the quantum sense. -/
theorem diagEq_serre_combine (v : Kˣ) {x y : List (signature n).Colour}
    {D₁ D₂ D₃ A B : (signature n).Diagram K}
    (h₁ : DiagEq (relations n v) x y D₁ (qInt v 2 • A))
    (h₃ : DiagEq (relations n v) x y D₃ (qInt v 2 • B))
    (h₂ : DiagEq (relations n v) x y D₂ (A + B)) :
    DiagEq (relations n v) x y (D₁ + D₃ - qInt v 2 • D₂) 0 := by
  have h := (h₁.add h₃).sub (h₂.smul (qInt v 2))
  exact h.trans (DiagEq.of_eq h.mem_right (by rw [smul_add, sub_self]))

variable (v : Kˣ)

/-- The relation of `E_i` twice and `E_(i+1)` once on three strands. -/
theorem diagEq_serreE_left {a b c : ℕ} (hb : b ≤ n) :
    DiagEq (relations n v) ((strand n a) ++ ((strand n b) ++ (strand n c))) ((strand n (a + 2)) ++
        ((strand n (b - 1)) ++ (strand n (c - 1))))
      (whisk K (strand n a) [] (rungE K 1 b c) *
          (whisk K [] (strand n (c - 1)) (rungE K 1 a (b + 1)) * whisk K [] (strand n (c - 1))
              (rungE K 1 (a + 1) b)) +
        whisk K [] (strand n c) (rungE K 1 a b) *
          (whisk K [] (strand n c) (rungE K 1 (a + 1) (b - 1)) *
            whisk K (strand n (a + 1 + 1)) [] (rungE K 1 (b - 1 - 1) c)) -
        qInt v 2 • (whisk K [] (strand n c) (rungE K 1 a b) *
          (whisk K (strand n (a + 1)) [] (rungE K 1 (b - 1) c) *
            whisk K [] (strand n (c - 1)) (rungE K 1 (a + 1) (b - 1 + 1))))) 0 := by
  by_cases hm : a + 2 ≤ n ∧ 1 ≤ b ∧ 1 ≤ c
  · obtain ⟨ha, h1, hc⟩ := hm
    rw [show b - 1 + 1 = b by omega, show b - 1 - 1 = b - 2 by omega]
    refine diagEq_serre_combine v
      (A := whisk K (strand n a) [] (rungE K 1 b c) * whisk K [] (strand n (c - 1)) (rungE K 2 a (b
          + 1)))
      (B := whisk K [] (strand n c) (rungE K 2 a b) * whisk K (strand n (a + 2)) [] (rungE K 1 (b -
          2) c)) ?_ ?_ ?_
    · have hl : whisk K (strand n a) [] (rungE (n := n) K 1 b c) ∈
          webSpan K ((strand n a) ++ ((strand n b) ++ (strand n c))) ((strand n a) ++ ((strand n (b
              + 1)) ++ (strand n (c - 1)))) :=
        whisk_mem _ _ (rungE_mem_sub 1 b c) (by simp) (by simp)
      by_cases hb' : b + 1 ≤ n
      · have e := ((diagEq_squareE' v (K := K) (a := a) hb').whisk [] (strand n (c - 1))).cast
          (x' := (strand n a) ++ ((strand n (b + 1)) ++ (strand n (c - 1)))) (y' := (strand n (a +
              2)) ++ ((strand n (b - 1)) ++ (strand n (c - 1))))
          (by simp) (by simp [show b + 1 - 2 = b - 1 by omega])
        have e' := (DiagEq.refl (rel := relations n v) hl).mul e
        refine (DiagEq.of_eq e'.mem_left ?_).symm.trans (e'.trans (DiagEq.of_eq e'.mem_right ?_))
        · simp [map_mul]
        · simp [map_smul]
      · rw [rungE_eq_zero_of_lt (n := n) (r := 1) (a := b) (b := c) (by omega)]
        simp only [map_zero, zero_mul, smul_zero]
        exact DiagEq.refl (zero_mem _)
    · have hr : whisk K (strand n (a + 2)) [] (rungE (n := n) K 1 (b - 2) c) ∈
          webSpan K ((strand n (a + 2)) ++ ((strand n (b - 2)) ++ (strand n c)))
            ((strand n (a + 2)) ++ ((strand n (b - 2 + 1)) ++ (strand n (c - 1)))) :=
        whisk_mem _ _ (rungE_mem_sub 1 (b - 2) c) (by simp) (by simp)
      by_cases h2 : 2 ≤ b
      · have e := ((diagEq_squareE' v (K := K) (a := a) hb).whisk [] (strand n c)).cast
          (x' := (strand n a) ++ ((strand n b) ++ (strand n c))) (y' := (strand n (a + 2)) ++
              ((strand n (b - 2)) ++ (strand n c)))
          (by simp) (by simp)
        have e' := (e.mul (DiagEq.refl (rel := relations n v) hr)).cast rfl
          (y' := (strand n (a + 2)) ++ ((strand n (b - 1)) ++ (strand n (c - 1)))) (by simp [show b
              - 2 + 1 = b - 1 by omega])
        refine (DiagEq.of_eq e'.mem_left ?_).symm.trans (e'.trans (DiagEq.of_eq e'.mem_right ?_))
        · simp [map_mul, mul_assoc]
        · simp [map_smul]
      · rw [rungE_eq_zero_of_lt (n := n) (r := 1) (a := a + 1) (b := b - 1) (by omega),
          rungE_eq_zero_of_lt (r := 2) (a := a) (b := b) (by omega)]
        simp only [map_zero, zero_mul, mul_zero, smul_zero]
        exact DiagEq.refl (zero_mem _)
    · simpa [mul_assoc] using diagEq_serreE₁ v (K := K) ha h1 hb hc
  · refine DiagEq.of_eq ?_ ?_ |>.trans (DiagEq.refl (zero_mem _))
    all_goals
      by_cases hc : 1 ≤ c
      · by_cases h1 : 1 ≤ b
        · simp [rungE_eq_zero_of_lt (n := n) (r := 1) (a := a + 1) (b := b) (by omega),
            rungE_eq_zero_of_lt (n := n) (r := 1) (a := a + 1) (b := b - 1) (by omega),
            rungE_eq_zero_of_lt (n := n) (r := 1) (a := a + 1) (b := b - 1 + 1) (by omega)]
        · simp [rungE_eq_zero_of_lt (n := n) (r := 1) (a := a + 1) (b := b) (by omega),
            rungE_eq_zero_of_lt (n := n) (r := 1) (a := a) (b := b) (by omega)]
      · simp [rungE_eq_zero_of_lt (n := n) (r := 1) (a := b) (b := c) (by omega),
          rungE_eq_zero_of_lt (n := n) (r := 1) (a := b - 1) (b := c) (by omega),
          rungE_eq_zero_of_lt (n := n) (r := 1) (a := b - 1 - 1) (b := c) (by omega)]

/-- The relation of `E_(i+1)` twice and `E_i` once on three strands. -/
theorem diagEq_serreE_right {a b c : ℕ} (hn : 2 ≤ n) (hb : b ≤ n) (hc : c ≤ n) :
    DiagEq (relations n v) ((strand n a) ++ ((strand n b) ++ (strand n c))) ((strand n (a + 1)) ++
        ((strand n (b + 1)) ++ (strand n (c - 2))))
      (whisk K [] (strand n c) (rungE K 1 a b) *
          (whisk K (strand n (a + 1)) [] (rungE K 1 (b - 1) c) *
            whisk K (strand n (a + 1)) [] (rungE K 1 (b - 1 + 1) (c - 1))) +
        whisk K (strand n a) [] (rungE K 1 b c) *
          (whisk K (strand n a) [] (rungE K 1 (b + 1) (c - 1)) *
            whisk K [] (strand n (c - 1 - 1)) (rungE K 1 a (b + 1 + 1))) -
        qInt v 2 • (whisk K (strand n a) [] (rungE K 1 b c) *
          (whisk K [] (strand n (c - 1)) (rungE K 1 a (b + 1)) *
            whisk K (strand n (a + 1)) [] (rungE K 1 b (c - 1))))) 0 := by
  by_cases hm : a + 1 ≤ n ∧ b + 1 ≤ n ∧ 2 ≤ c
  · obtain ⟨ha, hb', h2⟩ := hm
    rw [show c - 1 - 1 = c - 2 by omega]
    refine diagEq_serre_combine v
      (A := whisk K [] (strand n c) (rungE K 1 a b) * whisk K (strand n (a + 1)) [] (rungE K 2 (b -
          1) c))
      (B := whisk K (strand n a) [] (rungE K 2 b c) * whisk K [] (strand n (c - 2)) (rungE K 1 a (b
          + 2))) ?_ ?_ ?_
    · by_cases h1 : 1 ≤ b
      · have hl : whisk K [] (strand n c) (rungE (n := n) K 1 a b) ∈
            webSpan K ((strand n a) ++ ((strand n b) ++ (strand n c))) ((strand n (a + 1)) ++
                ((strand n (b - 1)) ++ (strand n c))) :=
          whisk_mem _ _ (rungE_mem_sub 1 a b) (by simp) (by simp)
        have e := ((diagEq_squareE' v (K := K) (a := b - 1) hc).whisk (strand n (a + 1)) []).cast
          (x' := (strand n (a + 1)) ++ ((strand n (b - 1)) ++ (strand n c))) (y' := (strand n (a +
              1)) ++ ((strand n (b + 1)) ++ (strand n (c - 2))))
          (by simp) (by simp [show b - 1 + 2 = b + 1 by omega])
        have e' := (DiagEq.refl (rel := relations n v) hl).mul e
        refine (DiagEq.of_eq e'.mem_left ?_).symm.trans (e'.trans (DiagEq.of_eq e'.mem_right ?_))
        · simp [map_mul]
        · simp [map_smul]
      · rw [rungE_eq_zero_of_lt (n := n) (r := 1) (a := a) (b := b) (by omega)]
        simp only [map_zero, zero_mul, smul_zero]
        exact DiagEq.refl (zero_mem _)
    · have e := ((diagEq_squareE' v (K := K) (a := b) hc).whisk (strand n a) []).cast
        (x' := (strand n a) ++ ((strand n b) ++ (strand n c))) (y' := (strand n a) ++ ((strand n (b
            + 2)) ++ (strand n (c - 2))))
        (by simp) (by simp)
      have hr : whisk K [] (strand n (c - 2)) (rungE (n := n) K 1 a (b + 2)) ∈
          webSpan K ((strand n a) ++ ((strand n (b + 2)) ++ (strand n (c - 2)))) ((strand n (a +
              1)) ++ ((strand n (b + 1)) ++ (strand n (c - 2)))) :=
        whisk_mem _ _ (rungE_mem_sub 1 a (b + 2)) (by simp)
          (by simp [show b + 2 - 1 = b + 1 by omega])
      have e' := e.mul (DiagEq.refl (rel := relations n v) hr)
      refine (DiagEq.of_eq e'.mem_left ?_).symm.trans (e'.trans (DiagEq.of_eq e'.mem_right ?_))
      · simp [map_mul, mul_assoc]
      · simp [map_smul]
    · have e := diagEq_serreE₂ v (K := K) (a := a) hb' hn h2 hc
      refine (DiagEq.of_eq e.mem_left (mul_assoc _ _ _)).symm.trans (e.trans
        (DiagEq.of_eq e.mem_right (add_comm _ _)))
  · refine DiagEq.of_eq ?_ ?_ |>.trans (DiagEq.refl (zero_mem _))
    all_goals
      by_cases ha : a + 1 ≤ n
      · simp [rungE_eq_zero_of_lt (n := n) (r := 1) (a := b - 1 + 1) (b := c - 1) (by omega),
          rungE_eq_zero_of_lt (n := n) (r := 1) (a := b + 1) (b := c - 1) (by omega),
          rungE_eq_zero_of_lt (n := n) (r := 1) (a := b) (b := c - 1) (by omega)]
      · simp [rungE_eq_zero_of_lt (n := n) (r := 1) (a := a) (b := b) (by omega),
          rungE_eq_zero_of_lt (n := n) (r := 1) (a := a) (b := b + 1) (by omega),
          rungE_eq_zero_of_lt (n := n) (r := 1) (a := a) (b := b + 1 + 1) (by omega)]

/-- The relation of `F_i` twice and `F_(i+1)` once on three strands. -/
theorem diagEq_serreF_left {a b c : ℕ} (ha : a ≤ n) :
    DiagEq (relations n v) ((strand n a) ++ ((strand n b) ++ (strand n c))) ((strand n (a - 2)) ++
        ((strand n (b + 1)) ++ (strand n (c + 1))))
      (whisk K (strand n a) [] (rungF K 1 b c) *
          (whisk K [] (strand n (c + 1)) (rungF K 1 a (b - 1)) *
            whisk K [] (strand n (c + 1)) (rungF K 1 (a - 1) (b - 1 + 1))) +
        whisk K [] (strand n c) (rungF K 1 a b) *
          (whisk K [] (strand n c) (rungF K 1 (a - 1) (b + 1)) *
            whisk K (strand n (a - 1 - 1)) [] (rungF K 1 (b + 1 + 1) c)) -
        qInt v 2 • (whisk K [] (strand n c) (rungF K 1 a b) *
          (whisk K (strand n (a - 1)) [] (rungF K 1 (b + 1) c) *
            whisk K [] (strand n (c + 1)) (rungF K 1 (a - 1) b)))) 0 := by
  by_cases hm : 2 ≤ a ∧ b + 1 ≤ n
  · obtain ⟨h2, hb⟩ := hm
    rw [show a - 1 - 1 = a - 2 by omega]
    refine diagEq_serre_combine v
      (A := whisk K (strand n a) [] (rungF K 1 b c) * whisk K [] (strand n (c + 1)) (rungF K 2 a (b
          - 1)))
      (B := whisk K [] (strand n c) (rungF K 2 a b) * whisk K (strand n (a - 2)) [] (rungF K 1 (b +
          2) c)) ?_ ?_ ?_
    · by_cases h1 : 1 ≤ b
      · have hl : whisk K (strand n a) [] (rungF (n := n) K 1 b c) ∈
            webSpan K ((strand n a) ++ ((strand n b) ++ (strand n c))) ((strand n a) ++ ((strand n
                (b - 1)) ++ (strand n (c + 1)))) :=
          whisk_mem _ _ (rungF_mem_sub 1 b c) (by simp) (by simp)
        have e := ((diagEq_squareF' v (K := K) (b := b - 1) ha).whisk [] (strand n (c + 1))).cast
          (x' := (strand n a) ++ ((strand n (b - 1)) ++ (strand n (c + 1)))) (y' := (strand n (a -
              2)) ++ ((strand n (b + 1)) ++ (strand n (c + 1))))
          (by simp) (by simp [show b - 1 + 2 = b + 1 by omega])
        have e' := (DiagEq.refl (rel := relations n v) hl).mul e
        refine (DiagEq.of_eq e'.mem_left ?_).symm.trans (e'.trans (DiagEq.of_eq e'.mem_right ?_))
        · simp [map_mul]
        · simp [map_smul]
      · rw [rungF_eq_zero_of_lt (n := n) (r := 1) (a := b) (b := c) (by omega)]
        simp only [map_zero, zero_mul, smul_zero]
        exact DiagEq.refl (zero_mem _)
    · have e := ((diagEq_squareF' v (K := K) (b := b) ha).whisk [] (strand n c)).cast
        (x' := (strand n a) ++ ((strand n b) ++ (strand n c))) (y' := (strand n (a - 2)) ++
            ((strand n (b + 2)) ++ (strand n c)))
        (by simp) (by simp)
      have hr : whisk K (strand n (a - 2)) [] (rungF (n := n) K 1 (b + 2) c) ∈
          webSpan K ((strand n (a - 2)) ++ ((strand n (b + 2)) ++ (strand n c))) ((strand n (a -
              2)) ++ ((strand n (b + 1)) ++ (strand n (c + 1)))) :=
        whisk_mem _ _ (rungF_mem_sub 1 (b + 2) c) (by simp)
          (by simp [show b + 2 - 1 = b + 1 by omega])
      have e' := e.mul (DiagEq.refl (rel := relations n v) hr)
      refine (DiagEq.of_eq e'.mem_left ?_).symm.trans (e'.trans (DiagEq.of_eq e'.mem_right ?_))
      · simp [map_mul, mul_assoc]
      · simp [map_smul]
    · have e := diagEq_serreF₁ v (K := K) (c := c) h2 ha hb
      refine (DiagEq.of_eq e.mem_left (mul_assoc _ _ _)).symm.trans (e.trans
        (DiagEq.of_eq e.mem_right (add_comm _ _)))
  · refine DiagEq.of_eq ?_ ?_ |>.trans (DiagEq.refl (zero_mem _))
    all_goals
      simp [rungF_eq_zero_of_lt (n := n) (r := 1) (a := a - 1) (b := b - 1 + 1) (by omega),
        rungF_eq_zero_of_lt (n := n) (r := 1) (a := a - 1) (b := b + 1) (by omega),
        rungF_eq_zero_of_lt (n := n) (r := 1) (a := a - 1) (b := b) (by omega)]

/-- The relation of `F_(i+1)` twice and `F_i` once on three strands. -/
theorem diagEq_serreF_right {a b c : ℕ} (hb : b ≤ n) :
    DiagEq (relations n v) ((strand n a) ++ ((strand n b) ++ (strand n c))) ((strand n (a - 1)) ++
        ((strand n (b - 1)) ++ (strand n (c + 2))))
      (whisk K [] (strand n c) (rungF K 1 a b) *
          (whisk K (strand n (a - 1)) [] (rungF K 1 (b + 1) c) *
            whisk K (strand n (a - 1)) [] (rungF K 1 b (c + 1))) +
        whisk K (strand n a) [] (rungF K 1 b c) *
          (whisk K (strand n a) [] (rungF K 1 (b - 1) (c + 1)) *
            whisk K [] (strand n (c + 1 + 1)) (rungF K 1 a (b - 1 - 1))) -
        qInt v 2 • (whisk K (strand n a) [] (rungF K 1 b c) *
          (whisk K [] (strand n (c + 1)) (rungF K 1 a (b - 1)) *
            whisk K (strand n (a - 1)) [] (rungF K 1 (b - 1 + 1) (c + 1))))) 0 := by
  by_cases hm : 1 ≤ a ∧ 1 ≤ b ∧ c + 2 ≤ n
  · obtain ⟨ha, h1, hc⟩ := hm
    rw [show b - 1 + 1 = b by omega, show b - 1 - 1 = b - 2 by omega]
    refine diagEq_serre_combine v
      (A := whisk K [] (strand n c) (rungF K 1 a b) * whisk K (strand n (a - 1)) [] (rungF K 2 (b +
          1) c))
      (B := whisk K (strand n a) [] (rungF K 2 b c) * whisk K [] (strand n (c + 2)) (rungF K 1 a (b
          - 2))) ?_ ?_ ?_
    · by_cases hb' : b + 1 ≤ n
      · have hl : whisk K [] (strand n c) (rungF (n := n) K 1 a b) ∈
            webSpan K ((strand n a) ++ ((strand n b) ++ (strand n c))) ((strand n (a - 1)) ++
                ((strand n (b + 1)) ++ (strand n c))) :=
          whisk_mem _ _ (rungF_mem_sub 1 a b) (by simp) (by simp)
        have e := ((diagEq_squareF' v (K := K) (b := c) hb').whisk (strand n (a - 1)) []).cast
          (x' := (strand n (a - 1)) ++ ((strand n (b + 1)) ++ (strand n c))) (y' := (strand n (a -
              1)) ++ ((strand n (b - 1)) ++ (strand n (c + 2))))
          (by simp) (by simp [show b + 1 - 2 = b - 1 by omega])
        have e' := (DiagEq.refl (rel := relations n v) hl).mul e
        refine (DiagEq.of_eq e'.mem_left ?_).symm.trans (e'.trans (DiagEq.of_eq e'.mem_right ?_))
        · simp [map_mul]
        · simp [map_smul]
      · rw [rungF_eq_zero_of_lt (n := n) (r := 1) (a := a) (b := b) (by omega)]
        simp only [map_zero, zero_mul, smul_zero]
        exact DiagEq.refl (zero_mem _)
    · by_cases h2 : 2 ≤ b
      · have e := ((diagEq_squareF' v (K := K) (b := c) hb).whisk (strand n a) []).cast
          (x' := (strand n a) ++ ((strand n b) ++ (strand n c))) (y' := (strand n a) ++ ((strand n
              (b - 2)) ++ (strand n (c + 2))))
          (by simp) (by simp)
        have hr : whisk K [] (strand n (c + 2)) (rungF (n := n) K 1 a (b - 2)) ∈
            webSpan K ((strand n a) ++ ((strand n (b - 2)) ++ (strand n (c + 2)))) ((strand n (a -
                1)) ++ ((strand n (b - 1)) ++ (strand n (c + 2)))) :=
          whisk_mem _ _ (rungF_mem_sub 1 a (b - 2)) (by simp)
            (by simp [show b - 2 + 1 = b - 1 by omega])
        have e' := e.mul (DiagEq.refl (rel := relations n v) hr)
        refine (DiagEq.of_eq e'.mem_left ?_).symm.trans (e'.trans (DiagEq.of_eq e'.mem_right ?_))
        · simp [map_mul, mul_assoc]
        · simp [map_smul]
      · rw [rungF_eq_zero_of_lt (r := 2) (a := b) (b := c) (by omega),
          rungF_eq_zero_of_lt (n := n) (r := 1) (a := b - 1) (b := c + 1) (by omega)]
        simp only [map_zero, zero_mul, mul_zero, smul_zero]
        exact DiagEq.refl (zero_mem _)
    · simpa [mul_assoc] using diagEq_serreF₂ v (K := K) ha h1 hb hc
  · refine DiagEq.of_eq ?_ ?_ |>.trans (DiagEq.refl (zero_mem _))
    all_goals
      by_cases ha : 1 ≤ a
      · by_cases h1 : 1 ≤ b
        · simp [rungF_eq_zero_of_lt (n := n) (r := 1) (a := b) (b := c + 1) (by omega),
            rungF_eq_zero_of_lt (n := n) (r := 1) (a := b - 1) (b := c + 1) (by omega),
            rungF_eq_zero_of_lt (n := n) (r := 1) (a := b - 1 + 1) (b := c + 1) (by omega)]
        · simp [rungF_eq_zero_of_lt (n := n) (r := 1) (a := b) (b := c + 1) (by omega),
            rungF_eq_zero_of_lt (n := n) (r := 1) (a := b) (b := c) (by omega)]
      · simp [rungF_eq_zero_of_lt (n := n) (r := 1) (a := a) (b := b) (by omega),
          rungF_eq_zero_of_lt (n := n) (r := 1) (a := a) (b := b - 1) (by omega),
          rungF_eq_zero_of_lt (n := n) (r := 1) (a := a) (b := b - 1 - 1) (by omega)]

/-- The Serre relation of a node and its right neighbour. -/
theorem rungsDiagram_serre_left (P R : List ℕ) {a b c : ℕ} (ha : a ≤ n) (hb : b ≤ n) (e : ℤˣ) :
    DiagEq (relations n v) (labelWord n (P ++ a :: b :: c :: R))
      (labelWord n (P ++ (if e = 1 then a + 2 else a - 2) :: (if e = 1 then b - 1 else b + 1) ::
        (if e = 1 then c - 1 else c + 1) :: R))
      (rungsDiagram n K [(e, P.length + 1), (e, P.length), (e, P.length)] (P ++ a :: b :: c :: R) +
        rungsDiagram n K [(e, P.length), (e, P.length), (e, P.length + 1)] (P ++ a :: b :: c :: R) -
        qInt v 2 •
          rungsDiagram n K [(e, P.length), (e, P.length + 1), (e, P.length)]
            (P ++ a :: b :: c :: R)) 0 := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · have e₀ := diagEq_whisk_labels v P R (x := [a, b, c]) (y := [a + 2, b - 1, c - 1])
      (by simpa [labelWord_cons, labelWord_nil] using diagEq_serreE_left v (K := K) (a := a) (c :=
          c) hb)
    simpa [rungsDiagram, rungAt_cut_left, rungAt_cut_succ, shiftAt_cut, shiftAt_cut_succ, map_mul,
      map_add, map_sub, map_smul] using e₀
  · have e₀ := diagEq_whisk_labels v P R (x := [a, b, c]) (y := [a - 2, b + 1, c + 1])
      (by simpa [labelWord_cons, labelWord_nil] using diagEq_serreF_left v (K := K) (b := b) (c :=
          c) ha)
    simpa [rungsDiagram, rungAt_cut_left, rungAt_cut_succ, shiftAt_cut, shiftAt_cut_succ, map_mul,
      map_add, map_sub, map_smul] using e₀

/-- The Serre relation of a node and its left neighbour. -/
theorem rungsDiagram_serre_right (P R : List ℕ) {a b c : ℕ} (hn : 2 ≤ n) (hb : b ≤ n) (hc : c ≤ n)
    (e : ℤˣ) :
    DiagEq (relations n v) (labelWord n (P ++ a :: b :: c :: R))
      (labelWord n (P ++ (if e = 1 then a + 1 else a - 1) :: (if e = 1 then b + 1 else b - 1) ::
        (if e = 1 then c - 2 else c + 2) :: R))
      (rungsDiagram n K [(e, P.length), (e, P.length + 1), (e, P.length + 1)]
          (P ++ a :: b :: c :: R) +
        rungsDiagram n K [(e, P.length + 1), (e, P.length + 1), (e, P.length)]
          (P ++ a :: b :: c :: R) -
        qInt v 2 •
          rungsDiagram n K [(e, P.length + 1), (e, P.length), (e, P.length + 1)]
            (P ++ a :: b :: c :: R)) 0 := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · have e₀ := diagEq_whisk_labels v P R (x := [a, b, c]) (y := [a + 1, b + 1, c - 2])
      (by simpa [labelWord_cons, labelWord_nil] using
        diagEq_serreE_right v (K := K) (a := a) hn hb hc)
    simpa [rungsDiagram, rungAt_cut_left, rungAt_cut_succ, shiftAt_cut, shiftAt_cut_succ, map_mul,
      map_add, map_sub, map_smul] using e₀
  · have e₀ := diagEq_whisk_labels v P R (x := [a, b, c]) (y := [a - 1, b - 1, c + 2])
      (by simpa [labelWord_cons, labelWord_nil] using
        diagEq_serreF_right v (K := K) (a := a) (c := c) hb)
    simpa [rungsDiagram, rungAt_cut_left, rungAt_cut_succ, shiftAt_cut, shiftAt_cut_succ, map_mul,
      map_add, map_sub, map_smul] using e₀

end FoamCat
