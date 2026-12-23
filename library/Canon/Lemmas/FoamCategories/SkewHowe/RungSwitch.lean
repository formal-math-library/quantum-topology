/-
Rungs of the spider of SL_n: sliding, thin square switches and bigons.
-/
import Canon.Lemmas.WebCategory.CKM.Rungs

/-!
# Rungs on two strands

* `FoamCat.diagEq_slide`: two separated pieces exchange their heights inside a larger word.
* `FoamCat.diagEq_switch`: the square switch between webs.
* `FoamCat.diagEq_switch_one`: `E F = F E + [a - b]` on two strands.
* `FoamCat.diagEq_squeezeE₁` and its three companions: the middle parts of the products of three
  rungs in the quantum Serre relations.
-/

universe u

open PresentedBicategory QuantumGroup Skein Skein.CKM Skein.PlanarWebSignature
  Skein.PlanarWebCategory

namespace FoamCat

variable {n : ℕ} {K : Type u} [CommRing K]

section Slide

variable {S : PlanarWebSignature} {rel : S.Relations K}

/-- Two separated combinations of diagrams exchange their heights between any strands. -/
theorem diagEq_slide {x y p q : List S.Colour} {m m' : S.Diagram K} (u v w : List S.Colour)
    (hm : m ∈ webSpan K x y) (hm' : m' ∈ webSpan K p q) :
    DiagEq rel (u ++ (x ++ (v ++ (p ++ w)))) (u ++ (y ++ (v ++ (q ++ w))))
      (whisk K u (v ++ (p ++ w)) m * whisk K (u ++ (y ++ v)) w m')
      (whisk K (u ++ (x ++ v)) w m' * whisk K u (v ++ (q ++ w)) m) := by
  have hv : whisk K v [] m' ∈ webSpan K (v ++ p) (v ++ q) := whisk_left_mem_cells v hm'
  have e := ((diagEq_exchange (rel := rel) hv hm).whisk u w).cast
    (x' := u ++ (x ++ (v ++ (p ++ w)))) (y' := u ++ (y ++ (v ++ (q ++ w))))
    (by simp only [List.append_assoc]) (by simp only [List.append_assoc])
  simpa only [map_mul, whisk_whisk, List.nil_append, List.append_nil, List.append_assoc] using e

end Slide

/-- A rung to the left that has enough to take is a split followed by a merge. -/
theorem rungE_eq {r a b : ℕ} (h : r ≤ b) : rungE (n := n) K r a b =
    whisk K (strand n a) [] (splitWeb K r (b - r)) * whisk K [] (strand n (b - r)) (mergeWeb K a r)
        := by
  unfold rungE
  split_ifs with hc
  · rw [mergeWeb_of_lt (by omega), map_zero, mul_zero]
  · rfl

/-- A rung to the right that has enough to take is a split followed by a merge. -/
theorem rungF_eq {r a b : ℕ} (h : r ≤ a) : rungF (n := n) K r a b =
    whisk K [] (strand n b) (splitWeb K (a - r) r) * whisk K (strand n (a - r)) [] (mergeWeb K r b)
        := by
  unfold rungF
  split_ifs with hc
  · rw [mergeWeb_of_lt (by omega), map_zero, mul_zero]
  · rfl

/-- A rung to the left with nothing to take is zero. -/
theorem rungE_eq_zero_of_lt {r a b : ℕ} (h : b < r ∨ n < a + r) :
    rungE (n := n) K r a b = 0 :=
  if_pos h

/-- A rung to the right with nothing to take is zero. -/
theorem rungF_eq_zero_of_lt {r a b : ℕ} (h : a < r ∨ n < b + r) :
    rungF (n := n) K r a b = 0 :=
  if_pos h

/-- The boundary words of a rung to the left, whatever it takes. -/
theorem rungE_mem_sub (r a b : ℕ) :
    rungE (n := n) K r a b ∈ webSpan K ((strand n a) ++ (strand n b)) ((strand n (a + r)) ++
        (strand n (b - r))) := by
  by_cases h : r ≤ b
  · exact rungE_mem rfl (by omega)
  · rw [rungE_eq_zero_of_lt (by omega)]
    exact zero_mem _

/-- The boundary words of a rung to the right, whatever it takes. -/
theorem rungF_mem_sub (r a b : ℕ) :
    rungF (n := n) K r a b ∈ webSpan K ((strand n a) ++ (strand n b)) ((strand n (a - r)) ++
        (strand n (b + r))) := by
  by_cases h : r ≤ a
  · exact rungF_mem (by omega) rfl
  · rw [rungF_eq_zero_of_lt (by omega)]
    exact zero_mem _

variable (v : Kˣ)

/-- The square switch as an equality of webs. -/
theorem diagEq_switch {a b r t a' b' : ℕ} (ha : a ≤ n) (hb : b ≤ n) (ha' : a' ≤ n) (hb' : b' ≤ n)
    (h₁ : a' + t = a + r) (h₂ : b' + r = b + t) :
    DiagEq (relations n v) ((strand n a) ++ (strand n b)) ((strand n a') ++ (strand n b'))
      (rungF K t a b * rungE K r (a - t) (b + t))
      (∑ i ∈ Finset.range (min r t + 1), qBinomialInt v ((a : ℤ) - b + r - t) i •
        (rungE K (r - i) a b * rungF K (t - i) (a + (r - i)) (b - (r - i)))) := by
  refine baseRelation_diagEq v (.squareSwitch a b r t a' b' ha hb ha' hb' h₁ h₂) ?_ ?_
  · by_cases ht : t ≤ a
    · by_cases hr : r ≤ b + t
      · exact mul_mem_cells (rungF_mem_sub t a b) (rungE_mem (by omega) (by omega))
      · omega
    · rw [rungF_eq_zero_of_lt (by omega), zero_mul]
      exact zero_mem _
  · refine sum_mem fun i hi => Submodule.smul_mem _ _ ?_
    rw [Finset.mem_range] at hi
    by_cases hr : r - i ≤ b
    · by_cases ht : t - i ≤ a + (r - i)
      · exact mul_mem_cells (rungE_mem_sub (r - i) a b) (rungF_mem (by omega) (by omega))
      · rw [rungF_eq_zero_of_lt (by omega), mul_zero]
        exact zero_mem _
    · rw [rungE_eq_zero_of_lt (by omega), zero_mul]
      exact zero_mem _

/-- The coefficient of a thin square switch is a quantum integer. -/
theorem qBinomialInt_one_eq_qInt (m : ℤ) : qBinomialInt v m 1 = qInt v m := by
  rw [qBinomialInt]
  split_ifs with h
  · rw [qBinomial_one_right, Int.toNat_of_nonneg h]
  · rw [qBinomial_one_right, show ((((-m).toNat + 1 - 1 : ℕ)) : ℤ) = -m by omega, qInt_neg]
    ring

/-- A rung of no label is the straight strands. -/
theorem rungE_zero' {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) : rungE (n := n) K 0 a b = 1 := by
  simp [rungE_eq (Nat.zero_le b), splitWeb_zero_left hb, mergeWeb_zero_right ha]

/-- A rung of no label is the straight strands. -/
theorem rungF_zero' {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) : rungF (n := n) K 0 a b = 1 := by
  simp [rungF_eq (Nat.zero_le a), splitWeb_zero_right ha, mergeWeb_zero_left hb]

/-- On two strands `E F` differs from `F E` by a quantum integer. -/
theorem diagEq_switch_one {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    DiagEq (relations n v) ((strand n a) ++ (strand n b)) ((strand n a) ++ (strand n b))
      (rungF K 1 a b * rungE K 1 (a - 1) (b + 1))
      (rungE K 1 a b * rungF K 1 (a + 1) (b - 1) + qInt v ((a : ℤ) - b) • 1) := by
  refine (diagEq_switch v ha hb ha hb rfl rfl).trans (DiagEq.of_eq
    (diagEq_switch v ha hb ha hb rfl rfl).mem_right ?_)
  rw [show min 1 1 + 1 = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_one,
    Skein.CKM.qBinomialInt_zero, qBinomialInt_one_eq_qInt, one_smul, Nat.sub_self, Nat.sub_zero,
    rungE_zero' ha hb, rungF_zero' (by omega) (by omega), one_mul,
    show (a : ℤ) - b + (1 : ℕ) - (1 : ℕ) = (a : ℤ) - b by omega]

/-- A switch with two terms: the coefficient of the second one. -/
theorem sum_range_min_one {M : Type*} [AddCommMonoid M] {t : ℕ} (h : 1 ≤ t) (f : ℕ → M) :
    ∑ i ∈ Finset.range (min 1 t + 1), f i = f 0 + f 1 := by
  rw [min_eq_left h, Finset.sum_range_succ, Finset.sum_range_one]

/-- The middle of `E_i E_j E_i`, `j` right of `i`. -/
theorem diagEq_squeezeE₁ {b : ℕ} (h1 : 1 ≤ b) (hb : b ≤ n) (hn : 2 ≤ n) :
    DiagEq (relations n v) ((strand n b) ++ (strand n 1)) ((strand n 2) ++ (strand n (b - 1)))
      (whisk K [] (strand n 1) (splitWeb K 1 (b - 1)) *
          whisk K (strand n 1) [] (mergeWeb K (b - 1) 1 * splitWeb K 1 (b - 1)) *
        whisk K [] (strand n (b - 1)) (mergeWeb K 1 1))
      (mergeWeb K b 1 * splitWeb K 2 (b - 1) +
        if 2 ≤ b then whisk K [] (strand n 1) (splitWeb K 2 (b - 2)) *
          whisk K (strand n 2) [] (mergeWeb K (b - 2) 1) else 0) := by
  have e := diagEq_switch v (K := K) (a := b) (b := 1) (r := 1) (t := b - 1) (a' := 2)
    (b' := b - 1) hb (by omega) hn (by omega) (by omega) (by omega)
  rw [show b - (b - 1) = 1 by omega, show 1 + (b - 1) = b by omega] at e
  have el : rungF (n := n) K (b - 1) b 1 * rungE K 1 1 b =
      whisk K [] (strand n 1) (splitWeb K 1 (b - 1)) *
          whisk K (strand n 1) [] (mergeWeb K (b - 1) 1 * splitWeb K 1 (b - 1)) *
        whisk K [] (strand n (b - 1)) (mergeWeb K 1 1) := by
    rw [rungF_eq (show b - 1 ≤ b by omega), rungE_eq h1, show b - (b - 1) = 1 by omega, map_mul]
    simp only [mul_assoc]
  have e0 : rungE (n := n) K 1 b 1 * rungF K (b - 1) (b + 1) 0 =
      mergeWeb K b 1 * splitWeb K 2 (b - 1) := by
    rw [rungE_eq le_rfl, rungF_eq (show b - 1 ≤ b + 1 by omega),
      show b + 1 - (b - 1) = 2 by omega]
    simp [splitWeb_zero_right (show 1 ≤ n by omega), mergeWeb_zero_right (show b - 1 ≤ n by omega),
      strand_zero, whisk_nil]
  refine ((DiagEq.of_eq e.mem_left el).symm.trans e).trans (DiagEq.of_eq e.mem_right ?_)
  by_cases h2 : 2 ≤ b
  · rw [if_pos h2, sum_range_min_one (show 1 ≤ b - 1 by omega),
      show (b : ℤ) - (1 : ℕ) + (1 : ℕ) - (b - 1 : ℕ) = (1 : ℕ) by omega,
      Skein.CKM.qBinomialInt_zero, qBinomialInt_one_eq_qInt, Nat.cast_one, qInt_one, one_smul,
      one_smul]
    simp only [Nat.sub_self, Nat.sub_zero, Nat.add_zero]
    rw [e0, rungE_zero' hb (show 1 ≤ n by omega), one_mul, rungF_eq (show b - 1 - 1 ≤ b by omega),
      show b - 1 - 1 = b - 2 by omega, show b - (b - 2) = 2 by omega]
  · obtain rfl : b = 1 := by omega
    simp [Skein.CKM.qBinomialInt_zero, rungF_zero' hn (Nat.zero_le n), rungE_eq,
      splitWeb_zero_right (show 1 ≤ n by omega), splitWeb_zero_right hn, strand_zero, whisk_nil]

/-- The middle of `E_j E_i E_j`, `j` right of `i`. -/
theorem diagEq_squeezeE₂ {b : ℕ} (hb : b + 1 ≤ n) (hn : 2 ≤ n) :
    DiagEq (relations n v) ((strand n b) ++ (strand n 2)) ((strand n 1) ++ (strand n (b + 1)))
      (whisk K (strand n b) [] (splitWeb K 1 1) * whisk K [] (strand n 1) (mergeWeb K b 1 *
          splitWeb K 1 b) *
        whisk K (strand n 1) [] (mergeWeb K b 1))
      (mergeWeb K b 2 * splitWeb K 1 (b + 1) +
        if 1 ≤ b then whisk K [] (strand n 2) (splitWeb K 1 (b - 1)) *
          whisk K (strand n 1) [] (mergeWeb K (b - 1) 2) else 0) := by
  have e := diagEq_switch v (K := K) (a := b) (b := 2) (r := 1) (t := b) (a' := 1) (b' := b + 1)
    (by omega) hn (by omega) hb (by omega) (by omega)
  have el : rungF (n := n) K b b 2 * rungE K 1 (b - b) (2 + b) =
      mergeWeb K b 2 * splitWeb K 1 (b + 1) := by
    rw [rungF_eq le_rfl, rungE_eq (show 1 ≤ 2 + b by omega), show 2 + b - 1 = b + 1 by omega,
      Nat.sub_self]
    simp [splitWeb_zero_left (show b ≤ n by omega), mergeWeb_zero_left (show 1 ≤ n by omega),
      strand_zero, whisk_nil]
  have e0 : rungE (n := n) K 1 b 2 * rungF K b (b + 1) (2 - 1) =
      whisk K (strand n b) [] (splitWeb K 1 1) * whisk K [] (strand n 1) (mergeWeb K b 1 * splitWeb
          K 1 b) *
        whisk K (strand n 1) [] (mergeWeb K b 1) := by
    rw [rungE_eq (show 1 ≤ 2 by omega), rungF_eq (show b ≤ b + 1 by omega),
      show 2 - 1 = 1 from rfl, show b + 1 - b = 1 by omega, map_mul]
    simp only [mul_assoc]
  rw [el] at e
  by_cases h1 : 1 ≤ b
  · rw [sum_range_min_one h1, show (b : ℤ) - (2 : ℕ) + (1 : ℕ) - b = -1 by omega,
      Skein.CKM.qBinomialInt_zero, Skein.CKM.qBinomialInt_neg_one_one, one_smul, neg_one_smul,
      ] at e
    simp only [Nat.sub_zero, Nat.sub_self, Nat.add_zero] at e
    rw [e0, rungE_zero' (show b ≤ n by omega) hn, one_mul,
      rungF_eq (show b - 1 ≤ b by omega), show b - (b - 1) = 1 by omega, ← sub_eq_add_neg] at e
    have hC : whisk K [] (strand n 2) (splitWeb K 1 (b - 1)) * whisk K (strand n 1) [] (mergeWeb K
        (b - 1) 2) ∈
        webSpan K ((strand n b) ++ (strand n 2)) ((strand n 1) ++ (strand n (b + 1))) := by
      have := rungF_mem (K := K) (n := n) (s := b - 1) (a := b) (b := 2) (a' := 1) (b' := b + 1)
        (by omega) (by omega)
      rwa [rungF_eq (show b - 1 ≤ b by omega), show b - (b - 1) = 1 by omega] at this
    have e' := (e.add (DiagEq.refl (rel := relations n v) hC)).symm
    rw [sub_add_cancel] at e'
    rwa [if_pos h1]
  · obtain rfl : b = 0 := by omega
    rw [show min 1 0 + 1 = 1 from rfl, Finset.sum_range_one, Skein.CKM.qBinomialInt_zero,
      one_smul, Nat.sub_zero, Nat.sub_zero, e0] at e
    rw [if_neg h1, add_zero]
    exact e.symm

/-- The middle of `F_i F_j F_i`, `j` right of `i`. -/
theorem diagEq_squeezeF₁ {b : ℕ} (hb : b + 1 ≤ n) (hn : 2 ≤ n) :
    DiagEq (relations n v) ((strand n 2) ++ (strand n b)) ((strand n (b + 1)) ++ (strand n 1))
      (whisk K [] (strand n b) (splitWeb K 1 1) * whisk K (strand n 1) [] (mergeWeb K 1 b *
          splitWeb K b 1) *
        whisk K [] (strand n 1) (mergeWeb K 1 b))
      (mergeWeb K 2 b * splitWeb K (b + 1) 1 +
        if 1 ≤ b then whisk K (strand n 2) [] (splitWeb K (b - 1) 1) *
          whisk K [] (strand n 1) (mergeWeb K 2 (b - 1)) else 0) := by
  have e := diagEq_switch v (K := K) (a := 2) (b := b) (r := b) (t := 1) (a' := b + 1) (b' := 1)
    hn (by omega) hb (by omega) (by omega) (by omega)
  have el : rungF (n := n) K 1 2 b * rungE K b (2 - 1) (b + 1) =
      whisk K [] (strand n b) (splitWeb K 1 1) * whisk K (strand n 1) [] (mergeWeb K 1 b * splitWeb
          K b 1) *
        whisk K [] (strand n 1) (mergeWeb K 1 b) := by
    rw [rungF_eq (show 1 ≤ 2 by omega), rungE_eq (show b ≤ b + 1 by omega),
      show 2 - 1 = 1 from rfl, show b + 1 - b = 1 by omega, map_mul]
    simp only [mul_assoc]
  have e0 : rungE (n := n) K b 2 b * rungF K 1 (2 + b) 0 =
      mergeWeb K 2 b * splitWeb K (b + 1) 1 := by
    rw [rungE_eq le_rfl, rungF_eq (show 1 ≤ 2 + b by omega), show 2 + b - 1 = b + 1 by omega,
      Nat.sub_self]
    simp [splitWeb_zero_right (show b ≤ n by omega), mergeWeb_zero_right (show 1 ≤ n by omega),
      strand_zero, whisk_nil]
  rw [el] at e
  refine e.trans (DiagEq.of_eq e.mem_right ?_)
  by_cases h1 : 1 ≤ b
  · rw [if_pos h1, min_comm, sum_range_min_one h1,
      show ((2 : ℕ) : ℤ) - b + b - (1 : ℕ) = (1 : ℕ) by omega,
      Skein.CKM.qBinomialInt_zero, qBinomialInt_one_eq_qInt, Nat.cast_one, qInt_one, one_smul,
      one_smul]
    simp only [Nat.sub_zero, Nat.sub_self]
    rw [e0, rungF_zero' (show 2 + (b - 1) ≤ n by omega) (show b - (b - 1) ≤ n by omega), mul_one,
      rungE_eq (show b - 1 ≤ b by omega), show b - (b - 1) = 1 by omega]
  · obtain rfl : b = 0 := by omega
    simp only [Nat.zero_min, zero_add, Finset.sum_range_one, Skein.CKM.qBinomialInt_zero,
      one_smul, Nat.sub_zero, e0, if_neg h1, add_zero]

/-- The middle of `F_j F_i F_j`, `j` right of `i`. -/
theorem diagEq_squeezeF₂ {b : ℕ} (h1 : 1 ≤ b) (hb : b ≤ n) (hn : 2 ≤ n) :
    DiagEq (relations n v) ((strand n 1) ++ (strand n b)) ((strand n (b - 1)) ++ (strand n 2))
      (whisk K (strand n 1) [] (splitWeb K (b - 1) 1) *
          whisk K [] (strand n 1) (mergeWeb K 1 (b - 1) * splitWeb K (b - 1) 1) *
        whisk K (strand n (b - 1)) [] (mergeWeb K 1 1))
      (mergeWeb K 1 b * splitWeb K (b - 1) 2 +
        if 2 ≤ b then whisk K (strand n 1) [] (splitWeb K (b - 2) 2) *
          whisk K [] (strand n 2) (mergeWeb K 1 (b - 2)) else 0) := by
  have e := diagEq_switch v (K := K) (a := 1) (b := b) (r := b - 1) (t := 1) (a' := b - 1)
    (b' := 2) (by omega) hb (by omega) hn (by omega) (by omega)
  have el : rungF (n := n) K 1 1 b * rungE K (b - 1) (1 - 1) (b + 1) =
      mergeWeb K 1 b * splitWeb K (b - 1) 2 := by
    rw [rungF_eq le_rfl, rungE_eq (show b - 1 ≤ b + 1 by omega), Nat.sub_self,
      show b + 1 - (b - 1) = 2 by omega]
    simp [splitWeb_zero_left (show 1 ≤ n by omega), mergeWeb_zero_left (show b - 1 ≤ n by omega),
      strand_zero, whisk_nil]
  have e0 : rungE (n := n) K (b - 1) 1 b * rungF K 1 (1 + (b - 1)) (b - (b - 1)) =
      whisk K (strand n 1) [] (splitWeb K (b - 1) 1) *
          whisk K [] (strand n 1) (mergeWeb K 1 (b - 1) * splitWeb K (b - 1) 1) *
        whisk K (strand n (b - 1)) [] (mergeWeb K 1 1) := by
    rw [rungE_eq (show b - 1 ≤ b by omega), show b - (b - 1) = 1 by omega,
      rungF_eq (show 1 ≤ 1 + (b - 1) by omega), show 1 + (b - 1) - 1 = b - 1 by omega, map_mul]
    simp only [mul_assoc]
  rw [el] at e
  by_cases h2 : 2 ≤ b
  · rw [min_comm, sum_range_min_one (show 1 ≤ b - 1 by omega),
      show ((1 : ℕ) : ℤ) - b + (b - 1 : ℕ) - (1 : ℕ) = -1 by omega,
      Skein.CKM.qBinomialInt_zero, Skein.CKM.qBinomialInt_neg_one_one, one_smul, neg_one_smul,
      ] at e
    simp only [Nat.sub_zero, Nat.sub_self] at e
    rw [e0, rungF_zero' (show 1 + (b - 1 - 1) ≤ n by omega) (show b - (b - 1 - 1) ≤ n by omega),
      mul_one, rungE_eq (show b - 1 - 1 ≤ b by omega), show b - 1 - 1 = b - 2 by omega,
      show b - (b - 2) = 2 by omega, ← sub_eq_add_neg] at e
    have hC : whisk K (strand n 1) [] (splitWeb K (b - 2) 2) * whisk K [] (strand n 2) (mergeWeb K
        1 (b - 2)) ∈
        webSpan K ((strand n 1) ++ (strand n b)) ((strand n (b - 1)) ++ (strand n 2)) := by
      have := rungE_mem (K := K) (n := n) (r := b - 2) (a := 1) (b := b) (a' := b - 1) (b' := 2)
        (by omega) (by omega)
      rwa [rungE_eq (show b - 2 ≤ b by omega), show b - (b - 2) = 2 by omega] at this
    have e' := (e.add (DiagEq.refl (rel := relations n v) hC)).symm
    rw [sub_add_cancel] at e'
    rwa [if_pos h2]
  · obtain rfl : b = 1 := by omega
    rw [show min (1 - 1) 1 + 1 = 1 from rfl, Finset.sum_range_one, Skein.CKM.qBinomialInt_zero,
      one_smul, Nat.sub_zero, Nat.sub_zero, e0] at e
    rw [if_neg h2, add_zero]
    exact e.symm

end FoamCat
