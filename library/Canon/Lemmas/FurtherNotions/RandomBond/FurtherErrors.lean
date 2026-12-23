import Canon.Lemmas.Checks.ToricThreshold
import Canon.Lemmas.FurtherNotions.RandomBond.Noise

/-!
# Further errors and the weights of homology classes

Errors of a larger probability, up to `1/2`, are errors of a smaller one followed by independent
further errors, so the weights of the classes for the larger probability are means of those for the
smaller one. Reverse hypercontractivity compares the ratios of two weights: if the logarithm of the
ratio has a large mean at the larger probability, it is large with high probability at the smaller
one, with a constant that does not depend on the size of the torus.

## Main result

* `FurtherNotions.RandomBond.exists_log_sum_ratio_le`: the comparison of two probabilities.
-/

namespace FurtherNotions.RandomBond

open Real ToricCode Checks.ToricThreshold
open scoped Classical

section Weight

variable {ι : Type*} [Fintype ι]

/-- Independent errors have positive weights for `p` strictly between `0` and `1`. -/
theorem bernoulliWeight_pos {p : ℝ} (h₀ : 0 < p) (h₁ : p < 1) (b : ι → ZMod 2) :
    0 < bernoulliWeight p b :=
  Finset.prod_pos fun i _ => by split_ifs <;> linarith

end Weight

/-- Reverse hypercontractivity for independent errors, read through further errors. -/
theorem exists_log_sum_bernoulliWeight_le {p d q : ℝ} (hp : 0 < p) (hp1 : p < 1) (hd : 0 < d)
    (hd1 : d < 1) (hq : q = d * (1 - p) + (1 - d) * p) :
    ∃ C > 0, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (f : (ι → ZMod 2) → ℝ), (∀ y, 0 < f y) →
      C * log (∑ y, bernoulliWeight p y * f y) ≤ ∑ w : ι → ZMod 2, bernoulliWeight q w *
        log ((∑ y, bernoulliWeight p y * bernoulliWeight d (w + y) * f y ^ C) /
          bernoulliWeight q w) := by
  have hpos : ∀ {q : ℝ}, 0 < q → q < 1 → ∀ a : ZMod 2, 0 < if a = 0 then 1 - q else q :=
    fun h h1 a => by split_ifs <;> linarith
  have hone : ∀ q : ℝ, ∑ a : ZMod 2, (if a = 0 then 1 - q else q) = 1 := fun q => by
    simp [sum_zmod_two]
  obtain ⟨C, hC, h⟩ := exists_log_sum_noise_le (hpos hp hp1) (hpos hd hd1) (hone p) (hone d)
    fun _ => rfl
  refine ⟨C, hC, fun ι _ _ f hf => ?_⟩
  let e := Fintype.equivFin ι
  let E : (Fin (Fintype.card ι) → ZMod 2) ≃ (ι → ZMod 2) := e.symm.arrowCongr (Equiv.refl _)
  have hb : ∀ q y, bernoulliWeight q (E y) = ∏ i, if y i = 0 then 1 - q else q := fun q y =>
    e.prod_comp fun i => if y i = 0 then 1 - q else q
  have hR : ∀ w : Fin (Fintype.card ι) → ZMod 2, bernoulliWeight q (E w) =
      ∏ i, ∑ a : ZMod 2, (if a = 0 then 1 - p else p) * if w i + a = 0 then 1 - d else d :=
    fun w => by
      rw [← sum_bernoulliWeight_mul hq, ← E.sum_comp, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hb, show E w + E y = E (w + y) from rfl, hb, ← Finset.prod_mul_distrib]
      rfl
  rw [← E.sum_comp, ← E.sum_comp]
  simp only [hb p]
  refine (h _ (fun y => f (E y)) fun y => hf _).trans_eq (Finset.sum_congr rfl fun w _ => ?_)
  rw [← E.sum_comp, Finset.sum_div, hR]
  congr 2
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, hb, show E w + E y = E (w + y) from rfl, hb,
    div_mul_eq_mul_div]
  rfl

variable {L : ℕ} [NeZero L]

/-- The weight of the class of a chain is a sum over the subspace. -/
theorem classWeight_eq_sum (p : ℝ) (B : Submodule (ZMod 2) (EdgeChain L)) (c : EdgeChain L) :
    classWeight L p B c = ∑ b with b ∈ B, bernoulliWeight p (c + b) := by
  rw [classWeight, Finset.sum_filter, Finset.sum_filter]
  refine (Fintype.sum_equiv (Equiv.addLeft c) _ _ fun b => ?_).symm
  rw [Equiv.coe_addLeft, add_right_comm, ZModModule.add_self, zero_add]

/-- A class has positive weight for `p` strictly between `0` and `1`. -/
theorem classWeight_pos {p : ℝ} (h₀ : 0 < p) (h₁ : p < 1)
    (B : Submodule (ZMod 2) (EdgeChain L)) (c : EdgeChain L) : 0 < classWeight L p B c :=
  Finset.sum_pos (fun _ _ => bernoulliWeight_pos h₀ h₁ _) ⟨c, by simp [ZModModule.add_self]⟩

/-- The weight of a class does not change along the subspace. -/
theorem classWeight_add (p : ℝ) (B : Submodule (ZMod 2) (EdgeChain L)) {z : EdgeChain L}
    (hz : z ∈ B) (c : EdgeChain L) : classWeight L p B (c + z) = classWeight L p B c := by
  refine Finset.sum_congr (Finset.filter_congr fun e _ => ?_) fun _ _ => rfl
  rw [← add_assoc, Submodule.add_mem_iff_left _ hz]

/-- The sum of a function of classes by their weights is a multiple of its mean. -/
theorem sum_classWeight_mul (p : ℝ) (B : Submodule (ZMod 2) (EdgeChain L)) {f : EdgeChain L → ℝ}
    (hf : ∀ b ∈ B, ∀ c, f (c + b) = f c) :
    ∑ c, classWeight L p B c * f c =
      (Finset.univ.filter (· ∈ B)).card * ∑ c, bernoulliWeight p c * f c := by
  simp only [classWeight_eq_sum, Finset.sum_mul]
  rw [Finset.sum_comm, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun b hb => Fintype.sum_equiv (Equiv.addRight b) _ _ fun c => ?_
  rw [Equiv.coe_addRight, hf b (Finset.mem_filter.1 hb).2]

/-- Further errors act on the weights of classes. -/
theorem sum_mul_classWeight {p d q : ℝ} (hq : q = d * (1 - p) + (1 - d) * p)
    (B : Submodule (ZMod 2) (EdgeChain L)) (c : EdgeChain L) :
    ∑ y, bernoulliWeight d (c + y) * classWeight L p B y = classWeight L q B c := by
  simp only [classWeight_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← sum_bernoulliWeight_mul hq]
  refine Fintype.sum_equiv (Equiv.addRight b) _ _ fun y => ?_
  rw [Equiv.coe_addRight, mul_comm, add_add_add_comm, ZModModule.add_self, add_zero]

/-- **Further errors lower the ratios of the weights of classes**, up to a constant that depends
only on the two probabilities. -/
theorem exists_log_sum_ratio_le {p q : ℝ} (hp : 0 < p) (hpq : p < q) (hq : q < 1 / 2) :
    ∃ C > 0, ∀ (L : ℕ) [NeZero L] (B : Submodule (ZMod 2) (EdgeChain L)) (z : EdgeChain L),
      C * log (∑ c, bernoulliWeight p c * (classWeight L p B (c + z) / classWeight L p B c) ^ C⁻¹) ≤
        ∑ c, bernoulliWeight q c * log (classWeight L q B (c + z) / classWeight L q B c) := by
  obtain ⟨d, hd0, hd1, hd⟩ : ∃ d, 0 < d ∧ d < 1 ∧ q = d * (1 - p) + (1 - d) * p := by
    have h : 0 < 1 - 2 * p := by linarith
    refine ⟨(q - p) / (1 - 2 * p), div_pos (by linarith) h, (div_lt_one h).2 (by linarith), ?_⟩
    linear_combination -div_mul_cancel₀ (q - p) h.ne'
  obtain ⟨C, hC, key⟩ := exists_log_sum_bernoulliWeight_le hp (by linarith) hd0 hd1 hd
  refine ⟨C, hC, fun L _ B z => ?_⟩
  have hwp := classWeight_pos hp (by linarith) B
  have hwq := classWeight_pos (hp.trans hpq) (by linarith) B
  have hbq := bernoulliWeight_pos (ι := ZMod L × ZMod L × Fin 2) (hp.trans hpq) (by linarith)
  refine (key _ _ fun y => rpow_pos_of_pos (div_pos (hwp _) (hwp _)) _).trans ?_
  simp only [rpow_inv_rpow (div_pos (hwp _) (hwp _)).le hC.ne']
  set U : EdgeChain L → ℝ := fun w => ∑ y, bernoulliWeight p y * bernoulliWeight d (w + y) *
    (classWeight L p B (y + z) / classWeight L p B y) with hU
  have hU0 : ∀ w, 0 < U w := fun w => Finset.sum_pos (fun y _ => mul_pos (mul_pos
    (bernoulliWeight_pos hp (by linarith) y) (bernoulliWeight_pos hd0 hd1 _))
    (div_pos (hwp _) (hwp _))) Finset.univ_nonempty
  set R : EdgeChain L → ℝ := fun w => classWeight L q B w / classWeight L q B (w + z) with hR
  have hRb : ∀ b ∈ B, ∀ w, R (w + b) = R w := fun b h w => by
    simp only [hR, add_right_comm w b z, classWeight_add q B h]
  have hone : ∑ w, U w * R w = 1 := by
    have hF := sum_classWeight_mul p B (f := fun y => classWeight L p B (y + z) /
      classWeight L p B y * ∑ w, bernoulliWeight d (w + y) * R w) fun b h y => by
        rw [add_right_comm, classWeight_add p B h, classWeight_add p B h]
        refine congrArg _ (Fintype.sum_equiv (Equiv.addRight b) _ _ fun w => ?_)
        simp only [Equiv.coe_addRight, hRb b h, add_assoc, add_comm b]
    have hB : ((Finset.univ.filter (· ∈ B)).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨0, by simp⟩).ne'
    have h1 := sum_classWeight_mul q B (f := 1) fun _ _ _ => rfl
    simp only [Pi.one_apply, mul_one, sum_bernoulliWeight] at h1
    refine mul_left_cancel₀ hB ?_
    rw [mul_one, ← h1]
    calc
      _ = ∑ y, classWeight L p B y * (classWeight L p B (y + z) / classWeight L p B y *
          ∑ w, bernoulliWeight d (w + y) * R w) := by
        rw [hF]
        congr 1
        simp only [hU, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ w, R w * ∑ y, bernoulliWeight d (w + y) * classWeight L p B (y + z) := by
        simp only [← mul_assoc, mul_div_cancel₀ _ (hwp _).ne', Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ w, classWeight L q B w := by
        refine Finset.sum_congr rfl fun w _ => ?_
        have h2 : ∑ y, bernoulliWeight d (w + y) * classWeight L p B (y + z) =
            classWeight L q B (w + z) := by
          rw [← sum_mul_classWeight hd]
          refine Fintype.sum_equiv (Equiv.addRight z) _ _ fun y => ?_
          simp only [Equiv.coe_addRight]
          rw [add_add_add_comm, ZModModule.add_self, add_zero]
        rw [h2]
        exact div_mul_cancel₀ _ (hwq _).ne'
  have hterm : ∀ w, bernoulliWeight q w * log (U w / bernoulliWeight q w) ≤
      bernoulliWeight q w * log (classWeight L q B (w + z) / classWeight L q B w) +
        (U w * R w - bernoulliWeight q w) := fun w => by
    have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
      (mul_pos (div_pos (hU0 w) (hbq w)) (div_pos (hwq w) (hwq (w + z))))) (hbq w).le
    rw [log_mul (div_pos (hU0 w) (hbq w)).ne' (div_pos (hwq w) (hwq (w + z))).ne', mul_sub,
      ← mul_assoc, mul_div_cancel₀ _ (hbq w).ne', ← inv_div (classWeight L q B (w + z)),
      log_inv, inv_div] at h
    linarith
  refine (Finset.sum_le_sum fun w _ => hterm w).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hone, sum_bernoulliWeight, sub_self, add_zero]

end FurtherNotions.RandomBond
