import Canon.Lemmas.Greene.IntersectionGraph.Basic

/-!
# Intervals next to a tight standard vector

How the interval of a standard vector meets that of a breakable tight one (Greene, Lemma 4.2),
and the two configurations in which it must be consecutive to it (Lemma 4.3).

## Main statements

* `Greene.LinearModel.tight_relation_cases`: the possible relations with the pairings.
* `Greene.LinearModel.consecutive_of_pred_add_tight`, `eq_one_and_consecutive_of_succ_tight`.
-/

open Finset

namespace Greene

variable {n : ℕ} {σ : Fin (n + 1) → ℤ}

namespace LinearModel

open LinearLatticeData (Interval)

variable (M : LinearModel σ) (h : IsChangemaker σ)

/-- The sign product of two standard vectors is `1` or `-1`. -/
theorem sign_mul_sign (i j : Idx n) :
    M.sign h i * M.sign h j = 1 ∨ M.sign h i * M.sign h j = -1 := by
  rcases M.sign_eq h i with e | e <;> rcases M.sign_eq h j with e' | e' <;> rw [e, e'] <;> simp

/-- The common excess of an unbreakable interval with any other is zero or the whole excess. -/
theorem commonExcess_cases {j : Idx n} {z : ℕ} (hz : (M.interval h j).heavy = {z})
    (T : M.data.Interval) :
    (T.left ≤ z ∧ z < T.right ∧ (M.interval h j).commonExcess T = M.data.excess z) ∨
      (¬(T.left ≤ z ∧ z < T.right) ∧ (M.interval h j).commonExcess T = 0) := by
  have hc := Interval.commonExcess_eq_ite hz T
  by_cases hin : T.left ≤ z ∧ z < T.right
  · rw [if_pos hin] at hc; exact Or.inl ⟨hin.1, hin.2, hc⟩
  · rw [if_neg hin] at hc; exact Or.inr ⟨hin, hc⟩

/-- **A breakable tight vector and another of norm at least three** (Greene, Lemma 4.2): the
interval of the latter is a proper end piece, is consecutive, crosses with its heavy vertex
inside, or has that vertex outside and pairs to zero. -/
theorem tight_relation_cases {t j : Idx n} (hne : j ≠ t) (ht : IsTightAt σ t)
    (hb : ¬ h.Unbreakable t) (h3 : 3 ≤ standardVector σ j ⬝ᵥ standardVector σ j) {z : ℕ}
    (hz : (M.interval h j).heavy = {z}) :
    ((M.interval h j).SharesEnd (M.interval h t) ∧
        (M.interval h t).left ≤ (M.interval h j).left ∧
        (M.interval h j).right ≤ (M.interval h t).right ∧
        standardVector σ j ⬝ᵥ standardVector σ t =
          standardVector σ j ⬝ᵥ standardVector σ j - 1) ∨
      ((M.interval h j).Consecutive (M.interval h t) ∧
        |standardVector σ j ⬝ᵥ standardVector σ t| = 1 ∧
        standardVector σ j ⬝ᵥ standardVector σ t = -(M.sign h j * M.sign h t)) ∨
      ((M.interval h j).Crosses (M.interval h t) ∧
        ((M.interval h t).left ≤ z ∧ z < (M.interval h t).right) ∧
        (standardVector σ j ⬝ᵥ standardVector σ t =
            standardVector σ j ⬝ᵥ standardVector σ j - 2 ∨
          (standardVector σ j ⬝ᵥ standardVector σ j = 3 ∧
            standardVector σ j ⬝ᵥ standardVector σ t = -1 ∧
            M.sign h j * M.sign h t = -1))) ∨
      (((M.interval h j).Crosses (M.interval h t) ∨ (M.interval h j).Distant (M.interval h t)) ∧
        ¬((M.interval h t).left ≤ z ∧ z < (M.interval h t).right) ∧
        standardVector σ j ⬝ᵥ standardVector σ t = 0) := by
  obtain ⟨z', hz', hn⟩ := M.exists_heavy h (M.unbreakable_of_ne h ht hne) h3
  rw [hz, singleton_inj] at hz'
  subst hz'
  have hd := M.dotProduct_eq h j t
  have hge := IsChangemaker.neg_one_le_standardVector_dotProduct (σ := σ) j.2 t.2
    fun e => hne (Subtype.ext e)
  have hself := M.form_interval_self h j
  rw [Interval.form_self] at hself
  have hcase := M.commonExcess_cases h hz (M.interval h t)
  rcases Interval.relation_cases (M.interval_ne h hne) with
    ⟨hr, -, hf⟩ | ⟨hr, -, hf⟩ | ⟨hr, -, hf⟩ | ⟨hr, -, -, hf⟩ <;> rw [hf] at hd
  · refine Or.inr (Or.inl ⟨hr, ?_, by rw [hd]; ring⟩)
    rcases M.sign_mul_sign h j t with e | e <;> rw [e] at hd <;> rw [hd] <;> simp
  · refine Or.inl ?_
    have hin : (M.interval h t).left ≤ (M.interval h j).left ∧
        (M.interval h j).right ≤ (M.interval h t).right := by
      by_contra hout
      -- otherwise the tight interval is part of an unbreakable one
      refine hb fun hbr => ?_
      have hbr' : IsBreakable M.data.form (M.interval h t).vec := by
        have := (isBreakable_map_iff M.equiv M.form_eq).2 hbr
        rw [equiv_standard] at this
        rcases M.sign_eq h t with e | e <;> rw [e] at this
        · rwa [one_smul] at this
        · rwa [neg_one_smul, isBreakable_neg_iff] at this
      refine ((Interval.not_isBreakable_iff _).2 fun p hp q hq => ?_) hbr'
      have hsub : ∀ x ∈ (M.interval h t).heavy, x = z := fun x hx => by
        have hx' : x ∈ (M.interval h j).heavy := by
          simp only [Interval.heavy, mem_filter, mem_Ico] at hx ⊢
          simp only [Interval.SharesEnd] at hr
          omega
        rwa [hz, mem_singleton] at hx'
      rw [hsub p hp, hsub q hq]
    refine ⟨hr, hin.1, hin.2, ?_⟩
    rcases hcase with ⟨-, -, hc⟩ | ⟨hnot, -⟩
    · rcases M.sign_mul_sign h j t with e | e <;> rw [e] at hd <;> omega
    · have hzm : z ∈ (M.interval h j).heavy := by rw [hz]; exact mem_singleton_self z
      simp only [Interval.heavy, mem_filter, mem_Ico] at hzm
      omega
  · rcases hcase with ⟨h1, h2, hc⟩ | ⟨hnot, hc⟩
    · refine Or.inr (Or.inr (Or.inl ⟨hr, ⟨h1, h2⟩, ?_⟩))
      rcases M.sign_mul_sign h j t with e | e <;> rw [e] at hd
      · left; omega
      · right; exact ⟨by omega, by omega, e⟩
    · refine Or.inr (Or.inr (Or.inr ⟨Or.inl hr, hnot, ?_⟩))
      rw [hd, hc, mul_zero]
  · refine Or.inr (Or.inr (Or.inr ⟨Or.inr hr, ?_, by rw [hd, mul_zero]⟩))
    have hzm : z ∈ (M.interval h j).heavy := by rw [hz]; exact mem_singleton_self z
    simp only [Interval.heavy, mem_filter, mem_Ico] at hzm
    simp only [Interval.Distant] at hr
    omega

/-- **Greene, Lemma 4.3(2)**: if `v_j = -e_j + e_{j-1} + e_t` with `j > t + 1` and `v_t` tight,
then the intervals of `v_t` and `v_j` are consecutive. -/
theorem consecutive_of_pred_add_tight {t j : Idx n} {i : Fin (n + 1)} (hti : (t : Fin (n + 1)) < i)
    (hij : (i : ℕ) + 1 = (j : Fin (n + 1))) (ht : IsTightAt σ t)
    (hjv : ∀ l, standardVector σ j l =
      if l = j then -1 else if l = i ∨ l = t then 1 else 0) :
    (M.interval h j).Consecutive (M.interval h t) := by
  have htj : (t : Fin (n + 1)) < j := hti.trans (by rw [Fin.lt_def]; omega)
  have hne : j ≠ t := fun e => htj.ne (by rw [e])
  have hjt : ¬ IsTightAt σ j := fun e => hne (M.eq_of_isTightAt h e ht)
  have hA : maxSet σ j = {i, (t : Fin (n + 1))} := by
    ext l
    have hl := hjv l
    rw [standardVector_of_not_isTightAt hjt] at hl
    have hlt : l ∈ maxSet σ j → l < j := lt_of_mem_maxSet
    simp only [mem_insert, mem_singleton]
    simp only [Fin.ext_iff, Fin.lt_def] at hl hlt hti htj ⊢
    split_ifs at hl <;> simp_all <;> omega
  have hnorm : standardVector σ j ⬝ᵥ standardVector σ j = 3 := by
    rw [IsChangemaker.dotProduct_self_of_not_isTightAt hjt, hA, card_pair hti.ne']
    norm_num
  have hdot : standardVector σ j ⬝ᵥ standardVector σ t = -1 := by
    rw [IsChangemaker.dotProduct_standardVector_of_not_isTightAt hjt, hA, sum_pair hti.ne',
      standardVector_of_gt hti, standardVector_of_gt htj, standardVector_self]
    norm_num
  obtain ⟨z, hz, hn⟩ := M.exists_heavy h (h.unbreakable_of_not_isTightAt hjt) (by omega)
  have hd := M.dotProduct_eq h j t
  rw [hdot] at hd
  have hc0 := (M.interval h j).commonExcess_nonneg (M.interval h t)
  rcases Interval.relation_cases (M.interval_ne h hne) with
    ⟨hr, -, hf⟩ | ⟨hr, -, hf⟩ | ⟨hr, -, hf⟩ | ⟨hr, -, -, hf⟩
  · exact hr
  · exfalso
    rcases M.commonExcess_cases h hz (M.interval h t) with ⟨-, -, hc⟩ | ⟨hnot, hc⟩
    · rcases M.sign_mul_sign h j t with e | e <;> rw [hf, e] at hd <;> omega
    · -- the tight interval would be an end piece without vertices of norm at least three
      have hsub : (M.interval h t).commonExcess (M.interval h t) =
          (M.interval h j).commonExcess (M.interval h t) := by
        have hzm : z ∈ (M.interval h j).heavy := by rw [hz]; exact mem_singleton_self z
        simp only [Interval.heavy, mem_filter, mem_Ico] at hzm
        simp only [Interval.SharesEnd] at hr
        simp only [Interval.commonExcess, max_self, min_self]
        congr 1
        congr 1 <;> omega
      have hself := M.form_interval_self h t
      rw [Interval.form_self, IsChangemaker.dotProduct_self_of_isTightAt t.2 ht] at hself
      omega
  · exfalso
    have hred := M.isReducible_of_crosses h hr
    rcases M.sign_mul_sign h j t with e | e <;> rw [hf, e] at hd
    · omega
    · rw [e, neg_one_smul, sub_neg_eq_add] at hred
      exact h.not_isReducible_add_tight t.2 j.2 hti hij ht hjv hred
  · rw [hf, mul_zero] at hd
    omega

/-- **Greene, Lemma 4.3(3)**: if `v_t` is tight and `v_{t+1}` is `-e_{t+1}` plus all earlier unit
vectors, then `t = 1` and their intervals are consecutive. -/
theorem eq_one_and_consecutive_of_succ_tight {t j : Idx n}
    (htj : ((t : Fin (n + 1)) : ℕ) + 1 = (j : Fin (n + 1))) (ht : IsTightAt σ t)
    (hjv : ∀ l, standardVector σ j l =
      if l = j then -1 else if l < (j : Fin (n + 1)) then 1 else 0) :
    ((t : Fin (n + 1)) : ℕ) = 1 ∧ (M.interval h j).Consecutive (M.interval h t) := by
  have hlt : (t : Fin (n + 1)) < j := by rw [Fin.lt_def]; omega
  have hne : j ≠ t := fun e => hlt.ne (by rw [e])
  have hjt : ¬ IsTightAt σ j := fun e => hne (M.eq_of_isTightAt h e ht)
  have hA : maxSet σ j = Iio (j : Fin (n + 1)) := by
    ext l
    have hl := hjv l
    rw [standardVector_of_not_isTightAt hjt] at hl
    have hlt' : l ∈ maxSet σ j → l < j := lt_of_mem_maxSet
    rw [mem_Iio]
    simp only [Fin.ext_iff, Fin.lt_def] at hl hlt' ⊢
    split_ifs at hl <;> simp_all <;> omega
  have hnorm : standardVector σ j ⬝ᵥ standardVector σ j = ((t : Fin (n + 1)) : ℕ) + 2 := by
    rw [IsChangemaker.dotProduct_self_of_not_isTightAt hjt, hA, Fin.card_Iio, ← htj]
    push_cast
    ring
  have ht0 : 0 < ((t : Fin (n + 1)) : ℕ) := Fin.pos_iff_ne_zero.2 t.2
  have hdot : standardVector σ t ⬝ᵥ standardVector σ j = ((t : Fin (n + 1)) : ℕ) := by
    rw [IsChangemaker.dotProduct_standardVector_of_isTightAt t.2 ht, hjv, hjv, if_neg hlt.ne,
      if_pos hlt, if_neg (fun e => j.2 e.symm), if_pos ((Fin.pos_iff_ne_zero.2 t.2).trans hlt),
      sum_congr rfl (g := fun _ => (1 : ℤ)) fun l hl => ?_]
    · simp [Fin.card_Iio]
    · rw [hjv, if_neg ((mem_Iio.1 hl).trans hlt).ne, if_pos ((mem_Iio.1 hl).trans hlt)]
  rw [dotProduct_comm] at hdot
  obtain ⟨z, hz, hn⟩ := M.exists_heavy h (h.unbreakable_of_not_isTightAt hjt) (by omega)
  have hd := M.dotProduct_eq h j t
  rw [hdot] at hd
  have hc0 := (M.interval h j).commonExcess_nonneg (M.interval h t)
  rcases Interval.relation_cases (M.interval_ne h hne) with
    ⟨hr, -, hf⟩ | ⟨hr, -, hf⟩ | ⟨hr, -, hf⟩ | ⟨hr, -, -, hf⟩
  · refine ⟨?_, hr⟩
    rcases M.sign_mul_sign h j t with e | e <;> rw [hf, e] at hd <;> omega
  · exfalso
    rcases M.commonExcess_cases h hz (M.interval h t) with ⟨-, -, hc⟩ | ⟨hnot, hc⟩
    · rcases M.sign_mul_sign h j t with e | e <;> rw [hf, e] at hd <;> omega
    · have hsub : (M.interval h t).commonExcess (M.interval h t) =
          (M.interval h j).commonExcess (M.interval h t) := by
        have hzm : z ∈ (M.interval h j).heavy := by rw [hz]; exact mem_singleton_self z
        simp only [Interval.heavy, mem_filter, mem_Ico] at hzm
        simp only [Interval.SharesEnd] at hr
        simp only [Interval.commonExcess, max_self, min_self]
        congr 1
        congr 1 <;> omega
      have hself := M.form_interval_self h t
      rw [Interval.form_self, IsChangemaker.dotProduct_self_of_isTightAt t.2 ht] at hself
      omega
  · exfalso
    have hred := M.isReducible_of_crosses h hr
    rcases M.sign_mul_sign h j t with e | e <;> rw [hf, e] at hd
    · rw [e, one_smul] at hred
      exact h.not_isReducible_succ_sub_tight t.2 j.2 htj ht hjv hred
    · omega
  · rw [hf, mul_zero] at hd
    omega

end LinearModel

end Greene
