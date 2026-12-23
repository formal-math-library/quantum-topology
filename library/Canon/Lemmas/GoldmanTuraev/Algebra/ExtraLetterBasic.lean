/-
Coefficients of series with one extra letter.
-/
import Canon.Lemmas.GoldmanTuraev.Algebra.ExtraLetter
import Canon.Lemmas.KashiwaraVergne.Subst

/-!
# Coefficients with the extra letter

A linear map on series that only sees finitely many degrees is determined by the words.  With it
the coefficients of `extend`, `doubleDeriv` and `forgetExtra` are read off on words.

## Main results

* `GoldmanTuraev.apply_eq_of_words`: extensionality by words.
* `GoldmanTuraev.coeff_doubleDeriv`: the coefficient of `p T q` in `∂ₖ b` is that of `p xₖ q` in `b`.
* `GoldmanTuraev.forgetExtra_mul_extend`, `GoldmanTuraev.forgetExtra_extend_mul`.
* `GoldmanTuraev.IsLinearExtra.ext`: series linear in `T` are equal if they agree on words `p T q`.
-/

noncomputable section

namespace GoldmanTuraev

open KV GradedCompletion FreeAlgebra

variable {K : Type*} [Field K] {n : ℕ}

/-- The product of the letters of a word. -/
abbrev word {X : Type*} (w : List X) : Ass K X :=
  (w.map Ass.gen).prod

/-- Two linear maps on series that kill a piece of the filtration agree if they agree on the
words. -/
theorem apply_eq_of_words {X : Type*} {M : Type*} [AddCommGroup M] [Module K M] (N : ℕ)
    {φ ψ : Ass K X →ₗ[K] M} (hφ : ∀ f ∈ degreeGE (gradedPart K X) N, φ f = 0)
    (hψ : ∀ f ∈ degreeGE (gradedPart K X) N, ψ f = 0)
    (h : ∀ w : List X, φ (word w) = ψ (word w)) (f : Ass K X) : φ f = ψ f := by
  obtain ⟨a, ha⟩ := Ass.exists_sub_lift_gen_mem_degreeGE f N
  have e : φ ∘ₗ (FreeAlgebra.lift K (Ass.gen : X → Ass K X)).toLinearMap =
      ψ ∘ₗ (FreeAlgebra.lift K (Ass.gen : X → Ass K X)).toLinearMap :=
    (basisFreeMonoid K X).ext fun w => by
      simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, KV.lift_basisFreeMonoid]
        using h (FreeMonoid.toList w)
  rw [← sub_add_cancel f (FreeAlgebra.lift K (Ass.gen : X → Ass K X) a), map_add, map_add, hφ _ ha,
    hψ _ ha]
  exact congrArg (0 + ·) (LinearMap.congr_fun e a)

/-- The letters of a word with the extra letter are the old ones. -/
theorem last_notMem_map_castSucc (l : List (Fin n)) : Fin.last n ∉ l.map Fin.castSucc := fun h => by
  obtain ⟨i, _, hi⟩ := List.mem_map.1 h
  exact Fin.castSucc_ne_last i hi

/-- A word without the extra letter comes from a word in the old letters. -/
theorem exists_map_castSucc {v : List (Fin (n + 1))} (h : Fin.last n ∉ v) :
    ∃ q : List (Fin n), v = q.map Fin.castSucc := by
  induction v with
  | nil => exact ⟨[], rfl⟩
  | cons x v ih =>
    rw [List.mem_cons, not_or] at h
    obtain ⟨q, rfl⟩ := ih h.2
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (Ne.symm h.1)
    exact ⟨i :: q, rfl⟩

/-- A word with one extra letter is of the form `p T q`. -/
theorem exists_split_of_count {v : List (Fin (n + 1))} (h : v.count (Fin.last n) = 1) :
    ∃ p q : List (Fin n), v = p.map Fin.castSucc ++ Fin.last n :: q.map Fin.castSucc := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem (List.count_pos_iff.1 (by rw [h]; exact Nat.one_pos))
  simp only [List.count_append, List.count_cons_self] at h
  obtain ⟨p, rfl⟩ := exists_map_castSucc (List.count_eq_zero.1 (by omega : a.count _ = 0))
  obtain ⟨q, rfl⟩ := exists_map_castSucc (List.count_eq_zero.1 (by omega : b.count _ = 0))
  exact ⟨p, q, rfl⟩

theorem map_castSucc_inj {p q : List (Fin n)} :
    p.map Fin.castSucc = q.map Fin.castSucc ↔ p = q :=
  (List.map_injective_iff.2 (Fin.castSucc_injective n)).eq_iff

/-- Series linear in `T` are equal if they agree on the words `p T q`. -/
theorem IsLinearExtra.ext {f g : Ass K (Fin (n + 1))} (hf : IsLinearExtra f) (hg : IsLinearExtra g)
    (h : ∀ p q : List (Fin n),
      Ass.coeff (p.map Fin.castSucc ++ Fin.last n :: q.map Fin.castSucc) f =
        Ass.coeff (p.map Fin.castSucc ++ Fin.last n :: q.map Fin.castSucc) g) : f = g :=
  Ass.ext fun v => by
    by_cases hv : v.count (Fin.last n) = 1
    · obtain ⟨p, q, rfl⟩ := exists_split_of_count hv
      exact h p q
    · rw [not_not.1 (mt (hf v) hv), not_not.1 (mt (hg v) hv)]

theorem IsLinearExtra.sub {f g : Ass K (Fin (n + 1))} (hf : IsLinearExtra f)
    (hg : IsLinearExtra g) : IsLinearExtra (f - g) := fun w h => by
  by_contra hc
  exact h (by rw [map_sub, not_not.1 (mt (hf w) hc), not_not.1 (mt (hg w) hc), sub_zero])

theorem IsLinearExtra.add {f g : Ass K (Fin (n + 1))} (hf : IsLinearExtra f)
    (hg : IsLinearExtra g) : IsLinearExtra (f + g) := fun w h => by
  by_contra hc
  exact h (by rw [map_add, not_not.1 (mt (hf w) hc), not_not.1 (mt (hg w) hc), add_zero])

theorem isLinearExtra_zero : IsLinearExtra (0 : Ass K (Fin (n + 1))) := fun _ h =>
  absurd (map_zero _) h

theorem IsLinearExtra.smul (c : K) {f : Ass K (Fin (n + 1))} (hf : IsLinearExtra f) :
    IsLinearExtra (c • f) := fun w h => hf w fun h0 => h (by rw [map_smul, h0, smul_zero])

theorem isLinearExtra_sum {ι : Type*} (s : Finset ι) {f : ι → Ass K (Fin (n + 1))}
    (hf : ∀ i ∈ s, IsLinearExtra (f i)) : IsLinearExtra (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLinearExtra_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (s.mem_insert_self a)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- The words of `extend f` do not contain the extra letter. -/
theorem coeff_extend (f : Ass K (Fin n)) (v : List (Fin (n + 1))) :
    (∀ q : List (Fin n), v = q.map Fin.castSucc → Ass.coeff v (extend f) = Ass.coeff q f) ∧
      (Fin.last n ∈ v → Ass.coeff v (extend f) = 0) := by
  have hw : ∀ w : List (Fin n),
      Ass.coeff v (extend (word w : Ass K (Fin n))) = if w.map Fin.castSucc = v then 1 else 0 := by
    intro w
    rw [extend, Ass.subst_prod_map_gen (fun x => by simp [Ass.coeff_gen]),
      show (fun i : Fin n => (Ass.gen i.castSucc : Ass K (Fin (n + 1)))) = Ass.gen ∘ Fin.castSucc
        from rfl, ← List.map_map, Ass.coeff_prod_map_gen]
    exact if_congr eq_comm rfl rfl
  constructor
  · rintro q rfl
    refine apply_eq_of_words (φ := Ass.coeff (q.map Fin.castSucc) ∘ₗ extend) (ψ := Ass.coeff q)
      (q.length + 1)
      (fun g hg => Ass.mem_degreeGE_iff_coeff.1 (Ass.subst_mem_degreeGE _ hg)
        (q.map Fin.castSucc) (by simp))
      (fun g hg => Ass.mem_degreeGE_iff_coeff.1 hg q (by simp)) (fun w => ?_) f
    rw [LinearMap.comp_apply, hw, Ass.coeff_prod_map_gen]
    simp only [map_castSucc_inj, eq_comm]
  · intro hm
    refine apply_eq_of_words (φ := Ass.coeff v ∘ₗ extend) (ψ := 0) (v.length + 1)
      (fun g hg => Ass.mem_degreeGE_iff_coeff.1 (Ass.subst_mem_degreeGE _ hg) v (by simp))
      (fun g _ => rfl) (fun w => ?_) f
    rw [LinearMap.comp_apply, hw, if_neg fun h : w.map Fin.castSucc = v =>
      last_notMem_map_castSucc w (by rw [h]; exact hm), LinearMap.zero_apply]

theorem coeff_extend_map (f : Ass K (Fin n)) (q : List (Fin n)) :
    Ass.coeff (q.map Fin.castSucc) (extend f) = Ass.coeff q f :=
  (coeff_extend f _).1 q rfl

theorem extend_mul (f g : Ass K (Fin n)) : extend (f * g) = extend f * extend g :=
  Ass.subst_mul _ f g

theorem extend_one : extend (1 : Ass K (Fin n)) = 1 :=
  Ass.subst_one _

theorem extend_gen (i : Fin n) : extend (Ass.gen i : Ass K (Fin n)) = Ass.gen i.castSucc :=
  Ass.subst_gen_of_coeff_nil (by simp [Ass.coeff_gen])

theorem extend_word (w : List (Fin n)) :
    extend (word w : Ass K (Fin n)) = word (w.map Fin.castSucc) := by
  rw [extend, Ass.subst_prod_map_gen (fun x => by simp [Ass.coeff_gen]), word, List.map_map]
  rfl

/-- A product with a factor free of the extra letter keeps linearity. -/
theorem IsLinearExtra.extend_mul_extend {f : Ass K (Fin (n + 1))} (hf : IsLinearExtra f)
    (a b : Ass K (Fin n)) : IsLinearExtra (extend a * f * extend b) := by
  intro v hv
  by_contra hc
  refine hv ?_
  rw [Ass.coeff_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hb : Fin.last n ∈ v.drop i
  · rw [(coeff_extend b _).2 hb, mul_zero]
  rw [Ass.coeff_mul, Finset.sum_mul]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases ha : Fin.last n ∈ (v.take i).take j
  · rw [(coeff_extend a _).2 ha, zero_mul, zero_mul]
  rw [not_not.1 (mt (hf ((v.take i).drop j)) fun h => hc ?_), mul_zero, zero_mul]
  conv_lhs => rw [← List.take_append_drop i v, ← List.take_append_drop j (v.take i)]
  rw [List.count_append, List.count_append, h, List.count_eq_zero.2 ha, List.count_eq_zero.2 hb]

theorem IsLinearExtra.mul_extend {f : Ass K (Fin (n + 1))} (hf : IsLinearExtra f)
    (b : Ass K (Fin n)) : IsLinearExtra (f * GoldmanTuraev.extend b) := by
  simpa [extend_one] using hf.extend_mul_extend 1 b

theorem IsLinearExtra.extend_mul {f : Ass K (Fin (n + 1))} (hf : IsLinearExtra f)
    (a : Ass K (Fin n)) : IsLinearExtra (GoldmanTuraev.extend a * f) := by
  simpa [extend_one] using hf.extend_mul_extend a 1

theorem isLinearExtra_extra : IsLinearExtra (extra : Ass K (Fin (n + 1))) := fun w h => by
  rw [extra, Ass.coeff_gen] at h
  rw [(ite_ne_right_iff.1 h).1, List.count_singleton_self]

/-! ### The double derivation -/

theorem doubleDeriv_values_mem (k : Fin n) (j : Fin (n + 1)) :
    (if j = k.castSucc then extra else 0 : Ass K (Fin (n + 1))) ∈
      degreeGE (gradedPart K (Fin (n + 1))) 1 := by
  split_ifs
  · exact Ass.gen_mem_degreeGE_one _
  · exact Submodule.zero_mem _

theorem doubleDeriv_mul (k : Fin n) (f g : Ass K (Fin n)) :
    doubleDeriv k (f * g) = extend f * doubleDeriv k g + doubleDeriv k f * extend g := by
  simp [doubleDeriv, extend_mul, Ass.der_mul (doubleDeriv_values_mem k)]

theorem doubleDeriv_gen (k i : Fin n) :
    doubleDeriv k (Ass.gen i : Ass K (Fin n)) = if i = k then extra else 0 := by
  simp [doubleDeriv, extend_gen, Ass.der_gen (doubleDeriv_values_mem k)]

theorem doubleDeriv_one (k : Fin n) : doubleDeriv k (1 : Ass K (Fin n)) = 0 := by
  simp [doubleDeriv, extend_one, Ass.der_one (doubleDeriv_values_mem k)]

theorem doubleDeriv_mem_degreeGE (k : Fin n) {f : Ass K (Fin n)} {m : ℕ}
    (hf : f ∈ degreeGE (gradedPart K (Fin n)) m) :
    doubleDeriv k f ∈ degreeGE (gradedPart K (Fin (n + 1))) m :=
  Ass.der_mem_degreeGE _ (Ass.subst_mem_degreeGE _ hf)

/-- The coefficient of a word in `∂ₖ` of a word. -/
theorem coeff_doubleDeriv_word (k : Fin n) (w : List (Fin n)) (v : List (Fin (n + 1))) :
    (∀ p q : List (Fin n), v = p.map Fin.castSucc ++ Fin.last n :: q.map Fin.castSucc →
      Ass.coeff v (doubleDeriv k (word w : Ass K (Fin n))) = if p ++ k :: q = w then 1 else 0) ∧
    (v.count (Fin.last n) ≠ 1 → Ass.coeff v (doubleDeriv k (word w : Ass K (Fin n))) = 0) := by
  induction w generalizing v with
  | nil =>
    simp only [word, List.map_nil, List.prod_nil, doubleDeriv_one, map_zero, implies_true,
      and_true]
    intro p q _
    rw [if_neg (by simp)]
  | cons x w ih =>
    have e : doubleDeriv k (word (x :: w) : Ass K (Fin n)) =
        Ass.gen x.castSucc * doubleDeriv k (word w) +
          if x = k then (extra : Ass K (Fin (n + 1))) * extend (word w) else 0 := by
      rw [word, List.map_cons, List.prod_cons, doubleDeriv_mul, extend_gen, doubleDeriv_gen,
        ite_mul, zero_mul]
    rw [e, map_add, Ass.coeff_gen_mul, apply_ite (Ass.coeff v), extra, Ass.coeff_gen_mul, map_zero]
    cases v with
    | nil => simp
    | cons y v =>
      simp only [List.head?_cons, Option.some.injEq, List.tail_cons]
      constructor
      · intro p q hv
        cases p with
        | nil =>
          obtain ⟨rfl, rfl⟩ : y = Fin.last n ∧ v = q.map Fin.castSucc := by simpa using hv
          rw [if_neg (Fin.castSucc_ne_last x).symm, zero_add, if_pos rfl, coeff_extend_map,
            Ass.coeff_prod_map_gen]
          simp only [List.nil_append, List.cons.injEq, eq_comm (a := k) (b := x)]
          by_cases hx : x = k <;> simp [hx, eq_comm]
        | cons i p =>
          obtain ⟨rfl, rfl⟩ : y = i.castSucc ∧
              v = p.map Fin.castSucc ++ Fin.last n :: q.map Fin.castSucc := by simpa using hv
          rw [if_neg (Fin.castSucc_ne_last i), ite_self, add_zero, (ih _).1 p q rfl]
          simp only [List.cons_append, List.cons.injEq, Fin.castSucc_inj]
          by_cases hx : i = x <;> simp [hx]
      · intro hc
        rcases eq_or_ne y (Fin.last n) with rfl | hy
        · rw [if_neg (Fin.castSucc_ne_last x).symm, zero_add, if_pos rfl]
          split_ifs with hxk
          · refine (coeff_extend _ _).2 (List.count_pos_iff.1 ?_)
            rw [List.count_cons_self] at hc
            omega
          · rfl
        · rw [if_neg hy, ite_self, add_zero]
          split_ifs
          · exact (ih v).2 (by rwa [List.count_cons_of_ne hy] at hc)
          · rfl

/-- The coefficient of `p T q` in `∂ₖ b` is the coefficient of `p xₖ q` in `b`. -/
theorem coeff_doubleDeriv (k : Fin n) (b : Ass K (Fin n)) (p q : List (Fin n)) :
    Ass.coeff (p.map Fin.castSucc ++ Fin.last n :: q.map Fin.castSucc) (doubleDeriv k b) =
      Ass.coeff (p ++ k :: q) b :=
  apply_eq_of_words
    (φ := Ass.coeff (p.map Fin.castSucc ++ Fin.last n :: q.map Fin.castSucc) ∘ₗ doubleDeriv k)
    (ψ := Ass.coeff (p ++ k :: q)) (p.length + q.length + 2)
    (fun g hg => Ass.mem_degreeGE_iff_coeff.1 (doubleDeriv_mem_degreeGE k hg)
      (p.map Fin.castSucc ++ Fin.last n :: q.map Fin.castSucc) (by simp; omega))
    (fun g hg => Ass.mem_degreeGE_iff_coeff.1 hg (p ++ k :: q) (by simp; omega))
    (fun w => by rw [LinearMap.comp_apply, (coeff_doubleDeriv_word k w _).1 p q rfl,
      Ass.coeff_prod_map_gen]) b

theorem isLinearExtra_doubleDeriv (k : Fin n) (b : Ass K (Fin n)) :
    IsLinearExtra (doubleDeriv k b) := fun v hv => by
  by_contra hc
  exact hv (apply_eq_of_words (φ := Ass.coeff v ∘ₗ doubleDeriv k) (ψ := 0) (v.length + 1)
    (fun g hg => Ass.mem_degreeGE_iff_coeff.1 (doubleDeriv_mem_degreeGE k hg) v (by simp))
    (fun g _ => rfl) (fun w => (coeff_doubleDeriv_word k w v).2 hc) b)

theorem isLinearExtra_swapSides (f : Ass K (Fin (n + 1))) : IsLinearExtra (swapSides f) :=
  fun w hw => by
    by_contra hc
    exact hw (by simp [swapSides, coeff_ofCoeff, hc])

/-! ### Forgetting the extra letter -/

theorem coeff_forgetExtra (f : Ass K (Fin (n + 1))) (w : List (Fin n)) :
    Ass.coeff w (forgetExtra f) = ∑ i ∈ Finset.range (w.length + 1),
      Ass.coeff ((w.map Fin.castSucc).insertIdx i (Fin.last n)) f := by
  simp [forgetExtra, coeff_ofCoeff]

theorem forgetExtra_mem_degreeGE {f : Ass K (Fin (n + 1))} {m : ℕ}
    (hf : f ∈ degreeGE (gradedPart K (Fin (n + 1))) (m + 1)) :
    forgetExtra f ∈ degreeGE (gradedPart K (Fin n)) m := by
  refine Ass.mem_degreeGE_iff_coeff.2 fun w hw => ?_
  rw [coeff_forgetExtra]
  refine Finset.sum_eq_zero fun i hi => Ass.mem_degreeGE_iff_coeff.1 hf _ ?_
  rw [List.length_insertIdx_of_le_length (by simp at hi ⊢; omega), List.length_map]
  omega

theorem insertIdx_length_append {α : Type*} (a b : List α) (x : α) :
    (a ++ b).insertIdx a.length x = a ++ x :: b := by
  induction a with
  | nil => simp
  | cons y a ih => simp [List.insertIdx_succ_cons, ih]

theorem idxOf_insertIdx {α : Type*} [DecidableEq α] {l : List α} {x : α} (h : x ∉ l) {i : ℕ}
    (hi : i ≤ l.length) : (l.insertIdx i x).idxOf x = i := by
  induction l generalizing i with
  | nil => simp [Nat.le_zero.1 hi]
  | cons y l ih =>
    rw [List.mem_cons, not_or] at h
    cases i with
    | zero => simp
    | succ i =>
      rw [List.insertIdx_succ_cons, List.idxOf_cons_ne _ (Ne.symm h.1), ih h.2 (by simpa using hi)]

/-- Forgetting the extra letter on the word `p T q`. -/
theorem forgetExtra_word (p q : List (Fin n)) :
    forgetExtra (word (p.map Fin.castSucc ++ Fin.last n :: q.map Fin.castSucc) :
      Ass K (Fin (n + 1))) = word (p ++ q) := by
  refine Ass.ext fun w => ?_
  rw [coeff_forgetExtra]
  simp only [word, Ass.coeff_prod_map_gen]
  by_cases hw : w = p ++ q
  · subst hw
    rw [if_pos rfl, Finset.sum_eq_single p.length]
    · rw [if_pos]
      rw [List.map_append]
      conv_lhs => rw [← List.length_map (as := p) Fin.castSucc]
      rw [insertIdx_length_append]
    · intro i hi hne
      rw [if_neg]
      intro h
      refine hne ?_
      have := congrArg (List.idxOf (Fin.last n)) h
      rwa [idxOf_insertIdx (last_notMem_map_castSucc _) (by simp at hi ⊢; omega),
        List.idxOf_append_of_notMem (last_notMem_map_castSucc p), List.idxOf_cons_self,
        List.length_map, Nat.add_zero] at this
    · intro h
      exact absurd (Finset.mem_range.2 (by simp)) h
  · rw [if_neg hw]
    refine Finset.sum_eq_zero fun i hi => if_neg fun h => hw ?_
    have := congrArg (fun l : List (Fin (n + 1)) => l.erase (Fin.last n)) h
    simp only [List.erase_append_right _ (last_notMem_map_castSucc p), List.erase_cons_head] at this
    rw [← map_castSucc_inj, List.map_append, ← this]
    clear this h hw hi
    induction w generalizing i with
    | nil => cases i <;> simp
    | cons y w ih =>
      cases i with
      | zero => simp
      | succ i => simp [List.insertIdx_succ_cons, List.erase_cons_tail, Fin.castSucc_ne_last, ← ih i]

/-- Forgetting the extra letter kills the words in which it does not occur once. -/
theorem forgetExtra_word_of_count {v : List (Fin (n + 1))} (hv : v.count (Fin.last n) ≠ 1) :
    forgetExtra (word v : Ass K (Fin (n + 1))) = 0 := by
  refine Ass.ext fun w => ?_
  rw [coeff_forgetExtra, map_zero]
  simp only [word, Ass.coeff_prod_map_gen]
  refine Finset.sum_eq_zero fun i hi => if_neg fun h => hv ?_
  rw [← h, List.Perm.count_eq (List.perm_insertIdx _ _ (by simp at hi ⊢; omega)),
    List.count_cons_self, List.count_eq_zero.2 (last_notMem_map_castSucc w)]

theorem forgetExtra_mul_extend (f : Ass K (Fin (n + 1))) (b : Ass K (Fin n)) :
    forgetExtra (f * extend b) = forgetExtra f * b := by
  refine Ass.ext fun w => ?_
  refine apply_eq_of_words (φ := Ass.coeff w ∘ₗ forgetExtra ∘ₗ LinearMap.mulLeft K f ∘ₗ extend)
    (ψ := Ass.coeff w ∘ₗ LinearMap.mulLeft K (forgetExtra f)) (w.length + 2) (fun g hg => ?_)
    (fun g hg => ?_) (fun u => ?_) b
  · exact Ass.mem_degreeGE_iff_coeff.1 (forgetExtra_mem_degreeGE (m := w.length + 1)
      (Ass.mul_mem_degreeGE_right f (Ass.subst_mem_degreeGE _ hg))) w (by simp)
  · exact Ass.mem_degreeGE_iff_coeff.1 (Ass.mul_mem_degreeGE_right _ hg) w (by omega)
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, extend_word]
  refine apply_eq_of_words
    (φ := Ass.coeff w ∘ₗ forgetExtra ∘ₗ LinearMap.mulRight K (word (u.map Fin.castSucc)))
    (ψ := Ass.coeff w ∘ₗ LinearMap.mulRight K (word u) ∘ₗ forgetExtra)
    (w.length + 2) (fun g hg => ?_) (fun g hg => ?_) (fun v => ?_) f
  · exact Ass.mem_degreeGE_iff_coeff.1 (forgetExtra_mem_degreeGE (m := w.length + 1)
      (Ass.mul_mem_degreeGE_left hg _)) w (by simp)
  · exact Ass.mem_degreeGE_iff_coeff.1
      (Ass.mul_mem_degreeGE_left (forgetExtra_mem_degreeGE (m := w.length + 1) hg) _) w (by simp)
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply]
  by_cases hv : v.count (Fin.last n) = 1
  · obtain ⟨p, q, rfl⟩ := exists_split_of_count hv
    have hmul : (word (p.map Fin.castSucc ++ Fin.last n :: q.map Fin.castSucc) :
          Ass K (Fin (n + 1))) * word (u.map Fin.castSucc) =
        word (p.map Fin.castSucc ++ Fin.last n :: (q ++ u).map Fin.castSucc) := by
      simp [word, mul_assoc]
    rw [hmul, forgetExtra_word, forgetExtra_word]
    simp [word, mul_assoc]
  · have hmul : (word v : Ass K (Fin (n + 1))) * word (u.map Fin.castSucc) =
        word (v ++ u.map Fin.castSucc) := by simp [word]
    rw [hmul, forgetExtra_word_of_count hv, zero_mul, forgetExtra_word_of_count]
    rwa [List.count_append, List.count_eq_zero.2 (last_notMem_map_castSucc u), Nat.add_zero]

theorem forgetExtra_extend_mul (a : Ass K (Fin n)) (f : Ass K (Fin (n + 1))) :
    forgetExtra (extend a * f) = a * forgetExtra f := by
  refine Ass.ext fun w => ?_
  refine apply_eq_of_words (φ := Ass.coeff w ∘ₗ forgetExtra ∘ₗ LinearMap.mulRight K f ∘ₗ extend)
    (ψ := Ass.coeff w ∘ₗ LinearMap.mulRight K (forgetExtra f)) (w.length + 2) (fun g hg => ?_)
    (fun g hg => ?_) (fun u => ?_) a
  · exact Ass.mem_degreeGE_iff_coeff.1 (forgetExtra_mem_degreeGE (m := w.length + 1)
      (Ass.mul_mem_degreeGE_left (Ass.subst_mem_degreeGE _ hg) f)) w (by simp)
  · exact Ass.mem_degreeGE_iff_coeff.1 (Ass.mul_mem_degreeGE_left hg _) w (by omega)
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, extend_word]
  refine apply_eq_of_words
    (φ := Ass.coeff w ∘ₗ forgetExtra ∘ₗ LinearMap.mulLeft K (word (u.map Fin.castSucc)))
    (ψ := Ass.coeff w ∘ₗ LinearMap.mulLeft K (word u) ∘ₗ forgetExtra)
    (w.length + 2) (fun g hg => ?_) (fun g hg => ?_) (fun v => ?_) f
  · exact Ass.mem_degreeGE_iff_coeff.1 (forgetExtra_mem_degreeGE (m := w.length + 1)
      (Ass.mul_mem_degreeGE_right _ hg)) w (by simp)
  · exact Ass.mem_degreeGE_iff_coeff.1
      (Ass.mul_mem_degreeGE_right _ (forgetExtra_mem_degreeGE (m := w.length + 1) hg)) w (by simp)
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
  by_cases hv : v.count (Fin.last n) = 1
  · obtain ⟨p, q, rfl⟩ := exists_split_of_count hv
    have hmul : (word (u.map Fin.castSucc) : Ass K (Fin (n + 1))) *
          word (p.map Fin.castSucc ++ Fin.last n :: q.map Fin.castSucc) =
        word ((u ++ p).map Fin.castSucc ++ Fin.last n :: q.map Fin.castSucc) := by
      simp [word]
    rw [hmul, forgetExtra_word, forgetExtra_word]
    simp [word]
  · have hmul : (word (u.map Fin.castSucc) : Ass K (Fin (n + 1))) * word v =
        word (u.map Fin.castSucc ++ v) := by simp [word]
    rw [hmul, forgetExtra_word_of_count hv, mul_zero, forgetExtra_word_of_count]
    rwa [List.count_append, List.count_eq_zero.2 (last_notMem_map_castSucc u), Nat.zero_add]

theorem forgetExtra_extra : forgetExtra (extra : Ass K (Fin (n + 1))) = 1 := by
  have h := forgetExtra_word (K := K) (n := n) [] []
  simpa [word, extra] using h

end GoldmanTuraev

end
