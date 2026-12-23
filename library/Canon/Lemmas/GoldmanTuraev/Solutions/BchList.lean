/-
The series `log (e^{x₁} ⋯ e^{xₙ})` as a nested Campbell–Hausdorff series, and its terms of degree
at most two.
-/
import Canon.GoldmanTuraev.KashiwaraVergne
import Canon.Lemmas.KashiwaraVergne.AssExtend
import Canon.Lemmas.KashiwaraVergne.FreeLie
import Canon.Lemmas.KashiwaraVergne.SubstCoeff
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# The series `log (e^{x₁} ⋯ e^{xₙ})`

The series satisfies `bch(x₁, …, x_{n+1}) = ch (x₁, bch(x₂, …, x_{n+1}))`.  Its part of degree one
is `x₁ + ⋯ + xₙ` and its part of degree two is `½ ∑_{i < j} [xᵢ, xⱼ]`.

## Main results

* `GoldmanTuraev.exp_bchList`, `GoldmanTuraev.bchList_succ`, `GoldmanTuraev.bchList_three`
* `GoldmanTuraev.coeff_single_bchList`, `GoldmanTuraev.coeff_pair_bchList`
-/

noncomputable section

namespace GoldmanTuraev

open KV GradedCompletion

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private theorem coeff_nil_gen {X : Type*} (x : X) : Ass.coeff [] (Ass.gen x : Ass K X) = 0 :=
  Ass.mem_degreeGE_one_iff.mp (Ass.gen_mem_degreeGE_one x)

/-- A product of exponentials has constant term `1`. -/
private theorem component_zero_prod_exp {X : Type*} (l : List (Ass K X)) :
    component (FreeAlgebra.gradedPart K X) 0 (l.map exp).prod = 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, component_zero_mul, component_zero_exp, ih, one_mul]

private theorem ofFn_exp_gen (n : ℕ) : (List.ofFn fun i => exp (Ass.gen i : Ass K (Fin n))) =
    (List.ofFn fun i => (Ass.gen i : Ass K (Fin n))).map exp :=
  (List.map_ofFn (f := fun i => (Ass.gen i : Ass K (Fin n))) (g := exp)).symm

/-- The exponential of the series is the product of the exponentials of the letters. -/
theorem exp_bchList (n : ℕ) :
    exp (bchList n : Ass K (Fin n)) = (List.ofFn fun i => exp (Ass.gen i : Ass K (Fin n))).prod :=
        by
  rw [bchList, exp_log]
  rw [ofFn_exp_gen]
  exact component_zero_prod_exp _

/-- The series has no constant term. -/
theorem coeff_nil_bchList (n : ℕ) : Ass.coeff [] (bchList n : Ass K (Fin n)) = 0 := by
  cases n with
  | zero =>
    have h : bchList (K := K) 0 = 0 := by
      rw [bchList, List.ofFn_zero, List.prod_nil, ← exp_zero, log_exp (map_zero _)]
    rw [h, map_zero]
  | succ n =>
    rw [bchList, List.ofFn_succ, List.prod_cons, ← exp_log (g := (List.ofFn fun i : Fin n =>
      exp (Ass.gen i.succ : Ass K (Fin (n + 1)))).prod)]
    · exact coeff_nil_ch _ _
    · rw [show (List.ofFn fun i : Fin n => exp (Ass.gen i.succ : Ass K (Fin (n + 1)))) =
        (List.ofFn fun i : Fin n => (Ass.gen i.succ : Ass K (Fin (n + 1)))).map exp from
        (List.map_ofFn (f := fun i : Fin n =>
            (Ass.gen i.succ : Ass K (Fin (n + 1)))) (g := exp)).symm]
      exact component_zero_prod_exp _

/-- **The nested form**: the first letter and the series in the other letters are put together
by the Campbell–Hausdorff series. -/
theorem bchList_succ (n : ℕ) : bchList (K := K) (n + 1) =
    ch (Ass.gen 0) (Ass.subst (fun i : Fin n => Ass.gen i.succ) (bchList n)) := by
  have hT := Ass.isFilteredAlgHom_subst (K := K) fun i : Fin n =>
      (Ass.gen i.succ : Ass K (Fin (n + 1)))
  have hprod : ∀ l : List (Ass K (Fin n)),
      Ass.subst (fun i => Ass.gen i.succ) l.prod =
        (l.map (Ass.subst fun i => Ass.gen i.succ)).prod := by
    intro l
    induction l with
    | nil => exact hT.1
    | cons a l ih => rw [List.prod_cons, hT.2.1, ih, List.map_cons, List.prod_cons]
  rw [ch, ← hT.map_exp (coeff_nil_bchList n), exp_bchList, hprod, List.map_ofFn]
  rw [bchList, List.ofFn_succ, List.prod_cons]
  congr 4
  funext i
  show exp (Ass.gen i.succ) = Ass.subst (fun i => Ass.gen i.succ) (exp (Ass.gen i))
  rw [hT.map_exp (coeff_nil_gen i),
    Ass.subst_gen_of_coeff_nil (b := fun i : Fin n => Ass.gen i.succ) (coeff_nil_gen _)]

/-- In three letters the series is `ch (x, ch (y, z))`. -/
theorem bchList_three :
    bchList (K := K) 3 = ch (Ass.gen 0) (ch (Ass.gen 1) (Ass.gen 2)) := by
  rw [bchList_succ]
  congr 1
  rw [bchList_succ 1,
    (Ass.isFilteredAlgHom_subst _).map_ch (coeff_nil_gen _)
      ((Ass.isFilteredAlgHom_subst _).coeff_nil (coeff_nil_bchList 1))]
  have h1 : bchList (K := K) 1 = Ass.gen 0 := by
    simp [bchList,
        log_exp (Ass.component_zero_eq_zero_iff.mpr (coeff_nil_gen (K := K) (0 : Fin 1)))]
  rw [h1, Ass.subst_gen_of_coeff_nil (b := fun i : Fin 1 => Ass.gen i.succ) (coeff_nil_gen _),
    Ass.subst_gen_of_coeff_nil (b := fun i : Fin 2 => Ass.gen i.succ) (coeff_nil_gen _),
    Ass.subst_gen_of_coeff_nil (b := fun i : Fin 2 => Ass.gen i.succ) (coeff_nil_gen _)]
  rfl

/-- The part of degree one is the sum of the letters. -/
theorem coeff_single_bchList : ∀ {n : ℕ} (i : Fin n),
    Ass.coeff [i] (bchList n : Ass K (Fin n)) = 1
  | 0, i => i.elim0
  | n + 1, i => by
    rw [bchList_succ, coeff_ch_of_length_lt_three (coeff_nil_gen _)
      ((Ass.isFilteredAlgHom_subst _).coeff_nil (coeff_nil_bchList n)) (by simp),
      Ass.coeff_single_subst fun p => coeff_nil_gen _]
    have h : ∀ f g : Ass K (Fin (n + 1)), Ass.coeff [] f = 0 → Ass.coeff [] g = 0 →
        Ass.coeff [i] (f * g) = 0 := fun f g hf hg => by
      rw [Ass.coeff_mul]
      simp [Finset.sum_range_succ, hf, hg]
    rw [h _ _ (coeff_nil_gen _) ((Ass.isFilteredAlgHom_subst _).coeff_nil (coeff_nil_bchList n)),
      h _ _ ((Ass.isFilteredAlgHom_subst _).coeff_nil (coeff_nil_bchList n)) (coeff_nil_gen _)]
    cases i using Fin.cases with
    | zero => simp [Ass.coeff_gen, (Fin.succ_ne_zero _).symm]
    | succ i => simp [Ass.coeff_gen, Fin.succ_ne_zero, coeff_single_bchList]

/-- The part of degree two is `½ ∑_{i < j} [xᵢ, xⱼ]`. -/
theorem coeff_pair_bchList : ∀ {n : ℕ} (i j : Fin n),
    Ass.coeff [i, j] (bchList n : Ass K (Fin n)) =
      if i < j then 1 / 2 else if j < i then -(1 / 2) else 0
  | 0, i, _ => i.elim0
  | n + 1, i, j => by
    have hb := (Ass.isFilteredAlgHom_subst (K := K) fun i : Fin n =>
      (Ass.gen i.succ : Ass K (Fin (n + 1)))).coeff_nil (coeff_nil_bchList n)
    have hmul : ∀ f g : Ass K (Fin (n + 1)), Ass.coeff [] f = 0 → Ass.coeff [] g = 0 →
        Ass.coeff [i, j] (f * g) = Ass.coeff [i] f * Ass.coeff [j] g := fun f g hf hg => by
      rw [Ass.coeff_mul]
      simp [Finset.sum_range_succ, hf, hg]
    rw [bchList_succ, coeff_ch_of_length_lt_three (coeff_nil_gen _) hb (by simp),
      hmul _ _ (coeff_nil_gen _) hb, hmul _ _ hb (coeff_nil_gen _),
      Ass.coeff_pair_subst fun p => coeff_nil_gen _, Ass.coeff_single_subst fun p =>
          coeff_nil_gen _,
      Ass.coeff_single_subst fun p => coeff_nil_gen _]
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp [Ass.coeff_gen, (Fin.succ_ne_zero _).symm]
      | succ j =>
        simp [Ass.coeff_gen, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, coeff_single_bchList,
          Fin.succ_pos]
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        simp [Ass.coeff_gen, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, coeff_single_bchList,
          Fin.succ_pos]
      | succ j =>
        simp [Ass.coeff_gen, Fin.succ_ne_zero, coeff_single_bchList, coeff_pair_bchList]

end GoldmanTuraev

end
