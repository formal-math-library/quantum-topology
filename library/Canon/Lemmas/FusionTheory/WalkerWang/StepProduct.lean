import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Products of matrices that each act on one site and an auxiliary index

A matrix on pairs of a family `ι → S` and an index in `J` may act on one member of the family and
the index alone. A product of such matrices for distinct members is a sum over the indices between
the factors of a product of entries.

## Main results

* `FusionTheory.sum_prod_liftAt_diag`: the partial trace of such a product.
-/

namespace FusionTheory

variable {ι S J R : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] [Fintype J]
  [DecidableEq J] [CommSemiring R]

/-- The matrix `K` acting on the member `w` of a family and the auxiliary index. -/
def liftAt (w : ι) (K : Matrix (S × J) (S × J) R) :
    Matrix ((ι → S) × J) ((ι → S) × J) R :=
  Matrix.of fun X' X =>
    if ∀ u, u ≠ w → X'.1 u = X.1 u then K (X'.1 w, X'.2) (X.1 w, X.2) else 0

omit [DecidableEq J] in
/-- Lifting respects products. -/
theorem liftAt_mul (w : ι) (K K' : Matrix (S × J) (S × J) R) :
    liftAt w (K * K') = liftAt w K * liftAt w K' := by
  ext ⟨X', j'⟩ ⟨X, j⟩
  simp only [liftAt, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  by_cases h : ∀ u, u ≠ w → X' u = X u
  · rw [if_pos h]
    symm
    refine Finset.sum_bij_ne_zero (fun Y _ _ => Y w) (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro Y _ hY Y' _ hY' hw
      obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hY
      obtain ⟨k', -, hk'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hY'
      have a := left_ne_zero_of_mul hk
      have a' := left_ne_zero_of_mul hk'
      split_ifs at a with b
      · split_ifs at a' with b'
        · funext u
          rcases eq_or_ne u w with rfl | hu
          · exact hw
          · rw [← b u hu, b' u hu]
        · exact absurd rfl a'
      · exact absurd rfl a
    · intro y _ hy
      have h1 : ∀ u, u ≠ w → X' u = Function.update X' w y u := fun u hu => by
        rw [Function.update_of_ne hu]
      have h2 : ∀ u, u ≠ w → Function.update X' w y u = X u := fun u hu => by
        rw [Function.update_of_ne hu, h u hu]
      refine ⟨Function.update X' w y, Finset.mem_univ _, ?_, Function.update_self ..⟩
      simp only [if_pos h1, if_pos h2, Function.update_self]
      exact hy
    · intro Y _ hY
      refine Finset.sum_congr rfl fun k _ => ?_
      obtain ⟨k', -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hY
      have a := left_ne_zero_of_mul hk
      have c := right_ne_zero_of_mul hk
      split_ifs at a with b
      · split_ifs at c with e
        · rw [if_pos b, if_pos e]
        · exact absurd rfl c
      · exact absurd rfl a
  · rw [if_neg h]
    refine (Finset.sum_eq_zero fun Y _ => Finset.sum_eq_zero fun k _ => ?_).symm
    split_ifs with a c
    · exact absurd (fun u hu => (a u hu).trans (c u hu)) h
    all_goals simp

omit [Fintype S] [Fintype J] in
/-- Lifting respects the identity. -/
theorem liftAt_one (w : ι) : liftAt w (1 : Matrix (S × J) (S × J) R) = 1 := by
  ext ⟨X', j'⟩ ⟨X, j⟩
  simp only [liftAt, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : X' = X
  · subst h
    simp
  · rw [if_neg (c := X' = X ∧ j' = j) fun e => h e.1]
    split_ifs with a b
    · exact absurd (funext fun u => if hu : u = w then hu ▸ b.1 else a u hu) h
    all_goals rfl

/-- Lifting respects products of lists. -/
theorem liftAt_list_prod (w : ι) (l : List (Matrix (S × J) (S × J) R)) :
    liftAt w l.prod = (l.map (liftAt w)).prod := by
  induction l with
  | nil => simp [liftAt_one]
  | cons K l ih => rw [List.prod_cons, List.map_cons, List.prod_cons, liftAt_mul, ih]

/-- An entry of a product of lifts at distinct members, the first factor on the right, as a sum
over the indices between the factors. -/
theorem prod_liftAt_apply : ∀ {m : ℕ} (w : Fin m → ι), Function.Injective w →
    ∀ (K : Fin m → Matrix (S × J) (S × J) R) (X' X : ι → S) (j' j : J),
    ((List.ofFn fun i => liftAt (w i) (K i)).reverse.prod) (X', j') (X, j) =
      if ∀ u, (∀ i, w i ≠ u) → X' u = X u then
        ∑ g : Fin (m + 1) → J, if g 0 = j ∧ g (Fin.last m) = j' then
          ∏ i : Fin m, K i (X' (w i), g i.succ) (X (w i), g i.castSucc) else 0
      else 0 := by
  intro m
  induction m with
  | zero =>
    intro w _ K X' X j' j
    simp only [List.ofFn_zero, List.reverse_nil, List.prod_nil, Matrix.one_apply, Prod.mk.injEq,
      IsEmpty.forall_iff, forall_const, Fin.prod_univ_zero]
    rw [← (Equiv.funUnique (Fin 1) J).symm.sum_comp]
    by_cases h : X' = X
    · subst h
      simp [ite_and, Finset.sum_ite_eq', eq_comm (a := j')]
    · rw [if_neg fun e => h e.1, if_neg fun e => h (funext e)]
  | succ m ih =>
    intro w hw K X' X j' j
    have hw' : Function.Injective fun i : Fin m => w i.succ := hw.comp (Fin.succ_injective m)
    rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton,
      Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [ih _ hw']
    simp only [liftAt, Matrix.of_apply]
    rw [Finset.sum_eq_single (Function.update X (w 0) (X' (w 0)))]
    · have h2 : ∀ u, u ≠ w 0 → Function.update X (w 0) (X' (w 0)) u = X u := fun u hu =>
        Function.update_of_ne hu ..
      simp only [if_pos h2, Function.update_self]
      by_cases h : ∀ u, (∀ i, w i ≠ u) → X' u = X u
      · have h1 : ∀ u, (∀ i : Fin m, w i.succ ≠ u) →
            X' u = Function.update X (w 0) (X' (w 0)) u := by
          intro u hu
          rcases eq_or_ne u (w 0) with rfl | hne
          · rw [Function.update_self]
          · rw [Function.update_of_ne hne]
            exact h u fun i => Fin.cases hne.symm hu i
        simp only [if_pos h, if_pos h1, Finset.sum_mul, ite_mul, zero_mul]
        rw [Finset.sum_comm]
        refine Eq.trans (b := ∑ g : Fin (m + 1) → J, if g (Fin.last m) = j' then
          (∏ i : Fin m, K i.succ (X' (w i.succ), g i.succ) (X (w i.succ), g i.castSucc)) *
            K 0 (X' (w 0), g 0) (X (w 0), j) else 0) ?_ ?_
        · refine Finset.sum_congr rfl fun g _ => ?_
          simp only [ite_and]
          rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
          refine if_congr Iff.rfl (congrArg (· * _) (Finset.prod_congr rfl fun i _ => ?_)) rfl
          rw [Function.update_of_ne fun e => Fin.succ_ne_zero i (hw e)]
        · rw [← (Fin.consEquiv fun _ : Fin (m + 1 + 1) => J).sum_comp, Fintype.sum_prod_type]
          simp only [Fin.consEquiv_apply, Fin.cons_zero, ite_and, ← Fin.succ_last, Fin.cons_succ]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ _), Fin.prod_univ_succ,
            mul_comm]
          simp only [Fin.cons_succ, Fin.castSucc_zero, Fin.cons_zero, ← Fin.succ_castSucc]
      · have h1 : ¬∀ u, (∀ i : Fin m, w i.succ ≠ u) →
            X' u = Function.update X (w 0) (X' (w 0)) u := fun h1 => h fun u hu => by
          rw [h1 u fun i => hu i.succ, h2 u (hu 0).symm]
        simp [if_neg h, if_neg h1]
    · intro Y _ hY
      refine Finset.sum_eq_zero fun k _ => ?_
      split_ifs with a b
      · refine absurd (funext fun u => ?_) hY
        rcases eq_or_ne u (w 0) with rfl | hne
        · rw [Function.update_self, a (w 0) fun i e => Fin.succ_ne_zero i (hw e)]
        · rw [Function.update_of_ne hne, b u hne]
      all_goals simp
    · simp

/-- The partial trace of a product of lifts at distinct members that are all of them: a sum over
one index between each two successive factors, round the cycle. -/
theorem sum_prod_liftAt_diag {n : ℕ} (w : Fin (n + 1) → ι) (hw : Function.Bijective w)
    (K : Fin (n + 1) → Matrix (S × J) (S × J) R) (X' X : ι → S) :
    ∑ j, ((List.ofFn fun i => liftAt (w i) (K i)).reverse.prod) (X', j) (X, j) =
      ∑ h : Fin (n + 1) → J, ∏ i, K i (X' (w i), h (i + 1)) (X (w i), h i) := by
  have hoff : ∀ u, (∀ i, w i ≠ u) → X' u = X u := fun u hu =>
    absurd (hw.2 u) fun ⟨i, hi⟩ => hu i hi
  simp only [prod_liftAt_apply w hw.1 K X' X, if_pos hoff]
  rw [Finset.sum_comm, ← (Fin.snocEquiv fun _ => J).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [Fin.snocEquiv_apply, Fin.snoc_last, ite_and, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, ← Fin.castSucc_zero, Fin.snoc_castSucc]
  rw [Finset.sum_ite_eq' Finset.univ (h 0), if_pos (Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
  · rw [Fin.succ_castSucc, Fin.snoc_castSucc, ← Fin.coeSucc_eq_succ]
  · rw [Fin.succ_last, Fin.snoc_last, Fin.last_add_one]

end FusionTheory
