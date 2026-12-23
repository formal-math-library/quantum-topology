import Canon.Lemmas.FusionTheory.WalkerWang.StepProduct
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Products of steps at sites that repeat

A walk may come back to a site. Each of its steps first changes an auxiliary index alone and then
acts on one member of a family and that index. An entry of the product is a sum over the indices
between the factors of a product over the sites: at each site the steps there are multiplied in
their order.

## Main definitions

* `LatticeConjectures.Modular.siteProduct`: the ordered product of the factors at one site.

## Main results

* `LatticeConjectures.Modular.prod_step_apply`: the entries of the product of the steps.
-/

namespace LatticeConjectures.Modular

variable {ι S J R : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] [Fintype J]
  [DecidableEq J] [CommSemiring R]

/-- The matrix `Q` acting on the auxiliary index alone. -/
def auxLift (Q : Matrix J J R) : Matrix ((ι → S) × J) ((ι → S) × J) R :=
  Matrix.of fun X' X => if X'.1 = X.1 then Q X'.2 X.2 else 0

/-- The product, in their order and the first one on the right, of the factors `A i` at the
site `u`. -/
def siteProduct {m : ℕ} (w : Fin m → ι) (A : Fin m → Matrix S S R) (u : ι) : Matrix S S R :=
  (List.ofFn fun i => if w i = u then A i else 1).reverse.prod

omit [Fintype ι] in
/-- The site product of one factor more at the beginning. -/
theorem siteProduct_succ {m : ℕ} (w : Fin (m + 1) → ι) (A : Fin (m + 1) → Matrix S S R) (u : ι) :
    siteProduct w A u = siteProduct (fun i => w i.succ) (fun i => A i.succ) u *
      if w 0 = u then A 0 else 1 := by
  rw [siteProduct, siteProduct, List.ofFn_succ, List.reverse_cons, List.prod_append,
    List.prod_singleton]

omit [Fintype ι] in
/-- The site product is zero when one of its factors at the site is zero. -/
theorem siteProduct_eq_zero {m : ℕ} {w : Fin m → ι} {A : Fin m → Matrix S S R} {u : ι}
    {i : Fin m} (hi : w i = u) (hA : A i = 0) : siteProduct w A u = 0 := by
  refine List.prod_eq_zero ?_
  rw [List.mem_reverse, List.mem_ofFn]
  exact ⟨i, by rw [if_pos hi, hA]⟩

omit [Fintype ι] in
/-- The site product along an injective map of sites. -/
theorem siteProduct_comp {κ : Type*} [DecidableEq κ] {f : ι → κ} (hf : Function.Injective f)
    {m : ℕ} (w : Fin m → ι) (A : Fin m → Matrix S S R) (u : ι) :
    siteProduct (fun i => f (w i)) A (f u) = siteProduct w A u := by
  simp only [siteProduct, hf.eq_iff]

omit [Fintype ι] in
/-- What the non-zero entries of all factors at a site keep, the non-zero entries of the site
product keep. -/
theorem apply_eq_of_siteProduct_ne_zero {β : Type*} (f : S → β) : ∀ {m : ℕ} (w : Fin m → ι)
    (A : Fin m → Matrix S S R) (u : ι),
    (∀ i, w i = u → ∀ y' y, A i y' y ≠ 0 → f y' = f y) →
      ∀ {y' y : S}, siteProduct w A u y' y ≠ 0 → f y' = f y := by
  intro m
  induction m with
  | zero =>
    intro w A u _ y' y h
    simp only [siteProduct, List.ofFn_zero, List.reverse_nil, List.prod_nil, Matrix.one_apply,
      ne_eq, ite_eq_right_iff, Classical.not_imp] at h
    rw [h.1]
  | succ m ih =>
    intro w A u hA y' y h
    rw [siteProduct_succ, Matrix.mul_apply] at h
    obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    refine (ih _ _ u (fun i => hA i.succ) (left_ne_zero_of_mul hz)).trans ?_
    have h0 := right_ne_zero_of_mul hz
    split_ifs at h0 with hw
    · exact hA 0 hw z y h0
    · simp only [Matrix.one_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at h0
      rw [h0.1]

omit [Fintype S] [Fintype J] [DecidableEq J] in
/-- A factor at the site `a`, read as a product over all sites. -/
theorem liftAt_apply_eq_prod (a : ι) (K : Matrix (S × J) (S × J) R) (Y X : ι → S) (k k' : J) :
    FusionTheory.liftAt a K (Y, k) (X, k') =
      ∏ u, (if a = u then (Matrix.of fun y' y => K (y', k) (y, k')) else 1) (Y u) (X u) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), if_pos rfl,
    FusionTheory.liftAt, Matrix.of_apply, Matrix.of_apply]
  by_cases h : ∀ u, u ≠ a → Y u = X u
  · rw [if_pos h, Finset.prod_eq_one fun u hu => ?_, mul_one]
    have hu' := Finset.ne_of_mem_erase hu
    rw [if_neg fun e => hu' e.symm, h u hu', Matrix.one_apply_eq]
  · rw [if_neg h]
    push Not at h
    obtain ⟨u, hu, hne⟩ := h
    refine (mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := u) ?_ ?_)).symm
    · exact Finset.mem_erase.2 ⟨hu, Finset.mem_univ u⟩
    · rw [if_neg fun e => hu e.symm, Matrix.one_apply_ne hne]

/-- **An entry of a product of steps.** The step `i` applies `Q i` to the auxiliary index and
then `K i` to the site `w i` and that index. -/
theorem prod_step_apply : ∀ {m : ℕ} (w : Fin m → ι) (K : Fin m → Matrix (S × J) (S × J) R)
    (Q : Fin m → Matrix J J R) (X' X : ι → S) (j' j : J),
    (List.ofFn fun i => FusionTheory.liftAt (w i) (K i) *
        auxLift (ι := ι) (S := S) (Q i)).reverse.prod
        (X', j') (X, j) =
      ∑ g : Fin (m + 1) → J, ∑ h : Fin m → J,
        if g 0 = j ∧ g (Fin.last m) = j' then
          (∏ i, Q i (h i) (g i.castSucc)) *
            ∏ u, siteProduct w
              (fun i => Matrix.of fun y' y => K i (y', g i.succ) (y, h i)) u (X' u) (X u)
        else 0 := by
  intro m
  induction m with
  | zero =>
    intro w K Q X' X j' j
    have hs : ∀ (g : Fin 1 → J) (h : Fin 0 → J) (u : ι), siteProduct w
        (fun i => Matrix.of fun y' y => K i (y', g i.succ) (y, h i)) u (X' u) (X u) =
          if X' u = X u then 1 else 0 := fun g h u => by
      simp [siteProduct, Matrix.one_apply]
    simp only [hs, Finset.prod_ite_zero, Finset.prod_const_one, Finset.mem_univ, forall_const,
      ← funext_iff, Finset.univ_eq_empty, Finset.prod_empty, one_mul, Fintype.sum_unique,
      List.ofFn_zero, List.reverse_nil, List.prod_nil, Matrix.one_apply]
    rw [← (Equiv.funUnique (Fin 1) J).symm.sum_comp]
    by_cases h : X' = X
    · subst h
      simp [ite_and, Finset.sum_ite_eq', eq_comm (a := j')]
    · simp [h]
  | succ m ih =>
    intro w K Q X' X j' j
    -- the factors at the sites, of the first step and of the others
    let F : J → J → ι → Matrix S S R := fun k k' u =>
      if w 0 = u then Matrix.of fun y' y => K 0 (y', k) (y, k') else 1
    let G : (Fin (m + 1) → J) → (Fin m → J) → ι → Matrix S S R := fun g h =>
      siteProduct (fun i => w i.succ)
          fun i => Matrix.of fun y' y => K i.succ (y', g i.succ) (y, h i)
    let a : (Fin (m + 1) → J) → (Fin m → J) → R := fun g h => ∏ i, Q i.succ (h i) (g i.castSucc)
    have hfirst : ∀ (Y : ι → S) (k : J), (FusionTheory.liftAt (w 0) (K 0) *
        auxLift (ι := ι) (S := S) (Q 0)) (Y, k) (X, j) =
        ∑ k', (∏ u, F k k' u (Y u) (X u)) * Q 0 k' j := by
      intro Y k
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single X]
      · exact Finset.sum_congr rfl fun k' _ => by simp [auxLift, liftAt_apply_eq_prod, F]
      · intro Z _ hZ
        simp [auxLift, hZ]
      · simp
    calc (List.ofFn fun i => FusionTheory.liftAt (w i) (K i) *
        auxLift (ι := ι) (S := S) (Q i)).reverse.prod
          (X', j') (X, j)
        = ∑ Y : ι → S, ∑ k, (∑ g, ∑ h, if g 0 = k ∧ g (Fin.last m) = j' then
            a g h * ∏ u, G g h u (X' u) (Y u) else 0) *
            ∑ k', (∏ u, F k k' u (Y u) (X u)) * Q 0 k' j := by
          rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton,
            Matrix.mul_apply, Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun k _ => by
            rw [ih, hfirst]
      _ = ∑ Y : ι → S, ∑ g, ∑ h, ∑ k', if g (Fin.last m) = j' then
            a g h * Q 0 k' j * ((∏ u, G g h u (X' u) (Y u)) * ∏ u, F (g 0) k' u (Y u) (X u))
          else 0 := by
          refine Finset.sum_congr rfl fun Y _ => ?_
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h _ => ?_
          simp only [ite_and, ite_mul, zero_mul]
          rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), Finset.mul_sum]
          split_ifs
          · exact Finset.sum_congr rfl fun k' _ => by ring
          · simp
      _ = ∑ g, ∑ h, ∑ k', if g (Fin.last m) = j' then
            a g h * Q 0 k' j * ∏ u, (G g h u * F (g 0) k' u) (X' u) (X u) else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k' _ => ?_
          split_ifs
          · simp only [Matrix.mul_apply, Fintype.prod_sum, Finset.mul_sum, Finset.prod_mul_distrib]
          · simp
      _ = _ := by
          rw [← (Fin.consEquiv fun _ : Fin (m + 1 + 1) => J).sum_comp, Fintype.sum_prod_type]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => ?_
          simp only [Fin.consEquiv_apply, Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ, ite_and]
          conv_rhs =>
            rw [Fintype.sum_eq_single j
              fun x hx => Finset.sum_eq_zero fun H _ => if_neg hx]
          simp only [if_true]
          rw [← (Fin.consEquiv fun _ : Fin (m + 1) => J).sum_comp, Fintype.sum_prod_type,
            Finset.sum_comm]
          refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun h _ => ?_
          refine if_congr Iff.rfl ?_ rfl
          simp only [a, G, F, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero,
            Fin.cons_succ, Fin.castSucc_zero, Fin.castSucc_succ, siteProduct_succ]
          ring

omit [DecidableEq ι] [Fintype ι] in
/-- A history of two indices whose first entries agree is a history of the second index and the
later entries of the first. -/
theorem sum_ite_first_eq {A : Type*} [Fintype A] [DecidableEq A] {R : Type*} [AddCommMonoid R]
    {n : ℕ} (F : (Fin (n + 1) → A × A) → R) :
    (∑ g : Fin (n + 1) → A × A, if (g 0).1 = (g 0).2 then F g else 0) =
      ∑ q : (Fin n → A) × (Fin (n + 1) → A),
        F fun i => ((Fin.cons (q.2 0) q.1 : Fin (n + 1) → A) i, q.2 i) := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  symm
  refine Finset.sum_bij (fun q _ i => ((Fin.cons (q.2 0) q.1 : Fin (n + 1) → A) i, q.2 i))
    (fun q _ => by simp) ?_ ?_ fun _ _ => rfl
  · intro q _ q' _ hq
    have hw : q.2 = q'.2 := funext fun i => congrArg (·.2) (congrFun hq i)
    refine Prod.ext (funext fun i => ?_) hw
    simpa using congrArg (·.1) (congrFun hq i.succ)
  · intro g hg
    refine ⟨(fun i => (g i.succ).1, fun i => (g i).2), Finset.mem_univ _, funext fun i => ?_⟩
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      exact Prod.ext (Finset.mem_filter.1 hg).2.symm rfl
    | succ i => simp

end LatticeConjectures.Modular
