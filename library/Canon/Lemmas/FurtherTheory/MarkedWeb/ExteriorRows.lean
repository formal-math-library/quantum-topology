import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-!
# Koszul differentials on the ordered monomials of an exterior algebra

The exterior algebra of a free module with a linearly ordered basis has the ordered monomials
`e_S` as a basis.  The operator `x ↦ a ∧ x + c ⌟ x` takes `e_S` to the sum over the basis
vectors `r` of `± a_r e_{S + r}` for `r` outside `S` and of `± c_r e_{S - r}` for `r` in `S`, the
sign being `(-1)` to the number of members of `S` before `r`.

## Main results

* `FurtherTheory.ExteriorRows.koszul_monomial`: the differential on monomials.
* `FurtherTheory.ExteriorRows.mem_evenOdd_iff`: the even and the odd part.
-/

open scoped symmDiff

namespace FurtherTheory.ExteriorRows

variable {R M I : Type*} [LinearOrder I] [CommRing R] [AddCommGroup M] [Module R M]
  (b : Module.Basis I R M)

/-- A monomial is the product of its basis vectors in their order. -/
theorem monomial_eq_prod (S : Finset I) :
    b.ExteriorAlgebra S = (S.sort.map fun r => ExteriorAlgebra.ι R (b r)).prod := by
  have h : (List.ofFn fun i : Fin S.card => ExteriorAlgebra.ι R (b (S.orderEmbOfFin rfl i))) =
      S.sort.map fun r => ExteriorAlgebra.ι R (b r) :=
    List.ext_getElem (by simp) fun i _ _ => by simp [Finset.orderEmbOfFin_apply]
  rw [ExteriorAlgebra.basis_apply, ← h]
  exact ExteriorAlgebra.ιMulti_apply _

/-- The monomial of the empty set is the unit. -/
theorem monomial_empty : b.ExteriorAlgebra ∅ = 1 := by
  simp [monomial_eq_prod]

/-- The first basis vector splits off a monomial. -/
theorem monomial_insert {s : I} {S : Finset I} (h : ∀ r ∈ S, s < r) :
    b.ExteriorAlgebra (insert s S) = ExteriorAlgebra.ι R (b s) * b.ExteriorAlgebra S := by
  rw [monomial_eq_prod, monomial_eq_prod, Finset.sort_insert _ (fun r hr => (h r hr).le)
    fun hs => lt_irrefl _ (h s hs), List.map_cons, List.prod_cons]

/-- The sign of a basis vector against a monomial. -/
def sign (r : I) (S : Finset I) : R := (-1) ^ (S.filter (· < r)).card

variable (R) in
/-- The sign against a monomial with one more basis vector. -/
theorem sign_insert {s r : I} {S : Finset I} (hs : s ∉ S) :
    sign r (insert s S) = (if s < r then -1 else 1) * sign (R := R) r S := by
  rw [sign, sign, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem fun h' => hs (Finset.mem_of_mem_filter _ h'), pow_succ']
  · rw [one_mul]

variable (R) in
/-- The first basis vector has the sign one. -/
theorem sign_of_le {r : I} {S : Finset I} (h : ∀ t ∈ S, r ≤ t) : sign (R := R) r S = 1 := by
  rw [sign, Finset.filter_eq_empty_iff.2 fun t ht => not_lt.2 (h t ht), Finset.card_empty, pow_zero]

/-- The product of a basis vector and a monomial. -/
theorem ι_mul_monomial (r : I) (S : Finset I) :
    ExteriorAlgebra.ι R (b r) * b.ExteriorAlgebra S =
      if r ∈ S then 0 else sign (R := R) r S • b.ExteriorAlgebra (insert r S) := by
  induction S using Finset.induction_on_min with
  | empty => simpa [sign] using (monomial_insert b (s := r) (S := ∅) (by simp)).symm
  | insert s S hs ih =>
    have hn : s ∉ S := fun h => lt_irrefl _ (hs s h)
    rcases lt_trichotomy r s with h | rfl | h
    · have hr : ∀ t ∈ insert s S, r < t := fun t ht =>
        (Finset.mem_insert.1 ht).elim (fun e => e ▸ h) fun ht => h.trans (hs t ht)
      rw [if_neg fun h' => lt_irrefl _ (hr r h'), sign_of_le R fun t ht => (hr t ht).le, one_smul,
        monomial_insert b hr]
    · rw [if_pos (Finset.mem_insert_self _ _), monomial_insert b hs, ← mul_assoc,
        ExteriorAlgebra.ι_sq_zero, zero_mul]
    · have hswap : ExteriorAlgebra.ι R (b r) * ExteriorAlgebra.ι R (b s) =
          -(ExteriorAlgebra.ι R (b s) * ExteriorAlgebra.ι R (b r)) :=
        eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
      rw [monomial_insert b hs, ← mul_assoc, hswap, neg_mul, mul_assoc, ih]
      by_cases hr : r ∈ S
      · simp [hr]
      · have hsr : ∀ t ∈ insert r S, s < t := fun t ht =>
          (Finset.mem_insert.1 ht).elim (fun e => e ▸ h) (hs t)
        rw [if_neg hr, if_neg (by simp [hr, h.ne']), Finset.insert_comm, monomial_insert b hsr,
          sign_insert R hn, if_pos h, mul_smul_comm, neg_one_mul, neg_smul]

/-- The contraction of a monomial with a coordinate. -/
theorem contractLeft_monomial (r : I) (S : Finset I) :
    CliffordAlgebra.contractLeft (b.coord r) (b.ExteriorAlgebra S) =
      if r ∈ S then sign (R := R) r S • b.ExteriorAlgebra (S.erase r) else 0 := by
  induction S using Finset.induction_on_min with
  | empty => rw [monomial_empty]; simp
  | insert s S hs ih =>
    have hn : s ∉ S := fun h => lt_irrefl _ (hs s h)
    have hd : CliffordAlgebra.contractLeft (b.coord r)
        (ExteriorAlgebra.ι R (b s) * b.ExteriorAlgebra S) =
        b.coord r (b s) • b.ExteriorAlgebra S - ExteriorAlgebra.ι R (b s) *
          CliffordAlgebra.contractLeft (b.coord r) (b.ExteriorAlgebra S) :=
      CliffordAlgebra.contractLeft_ι_mul _ _ _
    rw [monomial_insert b hs, hd, ih, b.coord_apply, b.repr_self, Finsupp.single_apply,
      sign_insert R hn]
    rcases eq_or_ne s r with rfl | h
    · rw [if_pos rfl, if_neg hn, if_pos (Finset.mem_insert_self _ _), mul_zero, sub_zero,
        Finset.erase_insert hn, if_neg (lt_irrefl _), sign_of_le R fun t ht => (hs t ht).le,
        one_mul]
    · rw [if_neg h, zero_smul, zero_sub]
      by_cases hr : r ∈ S
      · rw [if_pos hr, if_pos (Finset.mem_insert_of_mem hr), Finset.erase_insert_of_ne h,
          monomial_insert b fun t ht => hs t (Finset.mem_of_mem_erase ht), if_pos (hs r hr),
          mul_smul_comm, neg_one_mul, neg_smul]
      · rw [if_neg hr, if_neg (by simp [hr, h.symm]), mul_zero, neg_zero]

/-- **The Koszul differential** of a monomial. -/
theorem koszul_monomial [Fintype I] (a c : I → R) (S : Finset I) :
    ExteriorAlgebra.ι R (∑ r, a r • b r) * b.ExteriorAlgebra S +
        CliffordAlgebra.contractLeft (∑ r, c r • b.coord r) (b.ExteriorAlgebra S) =
      ∑ r, (sign r S * if r ∈ S then c r else a r) • b.ExteriorAlgebra (S ∆ {r}) := by
  rw [map_sum, map_sum, Finset.sum_mul, LinearMap.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_mul_assoc, ι_mul_monomial,
    contractLeft_monomial]
  by_cases h : r ∈ S
  · rw [if_pos h, if_pos h, if_pos h, smul_zero, zero_add, smul_smul, mul_comm,
      show S ∆ {r} = S.erase r by ext x; simp [Finset.mem_symmDiff]; grind]
  · rw [if_neg h, if_neg h, if_neg h, smul_zero, add_zero, smul_smul, mul_comm,
      show S ∆ {r} = insert r S by ext x; simp [Finset.mem_symmDiff]; grind]

/-- The parity of a monomial. -/
theorem monomial_mem_evenOdd (S : Finset I) :
    b.ExteriorAlgebra S ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) (S.card : ZMod 2) := by
  induction S using Finset.induction_on_min with
  | empty =>
    rw [monomial_empty, Finset.card_empty, Nat.cast_zero]
    exact SetLike.GradedOne.one_mem (A := CliffordAlgebra.evenOdd (0 : QuadraticForm R M))
  | insert s S hs ih =>
    rw [monomial_insert b hs, Finset.card_insert_of_notMem fun h => lt_irrefl _ (hs s h),
      Nat.cast_succ, add_comm]
    exact SetLike.mul_mem_graded (A := CliffordAlgebra.evenOdd (0 : QuadraticForm R M))
      (CliffordAlgebra.ι_mem_evenOdd_one _ _) ih

/-- **The even and the odd part** through the coefficients of the monomials. -/
theorem mem_evenOdd_iff [Fintype I] (ε : ZMod 2) (x : ExteriorAlgebra R M) :
    x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) ε ↔
      ∀ S : Finset I, (S.card : ZMod 2) ≠ ε → b.ExteriorAlgebra.repr x S = 0 := by
  classical
  let P : ZMod 2 → ExteriorAlgebra R M := fun δ =>
    ∑ S : Finset I with (S.card : ZMod 2) = δ, b.ExteriorAlgebra.repr x S • b.ExteriorAlgebra S
  have hmem : ∀ δ, P δ ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) δ := fun δ =>
    Submodule.sum_mem _ fun S hS => Submodule.smul_mem _ _
      ((Finset.mem_filter.1 hS).2 ▸ monomial_mem_evenOdd b S)
  have hrepr : ∀ S : Finset I, b.ExteriorAlgebra.repr (P (S.card : ZMod 2)) S =
      b.ExteriorAlgebra.repr x S := fun S => by
    simp [P, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq']
  have hsum : ∀ ε : ZMod 2, x = P ε + P (ε + 1) := fun ε => by
    conv_lhs => rw [← b.ExteriorAlgebra.sum_repr x]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      fun S : Finset I => (S.card : ZMod 2) = ε]
    congr 2
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    generalize (S.card : ZMod 2) = δ
    revert δ ε
    decide
  have hdis : ∀ ε : ZMod 2, Disjoint (CliffordAlgebra.evenOdd (0 : QuadraticForm R M) ε)
      (CliffordAlgebra.evenOdd (0 : QuadraticForm R M) (ε + 1)) := fun ε => by
    have h := (CliffordAlgebra.evenOdd_isCompl (0 : QuadraticForm R M)).disjoint
    fin_cases ε
    · exact h
    · exact h.symm
  refine ⟨fun hx S hS => ?_, fun h => ?_⟩
  · have h0 : P (ε + 1) = 0 := Submodule.disjoint_def.1 (hdis ε) _ (by
      rw [eq_sub_of_add_eq' (hsum ε).symm]
      exact Submodule.sub_mem _ hx (hmem ε)) (hmem _)
    have h1 : ∀ δ ε : ZMod 2, δ ≠ ε → δ = ε + 1 := by decide
    rw [← hrepr, h1 _ _ hS, h0]
    simp
  · have h0 : P (ε + 1) = 0 := Finset.sum_eq_zero fun S hS => by
      rw [h S fun h' => ?_, zero_smul]
      rw [(Finset.mem_filter.1 hS).2] at h'
      simp at h'
    rw [hsum ε, h0, add_zero]
    exact hmem ε

end FurtherTheory.ExteriorRows
