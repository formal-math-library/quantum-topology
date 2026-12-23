import Canon.Lemmas.KLR.PermWord
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# The basis of `R(ν)` is homogeneous

For a reduced word `l` with permutation `v`, the product `τ_l 1_i` lies in `1_{i ∘ v⁻¹} R(ν) 1_i`
(`KLRAlgebra.idem_mul_tauWord_mul_idem`) and is homogeneous of degree
`-∑ i_p · i_q`, the sum over the inversions `p < q` of `v`
(`KLRAlgebra.tauWord_mul_idem_mem_grading`); the exponent is `KLRAlgebra.invPairing`. So the
elements `τ_v x^e 1_i` of the basis of `Canon.Lemmas.KLR.PermWord` are homogeneous
(`KLRAlgebra.tauWord_mul_dotMonomial_mul_idem_mem_grading`), and those with `i ∘ v⁻¹ = j` of
degree `N` form a basis of the component `1_j R(ν)_N 1_i` (`KLRAlgebra.idemGradedBasis`). As
these components are finite-dimensional when the dots have positive degree, the basis theorem
holds for every choice of reduced words of the permutations
(`KLRAlgebra.basisOfReducedWords`).
-/

universe u v

open MvPolynomial

open Garside.Perm (invCount inversions mem_inversions invCount_one)

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k]

section Perm

variable {m : ℕ}

/-- If exchanging the values `a`, `a + 1` of `v` creates an inversion, then `a` stands to the
left of `a + 1` in `v`. -/
theorem lt_of_invCount_swap_mul {a b : Fin m} (hab : b.1 = a.1 + 1) (v : Equiv.Perm (Fin m))
    (h : invCount (Equiv.swap a b * v) = invCount v + 1) : v.symm a < v.symm b := by
  by_contra hcon
  have hne : v.symm a ≠ v.symm b := fun h1 => by
    have h2 := congrArg Fin.val (v.symm.injective h1)
    omega
  have h1 : (Equiv.swap a b * v).symm a < (Equiv.swap a b * v).symm b := by
    change v.symm ((Equiv.swap a b).symm a) < v.symm ((Equiv.swap a b).symm b)
    rw [Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact lt_of_le_of_ne (not_lt.1 hcon) (Ne.symm hne)
  have h2 := invCount_swap_mul_of_lt hab _ h1
  rw [← mul_assoc, Equiv.swap_mul_self, one_mul] at h2
  omega

/-- The letters of a reduced word are crossings of the `m` strands. -/
theorem lt_of_mem_of_invCount_wordPerm_eq {l : List ℕ}
    (hred : invCount (wordPerm m l) = l.length) : ∀ a ∈ l, a + 1 < m := by
  induction l with
  | nil => exact fun a ha => absurd ha List.not_mem_nil
  | cons b l ih =>
    have h1 := invCount_adjSwap_mul_le m b (wordPerm m l)
    have h2 := invCount_wordPerm_le m l
    rw [wordPerm_cons, List.length_cons] at hred
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · by_contra hcon
      rw [adjSwap, dif_neg hcon, one_mul] at hred
      omega
    · exact ih (by omega) a ha

/-- The sum of `c (i p) (i q)` over the inversions `p < q` of the permutation `v`: minus the
degree of the crossings `τ_v 1_i`. -/
def invPairing (c : I → I → ℤ) (i : Fin m → I) (v : Equiv.Perm (Fin m)) : ℤ :=
  ∑ a : Fin m, ∑ b : Fin m, if a < b ∧ v b < v a then c (i a) (i b) else 0

/-- The pairing of a permutation `v` is the sum of `c (i p) (i q)` over the inversions `(p, q)` of
`v`. -/
theorem invPairing_eq_sum_inversions (c : I → I → ℤ) (i : Fin m → I)
    (v : Equiv.Perm (Fin m)) :
    invPairing c i v = ∑ p ∈ inversions v, c (i p.1) (i p.2) := by
  rw [invPairing, inversions, Finset.sum_filter, ← Finset.univ_product_univ,
    Finset.sum_product]

/-- The pairing of the identity permutation is zero. -/
theorem invPairing_one (c : I → I → ℤ) (i : Fin m → I) : invPairing c i 1 = 0 := by
  rw [invPairing_eq_sum_inversions]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [mem_inversions] at hp
  exact absurd hp.2 (lt_asymm hp.1)

/-- Exchanging two neighbouring values that stand in order adds the pairing of the colours at
their positions. -/
theorem invPairing_swap_mul (c : I → I → ℤ) (i : Fin m → I) {a b : Fin m}
    (hab : b.1 = a.1 + 1) (v : Equiv.Perm (Fin m)) (h : v.symm a < v.symm b) :
    invPairing c i (Equiv.swap a b * v) =
      c (i (v.symm a)) (i (v.symm b)) + invPairing c i v := by
  rw [invPairing_eq_sum_inversions, invPairing_eq_sum_inversions,
    inversions_swap_mul_of_lt hab v h, Finset.sum_insert (notMem_inversions_of_lt hab v)]

end Perm

section Graded

variable (Q : I → I → MvPolynomial (Fin 2) k) {ν : Multiset I} (c : I → I → ℤ)

/-- The product of crossings along a word with permutation `v` takes `1_i` to
`1_{i ∘ v⁻¹}`. -/
theorem idem_mul_tauWord_mul_idem (l : List ℕ) (i : Seq ν) :
    idem Q (i.comp (wordPerm (Multiset.card ν) l)⁻¹) * (tauWord Q l * idem Q i) =
      tauWord Q l * idem Q i := by
  induction l with
  | nil => rw [wordPerm_nil, inv_one, Seq.comp_one, tauWord_nil, one_mul, idem_mul_idem]
  | cons a l ih =>
    by_cases ha : a < Multiset.card ν - 1
    · have h1 : i.comp (wordPerm (Multiset.card ν) (a :: l))⁻¹ =
          (i.comp (wordPerm (Multiset.card ν) l)⁻¹).swap ⟨a, ha⟩ := by
        rw [wordPerm_cons, mul_inv_rev, adjSwap_of_lt (by omega), Equiv.swap_inv,
          Seq.swap_eq_comp, Seq.comp_comp]
        rfl
      have h2 : tauWord Q (a :: l) * idem Q i =
          idem Q ((i.comp (wordPerm (Multiset.card ν) l)⁻¹).swap ⟨a, ha⟩) *
            (crossSum Q ⟨a, ha⟩ * (tauWord Q l * idem Q i)) := by
        calc tauWord Q (a :: l) * idem Q i
            = tau Q ν a * (idem Q (i.comp (wordPerm (Multiset.card ν) l)⁻¹) *
                (tauWord Q l * idem Q i)) := by rw [ih, tauWord_cons, mul_assoc]
          _ = _ := by
            rw [← mul_assoc, tau_of_lt Q ha, crossSum_mul_idem_comm, mul_assoc]
      rw [h1, h2, ← mul_assoc, idem_mul_idem]
    · rw [tauWord_cons, tau_of_not_lt Q ha, zero_mul, zero_mul, mul_zero]

/-- The product of crossings along a reduced word with permutation `v`, on the strands
coloured by `i`, is homogeneous of degree `-∑ i_p · i_q`, the sum over the inversions `p < q`
of `v`. -/
theorem tauWord_mul_idem_mem_grading {l : List ℕ}
    (hred : invCount (wordPerm (Multiset.card ν) l) = l.length) (i : Seq ν) :
    tauWord Q l * idem Q i ∈
      grading c Q ν (-invPairing c i (wordPerm (Multiset.card ν) l)) := by
  induction l with
  | nil =>
    rw [tauWord_nil, one_mul, wordPerm_nil, invPairing_one, neg_zero]
    exact idem_mem_grading c Q ν i
  | cons a l ih =>
    have h1 := invCount_adjSwap_mul_le (Multiset.card ν) a (wordPerm (Multiset.card ν) l)
    have h2 := invCount_wordPerm_le (Multiset.card ν) l
    rw [wordPerm_cons, List.length_cons] at hred
    have hl : invCount (wordPerm (Multiset.card ν) l) = l.length := by omega
    have ha : a + 1 < Multiset.card ν := by
      by_contra hcon
      rw [adjSwap, dif_neg hcon, one_mul] at hred
      omega
    have ha' : a < Multiset.card ν - 1 := by omega
    rw [adjSwap_of_lt ha] at hred
    have hlt := lt_of_invCount_swap_mul rfl _ (hred.trans (by rw [hl]))
    have key : tauWord Q (a :: l) * idem Q i =
        cross Q ⟨a, ha'⟩ (i.comp (wordPerm (Multiset.card ν) l)⁻¹) *
          (tauWord Q l * idem Q i) := by
      calc tauWord Q (a :: l) * idem Q i
          = tau Q ν a * (idem Q (i.comp (wordPerm (Multiset.card ν) l)⁻¹) *
              (tauWord Q l * idem Q i)) := by
            rw [idem_mul_tauWord_mul_idem Q l i, tauWord_cons, mul_assoc]
        _ = _ := by rw [← mul_assoc, tau_of_lt Q ha', crossSum_mul_idem]
    have hdeg : -invPairing c i (wordPerm (Multiset.card ν) (a :: l)) =
        -c ((i.comp (wordPerm (Multiset.card ν) l)⁻¹) (lo ⟨a, ha'⟩))
            ((i.comp (wordPerm (Multiset.card ν) l)⁻¹) (hi ⟨a, ha'⟩)) +
          -invPairing c i (wordPerm (Multiset.card ν) l) := by
      rw [wordPerm_cons, adjSwap_of_lt ha, invPairing_swap_mul c i rfl _ hlt, neg_add]
      rfl
    rw [key, hdeg]
    exact mul_mem_grading c Q ν (cross_mem_grading c Q ν ⟨a, ha'⟩ _) (ih hl)

/-- A power of a dot on the strands coloured by `i` is homogeneous. -/
theorem dotSum_pow_mul_idem_mem_grading (b : Fin (Multiset.card ν)) (n : ℕ) (i : Seq ν) :
    dotSum Q b ^ n * idem Q i ∈ grading c Q ν (n * c (i b) (i b)) := by
  induction n with
  | zero =>
    rw [pow_zero, one_mul, Nat.cast_zero, zero_mul]
    exact idem_mem_grading c Q ν i
  | succ n ih =>
    have h : dotSum Q b ^ (n + 1) * idem Q i = dotSum Q b ^ n * idem Q i * dot Q b i := by
      rw [pow_succ, mul_assoc, dotSum_mul_idem, mul_assoc, idem_mul_dot]
    rw [h, Nat.cast_succ, add_mul, one_mul]
    exact mul_mem_grading c Q ν ih (dot_mem_grading c Q ν b i)

/-- The idempotents commute with the monomials in the dots. -/
theorem idem_mul_dotMonomial_comm (i : Seq ν) (e : Fin (Multiset.card ν) →₀ ℕ) :
    idem Q i * dotMonomial Q e = dotMonomial Q e * idem Q i := by
  refine (Commute.list_prod_right _ _ fun x hx => ?_).eq
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
  exact Commute.pow_right (dotSum_mul_idem_comm Q b i).symm _

/-- The monomial `x^e 1_i` is homogeneous of degree `∑_b e_b (i_b · i_b)`. -/
theorem dotMonomial_mul_idem_mem_grading (e : Fin (Multiset.card ν) →₀ ℕ) (i : Seq ν) :
    dotMonomial Q e * idem Q i ∈ grading c Q ν (∑ b, (e b : ℤ) * c (i b) (i b)) := by
  have key : ∀ L : List (Fin (Multiset.card ν)),
      (L.map fun b => dotSum Q b ^ e b).prod * idem Q i ∈
        grading c Q ν (L.map fun b => (e b : ℤ) * c (i b) (i b)).sum := by
    intro L
    induction L with
    | nil =>
      simp only [List.map_nil, List.prod_nil, one_mul, List.sum_nil]
      exact idem_mem_grading c Q ν i
    | cons b L ih =>
      have hcomm : idem Q i * ((L.map fun b => dotSum Q b ^ e b).prod * idem Q i) =
          (L.map fun b => dotSum Q b ^ e b).prod * idem Q i := by
        rw [← mul_assoc, (Commute.list_prod_right _ _ fun x hx => by
          obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
          exact Commute.pow_right (dotSum_mul_idem_comm Q b i).symm _).eq, mul_assoc,
          idem_mul_idem]
      have h : (List.map (fun b => dotSum Q b ^ e b) (b :: L)).prod * idem Q i =
          dotSum Q b ^ e b * idem Q i * ((L.map fun b => dotSum Q b ^ e b).prod * idem Q i) := by
        rw [List.map_cons, List.prod_cons, mul_assoc, mul_assoc, hcomm]
      rw [h, List.map_cons, List.sum_cons]
      exact mul_mem_grading c Q ν (dotSum_pow_mul_idem_mem_grading Q c b (e b) i) ih
  rw [Fin.sum_univ_def]
  exact key _

/-- The degree `∑_b e_b (i_b · i_b) - ∑ i_p · i_q` of the product `τ_v x^e 1_i`, the second sum
over the inversions `p < q` of `v`. -/
def basisDegree {m : ℕ} (c : I → I → ℤ) (i : Fin m → I) (v : Equiv.Perm (Fin m))
    (e : Fin m →₀ ℕ) : ℤ :=
  ∑ b, (e b : ℤ) * c (i b) (i b) - invPairing c i v

/-- The product `τ_l x^e 1_i` is the product of `τ_l 1_i` and `x^e 1_i`. -/
theorem tauWord_mul_dotMonomial_mul_idem_eq (l : List ℕ) (e : Fin (Multiset.card ν) →₀ ℕ)
    (i : Seq ν) :
    tauWord Q l * dotMonomial Q e * idem Q i =
      tauWord Q l * idem Q i * (dotMonomial Q e * idem Q i) := by
  rw [mul_assoc (tauWord Q l) (idem Q i), ← mul_assoc (idem Q i), idem_mul_dotMonomial_comm,
    mul_assoc (dotMonomial Q e), idem_mul_idem, mul_assoc]

/-- The product `τ_l x^e 1_i` along a reduced word `l` with permutation `v` is homogeneous of
degree `∑_b e_b (i_b · i_b) - ∑ i_p · i_q`, the second sum over the inversions of `v`. -/
theorem tauWord_mul_dotMonomial_mul_idem_mem_grading {l : List ℕ}
    (hred : invCount (wordPerm (Multiset.card ν) l) = l.length)
    (e : Fin (Multiset.card ν) →₀ ℕ) (i : Seq ν) :
    tauWord Q l * dotMonomial Q e * idem Q i ∈
      grading c Q ν (basisDegree c i (wordPerm (Multiset.card ν) l) e) := by
  rw [tauWord_mul_dotMonomial_mul_idem_eq, basisDegree, sub_eq_neg_add]
  exact mul_mem_grading c Q ν (tauWord_mul_idem_mem_grading Q c hred i)
    (dotMonomial_mul_idem_mem_grading Q c e i)

/-- The product `τ_l x^e 1_i` along a word with permutation `v` lies in
`1_{i ∘ v⁻¹} R(ν) 1_i`. -/
theorem idem_mul_tauWord_mul_dotMonomial_mul_idem (l : List ℕ)
    (e : Fin (Multiset.card ν) →₀ ℕ) (i : Seq ν) :
    idem Q (i.comp (wordPerm (Multiset.card ν) l)⁻¹) *
        (tauWord Q l * dotMonomial Q e * idem Q i) * idem Q i =
      tauWord Q l * dotMonomial Q e * idem Q i := by
  rw [mul_assoc, mul_assoc (tauWord Q l * dotMonomial Q e), idem_mul_idem,
    tauWord_mul_dotMonomial_mul_idem_eq, ← mul_assoc, idem_mul_tauWord_mul_idem]

/-- The component `1_j R(ν)_N 1_i` of `R(ν)`: the elements `u` of degree `N` with
`1_j u 1_i = u`. -/
def idemGraded (j i : Seq ν) (N : ℤ) : Submodule k (KLRAlgebra Q ν) where
  carrier := {u | idem Q j * u * idem Q i = u ∧ u ∈ grading c Q ν N}
  add_mem' := by
    rintro u u' ⟨hu, hu'⟩ ⟨hv, hv'⟩
    exact ⟨by rw [mul_add, add_mul, hu, hv], add_mem hu' hv'⟩
  zero_mem' := ⟨by rw [mul_zero, zero_mul], zero_mem _⟩
  smul_mem' := by
    rintro a u ⟨hu, hu'⟩
    exact ⟨by rw [mul_smul_comm, smul_mul_assoc, hu], Submodule.smul_mem _ a hu'⟩

end Graded

section Pieces

variable (Q : I → I → MvPolynomial (Fin 2) k) {ν : Multiset I} (c : I → I → ℤ)
  {W : Equiv.Perm (Fin (Multiset.card ν)) → List ℕ}

/-- For reduced words `W v` of the permutations `v`, the product `τ_{W v} x^e 1_i` lies in the
component `1_{i ∘ v⁻¹} R(ν)_N 1_i` of its degree `N`. -/
theorem tauWord_mul_dotMonomial_mul_idem_mem_idemGraded
    (hW : ∀ v, wordPerm (Multiset.card ν) (W v) = v) (hWred : ∀ v, (W v).length = invCount v)
    (v : Equiv.Perm (Fin (Multiset.card ν))) (e : Fin (Multiset.card ν) →₀ ℕ) (i : Seq ν) :
    tauWord Q (W v) * dotMonomial Q e * idem Q i ∈
      idemGraded Q c (i.comp v⁻¹) i (basisDegree c i v e) := by
  refine ⟨?_, ?_⟩
  · have h := idem_mul_tauWord_mul_dotMonomial_mul_idem Q (W v) e i
    rwa [hW] at h
  · have h := tauWord_mul_dotMonomial_mul_idem_mem_grading Q c (l := W v)
      (by rw [hW, hWred]) e i
    rwa [hW] at h

variable [Fact (IsHomogeneous c Q)]

/-- If the products `τ_{W v} x^e 1_i` along reduced words form a basis of `R(ν)`, the component
`1_j R(ν)_N 1_i` is spanned by those with `i ∘ v⁻¹ = j` of degree `N`. -/
theorem idemGraded_eq_span
    (hW : ∀ v, wordPerm (Multiset.card ν) (W v) = v) (hWred : ∀ v, (W v).length = invCount v)
    (B : Module.Basis (Equiv.Perm (Fin (Multiset.card ν)) × (Fin (Multiset.card ν) →₀ ℕ) × Seq ν)
      k (KLRAlgebra Q ν))
    (hB : ∀ p, B p = tauWord Q (W p.1) * dotMonomial Q p.2.1 * idem Q p.2.2)
    (j i : Seq ν) (N : ℤ) :
    idemGraded Q c j i N = Submodule.span k
      ((fun q : Equiv.Perm (Fin (Multiset.card ν)) × (Fin (Multiset.card ν) →₀ ℕ) =>
        tauWord Q (W q.1) * dotMonomial Q q.2 * idem Q i) ''
        {q | i.comp q.1⁻¹ = j ∧ basisDegree c i q.1 q.2 = N}) := by
  classical
  refine le_antisymm (fun u hu => ?_) (Submodule.span_le.2 ?_)
  · set S := Submodule.span k
      ((fun q : Equiv.Perm (Fin (Multiset.card ν)) × (Fin (Multiset.card ν) →₀ ℕ) =>
        tauWord Q (W q.1) * dotMonomial Q q.2 * idem Q i) ''
        {q | i.comp q.1⁻¹ = j ∧ basisDegree c i q.1 q.2 = N}) with hS
    have key : ∀ p, GradedAlgebra.proj (grading c Q ν) N (idem Q j * B p * idem Q i) ∈ S := by
      rintro ⟨v, e, i'⟩
      have hmem := tauWord_mul_dotMonomial_mul_idem_mem_idemGraded Q c hW hWred v e i'
      rw [hB]
      by_cases h1 : i' = i
      · subst h1
        by_cases h2 : i'.comp v⁻¹ = j
        · subst h2
          rw [hmem.1, GradedAlgebra.proj_apply]
          by_cases h3 : basisDegree c i' v e = N
          · rw [DirectSum.decompose_of_mem_same _ (h3 ▸ hmem.2)]
            exact Submodule.subset_span ⟨(v, e), ⟨rfl, h3⟩, rfl⟩
          · rw [DirectSum.decompose_of_mem_ne _ hmem.2 h3]
            exact zero_mem _
        · rw [← hmem.1, mul_assoc (idem Q (i'.comp v⁻¹)), ← mul_assoc (idem Q j),
            idem_mul_idem_of_ne Q (Ne.symm h2), zero_mul, zero_mul, map_zero]
          exact zero_mem _
      · rw [mul_assoc (idem Q j), mul_assoc (tauWord Q (W v) * dotMonomial Q e),
          idem_mul_idem_of_ne Q h1, mul_zero, mul_zero, map_zero]
        exact zero_mem _
    have hu' : GradedAlgebra.proj (grading c Q ν) N (idem Q j * u * idem Q i) = u := by
      rw [hu.1, GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same _ hu.2]
    rw [← hu', ← B.linearCombination_repr u, Finsupp.linearCombination_apply, Finsupp.sum,
      Finset.mul_sum, Finset.sum_mul, map_sum]
    refine Submodule.sum_mem _ fun p _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, map_smul]
    exact Submodule.smul_mem _ _ (key p)
  · rintro _ ⟨q, ⟨rfl, rfl⟩, rfl⟩
    exact tauWord_mul_dotMonomial_mul_idem_mem_idemGraded Q c hW hWred q.1 q.2 i

/-- If the products `τ_{W v} x^e 1_i` along reduced words form a basis of `R(ν)`, those with
`i ∘ v⁻¹ = j` of degree `N` form a basis of the component `1_j R(ν)_N 1_i`. -/
noncomputable def idemGradedBasis
    (hW : ∀ v, wordPerm (Multiset.card ν) (W v) = v) (hWred : ∀ v, (W v).length = invCount v)
    (B : Module.Basis (Equiv.Perm (Fin (Multiset.card ν)) × (Fin (Multiset.card ν) →₀ ℕ) × Seq ν)
      k (KLRAlgebra Q ν))
    (hB : ∀ p, B p = tauWord Q (W p.1) * dotMonomial Q p.2.1 * idem Q p.2.2)
    (j i : Seq ν) (N : ℤ) :
    Module.Basis {q : Equiv.Perm (Fin (Multiset.card ν)) × (Fin (Multiset.card ν) →₀ ℕ) //
      i.comp q.1⁻¹ = j ∧ basisDegree c i q.1 q.2 = N} k (idemGraded Q c j i N) :=
  Module.Basis.mk
    (v := fun q => ⟨tauWord Q (W q.1.1) * dotMonomial Q q.1.2 * idem Q i, by
      have h := tauWord_mul_dotMonomial_mul_idem_mem_idemGraded Q c hW hWred q.1.1 q.1.2 i
      rwa [q.2.1, q.2.2] at h⟩)
    (LinearIndependent.of_comp (idemGraded Q c j i N).subtype (by
      have h := B.linearIndependent.comp
        (fun q : {q : Equiv.Perm (Fin (Multiset.card ν)) × (Fin (Multiset.card ν) →₀ ℕ) //
          i.comp q.1⁻¹ = j ∧ basisDegree c i q.1 q.2 = N} => (q.1.1, q.1.2, i))
        (fun q q' h => by
          have h1 := Prod.mk.inj h
          exact Subtype.ext (Prod.ext h1.1 (Prod.mk.inj h1.2).1))
      have h2 : (⇑B ∘ fun q : {q : Equiv.Perm (Fin (Multiset.card ν)) ×
          (Fin (Multiset.card ν) →₀ ℕ) // i.comp q.1⁻¹ = j ∧ basisDegree c i q.1 q.2 = N} =>
          (q.1.1, q.1.2, i)) = fun q => tauWord Q (W q.1.1) * dotMonomial Q q.1.2 * idem Q i :=
        funext fun q => hB _
      rw [h2] at h
      exact h))
    (by
      rw [← Submodule.map_le_map_iff_of_injective (idemGraded Q c j i N).injective_subtype,
        Submodule.map_top, Submodule.range_subtype, Submodule.map_span, ← Set.range_comp]
      refine (idemGraded_eq_span Q c hW hWred B hB j i N).le.trans (Submodule.span_mono ?_)
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨⟨q, hq⟩, rfl⟩)

/-- The dimension of the component `1_j R(ν)_N 1_i` is the number of pairs of a permutation `v`
with `i ∘ v⁻¹ = j` and an exponent `e` for which `τ_v x^e 1_i` has degree `N`. -/
theorem finrank_idemGraded [Nontrivial k]
    (hW : ∀ v, wordPerm (Multiset.card ν) (W v) = v) (hWred : ∀ v, (W v).length = invCount v)
    (B : Module.Basis (Equiv.Perm (Fin (Multiset.card ν)) × (Fin (Multiset.card ν) →₀ ℕ) × Seq ν)
      k (KLRAlgebra Q ν))
    (hB : ∀ p, B p = tauWord Q (W p.1) * dotMonomial Q p.2.1 * idem Q p.2.2)
    (j i : Seq ν) (N : ℤ) :
    Module.finrank k (idemGraded Q c j i N) =
      Nat.card {q : Equiv.Perm (Fin (Multiset.card ν)) × (Fin (Multiset.card ν) →₀ ℕ) //
        i.comp q.1⁻¹ = j ∧ basisDegree c i q.1 q.2 = N} :=
  Module.finrank_eq_nat_card_basis (idemGradedBasis Q c hW hWred B hB j i N)

end Pieces

section AnyWord

variable {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k) {ν : Multiset I}
  (c : I → I → ℤ) [Fact (IsHomogeneous c Q)]
  {W₀ W : Equiv.Perm (Fin (Multiset.card ν)) → List ℕ}

/-- If the products `τ_{W₀ v} x^e 1_i` along one choice of reduced words form a basis of `R(ν)`
and every dot has positive degree, then the linearly independent products `τ_{W v} x^e 1_i`
along any other choice of reduced words span `R(ν)`: in every component `1_j R(ν)_N 1_i` there
are as many of the second kind as of the first. -/
theorem span_tauWord_eq_top_of_basis (hpos : ∀ i ∈ ν, 0 < c i i)
    (hW₀ : ∀ v, wordPerm (Multiset.card ν) (W₀ v) = v)
    (hW₀red : ∀ v, (W₀ v).length = invCount v)
    (B : Module.Basis (Equiv.Perm (Fin (Multiset.card ν)) × (Fin (Multiset.card ν) →₀ ℕ) × Seq ν)
      k (KLRAlgebra Q ν))
    (hB : ∀ p, B p = tauWord Q (W₀ p.1) * dotMonomial Q p.2.1 * idem Q p.2.2)
    (hW : ∀ v, wordPerm (Multiset.card ν) (W v) = v) (hWred : ∀ v, (W v).length = invCount v)
    (hli : LinearIndependent k fun p :
        Equiv.Perm (Fin (Multiset.card ν)) × (Fin (Multiset.card ν) →₀ ℕ) × Seq ν =>
      tauWord Q (W p.1) * dotMonomial Q p.2.1 * idem Q p.2.2) :
    Submodule.span k (Set.range fun p :
        Equiv.Perm (Fin (Multiset.card ν)) × (Fin (Multiset.card ν) →₀ ℕ) × Seq ν =>
      tauWord Q (W p.1) * dotMonomial Q p.2.1 * idem Q p.2.2) = ⊤ := by
  rw [eq_top_iff, ← B.span_eq]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨⟨v, e, i⟩, rfl⟩
  have hx := tauWord_mul_dotMonomial_mul_idem_mem_idemGraded Q c hW₀ hW₀red v e i
  rw [hB]
  obtain ⟨-, -, hfin⟩ := exists_grading_eq_bot_and_finite Q c hpos
  have := hfin (basisDegree c i v e)
  have hfd : FiniteDimensional k (idemGraded Q c (i.comp v⁻¹) i (basisDegree c i v e)) :=
    Submodule.finiteDimensional_of_le fun u hu => hu.2
  have : Finite {q : Equiv.Perm (Fin (Multiset.card ν)) × (Fin (Multiset.card ν) →₀ ℕ) //
      i.comp q.1⁻¹ = i.comp v⁻¹ ∧ basisDegree c i q.1 q.2 = basisDegree c i v e} :=
    Module.Finite.finite_basis (idemGradedBasis Q c hW₀ hW₀red B hB _ i _)
  let _ := Fintype.ofFinite {q : Equiv.Perm (Fin (Multiset.card ν)) ×
    (Fin (Multiset.card ν) →₀ ℕ) //
    i.comp q.1⁻¹ = i.comp v⁻¹ ∧ basisDegree c i q.1 q.2 = basisDegree c i v e}
  have hli' : LinearIndependent k
      (fun q : {q : Equiv.Perm (Fin (Multiset.card ν)) × (Fin (Multiset.card ν) →₀ ℕ) //
        i.comp q.1⁻¹ = i.comp v⁻¹ ∧ basisDegree c i q.1 q.2 = basisDegree c i v e} =>
        (⟨tauWord Q (W q.1.1) * dotMonomial Q q.1.2 * idem Q i, by
          have h := tauWord_mul_dotMonomial_mul_idem_mem_idemGraded Q c hW hWred q.1.1 q.1.2 i
          rwa [q.2.1, q.2.2] at h⟩ :
          idemGraded Q c (i.comp v⁻¹) i (basisDegree c i v e))) :=
    LinearIndependent.of_comp (idemGraded Q c (i.comp v⁻¹) i (basisDegree c i v e)).subtype
      (hli.comp (fun q : {q : Equiv.Perm (Fin (Multiset.card ν)) ×
          (Fin (Multiset.card ν) →₀ ℕ) //
          i.comp q.1⁻¹ = i.comp v⁻¹ ∧ basisDegree c i q.1 q.2 = basisDegree c i v e} =>
          (q.1.1, q.1.2, i))
        fun q q' h => by
          have h1 := Prod.mk.inj h
          exact Subtype.ext (Prod.ext h1.1 (Prod.mk.inj h1.2).1))
  have hspan := hli'.span_eq_top_of_card_eq_finrank'
    (Module.finrank_eq_card_basis (idemGradedBasis Q c hW₀ hW₀red B hB _ i _)).symm
  have hmem : (⟨_, hx⟩ : idemGraded Q c (i.comp v⁻¹) i (basisDegree c i v e)) ∈
      Submodule.span k (Set.range fun q : {q : Equiv.Perm (Fin (Multiset.card ν)) ×
        (Fin (Multiset.card ν) →₀ ℕ) //
        i.comp q.1⁻¹ = i.comp v⁻¹ ∧ basisDegree c i q.1 q.2 = basisDegree c i v e} =>
        (⟨tauWord Q (W q.1.1) * dotMonomial Q q.1.2 * idem Q i, by
          have h := tauWord_mul_dotMonomial_mul_idem_mem_idemGraded Q c hW hWred q.1.1 q.1.2 i
          rwa [q.2.1, q.2.2] at h⟩ :
          idemGraded Q c (i.comp v⁻¹) i (basisDegree c i v e))) := by
    rw [hspan]
    exact Submodule.mem_top
  have hmap := Submodule.mem_map_of_mem
    (f := (idemGraded Q c (i.comp v⁻¹) i (basisDegree c i v e)).subtype) hmem
  rw [Submodule.map_span, ← Set.range_comp] at hmap
  refine Submodule.span_mono ?_ hmap
  rintro _ ⟨q, rfl⟩
  exact ⟨(q.1.1, q.1.2, i), rfl⟩

variable (ρ : KLRAlgebra Q ν →ₐ[k]
  Module.End k (Seq ν → MvPolynomial (Fin (Multiset.card ν)) k))

/-- **The basis theorem for any reduced words.** If `R(ν)` has a polynomial representation `ρ`
as in `KLRAlgebra.basisOfPolyRep` and every dot has positive degree, then for every choice of a
reduced word `W v` of each permutation `v` of the strands the products `τ_{W v} x^e 1_i` form a
basis of `R(ν)`. -/
noncomputable def basisOfReducedWords (hpos : ∀ i ∈ ν, 0 < c i i)
    (hidem : ∀ (i : Seq ν) F, ρ (idem Q i) F i = F i)
    (hidem' : ∀ (i : Seq ν) F j, j ≠ i → ρ (idem Q i) F j = 0)
    (hdot : ∀ (b : Fin (Multiset.card ν)) F j, ρ (dotSum Q b) F j = X b * F j)
    (hcross : ∀ (a : Fin (Multiset.card ν - 1)) (i : Seq ν),
      ∃ α β : MvPolynomial (Fin (Multiset.card ν)) k, α ≠ 0 ∧ (i.swap a ≠ i → β = 0) ∧ ∀ F,
        (X (lo a) - X (hi a)) * ρ (cross Q a i) F (i.swap a) =
          α * rename (Equiv.swap (lo a) (hi a)) (F i) + β * F i)
    (hW : ∀ v, wordPerm (Multiset.card ν) (W v) = v)
    (hWred : ∀ v, (W v).length = invCount v) :
    Module.Basis (Equiv.Perm (Fin (Multiset.card ν)) × (Fin (Multiset.card ν) →₀ ℕ) × Seq ν) k
      (KLRAlgebra Q ν) :=
  Module.Basis.mk (linearIndependent_tauWord_mul_dotMonomial_mul_idem Q ρ hidem hidem' hdot hcross
      W (fun v => lt_of_mem_of_invCount_wordPerm_eq (by rw [hW, hWred]))
      (fun v => by rw [hW, hWred]) fun v w h => by simpa only [hW] using h)
    (span_tauWord_eq_top_of_basis Q c hpos wordPerm_permWord length_permWord
      (basisOfPolyRep Q ρ hidem hidem' hdot hcross)
      (basisOfPolyRep_apply Q ρ hidem hidem' hdot hcross) hW hWred
      (linearIndependent_tauWord_mul_dotMonomial_mul_idem Q ρ hidem hidem' hdot hcross
        W (fun v => lt_of_mem_of_invCount_wordPerm_eq (by rw [hW, hWred]))
        (fun v => by rw [hW, hWred]) fun v w h => by simpa only [hW] using h)).ge

/-- For a choice `W` of reduced words the basis of `R(ν)` takes `(v, e, i)` to `τ_{W v} x^e 1_i`. -/
@[simp]
theorem basisOfReducedWords_apply (hpos : ∀ i ∈ ν, 0 < c i i)
    (hidem : ∀ (i : Seq ν) F, ρ (idem Q i) F i = F i)
    (hidem' : ∀ (i : Seq ν) F j, j ≠ i → ρ (idem Q i) F j = 0)
    (hdot : ∀ (b : Fin (Multiset.card ν)) F j, ρ (dotSum Q b) F j = X b * F j)
    (hcross : ∀ (a : Fin (Multiset.card ν - 1)) (i : Seq ν),
      ∃ α β : MvPolynomial (Fin (Multiset.card ν)) k, α ≠ 0 ∧ (i.swap a ≠ i → β = 0) ∧ ∀ F,
        (X (lo a) - X (hi a)) * ρ (cross Q a i) F (i.swap a) =
          α * rename (Equiv.swap (lo a) (hi a)) (F i) + β * F i)
    (hW : ∀ v, wordPerm (Multiset.card ν) (W v) = v)
    (hWred : ∀ v, (W v).length = invCount v)
    (p : Equiv.Perm (Fin (Multiset.card ν)) × (Fin (Multiset.card ν) →₀ ℕ) × Seq ν) :
    basisOfReducedWords Q c ρ hpos hidem hidem' hdot hcross hW hWred p =
      tauWord Q (W p.1) * dotMonomial Q p.2.1 * idem Q p.2.2 :=
  Module.Basis.mk_apply _ _ p

end AnyWord

end KLRAlgebra
