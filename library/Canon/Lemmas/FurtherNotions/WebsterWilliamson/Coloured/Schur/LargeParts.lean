import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Schur.Basis
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Schur.Box

/-!
# Monomials with large exponents

A module is free over `M₀` with the monomials in `n` operators `x_j` with exponents `a_j < c - j` as
a basis. A combination of Schur functions has only monomials with exponents at least `r` if and only
if all partitions have parts at least `r`. A subgroup that is spanned by products of such
combinations with small monomials consists of all combinations of monomials with exponents at least
`r`, if its elements have large exponents with respect to some of the variables and it has a
complement of the same kind.

## Main definitions

* `WebsterWilliamson.Schur.largeMonomials`: the combinations of monomials with large exponents.

## Main results

* `WebsterWilliamson.Schur.sum_jtDet_mem_iff`: the combinations of Schur functions among them.
* `WebsterWilliamson.Schur.eq_largeMonomials`: a subgroup that consists of them.
-/

open MvPolynomial JacobiTrudi

namespace WebsterWilliamson.Schur

variable {n : ℕ}

/-- The Schur polynomial of a partition with all parts larger by `r`. -/
theorem jtDet_add (b : Fin n → ℕ) (r : ℕ) :
    jtDet (completeHom (X : Fin n → MvPolynomial (Fin n) ℤ)) (fun j ↦ b j + r) =
      (∏ j, X j ^ r) * jtDet (completeHom X) b := by
  have h (b : Fin n → ℕ) := jtDet_completeHom_mul_alternant (X : Fin n → MvPolynomial (Fin n) ℤ) b
  refine mul_right_cancel₀ det_pow_top_ne_zero ((h _).trans ?_)
  rw [mul_assoc]
  refine .trans ?_ (congrArg _ (h b).symm)
  rw [← Matrix.det_mul_row]
  exact congrArg Matrix.det (Matrix.ext fun i j ↦ by
    simp [pow_add, mul_comm, mul_assoc])

/-- The exponents of the monomials of a Schur polynomial are at least the smallest part. -/
theorem le_apply_of_mem_support {b : Fin n → ℕ} {r : ℕ} (hb : ∀ j, r ≤ b j) {d : Fin n →₀ ℕ}
    (hd : d ∈ (jtDet (completeHom (X : Fin n → MvPolynomial (Fin n) ℤ)) b).support) (j : Fin n) :
    r ≤ d j := by
  obtain ⟨b, rfl⟩ : ∃ b', b = fun j ↦ b' j + r :=
    ⟨fun j ↦ b j - r, funext fun j ↦ (Nat.sub_add_cancel (hb j)).symm⟩
  have h := prod_X_pow (fun _ : Fin n ↦ r) 1
  simp only [Equiv.Perm.one_apply] at h
  rw [jtDet_add, h, mem_support_iff, coeff_monomial_mul'] at hd
  by_contra! hj
  exact hd (if_neg fun h ↦ hj.not_ge (h j))

/-- The coefficients of a Schur polynomial are symmetric. -/
theorem coeff_jtDet_comp (a b : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    coeff (exponents (a ∘ σ)) (jtDet (completeHom (X : Fin n → MvPolynomial (Fin n) ℤ)) b) =
      coeff (exponents a) (jtDet (completeHom X) b) := by
  have h : (exponents (a ∘ σ)).mapDomain σ = exponents a := Finsupp.ext fun j ↦ by
    rw [← σ.apply_symm_apply j, Finsupp.mapDomain_apply σ.injective]
    rfl
  rw [← coeff_rename_mapDomain σ σ.injective, rename_jtDet, h]

section Module

variable {c r : ℕ} {S M₀ M : Type*} [CommRing S] [AddCommGroup M₀] [AddCommGroup M] [Module S M]
  (x : Fin n → S) (u : M₀ →+ M) {s : Set (Fin n)}

/-- The combinations of the monomials with exponents `a_j < c - j`. -/
def sumMonomials : ((∀ j : Fin n, Fin (c - j)) → M₀) →+ M where
  toFun f := ∑ a, (∏ j, x j ^ (a j : ℕ)) • u (f a)
  map_zero' := by simp
  map_add' f g := by simp [Finset.sum_add_distrib]

/-- The combinations of the monomials whose exponents with indices in `s` are at least `r`. -/
def largeMonomials (c r : ℕ) (s : Set (Fin n)) : AddSubgroup M :=
  (AddSubgroup.pi {a : ∀ j : Fin n, Fin (c - j) | ∃ j ∈ s, (a j : ℕ) < r} fun _ ↦ ⊥).map
    (sumMonomials x u)

variable {x u}

theorem mem_largeMonomials {z : M} : z ∈ largeMonomials x u c r s ↔
    ∃ f : (∀ j : Fin n, Fin (c - j)) → M₀, (∀ a, ∀ j ∈ s, (a j : ℕ) < r → f a = 0) ∧
      sumMonomials x u f = z := by
  simp [largeMonomials, AddSubgroup.mem_pi]

variable (s) in
theorem largeMonomials_le : largeMonomials x u c r Set.univ ≤ largeMonomials x u c r s :=
  fun _ hz ↦
    let ⟨f, hf, hz⟩ := mem_largeMonomials.1 hz
    mem_largeMonomials.2 ⟨f, fun a j _ ↦ hf a j trivial, hz⟩

/-- The values of polynomials with large exponents. -/
theorem aeval_smul_mem_largeMonomials {P : MvPolynomial (Fin n) ℤ}
    (hP : ∀ d ∈ P.support, ∀ j, d j < c - j ∧ r ≤ d j) (m : M₀) :
    aeval x P • u m ∈ largeMonomials x u c r s := by
  refine mem_largeMonomials.2 ⟨fun a ↦ coeff (exponents fun j ↦ a j) P • m, fun a j _ ha ↦ ?_, ?_⟩
  · exact (congrArg (· • m) (notMem_support_iff.1 fun h ↦ ha.not_ge (hP _ h j).2)).trans
      (zero_smul _ _)
  · rw [aeval_eq_sum_coeff fun d hd j ↦ (hP d hd j).1, Finset.sum_smul]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [map_zsmul, smul_assoc, smul_comm]

theorem apply_mem_of_mem_support {b : Box n c} (hb : ∀ j, r ≤ (b.1 j : ℕ))
    {d : Fin n →₀ ℕ} (hd : d ∈ (jtDet (completeHom (X : Fin n → MvPolynomial (Fin n) ℤ))
      fun j ↦ (b.1 j : ℕ)).support) (j : Fin n) : d j ≤ c - n ∧ r ≤ d j :=
  ⟨(apply_le_of_mem_support (fun _ _ hij ↦ Fin.le_def.1 (b.2 hij)) hd j).trans
    (Nat.le_of_lt_succ (b.1 _).isLt), le_apply_of_mem_support hb hd j⟩

variable (hu : Function.Injective (sumMonomials (c := c) x u)) (hn : n ≤ c)

include hu hn

/-- A combination of Schur functions has only monomials with large exponents if and only if the
partitions have large parts. -/
theorem sum_jtDet_mem_iff (hs : s.Nonempty) (f : Box n c → M₀) :
    ∑ b, jtDet (completeHom x) (fun j ↦ b.1 j) • u (f b) ∈ largeMonomials x u c r s ↔
      ∀ b j, (b.1 j : ℕ) < r → f b = 0 := by
  refine ⟨fun h b j hj ↦ ?_, fun h ↦ sum_mem fun b _ ↦ ?_⟩
  · obtain ⟨g, hg, hg'⟩ := mem_largeMonomials.1 h
    obtain ⟨i, hi⟩ := hs
    have hc := hu (hg'.trans (sum_jtDet_smul_eq hn u f))
    refine eq_zero_of_sum_coeff (T := {b | ∃ j, (b.1 j : ℕ) < r}) ?_ ?_ b ⟨j, hj⟩
    · rintro b ⟨j, hj⟩ b' hb'
      refine notMem_support_iff.1 fun h ↦ hj.not_ge (le_apply_of_mem_support (fun i ↦ ?_) h j)
      exact not_lt.1 fun h ↦ hb' ⟨i, h⟩
    · rintro b ⟨j, hj⟩
      let a (l : Fin n) : Fin (c - l) := ⟨b.1 (Equiv.swap i j l), by omega⟩
      have := (congrFun hc a).symm.trans (hg a i hi (by simpa [a] using hj))
      simp only [← coeff_jtDet_comp (fun j ↦ (b.1 j : ℕ)) _ (Equiv.swap i j)]
      exact this
  · by_cases hb : ∀ j, r ≤ (b.1 j : ℕ)
    · rw [← aeval_jtDet]
      refine aeval_smul_mem_largeMonomials (fun d hd j ↦ ?_) _
      have := apply_mem_of_mem_support hb hd j
      omega
    · obtain ⟨j, hj⟩ := not_forall.1 hb
      rw [h b j (not_le.1 hj), map_zero, smul_zero]
      exact zero_mem _

/-- Let the elements of a subgroup have large exponents with respect to some of the variables, and
be sums of products of small monomials with combinations of Schur functions in the subgroup. Then
they have large exponents with respect to all variables. If the monomials with small exponents give
a complement, then the subgroup contains all combinations of monomials with large exponents. -/
theorem eq_largeMonomials (hs : s.Nonempty) {E C : AddSubgroup M}
    (hE : E ≤ largeMonomials x u c r s)
    (hC : ∀ z ∈ C, ∃ f : (∀ j : Fin n, Fin (c - j)) → M₀, (∀ a, (∀ j, r ≤ (a j : ℕ)) → f a = 0) ∧
      sumMonomials x u f = z)
    (hEC : largeMonomials x u c r s ≤ E ⊔ C)
    (hS : ∀ z ∈ E, ∃ y : (∀ j : Fin n, Fin (n - j)) → M,
      (∀ e, y e ∈ E ∧ ∃ f : Box n c → M₀,
        ∑ b, jtDet (completeHom x) (fun j ↦ b.1 j) • u (f b) = y e) ∧
      ∑ e, (∏ j, x j ^ (e j : ℕ)) • y e = z) :
    E = largeMonomials x u c r Set.univ := by
  have h : E ≤ largeMonomials x u c r Set.univ := fun z hz ↦ by
    obtain ⟨y, hy, rfl⟩ := hS z hz
    refine sum_mem fun e _ ↦ ?_
    obtain ⟨h, f, hf⟩ := hy e
    have hf' := (sum_jtDet_mem_iff hu hn hs f).1 (hf ▸ hE h)
    rw [← hf, Finset.smul_sum]
    refine sum_mem fun b _ ↦ ?_
    by_cases hb : ∀ j, r ≤ (b.1 j : ℕ)
    · have h₁ : (∏ j, x j ^ (e j : ℕ)) • jtDet (completeHom x) (fun j ↦ b.1 j) • u (f b) =
          aeval x ((∏ j, (X j : MvPolynomial (Fin n) ℤ) ^ (e j : ℕ)) *
            jtDet (completeHom X) fun j ↦ b.1 j) • u (f b) := by
        rw [map_mul, aeval_jtDet, mul_smul]
        simp
      rw [h₁]
      refine aeval_smul_mem_largeMonomials (fun d hd j ↦ ?_) _
      have h₂ : ∏ j, (X j : MvPolynomial (Fin n) ℤ) ^ (e j : ℕ) =
          monomial (exponents fun j ↦ (e j : ℕ)) 1 := prod_X_pow (fun j ↦ (e j : ℕ)) 1
      rw [h₂, mem_support_iff, coeff_monomial_mul', ite_ne_right_iff, one_mul] at hd
      have h₃ := hd.1 j
      have h₄ := apply_mem_of_mem_support hb (mem_support_iff.2 hd.2) j
      have h₅ : (exponents fun j ↦ (e j : ℕ)) j = e j := rfl
      rw [Finsupp.tsub_apply] at h₄
      omega
    · obtain ⟨j, hj⟩ := not_forall.1 hb
      rw [hf' b j (not_le.1 hj), map_zero, smul_zero, smul_zero]
      exact zero_mem _
  refine h.antisymm fun z hz ↦ ?_
  obtain ⟨e, he, c', hc', rfl⟩ := AddSubgroup.mem_sup.1 (hEC (largeMonomials_le s hz))
  obtain ⟨f, hf, hf'⟩ := hC c' hc'
  obtain ⟨g, hg, hg'⟩ := mem_largeMonomials.1 ((add_mem_cancel_left (h he)).1 hz)
  obtain rfl := hu (hg'.trans hf'.symm)
  suffices g = 0 by
    rw [← hf', this, map_zero, add_zero]
    exact he
  funext a
  by_cases ha : ∀ j, r ≤ (a j : ℕ)
  · exact hf a ha
  · obtain ⟨j, hj⟩ := not_forall.1 ha
    exact hg a j trivial (not_le.1 hj)

end Module

end WebsterWilliamson.Schur
