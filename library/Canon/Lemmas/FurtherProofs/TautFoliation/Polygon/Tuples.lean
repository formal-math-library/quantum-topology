/-
Families of multisets of complex numbers given by their power sums, and tuples in a torus with a
constant part.
-/
import Canon.Lemmas.FloerAnalysis.NICE.RegularModelSlots
import Canon.Lemmas.SymmetricProduct.Transition
import Canon.Lemmas.SymmetricProduct.Vieta

/-!
# Tuples with a constant part

## Main results

* `FurtherProofs.TautFoliation.exists_coefficients`: when the power sums of a family of `n`
  complex numbers are continuous or holomorphic, so are the coefficients of the polynomial with
  these roots.
* `FurtherProofs.TautFoliation.mem_torus_iff_add`: a tuple that differs from a tuple of a torus
  in the points on some curves is in the torus when the other points are on these curves.
-/

noncomputable section

namespace FurtherProofs.TautFoliation

open Set Polynomial SymmetricProductSpace
open HeegaardFloer FloerAnalysis.NICE

/-- Newton's identities, solved for the elementary symmetric function. -/
theorem esymm_eq {k : ℕ} (hk : k ≠ 0) (M : Multiset ℂ) :
    M.esymm k = (k : ℂ)⁻¹ * ((-1) ^ (k + 1) *
      ∑ a ∈ Finset.antidiagonal k with a.1 < k,
        (-1) ^ a.1 * M.esymm a.1 * (M.map (· ^ a.2)).sum) := by
  rw [eq_inv_mul_iff_mul_eq₀ (Nat.cast_ne_zero.2 hk), Multiset.mul_esymm_eq_sum]

/-- **Coefficients from power sums**: for a family of `n` numbers whose power sums are continuous
on `A` and holomorphic on `B`, so are the coefficients of the polynomials with these roots. -/
theorem exists_coefficients {n : ℕ} {A B : Set ℂ} {M : ℂ → Multiset ℂ}
    (hM : ∀ z ∈ A, Multiset.card (M z) = n)
    (hA : ∀ j : ℕ, ContinuousOn (fun z => ((M z).map (· ^ j)).sum) A)
    (hB : ∀ j : ℕ, DifferentiableOn ℂ (fun z => ((M z).map (· ^ j)).sum) B) :
    ∃ e : ℂ → Fin n → ℂ, ContinuousOn e A ∧ DifferentiableOn ℂ e B ∧
      ∀ z ∈ A, (monicPolynomial (e z)).roots = M z := by
  have key : ∀ k : ℕ, ContinuousOn (fun z => (M z).esymm k) A ∧
      DifferentiableOn ℂ (fun z => (M z).esymm k) B := fun k => by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases eq_or_ne k 0 with rfl | hk
      · simp only [Multiset.esymm, Multiset.powersetCard_zero_left, Multiset.map_singleton,
          Multiset.prod_zero, Multiset.sum_singleton]
        exact ⟨continuousOn_const, differentiableOn_const _⟩
      · simp only [esymm_eq hk]
        refine ⟨continuousOn_const.mul (continuousOn_const.mul (continuousOn_finsetSum _
          fun a ha => (continuousOn_const.mul (ih a.1 (Finset.mem_filter.1 ha).2).1).mul (hA a.2))),
          ((DifferentiableOn.fun_sum fun a ha =>
            ((ih a.1 (Finset.mem_filter.1 ha).2).2.const_mul _).mul (hB a.2)).const_mul _).const_mul
              _⟩
  refine ⟨fun z i => (-1) ^ (n - (i : ℕ)) * (M z).esymm (n - i),
    continuousOn_pi.2 fun i => continuousOn_const.mul (key _).1,
    differentiableOn_pi.2 fun i => (key _).2.const_mul _, fun z hz => ?_⟩
  have hm : ((M z).map fun r => X - C r).prod.Monic :=
    monic_multiset_prod_of_monic _ _ fun r _ => monic_X_sub_C r
  have hd : ((M z).map fun r => X - C r).prod.natDegree = n := by
    rw [natDegree_multiset_prod_X_sub_C_eq_card, hM z hz]
  have he : (fun i : Fin n => (-1) ^ (n - (i : ℕ)) * (M z).esymm (n - i)) =
      fun i : Fin n => ((M z).map fun r => X - C r).prod.coeff i := funext fun i => by
    rw [Multiset.prod_X_sub_C_coeff _ ((hM z hz).symm ▸ i.2.le), hM z hz]
  beta_reduce
  rw [he, monicPolynomial_coeff hm hd, roots_multiset_prod_X_sub_C]

variable {S : Type*} [TopologicalSpace S] {d n : ℕ} {a : Fin d → Set S}
  {x t : SymmetricProductSpace S d}

open Classical in
/-- **Tuples in a torus with a constant part.** Let a tuple of the torus have the points `p` on the
curves `i` and the points `R` besides.  A tuple with the points `R` is in the torus exactly when its
other points are one on each of the curves `i`. -/
theorem mem_torus_iff_add (hd : Pairwise (Function.onFun Disjoint a)) (hx : x ∈ torus a)
    {i : Fin n → Fin d} (hi : Function.Injective i) {p : Fin n → S} (hp : ∀ k, p k ∈ a (i k))
    {R N : Multiset S} (hpx : points x = Finset.univ.val.map p + R) (ht : points t = N + R) :
    t ∈ torus a ↔ ∃ q : Fin n → S, (∀ k, q k ∈ a (i k)) ∧ N = Finset.univ.val.map q := by
  obtain ⟨p₀, hp₀, rfl⟩ := hx
  set J : Finset (Fin d) := Finset.univ.map ⟨i, hi⟩
  have hJ : ∀ q : Fin d → S, J.val.map q = Finset.univ.val.map (q ∘ i) := fun q => by
    rw [Finset.map_val, Multiset.map_map]
    rfl
  have hmem : ∀ {q : Fin d → S}, (∀ k, q k ∈ a k) →
      ∀ r ∈ points (mk q), ∀ k, r ∈ a k → r = q k := by
    intro q hq r hr k hrk
    obtain ⟨l, rfl⟩ := mem_points_mk.1 hr
    rw [show l = k from by_contra fun hne => Set.disjoint_left.1 (hd hne) (hq l) hrk]
  have hR : R = Jᶜ.val.map p₀ := by
    have h := points_mk_split p₀ J
    rw [hpx, hJ, show p₀ ∘ i = p from funext fun k => (hmem hp₀ (p k) (hpx ▸ Multiset.mem_add.2
      (Or.inl (Multiset.mem_map_of_mem p (Finset.mem_univ_val k)))) (i k) (hp k)).symm] at h
    exact add_left_cancel h
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨q ∘ i, fun k => hq _, ?_⟩
    have h := points_mk_split q J
    rw [ht, hJ, show Jᶜ.val.map q = R from ?_] at h
    · exact add_right_cancel h
    rw [hR]
    refine Multiset.map_congr rfl fun l hl => (hmem hq (p₀ l) ?_ l (hp₀ l)).symm
    rw [ht, hR]
    exact Multiset.mem_add.2 (Or.inr (Multiset.mem_map_of_mem p₀ hl))
  · rintro ⟨q, hq, rfl⟩
    refine ⟨Function.extend i q p₀, fun l => ?_, SymmetricProductSpace.ext ?_⟩
    · by_cases h : ∃ k, i k = l
      · obtain ⟨k, rfl⟩ := h
        rw [hi.extend_apply]
        exact hq k
      · rw [Function.extend_apply' _ _ _ h]
        exact hp₀ l
    · rw [points_mk_split _ J, hJ, ht, hR, Function.extend_comp hi]
      refine congrArg _ (Multiset.map_congr rfl fun l hl => Function.extend_apply' _ _ _ ?_)
      rintro ⟨k, rfl⟩
      exact Finset.mem_compl.1 (Finset.mem_def.2 hl)
        (Finset.mem_map_of_mem (⟨i, hi⟩ : Fin n ↪ Fin d) (Finset.mem_univ k))

end FurtherProofs.TautFoliation
