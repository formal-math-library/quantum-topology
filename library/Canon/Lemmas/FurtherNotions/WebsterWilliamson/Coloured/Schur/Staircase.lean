import Canon.Lemmas.SymmetricFunction.JacobiTrudiBialternant
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Monomials with small exponents

Over the symmetric functions of `n` elements the monomials in these elements with exponents
`b_j < n - j`, where `j = 0, …, n - 1`, span all polynomials in them.

## Main results

* `WebsterWilliamson.Schur.mem_span_of_mem_adjoin`: these monomials span.
* `WebsterWilliamson.Schur.exists_perm_antitone`: different numbers in decreasing order are the sum
  of a partition and the largest exponents.
-/

open Polynomial JacobiTrudi

namespace WebsterWilliamson.Schur

section Span

variable {S : Type*} [CommRing S] {n : ℕ}

theorem natDegree_prod_X_sub_C_le {ι : Type*} (x : ι → S) (s : Finset ι) :
    (∏ j ∈ s, (X - C (x j))).natDegree ≤ s.card :=
  (natDegree_prod_le s _).trans <| (Finset.sum_le_card_nsmul s _ 1
    fun j _ ↦ natDegree_X_sub_C_le (x j)).trans_eq (mul_one _)

/-- If the coefficients of `∏ (X - x_j)` lie in a subring, then the monomials with exponents
`b_j < n - j` span the ring that the elements `x_j` generate over it. -/
theorem mem_span_of_mem_adjoin (A : Subring S) (x : Fin n → S)
    (h : ∃ f : A[X], f.map A.subtype = ∏ j, (X - C (x j))) {y : S}
    (hy : y ∈ Algebra.adjoin A (Set.range x)) :
    y ∈ Submodule.span A {z | ∃ b : Fin n → ℕ, (∀ j, b j + j < n) ∧ ∏ j, x j ^ b j = z} := by
  induction n generalizing A y with
  | zero =>
    rw [Set.range_eq_empty, Algebra.adjoin_empty, Algebra.mem_bot] at hy
    obtain ⟨a, rfl⟩ := hy
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun _ ↦ 0, fun j ↦ j.elim0, by simp⟩)
  | succ n ih =>
    classical
    obtain ⟨f, hf⟩ := h
    have hd : f.natDegree ≤ n + 1 := by
      rw [← natDegree_map_eq_of_injective (f := A.subtype) Subtype.val_injective, hf]
      simpa using natDegree_prod_X_sub_C_le x Finset.univ
    rw [Fin.prod_univ_succ] at hf
    have hm : f.Monic := Polynomial.monic_of_injective Subtype.val_injective <| hf ▸
      (monic_X_sub_C _).mul (monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C _)
    have h0 : aeval (x 0) f = 0 := by
      rw [aeval_def, eval₂_eq_eval_map]
      exact (congrArg (eval (x 0)) hf).trans (by simp)
    let B : Subring S := (Algebra.adjoin A {x 0}).toSubring
    let T : Submodule A S := Submodule.span A
      {z | ∃ b : Fin (n + 1) → ℕ, (∀ j, b j + j < n + 1) ∧ ∏ j, x j ^ b j = z}
    have hB (s : S) (hs : s ∈ B) (b : Fin n → ℕ) (hb : ∀ j, b j + j < n) :
        s * ∏ j, x j.succ ^ b j ∈ T := by
      replace hs : s ∈ Subalgebra.toSubmodule (Algebra.adjoin A {x 0}) := hs
      rw [← Submodule.span_range_natDegree_eq_adjoin hm h0] at hs
      induction hs using Submodule.span_induction with
      | mem s hs =>
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 (SetLike.mem_coe.mp hs)
        refine Submodule.subset_span ⟨Fin.cons e b, fun j ↦ ?_, by simp [Fin.prod_univ_succ]⟩
        refine Fin.cases ?_ (fun j ↦ ?_) j
        · exact (Finset.mem_range.1 he).trans_le hd
        · exact Nat.succ_lt_succ (hb j)
      | zero => simp
      | add s t _ _ hs ht => rw [add_mul]; exact add_mem hs ht
      | smul a s _ hs => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hs
    have hy' : y ∈ Algebra.adjoin B (Set.range fun j : Fin n ↦ x j.succ) := by
      refine Algebra.adjoin_induction (fun z hz ↦ ?_) (fun a ↦ ?_) (fun _ _ _ _ ↦ add_mem)
        (fun _ _ _ _ ↦ mul_mem) hy
      · obtain ⟨j, rfl⟩ := hz
        refine Fin.cases ?_ (fun j ↦ Algebra.subset_adjoin ⟨j, rfl⟩) j
        exact Subalgebra.algebraMap_mem (Algebra.adjoin B _)
          (⟨x 0, Algebra.subset_adjoin rfl⟩ : B)
      · exact Subalgebra.algebraMap_mem (Algebra.adjoin B _)
          (⟨a, Subalgebra.algebraMap_mem _ a⟩ : B)
    have hfB : ∃ g : B[X], g.map B.subtype = ∏ j : Fin n, (X - C (x j.succ)) := by
      let ι : A →+* B := algebraMap A (Algebra.adjoin A {x 0})
      refine ⟨f.map ι /ₘ (X - C (⟨x 0, Algebra.subset_adjoin rfl⟩ : B)), ?_⟩
      rw [map_divByMonic _ (monic_X_sub_C _), map_map]
      have : f.map (B.subtype.comp ι) = (X - C (x 0)) * ∏ j : Fin n, (X - C (x j.succ)) := hf
      rw [this]
      simp [mul_divByMonic_cancel_left _ (monic_X_sub_C _)]
    have key (s : S) (hs : s ∈ B) (z : S) (hz : z ∈ Submodule.span B
        {z | ∃ b : Fin n → ℕ, (∀ j, b j + j < n) ∧ ∏ j, x j.succ ^ b j = z}) : s * z ∈ T := by
      induction hz using Submodule.span_induction generalizing s with
      | mem z hz => obtain ⟨b, hb, rfl⟩ := hz; exact hB s hs b hb
      | zero => simp
      | add z w _ _ hz hw => rw [mul_add]; exact add_mem (hz s hs) (hw s hs)
      | smul a z _ hz =>
        have := hz (s * a) (mul_mem hs a.2)
        rwa [mul_assoc] at this
    have := key 1 (one_mem _) y (ih B _ hfB hy')
    rwa [one_mul] at this

/-- The coefficients of `∏ (X - x_j)`, in the opposite order, are those of `∏ (1 - x_j X)`. -/
theorem coeff_prod_X_sub_C (x : Fin n → S) (s : Finset (Fin n)) {r k : ℕ} (h : r + k = s.card) :
    (∏ j ∈ s, (X - C (x j))).coeff k = PowerSeries.coeff r (elemSeries x s) := by
  induction s using Finset.induction_on generalizing r k with
  | empty => simp_all [elemSeries]
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha] at h
    rw [Finset.prod_insert ha, sub_mul, coeff_sub, coeff_C_mul, elemSeries, Finset.prod_insert ha,
      sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_C_mul, ← elemSeries]
    cases k with
    | zero =>
      obtain rfl : r = s.card + 1 := h
      simp [PowerSeries.coeff_succ_X_mul, coeff_elemSeries_eq_zero x s (Nat.lt_succ_self _),
        ih (add_zero _)]
    | succ k =>
      rw [coeff_X_mul, ih (r := r) (by omega)]
      cases r with
      | zero =>
        have : (∏ j ∈ s, (X - C (x j))).coeff (k + 1) = 0 :=
          coeff_eq_zero_of_natDegree_lt ((natDegree_prod_X_sub_C_le x s).trans_lt (by omega))
        simp [this]
      | succ r => rw [PowerSeries.coeff_succ_X_mul, ih (r := r) (by omega)]

/-- A subring with the complete symmetric functions of the elements `x_j` contains the coefficients
of `∏ (X - x_j)`. -/
theorem exists_map_eq_prod {A : Subring S} {x : Fin n → S} (h : ∀ k, completeHom x k ∈ A) :
    ∃ f : A[X], f.map A.subtype = ∏ j, (X - C (x j)) := by
  let G : PowerSeries A := PowerSeries.mk fun k ↦ ⟨completeHom x k, h k⟩
  have hG : PowerSeries.map A.subtype G = ∏ j, geomSeries (x j) := by
    ext k
    simp [G, completeHom]
  have hE : elemSeries x Finset.univ = PowerSeries.map A.subtype (G.invOfUnit 1) := by
    have h₁ := congrArg (PowerSeries.map A.subtype)
      (PowerSeries.mul_invOfUnit G 1 (Subtype.ext (by simp [G])))
    rw [map_mul, map_one, hG] at h₁
    rw [← one_mul (PowerSeries.map _ _), ← prod_geomSeries_mul_elemSeries x, mul_right_comm, h₁,
      one_mul]
  refine (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts _).2 fun k ↦ ?_)
  by_cases hk : k ≤ n
  · rw [coeff_prod_X_sub_C x Finset.univ (r := n - k) (by simp [hk]), hE, PowerSeries.coeff_map]
    exact ⟨_, rfl⟩
  · exact ⟨0, (coeff_eq_zero_of_natDegree_lt
      ((natDegree_prod_X_sub_C_le x Finset.univ).trans_lt (by simpa using hk))).symm⟩

end Span

section Exponents

variable {n : ℕ}

/-- The largest exponents. -/
def top (j : Fin n) : Fin (n - j) :=
  ⟨n - 1 - j, by omega⟩

/-- Different exponents `b_j < n - j` are the largest ones. -/
theorem eq_top_of_injective {b : ∀ j : Fin n, Fin (n - j)}
    (hb : Function.Injective fun j ↦ (b j : ℕ)) : b = top := by
  have h (j : Fin n) : (b j : ℕ) < n := by omega
  let e : Fin n ≃ Fin n := Equiv.ofBijective (fun j ↦ ⟨b j, h j⟩)
    (Finite.injective_iff_bijective.1 fun i j hij ↦ hb (congrArg Fin.val hij))
  have hs : ∑ j : Fin n, (b j : ℕ) = ∑ j : Fin n, (top j : ℕ) := by
    calc ∑ j : Fin n, (b j : ℕ) = ∑ j : Fin n, (j : ℕ) := Equiv.sum_comp e fun j ↦ (j : ℕ)
      _ = ∑ j : Fin n, (j.rev : ℕ) := (Equiv.sum_comp Fin.revPerm fun j : Fin n ↦ (j : ℕ)).symm
      _ = _ := Finset.sum_congr rfl fun j _ ↦ by simp [top]; omega
  funext j
  exact Fin.ext <| (Finset.sum_eq_sum_iff_of_le fun j _ ↦ by simp [top]; omega).1 hs j
    (Finset.mem_univ j)

/-- Different numbers below `c` are, in decreasing order, the sum of a partition with `n` parts up
to `c - n` and the largest exponents. -/
theorem exists_perm_antitone {c : ℕ} {a : Fin n → ℕ} (ha : Function.Injective a)
    (hc : ∀ j, a j < c) : ∃ (σ : Equiv.Perm (Fin n)) (p : Fin n → Fin (c - n + 1)),
      Antitone p ∧ ∀ j, a (σ j) = p j + top j := by
  have hg : StrictMono (a ∘ Tuple.sort a) :=
    (Tuple.monotone_sort a).strictMono_of_injective (ha.comp (Tuple.sort a).injective)
  have key (d : ℕ) : ∀ i j : Fin n, (i : ℕ) + d = j →
      (a ∘ Tuple.sort a) i + d ≤ (a ∘ Tuple.sort a) j := by
    induction d with
    | zero => exact fun i j h ↦ (congrArg (a ∘ Tuple.sort a) (Fin.ext h)).le
    | succ d ih =>
      intro i j h
      have := ih i ⟨i + d, by omega⟩ rfl
      have := hg (a := ⟨i + d, by omega⟩) (b := j) (by rw [Fin.lt_def]; simp; omega)
      omega
  have hle (j : Fin n) : (j : ℕ) ≤ (a ∘ Tuple.sort a) j := by
    have := key j ⟨0, j.pos⟩ j (zero_add _)
    omega
  have hlt (j : Fin n) : (a ∘ Tuple.sort a) j - j < c - n + 1 := by
    let l : Fin n := ⟨n - 1, Nat.sub_one_lt_of_lt j.isLt⟩
    have := key (n - 1 - j) j l (show (j : ℕ) + (n - 1 - j) = n - 1 by omega)
    have := hc (Tuple.sort a l)
    simp only [Function.comp_apply] at *
    omega
  refine ⟨Fin.revPerm.trans (Tuple.sort a), fun j ↦ ⟨_, hlt j.rev⟩, fun i j hij ↦ ?_, fun j ↦ ?_⟩
  · have := key (j - i) j.rev i.rev (by simp; omega)
    have := hle i.rev
    have := hle j.rev
    rw [Fin.le_def]
    simp only [Fin.val_rev] at *
    omega
  · have := hle j.rev
    simp [top] at *
    omega

end Exponents

end WebsterWilliamson.Schur
