/-
A differential that commutes with a weight operator is conjugate to the part that keeps the weight.
-/
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Weights make a filtered complex split

Let the elements of a finite set have weights, and let an endomorphism of the functions on the set
not lower the weight.  If it commutes with a second one that acts on the layer of each weight as a
scalar plus a nilpotent map, with different scalars for different weights, then it is conjugate to
its part that keeps the weight.  For a differential this says that the spectral sequence of the
weights collapses.

## Main definitions

* `FurtherProofs.SymplecticKhovanov.fromWeight`: the functions supported in weights from `n` on.
* `FurtherProofs.SymplecticKhovanov.weightPart`: the part of a function in one weight.
* `FurtherProofs.SymplecticKhovanov.keepWeight`: the part of an endomorphism that keeps the
  weight.

## Main results

* `FurtherProofs.SymplecticKhovanov.exists_conj_keepWeight`
-/

open Polynomial

namespace FurtherProofs.SymplecticKhovanov

variable {K ι : Type*} [Field K] {q : ι → ℤ} {n : ℤ} {v : ι → K}

/-- The functions supported in weights from `n` on. -/
def fromWeight (K : Type*) [Field K] (q : ι → ℤ) (n : ℤ) : Submodule K (ι → K) where
  carrier := {v | ∀ x, q x < n → v x = 0}
  add_mem' hv hw x hx := by rw [Pi.add_apply, hv x hx, hw x hx, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' r v hv x hx := by rw [Pi.smul_apply, hv x hx, smul_zero]

/-- The part of a function in the weight `n`. -/
def weightPart (K : Type*) [Field K] (q : ι → ℤ) (n : ℤ) : Module.End K (ι → K) where
  toFun v x := if q x = n then v x else 0
  map_add' v w := funext fun x => by simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' r v := funext fun x => by simp

/-- The part of an endomorphism that keeps the weight. -/
def keepWeight (q : ι → ℤ) (d : Module.End K (ι → K)) : Module.End K (ι → K) where
  toFun v x := d (weightPart K q (q x) v) x
  map_add' v w := funext fun x => by simp
  map_smul' r v := funext fun x => by simp

/-- There are fewer functions from a higher weight on. -/
theorem fromWeight_mono {m : ℤ} (h : n ≤ m) : fromWeight K q m ≤ fromWeight K q n :=
  fun _ hv x hx => hv x (hx.trans_le h)

/-- The part of weight `n` has no lower weights. -/
theorem weightPart_mem : weightPart K q n v ∈ fromWeight K q n := fun _ hx => if_neg hx.ne

/-- A function without weights below `n` is its part of weight `n` up to higher weights. -/
theorem sub_weightPart_mem (hv : v ∈ fromWeight K q n) :
    v - weightPart K q n v ∈ fromWeight K q (n + 1) := fun x hx => by
  change v x - (if q x = n then v x else 0) = 0
  split_ifs with h
  · exact sub_self _
  · rw [hv x (by omega), sub_zero]

/-- If no element has the weight `n`, a function without lower weights has higher weights only. -/
theorem mem_succ_of_notMem (hn : ∀ x, q x ≠ n) (hv : v ∈ fromWeight K q n) :
    v ∈ fromWeight K q (n + 1) := fun x hx => hv x (by have := hn x; omega)

variable {b : Module.End K (ι → K)} {c : ℤ → K} {N : ℕ}

/-- A polynomial in an endomorphism keeps what the endomorphism keeps. -/
theorem aeval_mem {P : Submodule K (ι → K)} (hb : ∀ v ∈ P, b v ∈ P) (p : K[X]) (hv : v ∈ P) :
    aeval b p v ∈ P := by
  induction p using Polynomial.induction_on with
  | C a => simpa using P.smul_mem a hv
  | add p r hp hr => simpa using P.add_mem hp hr
  | monomial k a h =>
    rw [pow_succ, ← mul_assoc, mul_comm, map_mul, aeval_X]
    exact hb _ h

/-- In one weight the second endomorphism takes no scalar but its own. -/
private theorem mem_succ_of_aeval (hb : ∀ n, ∀ v ∈ fromWeight K q n, b v ∈ fromWeight K q n)
    (hN : ∀ v ∈ fromWeight K q n, ((b - algebraMap K _ (c n)) ^ N) v ∈ fromWeight K q (n + 1))
    {T : Finset ℤ} (hT : ∀ m ∈ T, c m ≠ c n) (hv : v ∈ fromWeight K q n)
    (h : aeval b (∏ m ∈ T, (X - C (c m)) ^ N) v ∈ fromWeight K q (n + 1)) :
    v ∈ fromWeight K q (n + 1) := by
  obtain ⟨r, s, hrs⟩ : IsCoprime (∏ m ∈ T, (X - C (c m)) ^ N) ((X - C (c n)) ^ N) :=
    IsCoprime.prod_left fun m hm => (isCoprime_X_sub_C_of_isUnit_sub
      (sub_ne_zero.2 (hT m hm)).isUnit).pow
  have h1 := congrArg (fun p => aeval b p v) hrs
  simp only [map_add, map_mul, map_one, Module.End.one_apply, LinearMap.add_apply,
    Module.End.mul_apply] at h1
  rw [← h1]
  refine Submodule.add_mem _ (aeval_mem (hb _) r h) (aeval_mem (hb _) s ?_)
  simpa using hN v hv

/-- The product of the factors of the weights from `n` on kills the functions with these weights. -/
private theorem aeval_eq_zero [Finite ι] (hN : ∀ n, ∀ v ∈ fromWeight K q n,
      ((b - algebraMap K _ (c n)) ^ N) v ∈ fromWeight K q (n + 1)) {T : Finset ℤ}
    (hT : ∀ x, n ≤ q x → q x ∈ T) (hv : v ∈ fromWeight K q n) :
    aeval b (∏ m ∈ T, (X - C (c m)) ^ N) v = 0 := by
  obtain ⟨M, hM⟩ := (Set.finite_range q).bddAbove
  have hM' : ∀ x, q x ≤ M := fun x => hM ⟨x, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, M < n + k := ⟨(M + 1 - n).toNat, by omega⟩
  induction k generalizing n T v with
  | zero =>
    have h0 : v = 0 := funext fun x => hv x (by have := hM' x; omega)
    rw [h0, map_zero]
  | succ k ih =>
    by_cases hn : ∃ x, q x = n
    · obtain ⟨x, rfl⟩ := hn
      rw [← Finset.prod_erase_mul _ _ (hT x le_rfl), map_mul, Module.End.mul_apply]
      refine ih (n := q x + 1) (fun y hy => Finset.mem_erase.2 ⟨by omega, hT y (by omega)⟩) ?_
        (by push_cast at hk; omega)
      simpa using hN _ v hv
    · push Not at hn
      exact ih (n := n + 1) (fun y hy => hT y (by omega)) (mem_succ_of_notMem hn hv)
        (by push_cast at hk; omega)

/-- **Weights make a filtered complex split.**  Let `d` and `b` commute and not lower the weight,
and let `b` act on the layer of each weight as a scalar plus a nilpotent map, with different scalars
for different weights.  Then `d` is conjugate to its part that keeps the weight, by a map that keeps
every subspace which `b` and the projections to the weights keep. -/
theorem exists_conj_keepWeight [Finite ι] {d : Module.End K (ι → K)}
    (hd : ∀ n, ∀ v ∈ fromWeight K q n, d v ∈ fromWeight K q n)
    (hb : ∀ n, ∀ v ∈ fromWeight K q n, b v ∈ fromWeight K q n)
    (hN : ∀ n, ∀ v ∈ fromWeight K q n,
      ((b - algebraMap K _ (c n)) ^ N) v ∈ fromWeight K q (n + 1))
    (hc : ∀ x y, q x ≠ q y → c (q x) ≠ c (q y)) (hbd : Commute b d) :
    ∃ u : (ι → K) ≃ₗ[K] (ι → K), (∀ v, d (u v) = u (keepWeight q d v)) ∧
      ∀ P : Submodule K (ι → K), (∀ v ∈ P, b v ∈ P) → (∀ n, ∀ v ∈ P, weightPart K q n v ∈ P) →
        P.map (u : (ι → K) →ₗ[K] (ι → K)) = P := by
  classical
  have := Fintype.ofFinite ι
  let S : Finset ℤ := Finset.univ.image q
  let e : ℤ → Module.End K (ι → K) := fun n =>
    aeval b (∏ m ∈ S.filter (n < ·), (X - C (c m)) ^ N)
  let U : Module.End K (ι → K) := ∑ n ∈ S, e n ∘ₗ weightPart K q n
  have hU : ∀ v, U v = ∑ n ∈ S, e n (weightPart K q n v) := fun v => by simp [U]
  have he : ∀ n, ∀ v ∈ fromWeight K q (n + 1), e n v = 0 := fun n v hv =>
    aeval_eq_zero hN (fun x hx => Finset.mem_filter.2
      ⟨Finset.mem_image_of_mem q (Finset.mem_univ x), by omega⟩) hv
  have hcomm : ∀ n v, d (e n v) = e n (d v) := fun n v => by
    have h : ∀ p : K[X], Commute (aeval b p) d := fun p => by
      induction p using Polynomial.induction_on with
      | C a => simpa using Algebra.commute_algebraMap_left a d
      | add p r hp hr => simpa using hp.add_left hr
      | monomial k a h =>
        rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
        exact h.mul_left hbd
    exact (LinearMap.congr_fun (h _).eq v).symm
  have hinj : Function.Injective U := by
    refine (injective_iff_map_eq_zero U).2 fun v hv => ?_
    have hstep : ∀ n, v ∈ fromWeight K q n → v ∈ fromWeight K q (n + 1) := fun n hvn => by
      by_cases hn : ∃ x, q x = n
      · obtain ⟨x, hx⟩ := hn
        have hnS : n ∈ S := hx ▸ Finset.mem_image_of_mem q (Finset.mem_univ x)
        have h1 : e n (weightPart K q n v) ∈ fromWeight K q (n + 1) := by
          rw [hU, ← Finset.add_sum_erase _ _ hnS] at hv
          rw [eq_neg_of_add_eq_zero_left hv]
          refine Submodule.neg_mem _ (Submodule.sum_mem _ fun m hm => ?_)
          rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hm) with h | h
          · have h0 : weightPart K q m v = 0 := funext fun y => by
              change (if q y = m then v y else 0) = 0
              split_ifs with h2
              exacts [hvn y (h2 ▸ h), rfl]
            rw [h0, map_zero]
            exact Submodule.zero_mem _
          · exact fromWeight_mono (by omega) (aeval_mem (hb m) _ weightPart_mem)
        have h2 := mem_succ_of_aeval hb (hN n) (fun m hm => by
          obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hm
          obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 h3
          rw [← hx]
          exact hc y x (by omega)) weightPart_mem h1
        simpa using Submodule.add_mem _ (sub_weightPart_mem hvn) h2
      · push Not at hn
        exact mem_succ_of_notMem hn hvn
    obtain ⟨m, hm⟩ := (Set.finite_range q).bddBelow
    have h1 : ∀ k : ℕ, v ∈ fromWeight K q (m + k) := fun k => by
      induction k with
      | zero => exact fun x hx => absurd (hm ⟨x, rfl⟩) (by simpa using hx)
      | succ k ih => simpa [add_assoc] using hstep _ ih
    exact funext fun x => h1 (q x + 1 - m).toNat x (by omega)
  refine ⟨LinearEquiv.ofInjectiveEndo U hinj, fun v => ?_, fun P hPb hPw => ?_⟩
  · change d (U v) = U (keepWeight q d v)
    rw [hU, hU, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have h1 : weightPart K q n (keepWeight q d v) = weightPart K q n (d (weightPart K q n v)) :=
      funext fun x => by
        change (if q x = n then d (weightPart K q (q x) v) x else 0) =
          if q x = n then d (weightPart K q n v) x else 0
        split_ifs with h
        exacts [by rw [h], rfl]
    rw [hcomm, h1, ← sub_eq_zero, ← map_sub]
    exact he n _ (sub_weightPart_mem (hd n _ weightPart_mem))
  · refine Submodule.eq_of_le_of_finrank_eq ?_ (LinearEquiv.finrank_map_eq _ _)
    rintro _ ⟨v, hv, rfl⟩
    change U v ∈ P
    rw [hU]
    exact Submodule.sum_mem _ fun n _ => aeval_mem hPb _ (hPw n v hv)

end FurtherProofs.SymplecticKhovanov
