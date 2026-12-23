import Canon.Lemmas.QuantumAffine.Expansion
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.Monomials
import Canon.Lemmas.QuantumAffine.ScreeningDominant
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Products of root monomials

A product of factors `A_{i,a}` determines its factors, and its weight determines how many of them
belong to each node.

## Main statements

* `GarsideBaxter.aProduct_injective`.
* `GarsideBaxter.mapDomain_fst_eq_of_monomialWeight_eq`.
-/

open QuantumGroup QuantumGroup.QuantumAffine
open _root_.QuantumAffine hiding IsTypeOne

namespace GarsideBaxter

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- A root exponent vanishes at the right end of another one that does not lie to the left of
its own. -/
theorem aExponent_apply_top_of_maximal (hC : C.IsFiniteType)
    {x y : I × ℂˣ} (hxy : y ≠ x)
    (hmax : ∀ n : ℕ, 0 < n → y.2 * q ^ C.d y.1 ≠ x.2 * q ^ C.d x.1 * q ^ n) :
    aExponent C q y.1 y.2 (x.1, x.2 * q ^ C.d x.1) = 0 := by
  by_contra hne
  rcases rootExponent_apply_eq_zero (q := q) hC.shortStrings y.1 y.2 _ hne with h | h |
      ⟨-, e, he, h⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [h1] at h2
    exact hxy (Prod.ext h1.symm (mul_right_cancel h2).symm)
  · obtain ⟨-, h2⟩ := Prod.mk.inj h
    refine hmax (C.d y.1 + C.d y.1) (by have := C.d_pos y.1; omega) ?_
    rw [h2, pow_add, ← mul_assoc, inv_mul_cancel_right]
  · simp only at h
    refine hmax ((C.d y.1 : ℤ) - e).toNat (by omega) ?_
    rw [h, ← zpow_natCast, ← zpow_natCast, Int.toNat_of_nonneg (by omega), mul_assoc, ← zpow_add,
      add_sub_cancel]

/-- A product of factors `A_{i,a}` determines its factors. -/
theorem aProduct_injective (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) :
    Function.Injective (aProduct C q) := by
  classical
  intro β β' h
  by_contra hne
  set S := β.support ∪ β'.support
  set T := S.filter fun x => β x ≠ β' x
  set t : I × ℂˣ → ℂˣ := fun x => x.2 * q ^ C.d x.1
  have hT : T.Nonempty := by
    obtain ⟨x, hx⟩ := Finsupp.ne_iff.mp hne
    refine ⟨x, Finset.mem_filter.mpr ⟨?_, hx⟩⟩
    by_contra hS
    simp [S] at hS
    exact hx (hS.1.trans hS.2.symm)
  obtain ⟨x, hxT, hcard⟩ := T.exists_max_image
    (fun x => (T.filter fun y => ∃ n : ℕ, 0 < n ∧ t x = t y * q ^ n).card) hT
  have hmax : ∀ y ∈ T, ∀ n : ℕ, 0 < n → t y ≠ t x * q ^ n := by
    intro y hy n hn he
    refine (hcard y hy).not_gt (Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr
      ⟨x, Finset.mem_filter.mpr ⟨hxT, n, hn, he⟩, fun hx => ?_⟩))
    · intro z hz
      obtain ⟨hzT, m, hm, hmz⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr
        ⟨hzT, m + n, by omega, by rw [he, hmz, pow_add, mul_assoc]⟩
    · obtain ⟨-, m, hm, hmx⟩ := Finset.mem_filter.mp hx
      exact hm.ne' (injective_pow_iff_not_isOfFinOrder.mpr hq
        (mul_left_cancel (a := t x) (by simpa using hmx.symm)))
  have hsum : ∀ γ : I × ℂˣ →₀ ℕ, γ.support ⊆ S → aProduct C q γ (x.1, t x) =
      ∑ y ∈ S, (γ y : ℤ) * aExponent C q y.1 y.2 (x.1, t x) := fun γ hγ => by
    rw [aProduct, Finsupp.sum_of_support_subset γ hγ (fun x k => k • aExponent C q x.1 x.2)
        fun _ _ => zero_nsmul _, Finsupp.finsetSum_apply]
    simp
  have hval := DFunLike.congr_fun h (x.1, t x)
  rw [hsum β Finset.subset_union_left, hsum β' Finset.subset_union_right, ← sub_eq_zero,
    ← Finset.sum_sub_distrib, Finset.sum_eq_single x] at hval
  · rw [← sub_mul, show aExponent C q x.1 x.2 (x.1, t x) = 1 from
      rootExponent_apply_top hq (C.d_pos x.1) x.2, mul_one] at hval
    exact (Finset.mem_filter.mp hxT).2 (by omega)
  · intro y hy hyx
    by_cases hyT : y ∈ T
    · rw [aExponent_apply_top_of_maximal hC hyx (hmax y hyT), mul_zero, mul_zero, sub_zero]
    · have : β y = β' y := by_contra fun hc => hyT (Finset.mem_filter.mpr ⟨hy, hc⟩)
      rw [this, sub_self]
  · exact fun hx => absurd (Finset.mem_filter.mp hxT).1 hx

/-- An element of the cone is minus a product of root exponents. -/
theorem exists_aProduct_of_mem_lowerCone {y : I × ℂˣ →₀ ℤ} (hy : y ∈ lowerCone C q) :
    ∃ β, y = -aProduct C q β :=
  exists_finsupp_of_mem_lowerCone hy

/-- The weight of a product of root monomials: the columns of the Cartan matrix with the numbers
of factors at the nodes. -/
theorem monomialWeight_aProduct (β : I × ℂˣ →₀ ℕ) :
    monomialWeight (aProduct C q β) =
      fun j => ∑ l, C.cartan j l * (β.mapDomain Prod.fst l : ℤ) := by
  induction β using Finsupp.induction_linear with
  | zero => funext j; simp [aProduct]
  | add f g hf hg =>
    rw [aProduct_add, map_add, hf, hg]
    funext j
    simp [Finsupp.mapDomain_add, mul_add, Finset.sum_add_distrib]
  | single x k =>
    funext j
    rw [aProduct, Finsupp.sum_single_index (by simp), map_nsmul, monomialWeight_aExponent,
      Finsupp.mapDomain_single]
    simp [Finsupp.single_apply, mul_comm]

/-- The weight of a product of root monomials determines the numbers of factors at the nodes. -/
theorem mapDomain_fst_eq_of_monomialWeight_eq (hC : C.IsFiniteType) {β : I × ℂˣ →₀ ℕ}
    {n : I → ℕ} (h : monomialWeight (aProduct C q β) = fun j => ∑ l, C.cartan j l * (n l : ℤ))
    (l : I) : β.mapDomain Prod.fst l = n l := by
  rw [monomialWeight_aProduct] at h
  have h0 : (Matrix.of fun i j => C.cartan i j).mulVec
      (fun l => (β.mapDomain Prod.fst l : ℤ) - n l) = 0 := by
    funext j
    simpa [Matrix.mulVec, dotProduct, mul_sub, sub_eq_zero] using congrFun h j
  have := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hC.det_cartan_pos.ne' h0) l
  simp only [Pi.zero_apply] at this
  omega

end GarsideBaxter
