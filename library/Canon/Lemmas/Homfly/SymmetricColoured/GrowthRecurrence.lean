/-
A sequence of linear growth satisfies a recurrence with polynomial coefficients.
-/
import Canon.Lemmas.QHolonomic.Proper
import Canon.Lemmas.QHolonomic.SubfieldRelations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# A sequence of linear growth satisfies a recurrence

Let `v` be a unit of a field `K` and `F` a function on the integers whose spaces of shifts grow at
most linearly.  The functions `x ↦ v ^ (a x) F (x + b)` with `|a|, |b| ≤ m` are `(2 m + 1) ^ 2` in
number and span a space of dimension `O(m)`, so one combination of them vanishes: after a
translation this is a nonzero family of polynomials `c i` with
`∑ i, (c i)(v ^ n) F (n + i) = 0` for all `n`.  If a positive power `q = v ^ e` and the values of
`F` at the natural numbers lie in a subfield, a linear functional moves the relation into the
subfield.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `Homfly.SymColour.exists_recurrence_of_hasGrowth`;
* `Homfly.SymColour.exists_recurrence_subfield`.
-/

noncomputable section

open Finset QHolonomic Polynomial

namespace Homfly.SymColour

variable {K : Type*} [Field K]

/-- Linear growth gives a vanishing combination of the shifts by a box. -/
theorem exists_relation_of_hasGrowth {v : Kˣ} {F : (Unit → ℤ) → K} (hF : HasGrowth v 1 F) :
    ∃ (m : ℕ) (g : (Unit → ℤ) × (Unit → ℤ) → K),
      (∃ p ∈ box Unit m ×ˢ box Unit m, g p ≠ 0) ∧
        ∀ x, ∑ p ∈ box Unit m ×ˢ box Unit m, g p * (qchar v p.1 x * F (x + p.2)) = 0 := by
  classical
  obtain ⟨C, hC⟩ := hF
  refine ⟨C + 1, ?_⟩
  set s := box Unit (C + 1) ×ˢ box Unit (C + 1) with hs
  have hdep : ¬ LinearIndependent K fun p : s => shiftGen v F p.1 := by
    intro hli
    have hmem : ∀ p : s, shiftGen v F p.1 ∈ shiftSpan v (C + 1) F := fun p =>
      shiftGen_mem_shiftSpan v F (mem_product.1 p.2).1 (mem_product.1 p.2).2
    have := finiteDimensional_shiftSpan v (C + 1) F
    have h1 : LinearIndependent K fun p : s => (⟨_, hmem p⟩ : shiftSpan v (C + 1) F) :=
      LinearIndependent.of_comp (shiftSpan v (C + 1) F).subtype hli
    have h2 := h1.fintype_card_le_finrank.trans (hC (C + 1))
    rw [Fintype.card_coe, hs, card_product, card_box, Fintype.card_unit, pow_one, pow_one] at h2
    nlinarith
  obtain ⟨g, hsum, p, hp⟩ := Fintype.not_linearIndependent_iff.1 hdep
  refine ⟨fun p => if h : p ∈ s then g ⟨p, h⟩ else 0, ⟨p.1, p.2, by simpa using hp⟩, fun x => ?_⟩
  have h3 := congrFun hsum x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h3
  rw [← Finset.sum_coe_sort, ← h3]
  exact Finset.sum_congr rfl fun i _ => by simp [shiftGen]

/-- **A sequence of linear growth satisfies a recurrence** with coefficients polynomial in
`v ^ n`. -/
theorem exists_recurrence_of_hasGrowth {v : Kˣ} {F : (Unit → ℤ) → K} (hF : HasGrowth v 1 F) :
    ∃ (d : ℕ) (c : Fin (d + 1) → K[X]), (∃ i, c i ≠ 0) ∧
      ∀ n : ℤ, ∑ i, (c i).eval ((v ^ n : Kˣ) : K) * F (fun _ => n + (i : ℕ)) = 0 := by
  classical
  obtain ⟨m, g, ⟨p₀, hp₀, hg₀⟩, hrel⟩ := exists_relation_of_hasGrowth hF
  set s := box Unit m ×ˢ box Unit m with hs
  have hbd : ∀ p ∈ s, -(m : ℤ) ≤ p.1 () ∧ p.1 () ≤ m ∧ -(m : ℤ) ≤ p.2 () ∧ p.2 () ≤ m := by
    intro p hp
    rw [hs, mem_product, mem_box_unit, mem_box_unit, abs_le, abs_le] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2⟩
  -- the row and the degree of a term after the translation by `m`
  let row : (Unit → ℤ) × (Unit → ℤ) → ℕ := fun p => (p.2 () + m).toNat
  let deg : (Unit → ℤ) × (Unit → ℤ) → ℕ := fun p => (p.1 () + m).toNat
  let c : Fin (2 * m + 1) → K[X] := fun i => ∑ p ∈ s with row p = i,
    monomial (deg p) (g p * ((v ^ (p.1 () * m) : Kˣ) : K))
  have hrow : ∀ p ∈ s, row p < 2 * m + 1 := by
    intro p hp
    have := hbd p hp
    simp only [row]
    omega
  refine ⟨2 * m, c, ⟨⟨row p₀, hrow _ hp₀⟩, ?_⟩, fun n => ?_⟩
  · intro h0
    have h1 := congrArg (fun f : K[X] => f.coeff (deg p₀)) h0
    simp only [c, finsetSum_coeff, coeff_monomial, coeff_zero] at h1
    rw [Finset.sum_eq_single_of_mem p₀ (by simp [hp₀])] at h1
    · rw [if_pos rfl] at h1
      exact hg₀ ((mul_eq_zero.1 h1).resolve_right (Units.ne_zero _))
    · intro p hp hne
      rw [mem_filter] at hp
      rw [if_neg]
      intro hd
      refine hne (Prod.ext (funext fun _ => ?_) (funext fun _ => ?_))
      · have := hbd p hp.1
        have := hbd p₀ hp₀
        simp only [deg] at hd
        show p.1 () = p₀.1 ()
        omega
      · have := hbd p hp.1
        have := hbd p₀ hp₀
        have hr := hp.2
        simp only [row] at hr
        show p.2 () = p₀.2 ()
        omega
  · have h1 := hrel fun _ => n + m
    have h2 : ∑ i, (c i).eval ((v ^ n : Kˣ) : K) * F (fun _ => n + (i : ℕ)) =
        ∑ p ∈ s, g p * ((v ^ (p.1 () * m) : Kˣ) : K) * ((v ^ n : Kˣ) : K) ^ deg p *
          F (fun _ => n + row p) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := s) (t := range (2 * m + 1)) (g := row)
        (fun p hp => mem_range.2 (hrow p hp)), ← Fin.sum_univ_eq_sum_range]
      refine sum_congr rfl fun i _ => ?_
      rw [eval_finsetSum, sum_mul]
      refine sum_congr rfl fun p hp => ?_
      rw [(mem_filter.1 hp).2, eval_monomial]
    rw [h2, ← mul_zero ((v ^ ((m : ℤ) * n) : Kˣ) : K), ← h1, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    have hb := hbd p hp
    have e1 : (fun _ : Unit => n + (row p : ℤ)) = (fun _ : Unit => n + (m : ℤ)) + p.2 := by
      funext u
      simp only [Pi.add_apply, row]
      rw [Int.toNat_of_nonneg (show (0 : ℤ) ≤ p.2 () + m by omega)]
      cases u
      exact (add_assoc n _ _).symm.trans (by rw [add_comm (n + p.2 ())]; abel)
    have e2 : ((v ^ (p.1 () * m) : Kˣ) : K) * ((v ^ n : Kˣ) : K) ^ deg p =
        ((v ^ ((m : ℤ) * n) : Kˣ) : K) * qchar v p.1 (fun _ => n + m) := by
      rw [qchar, Fintype.sum_unique, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul,
        ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
      congr 2
      have : (deg p : ℤ) = p.1 () + m := by simp only [deg]; omega
      rw [this]
      simp only [PUnit.default_eq_unit]
      ring
    rw [e1, mul_assoc (g p), e2]
    ring

/-- **The recurrence over a subfield**: if `q = v ^ e` with `e ≠ 0` and the values of `F` at the
natural numbers lie in `K₀`, the recurrence may be taken over `K₀`, in powers of `q`. -/
theorem exists_recurrence_subfield {K₀ : Type*} [Field K₀] [Algebra K₀ K] {v : Kˣ}
    {F : (Unit → ℤ) → K} (hF : HasGrowth v 1 F) {e : ℕ} (he : e ≠ 0) {q : K₀}
    (hq : algebraMap K₀ K q = (v : K) ^ e) (G : ℕ → K₀)
    (hG : ∀ n : ℕ, algebraMap K₀ K (G n) = F fun _ => n) :
    ∃ (d : ℕ) (c : Fin (d + 1) → K₀[X]), (∃ i, c i ≠ 0) ∧
      ∀ n : ℕ, ∑ i, (c i).eval (q ^ n) * G (n + i) = 0 := by
  classical
  obtain ⟨d, c, ⟨i₀, hi₀⟩, hrel⟩ := exists_recurrence_of_hasGrowth (hF.pow he)
  obtain ⟨j₀, hj₀⟩ : ∃ j, (c i₀).coeff j ≠ 0 := by
    by_contra h
    push Not at h
    exact hi₀ (Polynomial.ext fun j => by simp [h j])
  obtain ⟨φ, hφ⟩ : ∃ φ : K →ₗ[K₀] K₀, φ ((c i₀).coeff j₀) ≠ 0 := by
    by_contra h
    push Not at h
    exact hj₀ ((Module.forall_dual_apply_eq_zero_iff K₀ _).1 h)
  let c' : Fin (d + 1) → K₀[X] := fun i =>
    ∑ j ∈ (c i).support, monomial j (φ ((c i).coeff j))
  have hcoeff : ∀ i j, (c' i).coeff j = φ ((c i).coeff j) := by
    intro i j
    simp only [c', finsetSum_coeff, coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [notMem_support_iff.1 h, map_zero]
  refine ⟨d, c', ⟨i₀, fun h => hφ ?_⟩, fun n => ?_⟩
  · rw [← hcoeff, h, coeff_zero]
  · have h1 := congrArg φ (hrel n)
    rw [map_sum, map_zero] at h1
    refine Eq.trans (sum_congr rfl fun i _ => ?_) h1
    have h2 : (((v ^ e) ^ (n : ℤ) : Kˣ) : K) = algebraMap K₀ K (q ^ n) := by
      rw [map_pow, hq, zpow_natCast]
      simp
    have h3 : (fun _ : Unit => (n : ℤ) + (i : ℕ)) = fun _ : Unit => ((n + i : ℕ) : ℤ) := by
      push_cast
      rfl
    have h4 : (c i).eval ((((v ^ e) ^ (n : ℤ) : Kˣ)) : K) * F (fun _ => (n : ℤ) + (i : ℕ)) =
        ∑ j ∈ (c i).support, ((q ^ n) ^ j * G (n + i)) • (c i).coeff j := by
      rw [h2, h3, ← hG, eval_eq_sum, Polynomial.sum_def, sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, map_mul, map_pow _ (q ^ n)]
      ring
    rw [h4, map_sum, eval_eq_sum]
    rw [Polynomial.sum_over_range' (c' i) (by simp) ((c i).natDegree + 1) ?_]
    · rw [sum_mul]
      rw [← Finset.sum_subset (s₁ := (c i).support) (s₂ := range ((c i).natDegree + 1))
        (fun j hj => mem_range.2 (Nat.lt_succ_of_le (le_natDegree_of_mem_supp j hj)))]
      · refine sum_congr rfl fun j _ => ?_
        rw [map_smul, smul_eq_mul, hcoeff]
        ring
      · intro j _ hj
        rw [hcoeff, notMem_support_iff.1 hj, map_zero]
        ring
    · refine Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_)
      rw [hcoeff, coeff_eq_zero_of_natDegree_lt hj, map_zero]

end Homfly.SymColour

end
