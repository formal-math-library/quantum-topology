/-
Functions of integer labels that are polynomial.

Lemma-level file: no notion of the library is defined here.
-/
import Canon.Lemmas.Algebra.DifferenceDegree
import Canon.Lemmas.HomogeneousBraid.Series
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.CharZero.Defs
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Polynomial functions of integer labels

A function of several natural numbers of bounded difference degree is the restriction of exactly
one polynomial, so it extends to integer labels, and an identity between polynomial functions
that holds at natural labels holds at integer labels.

## Main results

* `DifferenceDegree.DegLT.exists_polynomial`
* `HomogeneousBraid.IsPolyFun.eq_of_forall_natCast`
* `HomogeneousBraid.IsPolySeries.eq_of_forall_natCast`
* `HomogeneousBraid.exists_isPolySeries_of_hasSlope`
-/

open MvPolynomial Finset

variable {K : Type*} [CommRing K] {σ : Type*}

namespace DifferenceDegree

/-- A function of natural labels of bounded difference degree is a polynomial in the labels. -/
theorem DegLT.exists_polynomial [Algebra ℚ K] [Fintype σ] [DecidableEq σ] {d : ℕ} {f : (σ → ℕ) → K}
    (hf : DegLT d f) : ∃ P : MvPolynomial σ K, ∀ s, f s = eval (fun i => (s i : K)) P := by
  let L := labelEval K (fun m : σ →₀ ℕ => (1 : K) • f ⇑m)
  have hL : ∀ {P : MvPolynomial σ K},
      P ∈ Ideal.span (Set.range fun i : σ => (X i - C 1 : MvPolynomial σ K)) ^ d → L P = 0 :=
    fun {P} hP => labelEval_eq_zero_of_mem_pow (fun _ => (1 : K)) (fun _ => 1)
      (fun _ _ => (one_mul (1 : K)).symm) hf hP
  let ch : ℕ → σ → MvPolynomial σ K := fun k i =>
    C (algebraMap ℚ K (k.factorial : ℚ)⁻¹) * Polynomial.aeval (X i) (descPochhammer K k)
  have hch : ∀ (k : ℕ) (i : σ) (s : σ → ℕ),
      eval (fun i => (s i : K)) (ch k i) = ((s i).choose k : K) := fun k i s => by
    rw [map_mul, eval_C]
    have h1 : eval (fun i => (s i : K)) (Polynomial.aeval (X i) (descPochhammer K k)) =
        ((s i).descFactorial k : K) := by
      rw [← descPochhammer_eval_eq_descFactorial, ← MvPolynomial.coe_aeval_eq_eval, RingHom.coe_coe,
        ← Polynomial.aeval_algHom_apply, aeval_X, Polynomial.aeval_def, Polynomial.eval,
        Algebra.algebraMap_self]
    rw [h1, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← map_natCast (algebraMap ℚ K),
      ← mul_assoc, ← map_mul, inv_mul_cancel₀ (by exact_mod_cast k.factorial_ne_zero), map_one,
      one_mul]
  refine ⟨∑ α ∈ Fintype.piFinset fun _ : σ => range d,
    C (L (∏ i, (X i - 1) ^ α i)) * ∏ i, ch (α i) i, fun s => ?_⟩
  have hf1 : f s = L (monomial (Finsupp.equivFunOnFinite.symm s) 1) := by
    simp [L, labelEval_monomial]
  have hbin : (monomial (Finsupp.equivFunOnFinite.symm s) (1 : K)) =
      ∑ α ∈ Fintype.piFinset fun i => range (s i + 1),
        C ((∏ i, ((s i).choose (α i) : K))) * ∏ i, (X i - 1) ^ α i := by
    rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ fun i => by rw [pow_zero]]
    conv_lhs =>
      enter [2, i]
      rw [Finsupp.equivFunOnFinite_symm_apply_apply,
        ← sub_add_cancel (X i : MvPolynomial σ K) 1, add_pow]
      enter [2, j]
      rw [one_pow, mul_one, mul_comm]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.prod_mul_distrib, map_prod]
    simp
  rw [hf1, hbin, map_sum, map_sum]
  have hterm : ∀ α : σ → ℕ,
      L (C (∏ i, ((s i).choose (α i) : K)) * ∏ i, (X i - 1) ^ α i) =
        eval (fun i => (s i : K)) (C (L (∏ i, (X i - 1) ^ α i)) * ∏ i, ch (α i) i) := by
    intro α
    rw [← smul_eq_C_mul, map_smul, map_mul, eval_C]
    simp only [map_prod, hch, smul_eq_mul, mul_comm]
  simp only [hterm]
  -- both sums reduce to the multi-indices below `s + 1` and `d`
  rw [← Finset.sum_subset (s₁ := Fintype.piFinset fun i => range (min (s i + 1) d))
    (s₂ := Fintype.piFinset fun i => range (s i + 1))]
  · refine Finset.sum_subset ?_ fun α hα hα' => ?_
    · exact Fintype.piFinset_subset _ _ fun i => range_mono (min_le_right _ _)
    · obtain ⟨i, hi⟩ : ∃ i, s i < α i := by
        simp only [Fintype.mem_piFinset, mem_range] at hα hα'
        by_contra h
        push Not at h
        exact hα' fun i => lt_min (Nat.lt_succ_of_le (h i)) (hα i)
      rw [map_mul]
      refine mul_eq_zero_of_right _ ?_
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by
        rw [hch, Nat.choose_eq_zero_of_lt hi, Nat.cast_zero])
  · exact Fintype.piFinset_subset _ _ fun i => range_mono (min_le_left _ _)
  · intro α hα hα'
    obtain ⟨i, hi⟩ : ∃ i, d ≤ α i := by
      simp only [Fintype.mem_piFinset, mem_range] at hα hα'
      by_contra h
      push Not at h
      exact hα' fun i => lt_min (hα i) (h i)
    rw [map_mul, eval_C, hL, zero_mul]
    refine Ideal.mem_of_dvd _ ((pow_dvd_pow _ hi).trans
      (Finset.dvd_prod_of_mem (fun i => (X i - 1 : MvPolynomial σ K) ^ α i) (Finset.mem_univ i))) ?_
    exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range.mpr ⟨i, by simp⟩)) d

end DifferenceDegree

namespace HomogeneousBraid

/-- Constant functions. -/
theorem isPolyFun_const (a : K) : IsPolyFun (σ := σ) fun _ => a := ⟨C a, fun m => by simp⟩

/-- The labels. -/
theorem isPolyFun_apply (i : σ) : IsPolyFun (A := K) fun m : σ → ℤ => (m i : K) :=
  ⟨X i, fun m => by simp⟩

/-- Sums of polynomial functions. -/
theorem IsPolyFun.add {f g : (σ → ℤ) → K} (hf : IsPolyFun f) (hg : IsPolyFun g) :
    IsPolyFun fun m => f m + g m := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P + Q, fun m => by simp [hP, hQ]⟩

/-- Products of polynomial functions. -/
theorem IsPolyFun.mul {f g : (σ → ℤ) → K} (hf : IsPolyFun f) (hg : IsPolyFun g) :
    IsPolyFun fun m => f m * g m := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P * Q, fun m => by simp [hP, hQ]⟩

/-- Finite sums of polynomial functions. -/
theorem IsPolyFun.sum {α : Type*} (s : Finset α) {f : α → (σ → ℤ) → K}
    (hf : ∀ a ∈ s, IsPolyFun (f a)) : IsPolyFun fun m => ∑ a ∈ s, f a m := by
  choose P hP using hf
  exact ⟨∑ a : {x // x ∈ s}, P a.val a.property, fun m => by
    rw [map_sum]
    beta_reduce
    rw [← Finset.sum_attach s]
    exact Finset.sum_congr rfl fun a _ => hP a.1 a.2 m⟩

/-- Polynomial functions composed with maps of labels whose components are polynomial. -/
theorem IsPolyFun.comp {τ : Type*} {f : (σ → ℤ) → K} (hf : IsPolyFun f) {l : (τ → ℤ) → σ → ℤ}
    (hl : ∀ i, IsPolyFun (A := K) fun m => (l m i : K)) : IsPolyFun fun m => f (l m) := by
  obtain ⟨P, hP⟩ := hf
  choose Q hQ using hl
  refine ⟨bind₁ Q P, fun m => ?_⟩
  simp only [hP]
  have hQ' : ∀ i, ((l m i : ℤ) : K) = eval (fun i => (m i : K)) (Q i) := fun i => hQ i m
  simp only [hQ']
  exact (eval₂Hom_bind₁ _ _ Q P).symm

/-- Two polynomial functions that agree at natural labels agree at all integer labels. -/
theorem IsPolyFun.eq_of_forall_natCast [IsDomain K] [CharZero K] {f g : (σ → ℤ) → K}
    (hf : IsPolyFun f) (hg : IsPolyFun g)
    (h : ∀ s : σ → ℕ, f (fun i => (s i : ℤ)) = g (fun i => (s i : ℤ))) : f = g := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  have hPQ : P = Q := by
    refine MvPolynomial.funext_set (fun _ => Set.range (Nat.cast : ℕ → K))
      (fun _ => Set.infinite_range_of_injective Nat.cast_injective) fun x hx => ?_
    choose s hs using fun i => hx i (Set.mem_univ i)
    have := h s
    rw [hP, hQ] at this
    simp only [Int.cast_natCast] at this
    simpa only [hs] using this
  funext m
  rw [hP, hQ, hPQ]

/-- Constant series. -/
theorem isPolySeries_const (a : PowerSeries K) : IsPolySeries (σ := σ) fun _ => a :=
  fun _ => isPolyFun_const _

/-- Products of series with polynomial coefficients. -/
theorem IsPolySeries.mul {F G : (σ → ℤ) → PowerSeries K} (hF : IsPolySeries F)
    (hG : IsPolySeries G) : IsPolySeries fun m => F m * G m := fun j => by
  simp only [PowerSeries.coeff_mul]
  exact IsPolyFun.sum _ fun p _ => (hF p.1).mul (hG p.2)

/-- Finite products of series with polynomial coefficients. -/
theorem IsPolySeries.prod {α : Type*} (s : Finset α) {F : α → (σ → ℤ) → PowerSeries K}
    (hF : ∀ a ∈ s, IsPolySeries (F a)) : IsPolySeries fun m => ∏ a ∈ s, F a m := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPolySeries_const (K := K) (σ := σ) 1
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).mul
      (ih fun b hb => hF b (Finset.mem_insert_of_mem hb))

/-- Series with polynomial coefficients composed with maps of labels. -/
theorem IsPolySeries.comp {τ : Type*} {F : (σ → ℤ) → PowerSeries K} (hF : IsPolySeries F)
    {l : (τ → ℤ) → σ → ℤ} (hl : ∀ i, IsPolyFun (A := K) fun m => (l m i : K)) :
    IsPolySeries fun m => F (l m) :=
  fun j => (hF j).comp hl

/-- Two series with polynomial coefficients that agree at natural labels agree at all integer
labels. -/
theorem IsPolySeries.eq_of_forall_natCast [IsDomain K] [CharZero K]
    {F G : (σ → ℤ) → PowerSeries K} (hF : IsPolySeries F)
    (hG : IsPolySeries G)
    (h : ∀ s : σ → ℕ, F (fun i => (s i : ℤ)) = G (fun i => (s i : ℤ))) : F = G :=
  funext fun m => PowerSeries.ext fun j =>
    congrFun ((hF j).eq_of_forall_natCast (hG j) fun s => by rw [h s]) m

/-- A series of bounded slope extends to integer labels with polynomial coefficients. -/
theorem exists_isPolySeries_of_hasSlope [Algebra ℚ K] [Fintype σ] [DecidableEq σ] {a : ℕ}
    {f : (σ → ℕ) → PowerSeries K} (hf : DifferenceDegree.HasSlope a f) :
    ∃ F : (σ → ℤ) → PowerSeries K, IsPolySeries F ∧ ∀ s, F (fun i => (s i : ℤ)) = f s := by
  choose P hP using fun j => (hf j).exists_polynomial
  refine ⟨fun m => PowerSeries.mk fun j => eval (fun i => (m i : K)) (P j),
    fun j => ⟨P j, fun m => PowerSeries.coeff_mk _ _⟩, fun s => ?_⟩
  ext j
  simp [hP]

/-- Integer powers of a series with constant term `1` have polynomial coefficients in the
exponent. -/
theorem isPolySeries_zpow [Algebra ℚ K] [IsDomain K] [CharZero K] {u : (PowerSeries K)ˣ}
    (hu : PowerSeries.constantCoeff (u : PowerSeries K) = 1) :
    IsPolySeries fun x : Fin 1 → ℤ => ((u ^ x 0 : (PowerSeries K)ˣ) : PowerSeries K) := by
  obtain ⟨F, hF, hFu⟩ := exists_isPolySeries_of_hasSlope
    (DifferenceDegree.hasSlope_pow hu (DifferenceDegree.isStep_apply (0 : Fin 1)))
  have hl : ∀ i, IsPolyFun (A := K) fun x : Fin 1 → ℤ => (((fun j => x j + 1) i : ℤ) : K) :=
    fun i => by
      simpa only [Int.cast_add, Int.cast_one] using (isPolyFun_apply i).add (isPolyFun_const 1)
  have hstep := IsPolySeries.eq_of_forall_natCast (hF.comp (l := fun x i => x i + 1) hl)
    (hF.mul (isPolySeries_const (u : PowerSeries K))) fun s => by
      have h1 := hFu fun i => s i + 1
      simp only [Nat.cast_add, Nat.cast_one] at h1
      simp only [h1, hFu, pow_succ]
  have key : ∀ z : ℤ, F (fun _ => z) = ((u ^ z : (PowerSeries K)ˣ) : PowerSeries K) := by
    intro z
    induction z with
    | zero => simpa using hFu fun _ => 0
    | succ n ih =>
      have h := congrFun hstep fun _ => (n : ℤ)
      simp only at h
      rw [h, ih, zpow_add_one, Units.val_mul]
    | pred n ih =>
      have h := congrFun hstep fun _ => -(n : ℤ) - 1
      simp only [sub_add_cancel, ih] at h
      rw [zpow_sub_one, Units.val_mul, h, mul_assoc, Units.mul_inv, mul_one]
  have heq : (fun x : Fin 1 → ℤ => ((u ^ x 0 : (PowerSeries K)ˣ) : PowerSeries K)) = F :=
    funext fun x => by
      rw [← key]
      exact congrArg F (funext fun i => by rw [Subsingleton.elim i 0])
  rw [heq]
  exact hF

end HomogeneousBraid
