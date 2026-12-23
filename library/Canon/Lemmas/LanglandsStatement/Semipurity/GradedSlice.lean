/-
Coordinates adapted to lowering derivations of a graded polynomial algebra.
-/
import Canon.Lemmas.LanglandsStatement.Semipurity.ContractionChart
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic.FieldSimp

/-!
# Coordinates adapted to lowering derivations

Let derivations `D_a` of a polynomial algebra with positive weights each lower weights by some
`δ_a`, be triangular for brackets and independent at the origin. Then there are homogeneous
coordinates `(z, σ)`, vanishing at the origin, in which `D_a σ = 0`, `D_a z_a = 1` and
`D_a z_b = 0` for `b < a`: the orbit through the origin of the unipotent group of the derivations
is the coordinate subspace `σ = 0`, and the `σ` cut out a slice.

## Main results

* `MvPolynomial.weight_add_of_coeff_derivation_ne_zero`: lowering derivations lower weights.
* `MvPolynomial.exists_killed_of_constantCoeff_eq_zero`: the flow of the derivations.
* `MvPolynomial.exists_slice_coordinates`: the coordinates.
-/

noncomputable section

universe u

namespace MvPolynomial

variable {k : Type u} [Field k] {σ : Type*} {w : σ → ℕ}

/-- A derivation lowering the weights of the variables by `δ` lowers every weight by `δ`. -/
theorem weight_add_of_coeff_derivation_ne_zero {δ : ℕ}
    {D : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)}
    (hD : ∀ i m, coeff m (D (X i)) ≠ 0 → Finsupp.weight w m + δ = w i) {p : MvPolynomial σ k}
    {n : ℕ} (hp : IsWeightedHomogeneous w p n) {m : σ →₀ ℕ} (hm : coeff m (D p) ≠ 0) :
    Finsupp.weight w m + δ = n := by
  classical
  have hD' : D = mkDerivation k (fun i => D (X i)) := by
    refine derivation_ext fun i => ?_
    exact (mkDerivation_X (R := k) (fun i => D (X i)) i).symm
  rw [p.as_sum, map_sum, coeff_sum] at hm
  obtain ⟨s, hs, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [hD', mkDerivation_monomial, coeff_smul, Finsupp.sum, coeff_sum] at hm
  obtain ⟨i, hi, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hm)
  rw [smul_eq_mul, coeff_monomial_mul'] at hm
  split_ifs at hm with hle
  swap
  · exact absurd rfl hm
  have h := hD i _ (right_ne_zero_of_mul hm)
  have hsi : Finsupp.single i 1 ≤ s :=
    Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi))
  have h1 := congrArg (Finsupp.weight w) (add_tsub_cancel_of_le hle)
  have h2 := congrArg (Finsupp.weight w) (add_tsub_cancel_of_le hsi)
  have hsn : Finsupp.weight w s = n := hp (mem_support_iff.1 hs)
  simp only [map_add, Finsupp.weight_single, one_smul] at h1 h2
  omega

/-- The value at the origin of a derivative sees only the linear part. -/
theorem constantCoeff_derivation [Fintype σ]
    (D : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)) (p : MvPolynomial σ k) :
    constantCoeff (D p) = ∑ i, coeff (Finsupp.single i 1) p * constantCoeff (D (X i)) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← algebraMap_eq, D.map_algebraMap, map_zero]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    rw [algebraMap_eq, coeff_C, if_neg (Finsupp.single_ne_zero.2 one_ne_zero).symm, zero_mul]
  | add p q hp hq => simp only [map_add, hp, hq, coeff_add, add_mul, Finset.sum_add_distrib]
  | mul_X p i _ =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, constantCoeff_X,
      zero_mul, add_zero, Finset.sum_eq_single i]
    · rw [coeff_single_one_mul, constantCoeff_X, mul_zero, add_zero, coeff_X, if_pos rfl, mul_one]
    · intro l _ hl
      rw [coeff_single_one_mul, constantCoeff_X, mul_zero, add_zero, coeff_X,
        if_neg fun h => hl (Finsupp.single_left_injective one_ne_zero h).symm, mul_zero, zero_mul]
    · exact fun h => absurd (Finset.mem_univ i) h

variable {d : ℕ} {δ : Fin d → ℕ} {D : Fin d → Derivation k (MvPolynomial σ k) (MvPolynomial σ k)}
  (hw : ∀ i, 0 < w i)
  (hδ : ∀ a i m, coeff m (D a (X i)) ≠ 0 → Finsupp.weight w m + δ a = w i)

include hw hδ in
/-- A derivative of weight zero is its value at the origin. -/
theorem derivation_eq_C_constantCoeff {p : MvPolynomial σ k} {a : Fin d}
    (hp : IsWeightedHomogeneous w p (δ a)) : D a p = C (constantCoeff (D a p)) := by
  classical
  ext m
  rw [coeff_C]
  split_ifs with h
  · subst h
    rw [constantCoeff_eq]
  · by_contra hm
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 (Ne.symm h)
    have h1 := weight_add_of_coeff_derivation_ne_zero (hδ a) hp hm
    have h2 : w i ≤ Finsupp.weight w m :=
      Finsupp.le_weight_of_ne_zero' (w := w) (Finsupp.mem_support_iff.1 hi)
    have := hw i
    omega

omit hw in
include hδ in
/-- Repeated derivatives of a homogeneous polynomial are homogeneous, and vanish once the weight
is used up. -/
theorem weight_add_of_coeff_iterate_ne_zero {p : MvPolynomial σ k} {n : ℕ}
    (hp : IsWeightedHomogeneous w p n) (a : Fin d) (j : ℕ) {m : σ →₀ ℕ}
    (hm : coeff m ((D a)^[j] p) ≠ 0) : Finsupp.weight w m + j * δ a = n := by
  induction j generalizing m with
  | zero => simpa using hp hm
  | succ j ih =>
    rw [Function.iterate_succ', Function.comp_apply] at hm
    by_cases hle : j * δ a ≤ n
    · have h : IsWeightedHomogeneous w ((D a)^[j] p) (n - j * δ a) := fun m hm => by
        have := ih hm
        omega
      have := weight_add_of_coeff_derivation_ne_zero (hδ a) h hm
      rw [add_mul, one_mul]
      omega
    · have h : (D a)^[j] p = 0 := ext _ _ fun m => by
        rw [coeff_zero]
        by_contra hm
        exact hle (Nat.le.intro (k := Finsupp.weight w m) (by rw [add_comm]; exact ih hm))
      rw [h, map_zero, coeff_zero] at hm
      exact absurd rfl hm

variable [CharZero k] [Fintype σ]
  (hbr : ∀ a b, a < b → ⁅D b, D a⁆ ∈ Submodule.span k (D '' Set.Ioi a))

include hbr in
omit [CharZero k] [Fintype σ] in
/-- A derivative of a polynomial killed by the later derivations is killed by them. -/
theorem derivation_iterate_eq_zero {p : MvPolynomial σ k} {a : Fin d}
    (hp : ∀ l, a < l → D l p = 0) (j : ℕ) {l : Fin d} (hl : a < l) : D l ((D a)^[j] p) = 0 := by
  induction j generalizing l with
  | zero => exact hp l hl
  | succ j ih =>
    rw [Function.iterate_succ', Function.comp_apply]
    have h : (⁅D l, D a⁆ : Derivation k _ _) ((D a)^[j] p) = 0 := by
      refine Submodule.span_induction (p := fun B _ => B ((D a)^[j] p) = 0) ?_ rfl
        (fun B B' _ _ h h' => ?_) (fun c B _ h => ?_) (hbr a l hl)
      · rintro _ ⟨l', hl', rfl⟩
        exact ih hl'
      · rw [Derivation.add_apply, h, h', add_zero]
      · rw [Derivation.smul_apply, h, smul_zero]
    rwa [Derivation.commutator_apply, ih hl, map_zero, sub_zero] at h

include hw hδ hbr in
omit [Fintype σ] in
/-- One step of the flow: with `D_a y = 1` and `y` killed by the later derivations, a polynomial
killed by them is changed to one killed also by `D_a` without changing its linear part. -/
theorem exists_killed_step {y : MvPolynomial σ k} {a : Fin d}
    (hy : IsWeightedHomogeneous w y (δ a)) (hya : D a y = 1) (hyl : ∀ l, a < l → D l y = 0)
    {r : MvPolynomial σ k} {n : ℕ} (hr : IsWeightedHomogeneous w r n)
    (hrl : ∀ l, a < l → D l r = 0) (hr0 : constantCoeff (D a r) = 0) :
    ∃ r', IsWeightedHomogeneous w r' n ∧
      (∀ i, coeff (Finsupp.single i 1) r' = coeff (Finsupp.single i 1) r) ∧
      ∀ l, a ≤ l → D l r' = 0 := by
  classical
  have hδa : δ a ≠ 0 := fun h => by
    have hC : y = C (constantCoeff y) := ext _ _ fun m => by
      rw [coeff_C]
      split_ifs with hm
      · subst hm
        rw [constantCoeff_eq]
      · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 (Ne.symm hm)
        refine hy.coeff_eq_zero m fun e => ?_
        have : w i ≤ Finsupp.weight w m :=
          Finsupp.le_weight_of_ne_zero' (w := w) (Finsupp.mem_support_iff.1 hi)
        have := hw i
        omega
    rw [hC, derivation_C] at hya
    exact zero_ne_one hya
  have hy0 : constantCoeff y = 0 := hy.coeff_eq_zero 0 (by simpa using hδa.symm)
  -- the terms of the series
  let t : ℕ → MvPolynomial σ k := fun j =>
    C (((-1) ^ j : k) * ((j.factorial : k))⁻¹) * (y ^ j * (D a)^[j] r)
  have hzero : ∀ j, n < j → (D a)^[j] r = 0 := fun j hj => ext _ _ fun m => by
    rw [coeff_zero]
    by_contra hm
    have := weight_add_of_coeff_iterate_ne_zero hδ hr a j hm
    nlinarith [Nat.pos_of_ne_zero hδa]
  refine ⟨∑ j ∈ Finset.range (n + 1), t j, IsWeightedHomogeneous.sum _ _ _ fun j _ => ?_, fun i => ?_,
    fun l hl => ?_⟩
  · refine IsWeightedHomogeneous.C_mul ?_ _
    by_cases hle : j * δ a ≤ n
    · have h : IsWeightedHomogeneous w ((D a)^[j] r) (n - j * δ a) := fun m hm => by
        have := weight_add_of_coeff_iterate_ne_zero hδ hr a j hm
        omega
      have := (hy.pow j).mul h
      rwa [smul_eq_mul, Nat.add_sub_cancel' hle] at this
    · rw [show (D a)^[j] r = 0 from ext _ _ fun m => by
        rw [coeff_zero]
        by_contra hm
        have := weight_add_of_coeff_iterate_ne_zero hδ hr a j hm
        omega, mul_zero]
      exact isWeightedHomogeneous_zero k w n
  · rw [coeff_sum, Finset.sum_eq_single 0]
    · simp [t]
    · intro j _ hj
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
      rw [coeff_C_mul, show y ^ j.succ * (D a)^[j.succ] r = y * (y ^ j * (D a)^[j.succ] r) by
        rw [Nat.succ_eq_add_one, pow_succ', mul_assoc], coeff_single_one_mul, hy0, zero_mul,
        zero_add]
      rcases Nat.eq_zero_or_pos j with rfl | hj'
      · simp [hr0]
      · rw [map_mul, map_pow, hy0, zero_pow hj'.ne', zero_mul, mul_zero, mul_zero]
    · exact fun h => absurd (Finset.mem_range.2 n.succ_pos) h
  rcases hl.eq_or_lt with rfl | hl
  · -- telescoping
    have hd : ∀ j, D a (t j) =
        C (((-1) ^ j : k) * ((j.factorial : k))⁻¹) * (j • y ^ (j - 1) * (D a)^[j] r) +
          C (((-1) ^ j : k) * ((j.factorial : k))⁻¹) * (y ^ j * (D a)^[j + 1] r) := fun j => by
      simp only [t, Derivation.leibniz, derivation_C, smul_eq_mul, mul_zero, add_zero,
        Derivation.leibniz_pow, hya, Function.iterate_succ', Function.comp_apply, mul_one,
        nsmul_eq_mul]
      ring
    let s : ℕ → MvPolynomial σ k := fun j =>
      C (((-1) ^ j : k) * ((j.factorial : k))⁻¹) * (y ^ j * (D a)^[j + 1] r)
    have hA : ∀ j, C (((-1) ^ (j + 1) : k) * (((j + 1).factorial : k))⁻¹) *
        ((j + 1) • y ^ j * (D a)^[j + 1] r) = -s j := fun j => by
      have hj : ((j + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.2 j.succ_ne_zero
      have hc : (-1) ^ (j + 1) * (((j + 1).factorial : k))⁻¹ * ((j + 1 : ℕ) : k) =
          -((-1) ^ j * ((j.factorial : k))⁻¹) := by
        rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, pow_succ]
        field_simp
      simp only [s]
      rw [nsmul_eq_mul, ← map_natCast (C : k →+* MvPolynomial σ k),
        mul_assoc (C ((j + 1 : ℕ) : k)), ← mul_assoc (C _) (C _), ← map_mul, hc, map_neg, neg_mul]
    rw [map_sum, Finset.sum_congr rfl fun j _ => hd j, Finset.sum_add_distrib,
      Finset.sum_range_succ', Finset.sum_range_succ (fun j => C _ * (y ^ j * _))]
    simp only [add_tsub_cancel_right, hA, zero_nsmul, zero_mul, mul_zero, add_zero,
      hzero (n + 1) n.lt_succ_self, Finset.sum_neg_distrib, s, neg_add_cancel]
  · rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [t, Derivation.leibniz_pow, hyl l hl, derivation_iterate_eq_zero hbr hrl j hl]

variable (J : Fin d → σ)
  (hJ : IsUnit (Matrix.det (Matrix.of fun a b => constantCoeff (D a (X (J b))) :
    Matrix (Fin d) (Fin d) k)))

omit [CharZero k] [Fintype σ] in
include hδ hJ in
/-- Linear forms dual to the derivations at the origin, homogeneous of their weights. -/
theorem exists_dual_forms : ∃ y : Fin d → MvPolynomial σ k,
    (∀ a, IsWeightedHomogeneous w (y a) (δ a)) ∧
    (∀ a i, i ∉ Set.range J → coeff (Finsupp.single i 1) (y a) = 0) ∧
    ∀ l a, constantCoeff (D l (y a)) = if l = a then 1 else 0 := by
  classical
  let Q : Matrix (Fin d) (Fin d) k := Matrix.of fun a b => constantCoeff (D a (X (J b)))
  have hQ : ∀ l b, Q l b ≠ 0 → w (J b) = δ l := fun l b h => by
    have := hδ l (J b) 0 (by rwa [← constantCoeff_eq])
    simpa using this.symm
  refine ⟨fun a => ∑ b with w (J b) = δ a, C (Q⁻¹ b a) * X (J b), fun a => ?_, fun a i hi => ?_,
    fun l a => ?_⟩
  · exact IsWeightedHomogeneous.sum _ _ _ fun b hb =>
      ((Finset.mem_filter.1 hb).2 ▸ isWeightedHomogeneous_X k w (J b)).C_mul _
  · rw [coeff_sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [coeff_C_mul, coeff_X, if_neg fun h =>
      hi ⟨b, Finsupp.single_left_injective one_ne_zero h⟩, mul_zero]
  · have h1 : (Q * Q⁻¹) l a = (1 : Matrix (Fin d) (Fin d) k) l a := by rw [Q.mul_nonsing_inv hJ]
    rw [Matrix.one_apply, Matrix.mul_apply] at h1
    have hterm : ∀ b, constantCoeff (D l (C (Q⁻¹ b a) * X (J b))) = Q l b * Q⁻¹ b a := fun b => by
      simp [Derivation.leibniz, Q, mul_comm]
    rw [map_sum, map_sum, Finset.sum_congr rfl fun b _ => hterm b]
    by_cases hla : δ l = δ a
    · rw [← h1]
      refine Finset.sum_filter_of_ne fun b _ hne => ?_
      exact (hQ l b (left_ne_zero_of_mul hne)).trans hla
    · rw [if_neg fun h => hla (congrArg δ h)]
      refine Finset.sum_eq_zero fun b hb => ?_
      by_contra hne
      exact hla ((hQ l b (left_ne_zero_of_mul hne)).symm.trans (Finset.mem_filter.1 hb).2)

include hw hδ hbr hJ in
/-- A homogeneous polynomial with derivatives vanishing at the origin is, in its linear part, one
killed by the derivations from a given one on. -/
theorem exists_killed_of_constantCoeff_eq_zero (t : ℕ) {r : MvPolynomial σ k} {n : ℕ}
    (hr : IsWeightedHomogeneous w r n)
    (hr0 : ∀ l : Fin d, t ≤ l → constantCoeff (D l r) = 0) :
    ∃ r', IsWeightedHomogeneous w r' n ∧
      (∀ i, coeff (Finsupp.single i 1) r' = coeff (Finsupp.single i 1) r) ∧
      ∀ l : Fin d, t ≤ l → D l r' = 0 := by
  classical
  obtain ⟨h, hh⟩ : ∃ h, d ≤ t + h := ⟨d, Nat.le_add_left d t⟩
  induction h generalizing t r n with
  | zero => exact ⟨r, hr, fun _ => rfl, fun l hl => absurd l.2 (by omega)⟩
  | succ h ih =>
    by_cases ht : d ≤ t
    · exact ⟨r, hr, fun _ => rfl, fun l hl => absurd l.2 (by omega)⟩
    let a : Fin d := ⟨t, by omega⟩
    obtain ⟨y, hy, -, hyD⟩ := exists_dual_forms hδ J hJ
    obtain ⟨z, hz, hzlin, hzl⟩ := ih (t + 1) (hy a)
      (fun l hl => by rw [hyD, if_neg fun h => absurd (congrArg Fin.val h) (by simp [a]; omega)])
      (by omega)
    have hza : D a z = 1 := by
      rw [derivation_eq_C_constantCoeff hw hδ hz, constantCoeff_derivation]
      simp only [hzlin]
      rw [← constantCoeff_derivation, hyD, if_pos rfl, map_one]
    obtain ⟨r₁, hr₁, hr₁lin, hr₁l⟩ := ih (t + 1) hr (fun l hl => hr0 l (by omega)) (by omega)
    obtain ⟨r', hr', hlin, hl'⟩ := exists_killed_step hw hδ hbr hz hza
      (fun l hl => hzl l (Fin.lt_def.1 hl)) hr₁ (fun l hl => hr₁l l (Fin.lt_def.1 hl))
      (by rw [constantCoeff_derivation]; simp only [hr₁lin]
          rw [← constantCoeff_derivation]; exact hr0 a le_rfl)
    exact ⟨r', hr', fun i => (hlin i).trans (hr₁lin i), fun l hl => hl' l hl⟩

include hw hδ hbr hJ in
/-- **Coordinates adapted to lowering derivations.** -/
theorem exists_slice_coordinates :
    ∃ (p : ℕ) (e : MvPolynomial (Fin d ⊕ Fin p) k ≃ₐ[k] MvPolynomial σ k),
      d + p = Fintype.card σ ∧ (∀ i, constantCoeff (e (X i)) = 0) ∧
      (∀ a i, D a (e (X (Sum.inr i))) = 0) ∧
      (∀ a b, b < a → D a (e (X (Sum.inl b))) = 0) ∧
      ∀ a, D a (e (X (Sum.inl a))) = 1 := by
  classical
  obtain ⟨y, hy, hysupp, hyD⟩ := exists_dual_forms hδ J hJ
  choose z hz hzlin hzl using fun a : Fin d =>
    exists_killed_of_constantCoeff_eq_zero hw hδ hbr J hJ (a + 1) (hy a) fun l hl => by
      rw [hyD, if_neg fun h => absurd (congrArg Fin.val h) (by omega)]
  have hza : ∀ a, D a (z a) = 1 := fun a => by
    rw [derivation_eq_C_constantCoeff hw hδ (hz a), constantCoeff_derivation]
    simp only [hzlin]
    rw [← constantCoeff_derivation, hyD, if_pos rfl, map_one]
  let S := {i : σ // i ∉ Set.range J}
  let p := Fintype.card S
  let ι : Fin p → σ := fun i => ((Fintype.equivFin S).symm i).1
  let r : Fin p → MvPolynomial σ k := fun i =>
    X (ι i) - ∑ a, C (constantCoeff (D a (X (ι i)))) * y a
  have hr : ∀ i, IsWeightedHomogeneous w (r i) (w (ι i)) := fun i => by
    refine (isWeightedHomogeneous_X k w (ι i)).sub (IsWeightedHomogeneous.sum _ _ _ fun a _ => ?_)
    by_cases h : constantCoeff (D a (X (ι i))) = 0
    · rw [h, map_zero, zero_mul]
      exact isWeightedHomogeneous_zero k w _
    · have := hδ a (ι i) 0 (by rwa [← constantCoeff_eq])
      simp only [map_zero, zero_add] at this
      exact (this ▸ hy a).C_mul _
  have hr0 : ∀ i l, constantCoeff (D l (r i)) = 0 := fun i l => by
    simp [r, Derivation.leibniz, hyD]
  choose s hs hslin hsl using fun i =>
    exists_killed_of_constantCoeff_eq_zero hw hδ hbr J hJ 0 (hr i) fun l _ => hr0 i l
  let φ : MvPolynomial (Fin d ⊕ Fin p) k →ₐ[k] MvPolynomial σ k := aeval (Sum.elim z s)
  let ω : Fin d ⊕ Fin p → ℕ := Sum.elim δ fun i => w (ι i)
  have hφ : ∀ i, IsWeightedHomogeneous w (φ (X i)) (ω i) := fun i => by
    rw [aeval_X]
    rcases i with a | i
    · exact hz a
    · exact hs i
  have hJinj : Function.Injective J := fun a b h => by
    by_contra hne
    exact hJ.ne_zero (Matrix.det_zero_of_column_eq hne fun l => by simp [h])
  have hcard : d + p = Fintype.card σ := by
    have h1 := Fintype.card_subtype_compl (fun i : σ => i ∈ Set.range J)
    have h2 : Fintype.card {i : σ // i ∈ Set.range J} = d :=
      (Fintype.card_congr (Equiv.ofInjective J hJinj).symm).trans (Fintype.card_fin d)
    have h3 := Fintype.card_subtype_le fun i : σ => i ∈ Set.range J
    simp only [p, S]
    omega
  have hlin : Function.Bijective (Fintype.linearCombination k
      fun i j => coeff (Finsupp.single j 1) (φ (X i))) := by
    suffices hinj : Function.Injective (Fintype.linearCombination k
        fun i j => coeff (Finsupp.single j 1) (φ (X i))) from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by simp [Module.finrank_fintype_fun_eq_card, hcard])).1 hinj⟩
    refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
    have hval : ∀ j, ∑ a, c (Sum.inl a) * coeff (Finsupp.single j 1) (y a) +
        ∑ i, c (Sum.inr i) * coeff (Finsupp.single j 1) (r i) = 0 := fun j => by
      have h := congrFun hc j
      rw [Fintype.linearCombination_apply, Finset.sum_apply, Fintype.sum_sum_type] at h
      simpa only [Pi.smul_apply, smul_eq_mul, φ, aeval_X, Sum.elim_inl, Sum.elim_inr, hzlin,
        hslin, Pi.zero_apply] using h
    have hι : Function.Injective ι := Subtype.val_injective.comp (Equiv.injective _)
    have hinr : ∀ i, c (Sum.inr i) = 0 := fun i => by
      have h := hval (ι i)
      have hout : ι i ∉ Set.range J := ((Fintype.equivFin S).symm i).2
      simp only [r, coeff_sub, coeff_sum, coeff_C_mul, hysupp _ _ hout, mul_zero,
        Finset.sum_const_zero, sub_zero, zero_add] at h
      rwa [Finset.sum_eq_single i (fun i' _ hi' => by
          rw [coeff_X, if_neg fun e => hi' (hι (Finsupp.single_left_injective one_ne_zero e)),
            mul_zero]) (fun h => absurd (Finset.mem_univ _) h),
        coeff_X, if_pos rfl, mul_one] at h
    have hinl : ∀ l, c (Sum.inl l) = 0 := fun l => by
      have h : constantCoeff (D l (∑ a, C (c (Sum.inl a)) * y a)) = 0 := by
        rw [constantCoeff_derivation]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hj := hval j
        simp only [hinr, zero_mul, Finset.sum_const_zero, add_zero] at hj
        simp only [coeff_sum, coeff_C_mul, hj, zero_mul]
      simpa [Derivation.leibniz, hyD] using h
    funext i
    rcases i with a | i
    · exact hinl a
    · exact hinr i
  have hbij := bijective_of_bijective_linearPart (wσ := ω) hw φ hφ hlin
  refine ⟨p, AlgEquiv.ofBijective φ hbij, hcard, fun i => ?_, fun a i => ?_, fun a b hba => ?_,
    fun a => ?_⟩
  · change constantCoeff (φ (X i)) = 0
    rcases i with a | i
    · refine (hφ (Sum.inl a)).coeff_eq_zero 0 ?_
      simp only [ω, Sum.elim_inl, map_zero]
      intro h
      obtain ⟨j, hj⟩ : ∃ j, coeff (Finsupp.single j 1) (y a) ≠ 0 := by
        by_contra! hne
        have := hyD a a
        rw [constantCoeff_derivation] at this
        simp [hne] at this
      have hwj := hy a hj
      rw [Finsupp.weight_single, one_smul] at hwj
      exact (hw j).ne' (hwj.trans h.symm)
    · exact (hφ (Sum.inr i)).coeff_eq_zero 0 (by simpa [ω] using (hw (ι i)).ne)
  · change D a (φ (X (Sum.inr i))) = 0
    rw [aeval_X]
    exact hsl i a (Nat.zero_le _)
  · change D a (φ (X (Sum.inl b))) = 0
    rw [aeval_X]
    exact hzl b a hba
  · change D a (φ (X (Sum.inl a))) = 1
    rw [aeval_X]
    exact hza a

end MvPolynomial
