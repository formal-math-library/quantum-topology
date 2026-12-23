import Canon.Lemmas.LieSuper.Duflo.ConvExp
import Canon.Lemmas.RingTheory.PowerSeries.ExpFormula

/-!
# Summing filtered series in the convolution algebra

For a zero bracket the convolution algebra `WithConv (U(g) →ₗ[R] A)` is filtered by the
submodules `convGE g hg A n` of the maps that vanish on the components of degree below `n`, and
it is complete for this filtration. A formal power series in a variable `t` whose coefficient
of `t ^ n` lies in `convGE g hg A n` (a member of `filteredSeries g hg`) can therefore be summed
at `t = 1`: `convSum g hg F`. The sum is multiplicative (`convSum_mul`), it is computed by a
finite sum on every element (`convSum_apply`), and it turns the formal exponential of a series
into the convolution exponential (`cexp_convSum`).

This is the bridge between identities of formal power series in one variable, such as the
exponential formula `PowerSeries.flow_add_mulLeft_one`, and identities in the convolution
algebra.
-/

open Finset

namespace LieSuper

namespace UniversalEnveloping

section Filtration

variable {R : Type*} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  (g : LieSuperalgebraB R L) (hg : g.bracket = 0) (A : Type*) [Ring A] [Algebra R A]

/-- The linear maps `U(g) → A` that vanish on the homogeneous components of degree below `n`,
for a zero bracket: the `n`-th step of the filtration of the convolution algebra. -/
noncomputable def convGE (n : ℕ) :
    Submodule R (WithConv (UniversalEnveloping g →ₗ[R] A)) where
  carrier := {f | ∀ d, d < n → piece g hg d f = 0}
  add_mem' := by
    intro f h hf hh d hd
    rw [map_add, hf d hd, hh d hd, add_zero]
  zero_mem' := fun d _ => map_zero _
  smul_mem' := by
    intro c f hf d hd
    rw [map_smul, hf d hd, smul_zero]

variable {A}

/-- Every map lies in the step `0` of the filtration. -/
theorem mem_convGE_zero (f : WithConv (UniversalEnveloping g →ₗ[R] A)) :
    f ∈ convGE g hg A 0 :=
  fun _ hd => absurd hd (Nat.not_lt_zero _)

/-- The filtration is multiplicative. -/
theorem mul_mem_convGE {m n : ℕ} {f h : WithConv (UniversalEnveloping g →ₗ[R] A)}
    (hf : f ∈ convGE g hg A m) (hh : h ∈ convGE g hg A n) :
    f * h ∈ convGE g hg A (m + n) := by
  intro d hd
  rw [piece_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hp' := mem_antidiagonal.mp hp
  by_cases h1 : p.1 < m
  · rw [hf p.1 h1, zero_mul]
  · rw [hh p.2 (by omega), mul_zero]

/-- A map that vanishes on the components of degree below `n` vanishes at every element without
components of degree `n` or more. -/
theorem apply_eq_zero_of_mem_convGE {n : ℕ} {f : WithConv (UniversalEnveloping g →ₗ[R] A)}
    (hf : f ∈ convGE g hg A n) {u : UniversalEnveloping g}
    (hu : ∀ d, n ≤ d → degreeComp g hg d u = 0) : f.ofConv u = 0 := by
  obtain ⟨N, hN⟩ := exists_degreeComp_eq_zero g hg u
  rw [← sum_degreeComp g hg u hN, map_sum]
  refine Finset.sum_eq_zero fun d _ => ?_
  by_cases hd : d < n
  · rw [← piece_apply, hf d hd]
    rfl
  · rw [hu d (by omega), map_zero]

/-- The formal power series in one variable `t` with coefficients in the convolution algebra
whose coefficient of `t ^ n` vanishes on the components of degree below `n`. Such a series can
be summed at `t = 1`. -/
noncomputable def filteredSeries :
    Subalgebra R (PowerSeries (WithConv (UniversalEnveloping g →ₗ[R] A))) where
  carrier := {F | ∀ n, PowerSeries.coeff n F ∈ convGE g hg A n}
  mul_mem' := by
    intro F G hF hG n
    rw [PowerSeries.coeff_mul]
    refine Submodule.sum_mem _ fun p hp => ?_
    have h := mul_mem_convGE g hg (hF p.1) (hG p.2)
    rwa [mem_antidiagonal.mp hp] at h
  add_mem' := by
    intro F G hF hG n
    rw [map_add]
    exact Submodule.add_mem _ (hF n) (hG n)
  algebraMap_mem' := by
    intro r n
    cases n with
    | zero => exact mem_convGE_zero g hg _
    | succ n =>
      have h : PowerSeries.coeff (n + 1) (algebraMap R
          (PowerSeries (WithConv (UniversalEnveloping g →ₗ[R] A))) r) = 0 := by
        rw [PowerSeries.algebraMap_apply, PowerSeries.coeff_C, if_neg (Nat.succ_ne_zero n)]
      rw [h]
      exact Submodule.zero_mem _

/-- The sum at `t = 1` of a formal power series in `t` with coefficients in the convolution
algebra: on the component of degree `d` it is the sum of the coefficients of `t ^ n` for
`n ≤ d`. For a series of `filteredSeries` this is the sum of all the coefficients. -/
noncomputable def convSum (F : PowerSeries (WithConv (UniversalEnveloping g →ₗ[R] A))) :
    WithConv (UniversalEnveloping g →ₗ[R] A) :=
  WithConv.toConv (byDegree g hg fun d => ∑ n ∈ range (d + 1), (PowerSeries.coeff n F).ofConv)

/-- The part of `convSum g hg F` on the component of degree `d`. -/
theorem piece_convSum (d : ℕ) (F : PowerSeries (WithConv (UniversalEnveloping g →ₗ[R] A))) :
    piece g hg d (convSum g hg F) =
      ∑ n ∈ range (d + 1), piece g hg d (PowerSeries.coeff n F) := by
  apply WithConv.ofConv_injective
  ext u
  rw [piece_apply, convSum, WithConv.ofConv_toConv, byDegree_degreeComp, WithConv.ofConv_sum,
    LinearMap.sum_apply, LinearMap.sum_apply]
  rfl

/-- A sum over the pairs `(i, j)` with `i + j ≤ d`, arranged by the value of `i + j`, is the sum
over the square `i, j ≤ d` when the terms with `i + j > d` vanish. -/
theorem sum_range_sum_antidiagonal_eq_sum_range_sum_range {M : Type*} [AddCommMonoid M] (d : ℕ)
    (f : ℕ × ℕ → M) (hf : ∀ p : ℕ × ℕ, d < p.1 + p.2 → f p = 0) :
    ∑ n ∈ range (d + 1), ∑ p ∈ antidiagonal n, f p =
      ∑ i ∈ range (d + 1), ∑ j ∈ range (d + 1), f (i, j) := by
  rw [← Finset.sum_product', ← Finset.sum_filter_add_sum_filter_not
    (range (d + 1) ×ˢ range (d + 1)) fun p => p.1 + p.2 ≤ d]
  have h2 : ∑ p ∈ (range (d + 1) ×ˢ range (d + 1)).filter (fun p => ¬ p.1 + p.2 ≤ d),
      f p = 0 :=
    Finset.sum_eq_zero fun p hp => hf p (not_le.mp (Finset.mem_filter.mp hp).2)
  rw [h2, add_zero, ← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2)
    (t := range (d + 1)) (fun p hp => Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2))]
  refine Finset.sum_congr rfl fun n hn => ?_
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext p
  have hn' := Finset.mem_range.mp hn
  simp only [mem_antidiagonal, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

/-- The sum at `t = 1` is multiplicative on `filteredSeries`. -/
theorem convSum_mul {F G : PowerSeries (WithConv (UniversalEnveloping g →ₗ[R] A))}
    (hF : F ∈ filteredSeries g hg) (hG : G ∈ filteredSeries g hg) :
    convSum g hg (F * G) = convSum g hg F * convSum g hg G := by
  apply conv_ext g hg
  intro d
  rw [piece_convSum, piece_mul]
  simp only [piece_convSum, PowerSeries.coeff_mul, map_sum, piece_mul]
  rw [Finset.sum_congr rfl fun n _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq' := mem_antidiagonal.mp hq
  rw [sum_range_sum_antidiagonal_eq_sum_range_sum_range d
    (fun p => piece g hg q.1 (PowerSeries.coeff p.1 F) * piece g hg q.2 (PowerSeries.coeff p.2 G))]
  · rw [Finset.sum_mul_sum]
    have e1 : ∀ i ∈ range (d + 1), i ∉ range (q.1 + 1) →
        piece g hg q.1 (PowerSeries.coeff i F) = 0 := by
      intro i _ hi
      exact hF i q.1 (by simpa using hi)
    have e2 : ∀ j ∈ range (d + 1), j ∉ range (q.2 + 1) →
        piece g hg q.2 (PowerSeries.coeff j G) = 0 := by
      intro j _ hj
      exact hG j q.2 (by simpa using hj)
    symm
    rw [Finset.sum_subset (Finset.range_mono (show q.1 + 1 ≤ d + 1 by omega))
      (fun i hi hi' => by rw [e1 i hi hi']; simp)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_subset (Finset.range_mono (show q.2 + 1 ≤ d + 1 by omega))
      (fun j hj hj' => by rw [e2 j hj hj', mul_zero])]
  · intro p hp
    by_cases h1 : q.1 < p.1
    · rw [hF p.1 q.1 h1, zero_mul]
    · rw [hG p.2 q.2 (by omega), mul_zero]

/-- The sum at `t = 1` of the constant series `1`. -/
theorem convSum_one :
    convSum g hg (1 : PowerSeries (WithConv (UniversalEnveloping g →ₗ[R] A))) = 1 := by
  apply conv_ext g hg
  intro d
  rw [piece_convSum, Finset.sum_eq_single 0]
  · rw [PowerSeries.coeff_zero_one]
  · intro n _ hn
    rw [PowerSeries.coeff_one, if_neg hn, map_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos d)) h

/-- The sum at `t = 1` commutes with powers on `filteredSeries`. -/
theorem convSum_pow {F : PowerSeries (WithConv (UniversalEnveloping g →ₗ[R] A))}
    (hF : F ∈ filteredSeries g hg) (q : ℕ) : convSum g hg (F ^ q) = convSum g hg F ^ q := by
  induction q with
  | zero => rw [pow_zero, pow_zero, convSum_one]
  | succ q ih => rw [pow_succ, convSum_mul g hg (Subalgebra.pow_mem _ hF q) hF, ih, pow_succ]

/-- The sum at `t = 1` of a series of `filteredSeries`, at an element without components of
degree above `N`, is the sum of the values of the first `N + 1` coefficients. -/
theorem convSum_apply {F : PowerSeries (WithConv (UniversalEnveloping g →ₗ[R] A))}
    (hF : F ∈ filteredSeries g hg) {u : UniversalEnveloping g} {N : ℕ}
    (hu : ∀ n, N < n → degreeComp g hg n u = 0) :
    (convSum g hg F).ofConv u = ∑ n ∈ range (N + 1), (PowerSeries.coeff n F).ofConv u := by
  have h1 : ∀ n ∈ range (N + 1), (PowerSeries.coeff n F).ofConv u =
      ∑ d ∈ range (N + 1), (PowerSeries.coeff n F).ofConv (degreeComp g hg d u) := by
    intro n _
    rw [← map_sum, sum_degreeComp g hg u hu]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, convSum, WithConv.ofConv_toConv,
    byDegree_eq_sum g hg _ u hu]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' := Finset.mem_range.mp hd
  rw [LinearMap.sum_apply]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hn => ?_
  have h2 := hF n d (by simpa using hn)
  rw [← piece_apply, h2]
  rfl

end Filtration

section Exp

variable {k : Type*} [Field k] [CharZero k] {W : Type*} [AddCommGroup W] [Module k W]
  (s : LieSuperalgebraB k W) (hs : s.bracket = 0) {A : Type*} [Ring A] [Algebra k A]

/-- The convolution exponential of the sum at `t = 1` of a series `H` without constant term is
the sum at `t = 1` of the formal exponential of `H`. -/
theorem cexp_convSum {H : PowerSeries (WithConv (UniversalEnveloping s →ₗ[k] A))}
    (hH : H ∈ filteredSeries s hs) (h0 : PowerSeries.constantCoeff H = 0) :
    cexp s hs (convSum s hs H) =
      convSum s hs (GradedCompletion.evalSeries k H (PowerSeries.exp ℚ)) := by
  apply conv_ext s hs
  intro d
  rw [piece_cexp, piece_convSum]
  have h1 : ∀ n ∈ range (d + 1),
      piece s hs d (PowerSeries.coeff n (GradedCompletion.evalSeries k H (PowerSeries.exp ℚ))) =
        ∑ q ∈ range (d + 1),
          (q.factorial : k)⁻¹ • piece s hs d (PowerSeries.coeff n (H ^ q)) := by
    intro n hn
    rw [GradedCompletion.coeff_evalSeries_of_le h0 (PowerSeries.exp ℚ)
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)), map_sum, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [PowerSeries.algebraMap_coeff_exp, PowerSeries.coeff_smul, map_smul]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← convSum_pow s hs hH, piece_convSum, Finset.smul_sum]

end Exp

end UniversalEnveloping

end LieSuper
