/-
Continuous functions of polynomial growth that are holomorphic off a hypersurface.
-/
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Functions of polynomial growth

A continuous function of several complex variables that grows no faster than a polynomial and is
holomorphic where a non-zero polynomial does not vanish is a polynomial.

## Main results

* `FurtherTheory.Faithful.exists_polynomial_of_growth`: entire functions of one variable of
  polynomial growth are polynomials;
* `FurtherTheory.Faithful.exists_mvPolynomial_of_growth`: the statement in several variables;
* `FurtherTheory.Faithful.exists_isHomogeneous_of_eval`: the polynomial of a homogeneous function
  is homogeneous.
-/

open Polynomial Set Filter Topology

noncomputable section

namespace FurtherTheory.Faithful

/-- An entire function of polynomial growth is a polynomial. -/
theorem exists_polynomial_of_growth {k : ℕ} : ∀ {f : ℂ → ℂ} (_ : Differentiable ℂ f) {C : ℝ}
    (_ : ∀ z, ‖f z‖ ≤ C * (1 + ‖z‖) ^ k), ∃ p : ℂ[X], p.natDegree ≤ k ∧ ∀ z, f z = p.eval z := by
  induction k with
  | zero =>
    intro f hf C hC
    refine ⟨Polynomial.C (f 0), by simp, fun z => ?_⟩
    rw [eval_C]
    refine hf.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.2 ⟨C, ?_⟩) z 0
    rintro _ ⟨w, rfl⟩
    simpa using hC w
  | succ k ih =>
    intro f hf C hC
    have hg : Differentiable ℂ (dslope f 0) := by
      rw [← differentiableOn_univ, Complex.differentiableOn_dslope univ_mem]
      exact hf.differentiableOn
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      hg.continuous.continuousOn
    have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by simp))
    obtain ⟨p, hp, hpf⟩ := ih hg (C := 2 * C + ‖f 0‖ + B) fun z => by
      have h1 : 1 ≤ (1 + ‖z‖) ^ k := one_le_pow₀ (by linarith [norm_nonneg z])
      rcases le_total ‖z‖ 1 with hz | hz
      · refine (hB z (by simpa using hz)).trans ?_
        nlinarith [norm_nonneg (f 0)]
      · have hz0 : z ≠ 0 := fun h => by simp [h] at hz; linarith
        rw [dslope_of_ne _ hz0, slope_def_field, sub_zero, norm_div,
          div_le_iff₀ (by linarith)]
        refine (norm_sub_le _ _).trans ?_
        have h2 := hC z
        have h3 : C * (1 + ‖z‖) ^ (k + 1) ≤ 2 * C * (1 + ‖z‖) ^ k * ‖z‖ := by
          rw [pow_succ]
          nlinarith [mul_nonneg hC0 (zero_le_one.trans h1)]
        have h4 : ‖f 0‖ ≤ ‖f 0‖ * (1 + ‖z‖) ^ k * ‖z‖ := by
          have : 1 ≤ (1 + ‖z‖) ^ k * ‖z‖ := by nlinarith
          nlinarith [norm_nonneg (f 0)]
        have h5 : 0 ≤ B * (1 + ‖z‖) ^ k * ‖z‖ := by positivity
        nlinarith
    refine ⟨Polynomial.C (f 0) + X * p, ?_, fun z => ?_⟩
    · refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
      refine natDegree_mul_le.trans ?_
      rw [natDegree_X]
      omega
    · have h := sub_smul_dslope f 0 z
      simp only [sub_zero, smul_eq_mul] at h
      rw [eval_add, eval_C, eval_mul, eval_X, ← hpf, h]
      ring

/-- A continuous function of polynomial growth that is holomorphic off a finite set is a
polynomial. -/
theorem exists_polynomial_of_growth_off {f : ℂ → ℂ} (hc : Continuous f) {s : Set ℂ} (hs : s.Finite)
    (hf : ∀ z, z ∉ s → DifferentiableAt ℂ f z) {k : ℕ} {C : ℝ}
    (hC : ∀ z, ‖f z‖ ≤ C * (1 + ‖z‖) ^ k) :
    ∃ p : ℂ[X], p.natDegree ≤ k ∧ ∀ z, f z = p.eval z := by
  refine exists_polynomial_of_growth (fun z => ?_) hC
  by_cases hz : z ∈ s
  · have hs' : (s \ {z})ᶜ ∈ 𝓝 z :=
      (hs.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
    refine ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff hs').1
      ⟨fun w hw => ?_, hc.continuousAt⟩).differentiableAt hs'
    exact (hf w fun h => hw.1 ⟨h, hw.2⟩).differentiableWithinAt
  · exact hf z hz

variable {σ : Type*}

/-- The restriction of a polynomial to a line. -/
theorem exists_polynomial_on_line (F : MvPolynomial σ ℂ) (a b : σ → ℂ) :
    ∃ q : ℂ[X], ∀ t, q.eval t = MvPolynomial.eval (a + t • b) F := by
  refine ⟨MvPolynomial.eval₂ Polynomial.C (fun i => Polynomial.C (a i) + X * Polynomial.C (b i)) F,
    fun t => ?_⟩
  rw [← Polynomial.coe_evalRingHom, MvPolynomial.hom_eval₂]
  have h : (evalRingHom t).comp Polynomial.C = RingHom.id ℂ := by
    ext x
    simp
  rw [h]
  refine congrArg (fun v => MvPolynomial.eval₂ (RingHom.id ℂ) v F) (funext fun i => ?_)
  rw [coe_evalRingHom, eval_add, eval_C, eval_mul, eval_X, eval_C]
  rfl

/-- The points at which a non-zero polynomial does not vanish are dense. -/
theorem dense_eval_ne_zero [Finite σ] {F : MvPolynomial σ ℂ} (hF : F ≠ 0) :
    Dense {z : σ → ℂ | MvPolynomial.eval z F ≠ 0} := by
  intro z
  obtain ⟨y, hy⟩ : ∃ y, MvPolynomial.eval y F ≠ 0 := by
    by_contra! h
    exact hF (MvPolynomial.funext fun y => by simpa using h y)
  obtain ⟨q, hq⟩ := exists_polynomial_on_line F z (y - z)
  have hq0 : q ≠ 0 := by
    rintro rfl
    have := hq 1
    simp at this
    exact hy this.symm
  have hne : ∀ᶠ t in 𝓝[≠] (0 : ℂ), q.eval t ≠ 0 := by
    have h : ((q.roots.toFinset : Set ℂ) \ {0})ᶜ ∈ 𝓝 (0 : ℂ) :=
      ((Finset.finite_toSet _).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds h, self_mem_nhdsWithin] with t ht ht0 h0
    exact ht ⟨by simpa [hq0] using h0, ht0⟩
  have hlim : Tendsto (fun t : ℂ => z + t • (y - z)) (𝓝[≠] 0) (𝓝 z) := by
    have : ContinuousAt (fun t : ℂ => z + t • (y - z)) 0 := by fun_prop
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto hlim (hne.mono fun t ht => by rwa [hq] at ht)

/-- The points at which a non-zero polynomial does not vanish form a connected set. -/
theorem isPreconnected_eval_ne_zero (F : MvPolynomial σ ℂ) :
    IsPreconnected {z : σ → ℂ | MvPolynomial.eval z F ≠ 0} := by
  refine isPreconnected_of_forall_pair fun z hz w hw => ?_
  obtain ⟨q, hq⟩ := exists_polynomial_on_line F z (w - z)
  have hq0 : q ≠ 0 := by
    rintro rfl
    have := hq 0
    simp only [eval_zero, zero_smul, add_zero] at this
    exact hz this.symm
  have hconn : IsPreconnected ((q.roots.toFinset : Set ℂ)ᶜ) :=
    ((Finset.countable_toSet _).isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat)).isConnected.isPreconnected
  refine ⟨(fun t : ℂ => z + t • (w - z)) '' (q.roots.toFinset : Set ℂ)ᶜ, ?_, ⟨0, ?_, by simp⟩,
    ⟨1, ?_, by simp⟩, hconn.image _ (by fun_prop)⟩
  · rintro _ ⟨t, ht, rfl⟩
    simpa [hq0, hq] using ht
  · simpa [hq0, hq] using hz
  · simpa [hq0, hq] using hw

/-- The nodes `0, 1, …` are different. -/
theorem injOn_natCast (s : Finset ℕ) : Set.InjOn (fun j : ℕ => (j : ℂ)) s :=
  fun _ _ _ _ h => Nat.cast_injective h

/-- The values of a polynomial of degree at most `k` in terms of those at `0, …, k`. -/
theorem eval_eq_sum_basis {p : ℂ[X]} {k : ℕ} (hp : p.natDegree ≤ k) (w : ℂ) :
    p.eval w = ∑ j ∈ Finset.range (k + 1),
      (Lagrange.basis (Finset.range (k + 1)) (fun j : ℕ => (j : ℂ)) j).eval w * p.eval (j : ℂ) := by
  have hd : p.degree < (Finset.range (k + 1)).card := by
    rw [Finset.card_range]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hp)
  conv_lhs => rw [Lagrange.eq_interpolate (injOn_natCast _) hd, Lagrange.interpolate_apply,
    eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_mul, eval_C, mul_comm]

/-- A function that is a polynomial of degree at most `k` in each variable, in the form of the
interpolation formula, is a polynomial. -/
theorem exists_mvPolynomial_of_interpolation {n k : ℕ} {f : (Fin n → ℂ) → ℂ}
    (h : ∀ i z, f z = ∑ j ∈ Finset.range (k + 1),
      (Lagrange.basis (Finset.range (k + 1)) (fun j : ℕ => (j : ℂ)) j).eval (z i) *
        f (Function.update z i (j : ℂ))) :
    ∃ P : MvPolynomial (Fin n) ℂ, ∀ z, f z = MvPolynomial.eval z P := by
  have key : ∀ s : Finset (Fin n), ∃ (ι : Type) (_ : Fintype ι) (c : ι → Fin n → ℂ)
      (Q : ι → MvPolynomial (Fin n) ℂ), ∀ z, f z = ∑ a, MvPolynomial.eval z (Q a) *
        f (s.piecewise (c a) z) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨Unit, inferInstance, fun _ => 0, fun _ => 1, fun z => by simp⟩
    | insert i s hi ih =>
      obtain ⟨ι, _, c, Q, hQ⟩ := ih
      refine ⟨ι × Fin (k + 1), inferInstance, fun a => Function.update (c a.1) i (a.2 : ℕ),
        fun a => Q a.1 * Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) ℂ)
          (Lagrange.basis (Finset.range (k + 1)) (fun j : ℕ => (j : ℂ)) (a.2 : ℕ)), fun z => ?_⟩
      rw [hQ z, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [h i (s.piecewise (c a) z), Finset.mul_sum, Finset.sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.piecewise_eq_of_notMem _ _ _ hi, map_mul, mul_assoc]
      have h1 : MvPolynomial.eval z (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) ℂ)
          (Lagrange.basis (Finset.range (k + 1)) (fun j : ℕ => (j : ℂ)) (j : ℕ))) =
          (Lagrange.basis (Finset.range (k + 1)) (fun j : ℕ => (j : ℂ)) (j : ℕ)).eval (z i) := by
        rw [← MvPolynomial.coe_aeval_eq_eval, RingHom.coe_coe, ← Polynomial.aeval_algHom_apply]
        simp
      rw [h1]
      congr 3
      ext l
      by_cases hl : l = i
      · subst hl
        simp
      · by_cases hs : l ∈ s <;> simp [hl, hs, Finset.piecewise]
  obtain ⟨ι, _, c, Q, hQ⟩ := key Finset.univ
  refine ⟨∑ a, Q a * MvPolynomial.C (f (c a)), fun z => ?_⟩
  rw [hQ z, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp

/-- A continuous function of several complex variables that has polynomial growth and is
differentiable where a non-zero polynomial does not vanish is a polynomial. -/
theorem exists_mvPolynomial_of_growth {n : ℕ} {f : (Fin n → ℂ) → ℂ} (hc : Continuous f)
    {F : MvPolynomial (Fin n) ℂ} (hF : F ≠ 0)
    (hf : ∀ z, MvPolynomial.eval z F ≠ 0 → DifferentiableAt ℂ f z) {k : ℕ} {C : ℝ}
    (hC : ∀ z, ‖f z‖ ≤ C * (1 + ‖z‖) ^ k) :
    ∃ P : MvPolynomial (Fin n) ℂ, ∀ z, f z = MvPolynomial.eval z P := by
  refine exists_mvPolynomial_of_interpolation (k := k) fun i => ?_
  refine fun z => congrFun (Continuous.ext_on (dense_eval_ne_zero hF) hc
    (continuous_finsetSum _ fun j _ => ((Polynomial.continuous _).comp (continuous_apply i)).mul
      (hc.comp (continuous_id.update i continuous_const))) fun z hz => ?_) z
  have hup : ∀ w : ℂ, Function.update z i w = z + (w - z i) • (Pi.single i (1 : ℂ)) := by
    intro w
    ext l
    by_cases hl : l = i
    · subst hl
      simp
    · simp [hl]
  obtain ⟨q, hq⟩ := exists_polynomial_on_line F z (Pi.single i (1 : ℂ))
  have hq0 : q ≠ 0 := by
    rintro rfl
    have := hq 0
    simp only [eval_zero, zero_smul, add_zero] at this
    exact hz this.symm
  have hc0 : q.comp (X - Polynomial.C (z i)) ≠ 0 := by
    intro h0
    refine hq0 ?_
    have := congrArg (fun r => r.comp (X + Polynomial.C (z i))) h0
    simpa [Polynomial.comp_assoc] using this
  have hdiff : ∀ w ∉ ((q.comp (X - Polynomial.C (z i))).roots.toFinset : Set ℂ),
      DifferentiableAt ℂ (fun w => f (Function.update z i w)) w := by
    intro w hw
    have hw' : MvPolynomial.eval (Function.update z i w) F ≠ 0 := by
      rw [hup, ← hq]
      simpa [hc0] using hw
    refine (hf _ hw').comp w ?_
    rw [funext hup]
    fun_prop
  have hgrowth : ∀ w, ‖f (Function.update z i w)‖ ≤ C * (1 + ‖z‖) ^ k * (1 + ‖w‖) ^ k := by
    intro w
    have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
    refine (hC _).trans ?_
    rw [mul_assoc, ← mul_pow]
    gcongr
    have h1 : ‖Function.update z i w‖ ≤ max ‖z‖ ‖w‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_
      by_cases hl : l = i
      · subst hl
        simp
      · simpa [hl] using Or.inl (norm_le_pi_norm z l)
    have h2 : max ‖z‖ ‖w‖ ≤ ‖z‖ + ‖w‖ := max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith [norm_nonneg z, norm_nonneg w]
  obtain ⟨p, hp, hpf⟩ := exists_polynomial_of_growth_off
    (hc.comp (continuous_const.update i continuous_id)) (Finset.finite_toSet _) hdiff hgrowth
  have := eval_eq_sum_basis hp (z i)
  simp only [← hpf, Function.comp_apply, id_eq, Function.update_eq_self] at this
  exact this

/-- The values of a homogeneous polynomial on a line through the origin. -/
theorem eval_smul_of_isHomogeneous {k : ℕ} {P : MvPolynomial σ ℂ} (hP : P.IsHomogeneous k) (a : ℂ)
    (z : σ → ℂ) : MvPolynomial.eval (a • z) P = a ^ k * MvPolynomial.eval z P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h : ∑ i ∈ d.support, d i = k := by
    have := hP (MvPolynomial.mem_support_iff.1 hd)
    rw [← this, Finsupp.weight_apply, Finsupp.sum]
    simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, h]
  ring

/-- The polynomial of a homogeneous function is homogeneous. -/
theorem exists_isHomogeneous_of_eval {n k : ℕ} {f : (Fin n → ℂ) → ℂ}
    (h : ∀ (a : ℂ) z, f (a • z) = a ^ k * f z) {P : MvPolynomial (Fin n) ℂ}
    (hP : ∀ z, f z = MvPolynomial.eval z P) :
    ∃ P' : MvPolynomial (Fin n) ℂ, P'.IsHomogeneous k ∧ ∀ z, f z = MvPolynomial.eval z P' := by
  refine ⟨MvPolynomial.homogeneousComponent k P,
    MvPolynomial.homogeneousComponent_isHomogeneous k P, fun z => ?_⟩
  have hsum : ∀ a : ℂ, MvPolynomial.eval (a • z) P = ∑ i ∈ Finset.range (P.totalDegree + 1),
      a ^ i * MvPolynomial.eval z (MvPolynomial.homogeneousComponent i P) := by
    intro a
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent P]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact eval_smul_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous i P) a z
  have hpoly : Polynomial.C (f z) * X ^ k = ∑ i ∈ Finset.range (P.totalDegree + 1),
      Polynomial.C (MvPolynomial.eval z (MvPolynomial.homogeneousComponent i P)) * X ^ i := by
    refine Polynomial.funext fun a => ?_
    rw [eval_finsetSum, eval_C_mul, eval_pow, eval_X, mul_comm, ← h, hP, hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval_C_mul, eval_pow, eval_X, mul_comm]
  have hk := congrArg (fun p => p.coeff k) hpoly
  simp only [coeff_C_mul, coeff_X_pow_self, mul_one, finsetSum_coeff, coeff_X_pow, mul_ite,
    mul_zero, Finset.sum_ite_eq, Finset.mem_range] at hk
  rw [hk]
  split_ifs with hlt
  · rfl
  · rw [MvPolynomial.homogeneousComponent_eq_zero _ _ (Nat.lt_of_succ_le (not_lt.1 hlt)), map_zero]

end FurtherTheory.Faithful

end
