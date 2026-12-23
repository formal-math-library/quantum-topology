/-
Limits of the coefficients of polynomials, and removable singularities.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleMatrix
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Limits of the coefficients of polynomials

Polynomials of bounded degree converge if their values at enough points do.  If monic products of
polynomials with linear factors converge, then so do the factors for a part of the sequence.

## Main definitions

* `SymplecticKhovanov.CoeffTendsto F l P`: the coefficients of the polynomials `F` tend to those of
  `P`.

## Main results

* `SymplecticKhovanov.exists_contDiffAt_update`: a function with residue zero goes on.
* `SymplecticKhovanov.CoeffTendsto.of_eval`: convergence of values.
* `SymplecticKhovanov.exists_coeffTendsto_of_mul`: convergence of factors.
-/

open Filter Function Metric Polynomial FurtherProofs.SeidelSmith Set
open scoped ContDiff Topology

noncomputable section

namespace SymplecticKhovanov

/-- **Removable singularities**: a function with residue zero goes on. -/
theorem exists_contDiffAt_update {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {g : ℂ → E} {a : ℂ} (hd : ∀ᶠ z in 𝓝[≠] a, DifferentiableAt ℂ g z)
    (h : Tendsto (fun z => (z - a) • g z) (𝓝[≠] a) (𝓝 0)) :
    ∃ L, ContDiffAt ℂ ω (update g a L) a := by
  have hne : ∀ᶠ z in 𝓝[≠] a, z ≠ a := self_mem_nhdsWithin
  have hev : ∀ {f : ℂ → E} {L : E}, ∀ᶠ z in 𝓝[≠] a, update f a L =ᶠ[𝓝 z] f := fun {f L} =>
    hne.mono fun z hz => by
      filter_upwards [isOpen_ne.mem_nhds hz] with y hy
      exact update_of_ne hy _ _
  have h1 : AnalyticAt ℂ (update (fun z => (z - a) • g z) a 0) a :=
    Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      ((hd.and hev).mono fun z hz => (((differentiableAt_id.sub_const a).smul
        hz.1).congr_of_eventuallyEq hz.2)) (continuousAt_update_same.2 h)
  have h2 := hasDerivAt_iff_tendsto_slope.1 h1.differentiableAt.hasDerivAt
  refine ⟨_, (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    ((hd.and hev).mono fun z hz => hz.1.congr_of_eventuallyEq hz.2)
      (continuousAt_update_same.2 (h2.congr' ?_))).contDiffAt⟩
  filter_upwards [hne] with z hz
  rw [slope_def_module, update_self, update_of_ne hz, sub_zero, inv_smul_smul₀ (sub_ne_zero.2 hz)]

/-- The difference `z - a` tends to zero. -/
theorem tendsto_sub_nhdsNE (a : ℂ) : Tendsto (fun z => z - a) (𝓝[≠] a) (𝓝 0) :=
  ((continuous_sub_right a).tendsto' a 0 (sub_self a)).mono_left nhdsWithin_le_nhds

/-- A simple zero of a function is a simple pole of its inverse. -/
theorem tendsto_of_simpleZero {f : ℂ → ℂ} {a s : ℂ} (hs : s ≠ 0)
    (hf : Tendsto (fun z => (z - a)⁻¹ * f z) (𝓝[≠] a) (𝓝 s⁻¹)) :
    Tendsto (fun z => (z - a) * (f z)⁻¹) (𝓝[≠] a) (𝓝 s) ∧ Tendsto f (𝓝[≠] a) (𝓝 0) := by
  refine ⟨?_, ?_⟩
  · have h := hf.inv₀ (inv_ne_zero hs)
    simp only [mul_inv, inv_inv] at h
    exact h
  · have h := (tendsto_sub_nhdsNE a).mul hf
    rw [zero_mul] at h
    exact h.congr' (eventually_mem_nhdsWithin.mono fun z hz =>
      mul_inv_cancel_left₀ (sub_ne_zero.2 hz) _)

section Limits

variable {α : Type*} {F G : α → ℂ[X]} {l : Filter α} {P Q : ℂ[X]}

/-- The coefficients of the polynomials `F` tend to those of `P`. -/
def CoeffTendsto (F : α → ℂ[X]) (l : Filter α) (P : ℂ[X]) : Prop :=
  ∀ i, Tendsto (fun x => (F x).coeff i) l (𝓝 (P.coeff i))

namespace CoeffTendsto

/-- Constant polynomials. -/
theorem const (P : ℂ[X]) : CoeffTendsto (fun _ : α => P) l P := fun _ => tendsto_const_nhds

/-- Polynomials of degree zero. -/
theorem C {f : α → ℂ} {c : ℂ} (h : Tendsto f l (𝓝 c)) :
    CoeffTendsto (fun x => C (f x)) l (C c) := fun i => by
  simp only [coeff_C]
  split_ifs
  · exact h
  · exact tendsto_const_nhds

/-- Sums. -/
theorem add (hF : CoeffTendsto F l P) (hG : CoeffTendsto G l Q) :
    CoeffTendsto (fun x => F x + G x) l (P + Q) := fun i => by
  simp only [coeff_add]
  exact (hF i).add (hG i)

/-- Differences. -/
theorem sub (hF : CoeffTendsto F l P) (hG : CoeffTendsto G l Q) :
    CoeffTendsto (fun x => F x - G x) l (P - Q) := fun i => by
  simp only [coeff_sub]
  exact (hF i).sub (hG i)

/-- Products. -/
theorem mul (hF : CoeffTendsto F l P) (hG : CoeffTendsto G l Q) :
    CoeffTendsto (fun x => F x * G x) l (P * Q) := fun i => by
  simp only [coeff_mul]
  exact tendsto_finsetSum _ fun k _ => (hF k.1).mul (hG k.2)

/-- Only the polynomials near the limit matter. -/
theorem congr' (hF : CoeffTendsto F l P) (h : F =ᶠ[l] G) : CoeffTendsto G l P := fun i =>
  (hF i).congr' (h.mono fun _ hx => congrArg (fun P => P.coeff i) hx)

/-- The limit is unique. -/
theorem unique [l.NeBot] (hF : CoeffTendsto F l P) (hG : CoeffTendsto F l Q) : P = Q :=
  ext fun i => tendsto_nhds_unique (hF i) (hG i)

/-- Polynomials of bounded degree converge if their values at enough points do. -/
theorem of_eval {ι : Type*} [Fintype ι] {c : ι → ℂ} (hc : Injective c)
    (hF : ∀ x, (F x).degree < Fintype.card ι) (hP : P.degree < Fintype.card ι)
    (h : ∀ k, Tendsto (fun x => (F x).eval (c k)) l (𝓝 (P.eval (c k)))) : CoeffTendsto F l P := by
  classical
  intro i
  have h1 : ∀ Q : ℂ[X], Q.degree < Fintype.card ι → Q.coeff i =
      ∑ k, Q.eval (c k) * (Lagrange.basis Finset.univ c k).coeff i := fun Q hQ => by
    conv_lhs => rw [Lagrange.eq_interpolate (s := Finset.univ) (v := c) hc.injOn hQ,
      Lagrange.interpolate_apply, finsetSum_coeff]
    simp only [coeff_C_mul]
  rw [h1 P hP]
  simp only [h1 _ (hF _)]
  exact tendsto_finsetSum _ fun k _ => (h k).mul_const _

/-- The values of polynomials of bounded degree. -/
theorem eval {m : ℕ} (h : CoeffTendsto F l P) (hF : ∀ x, (F x).degree < m) (hP : P.degree < m)
    (y : ℂ) : Tendsto (fun x => (F x).eval y) l (𝓝 (P.eval y)) := by
  have h1 : ∀ Q : ℂ[X], Q.degree < m → Q.eval y = ∑ i : Fin m, Q.coeff i * y ^ i.val := by
    intro Q hQ
    rcases eq_or_ne Q 0 with rfl | h0
    · simp
    · rw [eval_eq_sum_range' ((natDegree_lt_iff_degree_lt h0).2 hQ), Finset.sum_range]
  rw [h1 P hP]
  simp only [h1 _ (hF _)]
  exact tendsto_finsetSum _ fun k _ => (h k).mul_const _

end CoeffTendsto

/-- Polynomials of bounded degree converge if all their coefficients do. -/
theorem exists_coeffTendsto {m : ℕ} (hF : ∀ x, (F x).degree < m)
    (h : ∀ i, ∃ c, Tendsto (fun x => (F x).coeff i) l (𝓝 c)) :
    ∃ P : ℂ[X], P.degree < m ∧ CoeffTendsto F l P := by
  choose c hc using h
  refine ⟨∑ i : Fin m, C (c i) * X ^ i.val, ?_, fun i => ?_⟩
  · exact mem_degreeLT.1 (sum_mem fun i _ => C_mul_mem_degreeLT _
      (degreeLT_mono i.2 (X_pow_mem_degreeLT _)))
  · by_cases hi : i < m
    · have h1 : (∑ i : Fin m, C (c i) * X ^ i.val : ℂ[X]).coeff i = c i := by
        rw [finsetSum_coeff, Finset.sum_eq_single ⟨i, hi⟩ (fun k _ hk => ?_) (by simp)]
        · simp
        · rw [coeff_C_mul, coeff_X_pow, if_neg fun h => hk (Fin.ext h.symm), mul_zero]
      exact h1 ▸ hc i
    · have h1 : (∑ i : Fin m, C (c i) * X ^ i.val : ℂ[X]).coeff i = 0 := by
        rw [finsetSum_coeff]
        exact Finset.sum_eq_zero fun k _ => by
          rw [coeff_C_mul, coeff_X_pow, if_neg (by omega), mul_zero]
      rw [h1]
      refine tendsto_const_nhds.congr fun x => ?_
      exact (coeff_eq_zero_of_degree_lt ((hF x).trans_le (Nat.cast_le.2 (not_lt.1 hi)))).symm

/-- **The quotients by linear factors** converge for a part of the sequence, if the products are
monic and converge. -/
theorem exists_coeffTendsto_of_mul {ι : Type*} {m : ℕ} {q : ℕ → ℂ} {G : ι → ℕ → ℂ[X]} {P : ι → ℂ[X]}
    (hG : ∀ b i, (G b i).degree < m) {b₀ : ι} (hb₀ : ∀ i, (G b₀ i).coeff (m - 1) = 1)
    (h : ∀ b, CoeffTendsto (fun i => (X - C (q i)) * G b i) atTop (P b)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ q' : ℂ, Tendsto (q ∘ φ) atTop (𝓝 q') ∧
      ∀ b, ∃ Q : ℂ[X], Q.degree < m ∧ CoeffTendsto (fun i => G b (φ i)) atTop Q := by
  obtain ⟨B, hB⟩ : ∃ B, ∀ i, ‖q i‖ ≤ B := by
    choose B hB using fun k => (h b₀ k).norm.bddAbove_range
    refine ⟨∑ k ∈ Finset.range m, B k + 1, fun i => ?_⟩
    have h0 : G b₀ i ≠ 0 := fun h0 => by simpa [h0] using hb₀ i
    have h1 := (natDegree_lt_iff_degree_lt h0).2 (hG b₀ i)
    have h2 : ((X - C (q i)) * G b₀ i).Monic := (monic_X_sub_C _).mul
      (monic_of_degree_le (m - 1) (degree_le_of_natDegree_le (by omega)) (hb₀ i))
    have h3 := (IsRoot.norm_lt_cauchyBound h2.ne_zero (a := q i) (by simp)).le
    have h4 : ((X - C (q i)) * G b₀ i).natDegree ≤ m := by
      rw [natDegree_mul (X_sub_C_ne_zero _) h0, natDegree_X_sub_C]
      omega
    rw [cauchyBound, h2.leadingCoeff, nnnorm_one, div_one] at h3
    refine (NNReal.coe_le_coe.2 (h3.trans (add_le_add_left (Finset.sup_le fun k hk =>
      Finset.single_le_sum (f := fun k => ‖((X - C (q i)) * G b₀ i).coeff k‖₊)
        (fun _ _ => zero_le)
          (Finset.mem_range.2 ((Finset.mem_range.1 hk).trans_le h4))) 1))).trans ?_
    push_cast
    gcongr with k
    exact hB k (mem_range_self i)
  obtain ⟨q', -, φ, hφ, hq⟩ := tendsto_subseq_of_bounded
    (Metric.isBounded_closedBall (x := (0 : ℂ))) fun i => mem_closedBall_zero_iff.2 (hB i)
  refine ⟨φ, hφ, q', hq, fun b => exists_coeffTendsto (fun i => hG b _) fun k => ?_⟩
  obtain ⟨d, hd⟩ : ∃ d, m ≤ k + d := ⟨m, Nat.le_add_left _ _⟩
  induction d generalizing k with
  | zero => exact ⟨0, tendsto_const_nhds.congr fun i => (coeff_eq_zero_of_degree_lt
      ((hG b _).trans_le (Nat.cast_le.2 hd))).symm⟩
  | succ d ih =>
    obtain ⟨c, hc⟩ := ih (k + 1) (by omega)
    refine ⟨_, (((h b (k + 1)).comp hφ.tendsto_atTop).add (hq.mul hc)).congr fun i => ?_⟩
    simp [sub_mul, coeff_X_mul]

/-- Linear images of points of the slice. -/
theorem coeffTendsto_linearMap {n : ℕ} {f : α → Slice n} {y : Slice n} (h : Tendsto f l (𝓝 y))
    (L : Slice n →ₗ[ℂ] ℂ[X]) : CoeffTendsto (fun x => L (f x)) l (L y) := fun i =>
  ((LinearMap.toContinuousLinearMap (lcoeff ℂ i ∘ₗ L)).continuous.tendsto y).comp h

/-- Points of the slice converge if their polynomials do. -/
theorem tendsto_of_coeffTendsto {n : ℕ} {f : α → Slice n} {y : Slice n}
    (h : ∀ a b, CoeffTendsto (fun x => tail (f x) a b) l (tail y a b)) : Tendsto f l (𝓝 y) := by
  refine tendsto_subtype_rng.2 (((PiLp.continuous_toLp 2 fun _ : Fin n × Fin 2 × Fin 2 =>
    ℂ).tendsto y.1.ofLp).comp (f := fun x => (f x).1.ofLp) (tendsto_pi_nhds.2 fun q => ?_))
  have h1 := h q.2.1 q.2.2 (n - 1 - q.1)
  simp only [coeff_tail] at h1
  exact h1

end Limits

end SymplecticKhovanov
