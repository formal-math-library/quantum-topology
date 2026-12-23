/-
Finite parts of integrals.
-/
import Canon.FurtherTheory.FinitePart
import Mathlib.Topology.Algebra.Polynomial

/-!
# Finite parts of integrals and of the integrals of forms

## Main results

* `FurtherTheory.HasPolarPart`: the polynomial whose constant term is the finite part.
* `FurtherTheory.HasFinitePart.unique`: there is one finite part at most.
* `FurtherTheory.finitePart_const_mul`: a constant factor of the coordinate does not matter.
* `FurtherTheory.hasFinitePart_of_intervalIntegrable`: it is the integral if that converges.
* `FurtherTheory.hasFinitePart_of_hasDerivAt`: it is the value of a primitive at the end point, less
  its constant term at the other one.
* `FurtherTheory.iteratedFinitePart_eq_sum`: a sum of products of one-forms is integrated factor by
  factor.
-/

noncomputable section

open Filter Set TopologicalRecursion
open scoped Topology

namespace FurtherTheory

variable {z f h : ℝ → ℂ} {c d : ℂ}

/-- The integral of `f` over `[s, 1]` is the value of the polynomial `P` at `1 / z s`, up to
something that tends to `0`. -/
def HasPolarPart (z f : ℝ → ℂ) (P : Polynomial ℂ) : Prop :=
  Tendsto (fun s => (∫ t in s..1, f t) - P.eval (z s)⁻¹) (𝓝[>] 0) (𝓝 0)

/-- There is one such polynomial at most. -/
theorem HasPolarPart.unique {P Q : Polynomial ℂ} (hz : Tendsto z (𝓝[>] 0) (𝓝[≠] 0))
    (hP : HasPolarPart z f P) (hQ : HasPolarPart z f Q) : P = Q := by
  have h1 : Tendsto (fun s => (Q - P).eval (z s)⁻¹) (𝓝[>] 0) (𝓝 (0 - 0)) := by
    refine (Tendsto.sub hP hQ).congr fun s => ?_
    rw [Polynomial.eval_sub]
    ring
  have h2 : Tendsto (fun s => ‖(z s)⁻¹‖) (𝓝[>] 0) atTop :=
    tendsto_norm_cobounded_atTop.comp (tendsto_inv₀_nhdsNE_zero.comp hz)
  have h3 := Polynomial.eq_C_of_degree_le_zero (not_lt.1 fun hdeg =>
    not_tendsto_nhds_of_tendsto_atTop ((Q - P).tendsto_norm_atTop hdeg h2) _ h1.norm)
  rw [h3] at h1
  simp only [Polynomial.eval_C] at h1
  rw [tendsto_nhds_unique tendsto_const_nhds h1, sub_zero, Polynomial.C_0] at h3
  exact (sub_eq_zero.1 h3).symm

/-- The finite part is the constant term of the polynomial. -/
theorem HasFinitePart.exists_hasPolarPart (h : HasFinitePart z f c) :
    ∃ P : Polynomial ℂ, P.coeff 0 = c ∧ HasPolarPart z f P := by
  obtain ⟨-, -, P, hP, hc⟩ := h
  refine ⟨P + Polynomial.C c, by simp [hP], ?_⟩
  have h1 := hc.sub_const c
  rw [sub_self] at h1
  refine h1.congr fun s => ?_
  rw [Polynomial.eval_add, Polynomial.eval_C]
  ring

/-- There is one finite part at most. -/
theorem HasFinitePart.unique (hc : HasFinitePart z f c) (hd : HasFinitePart z f d) : c = d := by
  obtain ⟨P, hP, hcP⟩ := hc.exists_hasPolarPart
  obtain ⟨Q, hQ, hdQ⟩ := hd.exists_hasPolarPart
  rw [← hP, ← hQ, hcP.unique hc.1 hdQ]

/-- The finite part is the number with its property. -/
theorem HasFinitePart.finitePart_eq (hc : HasFinitePart z f c) : finitePart z f = c := by
  have h : ∃ c, HasFinitePart z f c := ⟨c, hc⟩
  rw [finitePart, dif_pos h]
  exact h.choose_spec.unique hc

/-- A constant factor of the coordinate does not matter. -/
theorem HasFinitePart.const_mul {k : ℂ} (hk : k ≠ 0) (hc : HasFinitePart z f c) :
    HasFinitePart (fun s => k * z s) f c := by
  obtain ⟨hz, hf, P, hP, hcP⟩ := hc
  obtain ⟨hz0, hz1⟩ := tendsto_nhdsWithin_iff.1 hz
  refine ⟨tendsto_nhdsWithin_iff.2 ⟨by simpa using hz0.const_mul k, hz1.mono fun s hs =>
    mul_ne_zero hk hs⟩, hf, P.comp (Polynomial.C k * Polynomial.X), by
      simp [Polynomial.comp_C_mul_X_coeff, hP], hcP.congr fun s => ?_⟩
  rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_inv,
    mul_inv_cancel_left₀ hk]

/-- Nor does it for the finite part. -/
theorem finitePart_const_mul {k : ℂ} (hk : k ≠ 0) (z f : ℝ → ℂ) :
    finitePart (fun s => k * z s) f = finitePart z f := by
  by_cases h : ∃ c, HasFinitePart z f c
  · obtain ⟨c, hc⟩ := h
    rw [hc.finitePart_eq, (hc.const_mul hk).finitePart_eq]
  · have h' : ¬∃ c, HasFinitePart (fun s => k * z s) f c := fun ⟨c, hc⟩ =>
      h ⟨c, by simpa [hk] using hc.const_mul (inv_ne_zero hk)⟩
    rw [finitePart, finitePart, dif_neg h, dif_neg h']

/-- An integral that converges is the limit of those from the points near `0`. -/
theorem tendsto_integral (hf : IntervalIntegrable f MeasureTheory.volume 0 1) :
    Tendsto (fun s => ∫ t in s..1, f t) (𝓝[>] 0) (𝓝 (∫ t in (0 : ℝ)..1, f t)) := by
  have h1 := intervalIntegral.continuousOn_primitive_interval_left (μ := MeasureTheory.volume)
    (f := f) (a := 0) (b := 1) (by
      rwa [uIcc_of_le zero_le_one, ← intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one])
  rw [uIcc_of_le zero_le_one] at h1
  exact (h1 0 (left_mem_Icc.2 zero_le_one)).tendsto.mono_left
    (nhdsWithin_le_of_mem (Icc_mem_nhdsGT zero_lt_one))

/-- If the integral converges, it is the finite part. -/
theorem hasFinitePart_of_intervalIntegrable (hz : Tendsto z (𝓝[>] 0) (𝓝[≠] 0))
    (hf : IntervalIntegrable f MeasureTheory.volume 0 1) :
    HasFinitePart z f (∫ t in (0 : ℝ)..1, f t) := by
  refine ⟨hz, fun s hs => hf.mono_set ?_, 0, by simp, by simpa using tendsto_integral hf⟩
  rw [uIcc_of_le zero_le_one, uIcc_of_le hs.2]
  exact Icc_subset_Icc_left hs.1.le

/-- The finite part of an integrand with the primitive `F`, which is at `0` a polar part, a constant
`d` and something that tends to `0`. -/
theorem hasFinitePart_of_hasDerivAt {F : ℝ → ℂ} (hz : Tendsto z (𝓝[>] 0) (𝓝[≠] 0))
    (hF : ∀ t ∈ Ioc (0 : ℝ) 1, HasDerivAt F (f t) t) (hf : ContinuousOn f (Ioc 0 1))
    (P : Polynomial ℂ) (hP : P.coeff 0 = 0)
    (h0 : Tendsto (fun s => F s - P.eval (z s)⁻¹) (𝓝[>] 0) (𝓝 d)) :
    HasFinitePart z f (F 1 - d) := by
  have hI : ∀ s ∈ Ioc (0 : ℝ) 1, IntervalIntegrable f MeasureTheory.volume s 1 := fun s hs =>
    (hf.mono fun t ht => by
      rw [uIcc_of_le hs.2] at ht
      exact ⟨hs.1.trans_le ht.1, ht.2⟩).intervalIntegrable
  refine ⟨hz, hI, -P, by simp [hP], (tendsto_const_nhds.sub h0).congr' ?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hF t ?_) (hI s hs),
    Polynomial.eval_neg]
  · ring
  · rw [uIcc_of_le hs.2] at ht
    exact ⟨hs.1.trans_le ht.1, ht.2⟩

/-- The finite part depends on the integrand off `0` only. -/
theorem HasFinitePart.congr (hc : HasFinitePart z f c) (hfh : EqOn f h (Ioc 0 1)) :
    HasFinitePart z h c := by
  have h1 : ∀ s ∈ Ioc (0 : ℝ) 1, EqOn f h (uIoc s 1) := fun s hs t ht => by
    rw [uIoc_of_le hs.2] at ht
    exact hfh ⟨hs.1.trans ht.1, ht.2⟩
  obtain ⟨P, hP, hcP⟩ := hc.2.2
  refine ⟨hc.1, fun s hs => (hc.2.1 s hs).congr (h1 s hs), P, hP,
    hcP.congr' ?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
  rw [intervalIntegral.integral_congr_ae (MeasureTheory.ae_of_all _ fun t ht => h1 s hs ht)]

/-- The finite part of a linear combination. -/
theorem hasFinitePart_sum {A : Type*} [Fintype A] {f : A → ℝ → ℂ} {c : A → ℂ} (k : A → ℂ)
    (hz : Tendsto z (𝓝[>] 0) (𝓝[≠] 0)) (hc : ∀ a, HasFinitePart z (f a) (c a)) :
    HasFinitePart z (fun t => ∑ a, k a * f a t) (∑ a, k a * c a) := by
  choose P hP hcP using fun a => (hc a).2.2
  have hI : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ a ∈ Finset.univ,
      IntervalIntegrable (fun t => k a * f a t) MeasureTheory.volume s 1 := fun s hs a _ =>
    ((hc a).2.1 s hs).const_mul (k a)
  refine ⟨hz, fun s hs => (IntervalIntegrable.sum _ (hI s hs)).congr fun t _ => by simp,
    ∑ a, Polynomial.C (k a) * P a, by simp [hP],
    (tendsto_finsetSum _ fun a _ => (hcP a).const_mul (k a)).congr' ?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
  rw [intervalIntegral.integral_finsetSum (hI s hs), Polynomial.eval_finsetSum,
    ← Finset.sum_sub_distrib]
  simp only [intervalIntegral.integral_const_mul, Polynomial.eval_mul, Polynomial.eval_C, mul_sub]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- A sum of products of one-forms is integrated factor by factor. -/
theorem iteratedFinitePart_eq_sum {A : Type*} [Fintype A] (hz : Tendsto z (𝓝[>] 0) (𝓝[≠] 0))
    {n : ℕ} {γ : Fin n → ℝ → X} {f : (Fin n → X) → ℂ} {φ : A → X → ℂ} {k : A → ℂ}
    {c : A → Fin n → ℂ} (hf : ∀ q : Fin n → X, (∀ i, q i ∈ γ i '' Ioc 0 1) →
      f q = ∑ a, k a * ∏ i, φ a (q i))
    (hc : ∀ a i, HasFinitePart z (formAlong (φ a) (γ i)) (c a i)) :
    iteratedFinitePart z n γ f = ∑ a, k a * ∏ i, c a i := by
  induction n generalizing k with
  | zero =>
    rw [iteratedFinitePart, hf _ fun i => i.elim0]
    simp
  | succ n ih =>
    rw [iteratedFinitePart]
    have h1 : ∀ t ∈ Ioc (0 : ℝ) 1, iteratedFinitePart z n (Fin.tail γ)
        (fun q => f (Fin.cons (γ 0 t) q)) = ∑ a, (k a * φ a (γ 0 t)) * ∏ i, c a (Fin.succ i) :=
      fun t ht => ih (fun q hq => by
        rw [hf _ (Fin.cases ⟨t, ht, rfl⟩ hq)]
        simp [Fin.prod_univ_succ, mul_assoc]) fun a i => hc a i.succ
    refine ((hasFinitePart_sum (fun a => k a * ∏ i, c a (Fin.succ i)) hz fun a => hc a 0).congr
      fun t ht => ?_).finitePart_eq.trans (Finset.sum_congr rfl fun a _ => ?_)
    · simp only [formAlong, h1 t ht, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by ring
    · rw [Fin.prod_univ_succ]
      ring

end FurtherTheory

end
