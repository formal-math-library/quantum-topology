/-
Self-dual exact two-forms and harmonic functions on a cobordism with a small weight.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Flux
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Slices
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Wedge

/-!
# Weighted forms on cobordisms

On a four-manifold with cylindrical ends let a weight grow or decay slowly enough on the ends.  Then
the exact two-forms which are self-dual or anti-self-dual and square integrable for the weight
vanish, and so do the gradients of harmonic functions if there are two connected ends.

## Main results

* `FurtherProofs.InstantonKnot.IsEndSystem.exists_extDeriv_eq_zero`: two-forms.
* `FurtherProofs.InstantonKnot.IsEndSystem.exists_gradient_eq_zero`: gradients.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

open MetricBundle MetricFrame.End PropertyP

/-- **The inequality of Poincaré** for the product with a function with mean value zero. -/
private theorem exists_abs_integral_mul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N] [CompactSpace N]
    [T2Space N] [ConnectedSpace N] (T : MetricFrame I N 3) : ∃ C, ∀ f g : N → ℝ,
      ContMDiff I 𝓘(ℝ) ∞ f → Continuous g → ∫ y, g y ∂T.volume = 0 →
        |∫ y, f y * g y ∂T.volume| ≤ C * ∫ y, ‖(trivial T ℝ).gradient f y‖ ^ 2 ∂T.volume +
          ∫ y, g y ^ 2 ∂T.volume := by
  obtain ⟨C, hC⟩ := exists_integral_sq_le T
  refine ⟨C, fun f g hf hg hg0 => ?_⟩
  have hi {u : N → ℝ} (hu : Continuous u) : Integrable u T.volume :=
    hu.integrable_of_hasCompactSupport (.of_compactSpace _)
  set m := ⨍ y, f y ∂T.volume
  have hm : ContMDiff I 𝓘(ℝ) ∞ fun y => f y - m := hf.sub contMDiff_const
  have i1 : Integrable (fun y => f y * g y) T.volume := hi (hf.continuous.mul hg)
  have i2 : Integrable (fun y => (f y - m) ^ 2) T.volume := hi (hm.continuous.pow 2)
  have i3 : Integrable (fun y => g y ^ 2) T.volume := hi (hg.pow 2)
  have h1 : ∫ y, f y * g y ∂T.volume = ∫ y, (f y - m) * g y ∂T.volume := by
    simp only [sub_mul]
    rw [integral_sub i1 ((hi hg).const_mul m), integral_const_mul, hg0, mul_zero, sub_zero]
  have h2 : (trivial T ℝ).gradient (fun y => f y - m) = (trivial T ℝ).gradient f := by
    funext y
    ext i
    rw [gradient_apply, deriv_sub ((isSmooth_trivial.2 hf).isDiffAt y)
      ((isSmooth_trivial.2 contMDiff_const).isDiffAt y), deriv_trivial i (fun _ => m),
      frameDeriv_fun_const, sub_zero]
    rfl
  rw [h1, ← Real.norm_eq_abs, ← h2]
  refine (norm_integral_le_of_norm_le (i2.add i3) (ae_of_all _ fun y => ?_)).trans
    ((integral_add i2 i3).trans_le (add_le_add (hC _ hm (integral_sub_average _ _)) le_rfl))
  rw [Real.norm_eq_abs, abs_mul, Pi.add_apply]
  have := two_mul_le_add_sq |f y - m| |g y|
  rw [sq_abs, sq_abs] at this
  nlinarith [mul_nonneg (abs_nonneg (f y - m)) (abs_nonneg (g y))]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M 4} {κ : Type*} [Finite κ]
  {τ : M → ℝ} {Φ : κ → T.End J} (h : IsEndSystem τ Φ) {p q : κ}

namespace IsEndSystem

include h

variable (p q) in
/-- **An exact two-form which is self-dual or anti-self-dual** vanishes if it is square integrable
for a small weight. -/
theorem exists_extDeriv_eq_zero : ∃ δ₀ > 0, ∀ δ, |δ| < δ₀ → ∀ s : ℝ, s * s = 1 → ∀ a,
    (trivial T ℝ).forms.IsSmooth a → (∀ x (i : Fin 3),
      (trivial T ℝ).extDeriv a (i + 1).succ (i + 2).succ x =
        s * (trivial T ℝ).extDeriv a 0 i.succ x) →
      (∀ i : Fin 3, MemLp (fun x => Real.exp (δ * timeDifference τ Φ p q x) *
        (trivial T ℝ).extDeriv a 0 i.succ x) 2 T.volume) →
      ∀ i j x, (trivial T ℝ).extDeriv a i j x = 0 := by
  choose C hC using fun k => exists_abs_integral_inner_curl_le (Φ k).frame
  obtain ⟨B, hB⟩ := (finite_range C).bddAbove
  have hB (k) : C k ≤ max B 0 := (hB (mem_range_self k)).trans (le_max_left _ _)
  set b := max B 0
  have hb : 0 ≤ b := le_max_right _ _
  refine ⟨(b + 1)⁻¹, by positivity, fun δ hδ s hs a ha hd hi => ?_⟩
  obtain ⟨X, hX, hX0, hdX⟩ := exists_divergence_eq ha
  set u : M → ℝ := fun x => 2 * ∑ i : Fin 3, (trivial T ℝ).extDeriv a 0 i.succ x ^ 2
  have hs1 : |s| = 1 := by nlinarith [abs_mul_abs_self s, abs_nonneg s]
  have hu : u = 0 := by
    refine h.eq_zero_of_divergence_eq (X := fun x => s • X x) (hX.const_smul s)
      (fun x => by positivity) (fun x => ?_) (C := b / 2) (fun k t ht => ?_) (p := p) (q := q)
      (δ := 2 * δ) ?_ ?_
    · have h1 : (trivial T ℝ).divergence (fun x => s • X x) x =
          s * (trivial T ℝ).divergence X x := by
        simp [divergence, deriv_const_smul (hX.isDiffAt x), Finset.mul_sum]
      rw [h1, hdX]
      simp only [hd, u, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination (2 * (trivial T ℝ).extDeriv a 0 i.succ x ^ 2) * hs
    · have h1 (y) : (s • X ((Φ k).map (t, y))) 0 =
          s * ⟪(Φ k).sliceForm a t y, (trivial (Φ k).frame ℝ).curl ((Φ k).sliceForm a t) y⟫ := by
        simp [hX0, PiLp.inner_apply, curl_apply, h.extDeriv_slice ha ht, sliceForm, mul_comm]
      have h2 (y) : u ((Φ k).map (t, y)) =
          2 * ‖(trivial (Φ k).frame ℝ).curl ((Φ k).sliceForm a t) y‖ ^ 2 := by
        simp only [PiLp.norm_sq_eq_of_L2, curl_apply, h.extDeriv_slice ha ht, hd, u]
        simp [mul_pow, sq s, hs]
      simp only [h1, h2, integral_const_mul, abs_mul, hs1, one_mul]
      have h3 := (hC k _ (h.isSmooth_slice ha ht)).trans
        (mul_le_mul_of_nonneg_right (hB k) (integral_nonneg fun _ => by positivity))
      linarith
    · have h1 := (lt_div_iff₀ (by positivity)).1 (one_div (b + 1) ▸ hδ)
      rw [abs_mul, abs_two]
      nlinarith [abs_nonneg δ]
    · refine ((integrable_finsetSum Finset.univ fun i _ => (hi i).integrable_sq).const_mul 2).congr
        (.of_forall fun x => ?_)
      simp only [u, mul_pow, ← Real.exp_nat_mul, ← Finset.mul_sum]
      push_cast
      ring_nf
  have h0 (x) (i : Fin 3) : (trivial T ℝ).extDeriv a 0 i.succ x = 0 := by
    have h1 : ∑ i : Fin 3, (trivial T ℝ).extDeriv a 0 i.succ x ^ 2 = 0 := by
      simpa [u] using congrFun hu x
    exact pow_eq_zero_iff two_ne_zero |>.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h1 i (Finset.mem_univ i))
  have h1 (x) (i : Fin 3) : (trivial T ℝ).extDeriv a (i + 1).succ (i + 2).succ x = 0 := by
    rw [hd, h0, mul_zero]
  have h2 (i j x) : (trivial T ℝ).extDeriv a i j x = -(trivial T ℝ).extDeriv a j i x :=
    (neg_sub _ _).symm
  have h3 : ∀ i j : Fin 3, i = j ∨ ∃ k, i = k + 1 ∧ j = k + 2 ∨ j = k + 1 ∧ i = k + 2 := by decide
  intro i j x
  refine Fin.cases (Fin.cases (sub_self _) (h0 x) j) (fun i => Fin.cases ?_ (fun j => ?_) j) i
  · rw [h2, h0, neg_zero]
  · obtain rfl | ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h3 i j
    · exact sub_self _
    · exact h1 x k
    · rw [h2, h1, neg_zero]

variable (hk : ∀ k, k = p ∨ k = q)
include hk

/-- **A form without divergence has no flux** if it is square integrable for a weight. -/
theorem integral_eq_zero_of_divergence_eq_zero {a : M → PiLp 2 fun _ : Fin 4 => ℝ}
    (ha : (trivial T ℝ).forms.IsSmooth a) (h0 : (trivial T ℝ).divergence a = 0) {δ : ℝ}
    (hi : MemLp (fun x => Real.exp (δ * timeDifference τ Φ p q x) • a x) 2 T.volume) (k : κ)
    {t : ℝ} (ht : 0 < (Φ k).sign * t) : ∫ y, a ((Φ k).map (t, y)) 0 ∂(Φ k).frame.volume = 0 := by
  classical
  have := Fintype.ofFinite κ
  choose c hc using fun k => h.exists_flux ha (congrFun h0) k
  obtain ⟨l, hl, hl1⟩ : ∃ l, (l = p ∨ l = q) ∧
      0 ≤ δ * (({p} : Set κ).indicator 1 l - ({q} : Set κ).indicator 1 l) := by
    rcases le_total 0 δ with h1 | h1
    · refine ⟨p, .inl rfl, mul_nonneg h1 ?_⟩
      simp only [indicator_apply]
      split_ifs <;> simp_all
    · refine ⟨q, .inr rfl, mul_nonneg_of_nonpos_of_nonpos h1 ?_⟩
      simp only [indicator_apply]
      split_ifs <;> simp_all
  have h1 : c l = 0 := by
    refine flux_eq_zero ha hi (fun P hP => ?_) (hc l)
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), h.timeDifference_map p q hP]
    refine le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp ?_)
    rw [← mul_assoc]
    exact mul_nonneg hl1 (neg_le_iff_add_nonneg.1 ((lateTime_of_nonpos (min_le_right _ 0)).ge.trans
      (monotone_lateTime (min_le_left _ _))))
  rw [hc k t ht]
  by_cases hkl : k = l
  · rw [hkl, h1]
  have h2 := h.sum_flux_eq_zero ha (congrFun h0) hc
  rw [Finset.sum_eq_single k (fun m _ hm => ?_) (by simp)] at h2
  · refine (mul_eq_zero.1 h2).resolve_left fun h3 => ?_
    simpa [h3] using (Φ k).abs_sign
  · have h3 : m = l := by
      have := hk m
      have := hk k
      grind
    rw [h3, h1, mul_zero]

/-- **The gradient of a harmonic function** on a cobordism vanishes if it is square integrable for a
small weight. -/
theorem exists_gradient_eq_zero (hc : ∀ k, ConnectedSpace (Φ k).Slice) :
    ∃ δ₀ > 0, ∀ δ, |δ| < δ₀ → ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f →
      (trivial T ℝ).divergence ((trivial T ℝ).gradient f) = 0 →
      MemLp (fun x => Real.exp (δ * timeDifference τ Φ p q x) • (trivial T ℝ).gradient f x) 2
        T.volume → (trivial T ℝ).gradient f = 0 := by
  choose C hC using fun k => have := hc k; exists_abs_integral_mul_le (Φ k).frame
  obtain ⟨B, hB⟩ := (finite_range C).bddAbove
  have hB (k) : C k ≤ max B 1 := (hB (mem_range_self k)).trans (le_max_left _ _)
  set b := max B 1
  have hb : 1 ≤ b := le_max_right _ _
  refine ⟨(2 * b)⁻¹, by positivity, fun δ hδ f hf hd hi => ?_⟩
  set X := (trivial T ℝ).gradient f
  have hX : (trivial T ℝ).forms.IsSmooth X := isSmooth_gradient (isSmooth_trivial.2 hf)
  have hu : (fun x => ‖X x‖ ^ 2) = 0 := by
    refine h.eq_zero_of_divergence_eq (X := fun x => f x • X x) (hX.smul hf)
      (fun x => by positivity) (fun x => ?_) (C := b) (fun k t ht => ?_) (p := p) (q := q)
      (δ := 2 * δ) ?_ ?_
    · rw [divergence_smul _ (hf.mdifferentiableAt (by simp)) (hX.isDiffAt x), hd]
      rw [Pi.zero_apply, smul_zero, zero_add, EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← deriv_trivial i f x, sq]
      rfl
    · have hp (y : (Φ k).Slice) := ((Φ k).mem_source_map (t, y)).2 ht
      have hg : ContMDiff J 𝓘(ℝ) ∞ fun y => f ((Φ k).map (t, y)) := fun y =>
        hf.contMDiffAt.comp y (((Φ k).isIdentification.contMDiffAt (hp y)).comp y
          (contMDiff_const.prodMk contMDiff_id).contMDiffAt)
      have hX0 : Continuous fun y => X ((Φ k).map (t, y)) 0 := continuous_iff_continuousAt.2
        fun y => (contMDiffAt_zero (p := (t, y)) hX ht).continuousAt.comp (by fun_prop)
      refine (hC k _ _ hg hX0 (h.integral_eq_zero_of_divergence_eq_zero hk hX hd hi k ht)).trans ?_
      rw [gradient_slice _ (hf.mdifferentiable (by simp)) ht]
      have i1 : Integrable (fun y => ‖(Φ k).sliceForm X t y‖ ^ 2) (Φ k).frame.volume :=
        ((h.isSmooth_slice hX ht).continuous_norm.pow 2).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      have i2 : Integrable (fun y => X ((Φ k).map (t, y)) 0 ^ 2) (Φ k).frame.volume :=
        (hX0.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
      have h2 : ∫ y, ‖X ((Φ k).map (t, y))‖ ^ 2 ∂(Φ k).frame.volume =
          ∫ y, X ((Φ k).map (t, y)) 0 ^ 2 ∂(Φ k).frame.volume +
            ∫ y, ‖(Φ k).sliceForm X t y‖ ^ 2 ∂(Φ k).frame.volume := by
        simp only [← norm_sliceForm_sq]
        exact integral_add i2 i1
      rw [h2, mul_add, add_comm]
      exact add_le_add (le_mul_of_one_le_left (integral_nonneg fun _ => sq_nonneg _) hb)
        (mul_le_mul_of_nonneg_right (hB k) (integral_nonneg fun _ => sq_nonneg _))
    · have h1 := (lt_div_iff₀ (by positivity)).1 (one_div (2 * b) ▸ hδ)
      rwa [abs_mul, abs_two, mul_comm 2, mul_assoc]
    · refine hi.integrable_norm_pow two_ne_zero |>.congr (.of_forall fun x => ?_)
      simp only [norm_smul, mul_pow, Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_nat_mul]
      push_cast
      ring_nf
  exact funext fun x => by simpa using congrFun hu x

end IsEndSystem

end FurtherProofs.InstantonKnot
