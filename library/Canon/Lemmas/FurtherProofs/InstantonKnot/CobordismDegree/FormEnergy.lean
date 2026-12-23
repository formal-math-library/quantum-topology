/-
Self-dual two-forms of slow growth on manifolds with cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.CobordismDegree.Energy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Flux
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Slices
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Wedge
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.LaterCuts

/-!
# Self-dual forms with slow growth

Let a closed two-form on a four-manifold with cylindrical ends vanish far out, and let its
difference from the exterior derivative of a one-form be self-dual or anti-self-dual and grow slowly
on the ends.  Then the integral of the square of the closed form is not negative or not positive,
and if it is zero the difference vanishes.

## Main results

* `FurtherProofs.InstantonKnot.isSmooth_wedge_closed`: the divergence of the product with a closed
  two-form.
* `FurtherProofs.InstantonKnot.IsEndSystem.exists_integral_square_nonneg`: the inequality.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

open MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] {T : MetricFrame I M 4}

/-- The two-form with the components `F` is closed: near each point it is an exterior derivative. -/
def IsClosedTwo (T : MetricFrame I M 4) (F : M → Fin 4 → Fin 4 → ℝ) : Prop :=
  ∀ x, ∃ b, (trivial T ℝ).forms.IsSmooth b ∧
    ∀ᶠ y in 𝓝 x, ∀ i j, (trivial T ℝ).extDeriv b i j y = F y i j

/-- **The divergence of the product** of a one-form with a closed two-form. -/
theorem isSmooth_wedge_closed {a : M → PiLp 2 fun _ : Fin 4 => ℝ}
    (ha : (trivial T ℝ).forms.IsSmooth a) {F : M → Fin 4 → Fin 4 → ℝ} (hF : IsClosedTwo T F) :
    (trivial T ℝ).forms.IsSmooth (fun x => wedge (a x) (F x)) ∧
      ∀ x, (trivial T ℝ).divergence (fun x => wedge (a x) (F x)) x = ∑ i : Fin 3,
        ((trivial T ℝ).extDeriv a 0 i.succ x * F x (i + 1).succ (i + 2).succ +
          (trivial T ℝ).extDeriv a (i + 1).succ (i + 2).succ x * F x 0 i.succ) := by
  have h1 (x : M) : ∃ b, (trivial T ℝ).forms.IsSmooth b ∧
      (fun x => wedge (a x) (F x)) =ᶠ[𝓝 x]
        (fun x => wedge (a x) fun i j => (trivial T ℝ).extDeriv b i j x) ∧
          ∀ i j, (trivial T ℝ).extDeriv b i j x = F x i j := by
    obtain ⟨b, hb, h⟩ := hF x
    exact ⟨b, hb, h.mono fun y hy => congrArg (wedge (a y)) (funext₂ fun i j => (hy i j).symm),
      h.self_of_nhds⟩
  refine ⟨isSmooth_iff.2 fun x => ?_, fun x => ?_⟩
  · obtain ⟨b, hb, h, -⟩ := h1 x
    exact ((isSmooth_wedge ha hb).isSmoothAt x).congr_of_eventuallyEq h
  · obtain ⟨b, hb, h, h2⟩ := h1 x
    simp only [← h2, ← divergence_wedge ha hb x, divergence, deriv_congr_of_eventuallyEq h]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]
  [T2Space M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {τ : M → ℝ}
  {Φ : κ → T.End J}

/-- The case of forms which vanish on the ends. -/
private theorem IsEndSystem.exists_integral_square_nonneg_aux (h : IsEndSystem τ Φ) :
    ∃ δ₀ > 0, ∀ δ, 0 ≤ δ → δ < δ₀ → ∀ s : ℝ, s * s = 1 → ∀ F, IsClosedTwo T F →
      (∀ x, 0 < τ x → F x = 0) → ∀ a, (trivial T ℝ).forms.IsSmooth a → (∀ x (i : Fin 3),
        (trivial T ℝ).extDeriv a (i + 1).succ (i + 2).succ x - F x (i + 1).succ (i + 2).succ =
          s * ((trivial T ℝ).extDeriv a 0 i.succ x - F x 0 i.succ)) →
      (∀ i : Fin 3, MemLp (fun x => decay τ δ x * ((trivial T ℝ).extDeriv a 0 i.succ x -
        F x 0 i.succ)) 2 T.volume) →
      0 ≤ s * ∫ x, ∑ i : Fin 3, F x 0 i.succ * F x (i + 1).succ (i + 2).succ ∂T.volume ∧
        (s * ∫ x, ∑ i : Fin 3, F x 0 i.succ * F x (i + 1).succ (i + 2).succ ∂T.volume ≤ 0 →
          ∀ x (i : Fin 3), (trivial T ℝ).extDeriv a 0 i.succ x = F x 0 i.succ) := by
  choose C hC using fun k => exists_abs_integral_inner_curl_le (Φ k).frame
  obtain ⟨B, hB⟩ := (finite_range C).bddAbove
  have hB (k) : C k ≤ max B 0 := (hB (mem_range_self k)).trans (le_max_left _ _)
  set b := max B 0
  have hb : 0 ≤ b := le_max_right _ _
  refine ⟨(b + 1)⁻¹, by positivity, fun δ hδ0 hδ s hs F hF hF0 a ha hd hi => ?_⟩
  have hs1 : |s| = 1 := by nlinarith [abs_mul_abs_self s, abs_nonneg s]
  have hG : IsClosedTwo T fun x i j => s * ((trivial T ℝ).extDeriv a i j x - 2 * F x i j) :=
    fun x => by
      obtain ⟨c, hc, hcF⟩ := hF x
      refine ⟨fun x => s • (a x + (-2 : ℝ) • c x), (ha.add (hc.const_smul _)).const_smul _,
        hcF.mono fun y hy i j => ?_⟩
      simp only [← hy, MetricBundle.extDeriv,
        deriv_const_smul ((ha.add (hc.const_smul _)).isDiffAt y),
        deriv_add (ha.isDiffAt y) ((hc.const_smul _).isDiffAt y), deriv_const_smul (hc.isDiffAt y),
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
  obtain ⟨hX, hdX⟩ := isSmooth_wedge_closed ha hG
  let u (x : M) : ℝ := 2 * ∑ i : Fin 3, ((trivial T ℝ).extDeriv a 0 i.succ x - F x 0 i.succ) ^ 2
  let g (x : M) : ℝ := -2 * s * ∑ i : Fin 3, F x 0 i.succ * F x (i + 1).succ (i + 2).succ
  have hu (x) : 0 ≤ u x := by positivity
  have hXu (x) : (trivial T ℝ).divergence (fun x => wedge (a x) fun i j =>
      s * ((trivial T ℝ).extDeriv a i j x - 2 * F x i j)) x = u x + g x := by
    rw [hdX]
    simp only [u, g, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sub_eq_iff_eq_add.1 (hd x i)]
    linear_combination (2 * ((trivial T ℝ).extDeriv a 0 i.succ x - F x 0 i.succ) ^ 2) * hs
  have hg0 (x) (hx : 0 < τ x) : g x = 0 := by simp [g, hF0 x hx]
  have hdc {Y} (hY : (trivial T ℝ).forms.IsSmooth Y) : Continuous ((trivial T ℝ).divergence Y) :=
    (isSmooth_trivial.1
      ((trivial T ℝ).isParallel_traceForm.isSmooth (isSmooth_gradient hY))).continuous
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun x => by
    obtain ⟨c, hc, hcF⟩ := hF x
    obtain ⟨Y, hY, -, hdY⟩ := exists_divergence_eq hc
    refine ((hdc hY).const_mul (-s)).continuousAt.congr (hcF.mono fun y hy => ?_)
    simp only [hdY, hy, g]
    ring
  have huc : Continuous u := ((hdc hX).sub hgc).congr fun x => sub_eq_of_eq_add (hXu x)
  have hi' : Integrable (fun x => decay τ (2 * δ) x * u x) T.volume := by
    refine ((integrable_finsetSum Finset.univ fun i _ => (hi i).integrable_sq).const_mul 2).congr
      (.of_forall fun x => ?_)
    simp only [u, mul_pow, decay, ← Real.exp_nat_mul, ← Finset.mul_sum]
    push_cast
    ring_nf
  have h1 := h.integral_le_neg_integral hX hu huc (C := b / 2) (by positivity) (fun k t ht => ?_)
    (δ := 2 * δ) (by positivity) hg0 hXu hi'
  · have h2 : 0 ≤ ∫ x, decay τ (2 * δ) x * u x ∂T.volume :=
      integral_nonneg fun x => mul_nonneg (Real.exp_nonneg _) (hu x)
    have h3 : 0 < 1 - 2 * δ * (b / 2) := by
      have := (lt_div_iff₀ (by positivity)).1 (one_div (b + 1) ▸ hδ)
      nlinarith
    simp only [g, integral_const_mul] at h1
    refine ⟨by nlinarith [mul_nonneg h3.le h2], fun h4 x i => ?_⟩
    have h5 : ∫ x, decay τ (2 * δ) x * u x ∂T.volume = 0 := by nlinarith
    have h6 := (Continuous.ae_eq_iff_eq T.volume
      ((continuous_decay h.contMDiff.continuous).mul huc) continuous_const).1
        ((integral_eq_zero_iff_of_nonneg (fun x => mul_nonneg (Real.exp_nonneg _) (hu x)) hi').1 h5)
    have h7 : ∑ i : Fin 3, ((trivial T ℝ).extDeriv a 0 i.succ x - F x 0 i.succ) ^ 2 = 0 := by
      have h8 := (mul_eq_zero.1 (congrFun h6 x)).resolve_left (Real.exp_pos _).ne'
      simpa [u] using h8
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h7 i (Finset.mem_univ i)))
  · have hp (y : (Φ k).Slice) : F ((Φ k).map (t, y)) = 0 :=
      hF0 _ (by rw [h.apply_map k _ (((Φ k).mem_source_map (t, y)).2 ht)]; exact ht)
    have h1 (y) : wedge (a ((Φ k).map (t, y))) (fun i j => s * ((trivial T ℝ).extDeriv a i j
        ((Φ k).map (t, y)) - 2 * F ((Φ k).map (t, y)) i j)) 0 =
          s * ⟪(Φ k).sliceForm a t y, (trivial (Φ k).frame ℝ).curl ((Φ k).sliceForm a t) y⟫ := by
      simp only [wedge, hp, PiLp.inner_apply, curl_apply, h.extDeriv_slice ha ht, Finset.mul_sum,
        Fin.cons_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [MetricFrame.End.sliceForm]
      ring
    have h2 (y) : u ((Φ k).map (t, y)) =
        2 * ‖(trivial (Φ k).frame ℝ).curl ((Φ k).sliceForm a t) y‖ ^ 2 := by
      have h3 (i : Fin 3) := hd ((Φ k).map (t, y)) i
      simp only [hp, Pi.zero_apply, sub_zero] at h3
      simp only [PiLp.norm_sq_eq_of_L2, curl_apply, h.extDeriv_slice ha ht, h3, u, hp]
      simp [mul_pow, sq s, hs]
    simp only [h1, h2, integral_const_mul, abs_mul, hs1, one_mul]
    have h3 := (hC k _ (h.isSmooth_slice ha ht)).trans
      (mul_le_mul_of_nonneg_right (hB k) (integral_nonneg fun _ => by positivity))
    linarith

/-- **Self-dual forms of slow growth.**  Let the closed two-form `F` vanish far out on the ends, and
let the difference of `da` and `F` be self-dual for `s = 1`, anti-self-dual for `s = -1`, and grow
slowly.  Then the product of `s` and the integral of the square of `F` is not negative, and if it is
zero the forms `da` and `F` agree. -/
theorem IsEndSystem.exists_integral_square_nonneg (h : IsEndSystem τ Φ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ δ₀ > 0, ∀ δ, 0 ≤ δ → δ < δ₀ → ∀ s : ℝ, s * s = 1 → ∀ F, IsClosedTwo T F →
      (∀ x, R < τ x → F x = 0) → ∀ a, (trivial T ℝ).forms.IsSmooth a → (∀ x (i : Fin 3),
        (trivial T ℝ).extDeriv a (i + 1).succ (i + 2).succ x - F x (i + 1).succ (i + 2).succ =
          s * ((trivial T ℝ).extDeriv a 0 i.succ x - F x 0 i.succ)) →
      (∀ i : Fin 3, MemLp (fun x => decay τ δ x * ((trivial T ℝ).extDeriv a 0 i.succ x -
        F x 0 i.succ)) 2 T.volume) →
      0 ≤ s * ∫ x, ∑ i : Fin 3, F x 0 i.succ * F x (i + 1).succ (i + 2).succ ∂T.volume ∧
        (s * ∫ x, ∑ i : Fin 3, F x 0 i.succ * F x (i + 1).succ (i + 2).succ ∂T.volume ≤ 0 →
          ∀ x (i : Fin 3), (trivial T ℝ).extDeriv a 0 i.succ x = F x 0 i.succ) := by
  obtain ⟨δ₀, hδ₀, h1⟩ := (h.later hR).exists_integral_square_nonneg_aux
  refine ⟨δ₀, hδ₀, fun δ hδ0 hδ s hs F hF hF0 a ha hd hi => h1 δ hδ0 hδ s hs F hF
    (fun x hx => hF0 x (sub_pos.1 hx)) a ha hd fun i => ?_⟩
  let r (x : M) : ℝ := Real.exp (δ * (lateTime (τ x - 1) - lateTime (τ x - 1 - R)))
  have hr : Continuous r := by
    have h2 := contDiff_lateTime.continuous
    have h3 := h.contMDiff.continuous
    fun_prop
  have hrR (x : M) : r x ≤ Real.exp (δ * R) := by
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hδ0)
    simpa using image_sub_le_mul_sub_of_deriv_le (C := 1)
      (fun t => (hasDerivAt_lateTime t).differentiableAt)
      (fun t => (hasDerivAt_lateTime t).deriv ▸ Real.smoothTransition.le_one _)
        (sub_le_self (τ x - 1) hR)
  have h3 (x : M) : decay (fun x => τ x - R) δ x = r x * decay τ δ x := by
    simp only [decay, r, ← Real.exp_add, sub_right_comm]
    ring_nf
  simp only [h3, mul_assoc]
  refine ((hi i).const_mul (Real.exp (δ * R))).of_le (hr.aestronglyMeasurable.mul (hi i).1)
    (ae_of_all _ fun x => ?_)
  rw [norm_mul, norm_mul (Real.exp (δ * R)), Real.norm_of_nonneg (Real.exp_nonneg _),
    Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_mul_of_nonneg_right (hrR x) (norm_nonneg _)

end FurtherProofs.InstantonKnot
