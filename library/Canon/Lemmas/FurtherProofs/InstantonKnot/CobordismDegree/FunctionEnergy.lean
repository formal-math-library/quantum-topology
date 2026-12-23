/-
Harmonic functions without flux on manifolds with cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.CobordismDegree.Energy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.WeightedForms

/-!
# Harmonic functions without flux

On a four-manifold with cylindrical ends with connected slices let the gradient of a harmonic
function grow slowly on the ends, and let its flux through the slices be zero.  Then it vanishes.

## Main results

* `FurtherProofs.InstantonKnot.IsEndSystem.exists_gradient_eq_zero_of_flux`: the vanishing.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

open MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M 4} {κ : Type*} [Finite κ]
  {τ : M → ℝ} {Φ : κ → T.End J}

/-- **The flux of a gradient times its function** through a slice is bounded by the energy on the
slice if the gradient has no flux. -/
theorem IsEndSystem.exists_abs_integral_smul_gradient_le (h : IsEndSystem τ Φ)
    (hc : ∀ k, ConnectedSpace (Φ k).Slice) : ∃ b, 0 ≤ b ∧ ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f →
      ∀ k t, 0 < (Φ k).sign * t →
        ∫ y, (trivial T ℝ).gradient f ((Φ k).map (t, y)) 0 ∂(Φ k).frame.volume = 0 →
          |∫ y, (f ((Φ k).map (t, y)) • (trivial T ℝ).gradient f ((Φ k).map (t, y))) 0
              ∂(Φ k).frame.volume| ≤
            b * ∫ y, ‖(trivial T ℝ).gradient f ((Φ k).map (t, y))‖ ^ 2 ∂(Φ k).frame.volume := by
  choose C hC using fun k => have := hc k; exists_integral_sq_le (Φ k).frame
  obtain ⟨B, hB⟩ := (finite_range C).bddAbove
  have hB (k) : C k ≤ max B 1 := (hB (mem_range_self k)).trans (le_max_left _ _)
  refine ⟨max B 1, one_pos.le.trans (le_max_right _ _), fun f hf k t ht h0 => ?_⟩
  have := hc k
  set X := (trivial T ℝ).gradient f
  have hX : (trivial T ℝ).forms.IsSmooth X := isSmooth_gradient (isSmooth_trivial.2 hf)
  have hp (y : (Φ k).Slice) := ((Φ k).mem_source_map (t, y)).2 ht
  set g : (Φ k).Slice → ℝ := fun y => f ((Φ k).map (t, y))
  set v : (Φ k).Slice → ℝ := fun y => X ((Φ k).map (t, y)) 0
  have hg : ContMDiff J 𝓘(ℝ) ∞ g := fun y =>
    hf.contMDiffAt.comp y (((Φ k).isIdentification.contMDiffAt (hp y)).comp y
      (contMDiff_const.prodMk contMDiff_id).contMDiffAt)
  have hv : Continuous v := continuous_iff_continuousAt.2 fun y =>
    (MetricFrame.End.contMDiffAt_zero (p := (t, y)) hX ht).continuousAt.comp (by fun_prop)
  have hi {u : (Φ k).Slice → ℝ} (hu : Continuous u) : Integrable u (Φ k).frame.volume :=
    hu.integrable_of_hasCompactSupport (.of_compactSpace _)
  set m := ⨍ y, g y ∂(Φ k).frame.volume
  have hm : ContMDiff J 𝓘(ℝ) ∞ fun y => g y - m := hg.sub contMDiff_const
  have hw := ((h.isSmooth_slice hX ht).continuous_norm.pow 2)
  have h1 : ∫ y, (g y - m) ^ 2 ∂(Φ k).frame.volume ≤
      C k * ∫ y, ‖(Φ k).sliceForm X t y‖ ^ 2 ∂(Φ k).frame.volume := by
    refine (hC k _ hm (integral_sub_average _ _)).trans_eq ?_
    rw [← MetricFrame.End.gradient_slice _ (hf.mdifferentiable (by simp)) ht]
    congr! 5 with y
    ext i
    rw [gradient_apply, deriv_sub ((isSmooth_trivial.2 hg).isDiffAt y)
      ((isSmooth_trivial.2 contMDiff_const).isDiffAt y), deriv_trivial i (fun _ => m),
      frameDeriv_fun_const, sub_zero]
    rfl
  have h2 : ∫ y, g y * v y ∂(Φ k).frame.volume = ∫ y, (g y - m) * v y ∂(Φ k).frame.volume := by
    have h3 : Continuous fun y => g y * v y := hg.continuous.mul hv
    simp only [sub_mul]
    rw [integral_sub (hi h3) ((hi hv).const_mul m), integral_const_mul, h0, mul_zero, sub_zero]
  have h3 : ∫ y, ‖X ((Φ k).map (t, y))‖ ^ 2 ∂(Φ k).frame.volume = ∫ y, v y ^ 2 ∂(Φ k).frame.volume +
      ∫ y, ‖(Φ k).sliceForm X t y‖ ^ 2 ∂(Φ k).frame.volume := by
    simp only [← MetricFrame.End.norm_sliceForm_sq]
    exact integral_add (hi (hv.pow 2)) (hi hw)
  refine (congrArg abs h2).trans_le ?_
  rw [h3, mul_add, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hi (hv.pow 2)).add (hi (hm.continuous.pow 2)))
    (ae_of_all _ fun y => ?_)).trans ((integral_add (hi (hv.pow 2))
      (hi (hm.continuous.pow 2))).trans_le (add_le_add (le_mul_of_one_le_left
        (integral_nonneg fun _ => sq_nonneg _) (le_max_right _ _)) (h1.trans
          (mul_le_mul_of_nonneg_right (hB k) (integral_nonneg fun _ => sq_nonneg _)))))
  rw [Real.norm_eq_abs, abs_mul]
  have := two_mul_le_add_sq |v y| |g y - m|
  rw [sq_abs, sq_abs] at this
  show |g y - m| * |v y| ≤ v y ^ 2 + (g y - m) ^ 2
  nlinarith [mul_nonneg (abs_nonneg (g y - m)) (abs_nonneg (v y))]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]

/-- **Harmonic functions without flux** are constant on the components if their gradients grow
slowly. -/
theorem IsEndSystem.exists_gradient_eq_zero_of_flux (h : IsEndSystem τ Φ)
    (hc : ∀ k, ConnectedSpace (Φ k).Slice) : ∃ δ₀ > 0, ∀ δ, 0 ≤ δ → δ < δ₀ → ∀ f : M → ℝ,
      ContMDiff I 𝓘(ℝ) ∞ f → (trivial T ℝ).divergence ((trivial T ℝ).gradient f) = 0 →
      (∀ k t, 0 < (Φ k).sign * t →
        ∫ y, (trivial T ℝ).gradient f ((Φ k).map (t, y)) 0 ∂(Φ k).frame.volume = 0) →
      MemLp (fun x => decay τ δ x • (trivial T ℝ).gradient f x) 2 T.volume →
        (trivial T ℝ).gradient f = 0 := by
  obtain ⟨b, hb, hC⟩ := h.exists_abs_integral_smul_gradient_le hc
  refine ⟨(2 * (b + 1))⁻¹, by positivity, fun δ hδ0 hδ f hf hd h0 hi => ?_⟩
  set X := (trivial T ℝ).gradient f
  have hX : (trivial T ℝ).forms.IsSmooth X := isSmooth_gradient (isSmooth_trivial.2 hf)
  have hXc : Continuous fun x => ‖X x‖ ^ 2 := hX.continuous_norm.pow 2
  have he (x : M) : decay τ (2 * δ) x * ‖X x‖ ^ 2 = ‖decay τ δ x • X x‖ ^ 2 := by
    rw [norm_smul, mul_pow, decay, decay, Real.norm_of_nonneg (Real.exp_nonneg _),
      ← Real.exp_nat_mul]
    push_cast
    ring_nf
  have hi2 : Integrable (fun x => decay τ (2 * δ) x * ‖X x‖ ^ 2) T.volume := by
    simp only [he]
    exact hi.integrable_norm_pow two_ne_zero
  have hn (x : M) : 0 ≤ decay τ (2 * δ) x * ‖X x‖ ^ 2 := (sq_nonneg _).trans_eq (he x).symm
  have h1 := h.integral_le_neg_integral (X := fun x => f x • X x) (hX.smul hf)
    (u := fun x => ‖X x‖ ^ 2) (fun x => by positivity) hXc hb
    (fun k t ht => hC f hf k t ht (h0 k t ht)) (δ := 2 * δ) (by positivity) (g := 0)
    (fun _ _ => rfl) (fun x => ?_) hi2
  · have h2 : 0 < 1 - 2 * δ * b := by
      have h3 := (lt_div_iff₀ (by positivity)).1 (one_div (2 * (b + 1)) ▸ hδ)
      nlinarith
    have h3 : ∫ x, decay τ (2 * δ) x * ‖X x‖ ^ 2 ∂T.volume = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right (h1.trans_eq (by simp)) h2) (integral_nonneg hn)
    have h4 := (Continuous.ae_eq_iff_eq T.volume ((continuous_decay h.contMDiff.continuous).mul hXc)
      continuous_const).1 ((integral_eq_zero_iff_of_nonneg hn hi2).1 h3)
    funext x
    have h5 := (mul_eq_zero.1 (congrFun h4 x)).resolve_left (Real.exp_ne_zero _)
    simpa using h5
  · rw [divergence_smul _ (hf.mdifferentiableAt (by simp)) (hX.isDiffAt x), hd]
    rw [Pi.zero_apply, smul_zero, zero_add, add_zero, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← deriv_trivial i f x, sq]
    rfl

end FurtherProofs.InstantonKnot
