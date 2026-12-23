/-
The perturbed functional along a neck, for perturbations with a weight.
-/
import Canon.Lemmas.MonopoleFloer.Limits.Basic
import Canon.Lemmas.MonopoleFloer.Limits.PerturbedValue
import Canon.Lemmas.MonopoleFloer.TameMultiple
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Trapezoid
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Solutions
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.SliceBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.FamilyBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.Sum
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ImaginaryEigenvalue

/-!
# The functional along a neck, for perturbations with a weight

If the perturbation of a neck has a weight that depends on the time, then the perturbed functional
does not need to decrease along a monopole: its derivative also contains the change of the weight
times the function of the perturbation.  This function is gauge invariant and its gradient grows at
most linearly, so it is small compared with the square of the gradient of the functional, and the
functional decreases up to a multiple of the change of the weight.

## Main results

* `FurtherProofs.MonopoleKnot.exists_abs_sub_zero_le`: gauge invariant functions are small
  compared with the square of the gradient.
* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.hasDerivAt_perturbedValue`: the derivative.
* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.exists_perturbedValue_add_le`: the functional
  decreases up to the change of the weight.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

section Slice

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0

/-- **Gauge invariant functions** whose gradients grow at most linearly are small compared with the
square of the gradient of the functional, for all perturbations that grow at most linearly. -/
theorem exists_abs_sub_zero_le (B : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ C, 0 ≤ C ∧
    ∀ (f : MonopoleFloer.Field Y → ℝ) (q p : MonopoleFloer.Field Y → MonopoleFloer.Field Y),
      (∀ g ∈ gaugeGroup Y, ∀ x, IsSmoothField x → f (gaugeField he u g x) = f x) →
      IsGradientOf e f q → (∀ x, IsSmoothField x → IsSmoothField (q x)) → IsLinearlyBounded e B q →
      (∀ x, IsSmoothField x → IsSmoothField (p x)) → IsLinearlyBounded e B p →
      ∀ x, IsSmoothField x → |f x - f 0| ≤ ε * fieldNorm e 0 (gradient he u p x) ^ 2 + C := by
  obtain ⟨K, hK, hg⟩ := exists_fieldNorm_gaugeField_sq_le he hu0 hu
  obtain ⟨C₁, hC₁, hE⟩ := exists_sliceEnergy_le_of_linear he u hu hu0 B
  have hdir := SeibergWitten.contMDiff_direction he u hu hu0
  have hfin := SeibergWitten.isFiniteMeasure_frameVolume he
  set V := (frameVolume e).real univ
  have hV : 0 ≤ V := measureReal_nonneg
  -- the constants
  set δ := ε / (2 * (C₁ + 1) * (K + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  set A := δ + B ^ 2 / (2 * δ) with hA
  have hA0 : 0 ≤ A := by positivity
  set η := ε / (2 * (C₁ + 1) * (A + 1)) with hη
  have hη0 : 0 < η := by positivity
  have h1 : δ * K * C₁ ≤ ε / 2 := by
    rw [hδ, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hε.le hK, mul_nonneg hε.le hC₁, mul_nonneg (mul_nonneg hε.le hK) hC₁]
  have h2 : A * η * C₁ ≤ ε / 2 := by
    rw [hη, mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hε.le hA0, mul_nonneg hε.le hC₁, mul_nonneg (mul_nonneg hε.le hA0) hC₁]
  refine ⟨ε + δ * K + A * (1 + V / (4 * η)), by positivity,
    fun f q p hf hfq hq hqB hp hpB x hx => ?_⟩
  obtain ⟨g, hgY, h3⟩ := hg x hx
  set x' := gaugeField he u g x
  have hx' : IsSmoothField x' := isSmoothField_gaugeField hdir hgY hx
  have hn (y : Y) : ‖x'.2 y‖ = ‖x.2 y‖ :=
    SeibergWitten.norm_spinorSMul (SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 y))
      (hgY.2 y) _
  set N := ∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume e
  have hN : 0 ≤ N := integral_nonneg fun y => sq_nonneg _
  set W := ∫ y, ∑ k, starCurvature he u x.1 y k ^ 2 ∂frameVolume e
  set G := fieldNorm e 0 (gradient he u p x)
  have h4 : sliceEnergy he u x ≤ C₁ * (1 + G ^ 2) := hE x (p x) hx (hp x hx) (hpB x hx)
  have h5 : W ≤ sliceEnergy he u x := by
    refine integral_mono_of_nonneg (ae_of_all _ fun y => by positivity)
      (integrable_sliceDensity he hdir hx) (ae_of_all _ fun y => ?_)
    exact le_add_of_nonneg_left (by positivity)
  have h6 : N ≤ η * sliceEnergy he u x + V / (4 * η) := by
    have h : N ≤ ∫ y, η * ‖x.2 y‖ ^ 4 + 1 / (4 * η) ∂frameVolume e := by
      refine integral_mono (integrable_frameVolume he (hx.2.continuous.norm.pow 2))
        (((integrable_frameVolume he (hx.2.continuous.norm.fun_pow 4)).const_mul η).add
          (integrable_const _)) fun y => ?_
      have h : η * ‖x.2 y‖ ^ 4 + 1 / (4 * η) - ‖x.2 y‖ ^ 2 =
          η * (‖x.2 y‖ ^ 2 - 1 / (2 * η)) ^ 2 := by
        field_simp
        ring
      have h' : 0 ≤ η * (‖x.2 y‖ ^ 2 - 1 / (2 * η)) ^ 2 := by positivity
      simp only
      linarith
    rw [integral_add ((integrable_frameVolume he (hx.2.continuous.norm.fun_pow 4)).const_mul η)
      (integrable_const _), integral_const_mul, integral_const, smul_eq_mul, mul_one_div] at h
    exact h.trans (add_le_add_left (mul_le_mul_of_nonneg_left (integral_norm_pow_four_le he hdir hx)
      hη0.le) _)
  have h7 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      |fieldInner e (q (0 + s • x')) x'| ≤ δ * K * (1 + W) + A * (1 + N) := by
    have h0 : IsSmoothField (0 + s • x') :=
      isSmoothField_add_smul ⟨contMDiff_const, contMDiff_const⟩ hx' s
    have h8 : ∫ y, ‖(0 + s • x').2 y‖ ^ 2 ∂frameVolume e ≤ N := by
      refine integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _)
        (integrable_frameVolume he (hx.2.continuous.norm.pow 2)) (ae_of_all _ fun y => ?_)
      have h8 : ‖(0 + s • x').2 y‖ = s * ‖x.2 y‖ := by
        simp [norm_smul, hn, abs_of_nonneg hs.1]
      simp only [h8]
      exact pow_le_pow_left₀ (by have := hs.1; positivity)
        (mul_le_of_le_one_left (norm_nonneg _) hs.2) 2
    have h9 : fieldNorm e 0 (q (0 + s • x')) ≤ |B| * (√N + 1) :=
      (hqB _ h0).trans (mul_le_mul (le_abs_self B) (by gcongr) (by positivity) (abs_nonneg B))
    have h10 : 0 ≤ fieldNorm e 0 x' := Real.sqrt_nonneg _
    refine (abs_fieldInner_le he (hq _ h0) hx').trans
      ((mul_le_mul_of_nonneg_right h9 h10).trans ?_)
    set Z := fieldNorm e 0 x'
    have h11 : |B| * (√N + 1) * Z ≤ δ * Z ^ 2 + B ^ 2 / (2 * δ) * (1 + N) := by
      have h11 : δ * Z ^ 2 + (|B| * (√N + 1)) ^ 2 / (4 * δ) - |B| * (√N + 1) * Z =
          δ * (Z - |B| * (√N + 1) / (2 * δ)) ^ 2 := by
        field_simp
        ring
      have h12 : 0 ≤ δ * (Z - |B| * (√N + 1) / (2 * δ)) ^ 2 := by positivity
      have h13 : (|B| * (√N + 1)) ^ 2 / (4 * δ) ≤ B ^ 2 / (2 * δ) * (1 + N) := by
        rw [mul_pow, sq_abs, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have h13 : (√N + 1) ^ 2 ≤ 2 * (1 + N) := by nlinarith [Real.sq_sqrt hN, sq_nonneg (√N - 1)]
        nlinarith [mul_le_mul_of_nonneg_left h13 (show 0 ≤ B ^ 2 * δ by positivity)]
      linarith
    have h12 := mul_le_mul_of_nonneg_left h3 hδ0.le
    rw [hA]
    linarith
  have h8 : |f x' - f 0| ≤ δ * K * (1 + W) + A * (1 + N) := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun s _ => (hfq.hasDerivAt_line ⟨contMDiff_const, contMDiff_const⟩ hx' s).hasDerivWithinAt)
      fun s hs => h7 s (Ico_subset_Icc_self hs)
    simpa using h
  rw [hf g hgY x hx] at h8
  refine h8.trans ?_
  have h9 := mul_le_mul_of_nonneg_left (h5.trans h4) (show 0 ≤ δ * K by positivity)
  have h10 := mul_le_mul_of_nonneg_left (h6.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left h4 hη0.le) _)) hA0
  have h11 := mul_le_mul_of_nonneg_right (add_le_add h1 h2) (show 0 ≤ 1 + G ^ 2 by positivity)
  linarith

end Slice

namespace SpincBundle.Neck

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {N : S.Neck} {c : N.datum.Slice → Fin 3 → ℝ}
  {q : MonopoleFloer.Field N.datum.Slice → MonopoleFloer.Field N.datum.Slice}
  {f : MonopoleFloer.Field N.datum.Slice → ℝ} {β : ℝ → ℝ} {v : M → PairSpace} {t : ℝ}

/-- **The derivative of the functional** along a neck, when the perturbation has a weight that
depends on the time. -/
theorem hasDerivAt_perturbedValue (hc : IsTame N.datum.isLocalFrameOn N.datum.field fun _ => (c, 0))
    (hq : IsTame N.datum.isLocalFrameOn N.datum.field q) (hf : IsGradientOf N.datum.frame f q)
    (hβ : DifferentiableAt ℝ β t) (hv : S.pairs.IsSmooth v) (ht : t ∈ N.times)
    (h : N.SolvesOn (fun t => (fun _ => (c, 0)) + β t • q) {t} v) :
    let g := gradient N.datum.isLocalFrameOn N.datum.field ((fun _ => (c, 0)) + β t • q)
      (N.slice v t)
    HasDerivAt (fun t => perturbedValue N.datum.isLocalFrameOn N.datum.field
        ((fun _ => (c, 0)) + β t • q) (N.slice v t))
      (-fieldInner N.datum.frame g g + deriv β t * (f (N.slice v t) - f 0)) t := by
  have he := N.datum.isLocalFrameOn
  have hu := N.datum.contMDiff_field
  have h0 := N.datum.field_ne_zero
  have hdir := SeibergWitten.contMDiff_direction he N.datum.field hu h0
  have hp (r : ℝ) : IsTame he N.datum.field ((fun _ => (c, 0)) + r • q) :=
    isTame_add hu h0 hc (hq.smul r)
  let N' : S.Neck := N.perturb (hp (β t))
  have h1 : ∀ y, S.equation v (N'.map (t, y)) + N'.term 1 v (N'.map (t, y)) = 0 :=
    (solvesOn_iff (N := N') (singleton_subset_iff.2 ht)).1
      (h.congr (q' := fun _ => (fun _ => (c, 0)) + β t • q) fun s hs => by rw [hs]) t rfl
  have h2 := N'.hasDerivAt_functional hv ht h1
  have h3 (x : MonopoleFloer.Field N.datum.Slice) (k : N.datum.Slice → ℝ) (hx : IsSmoothField x)
      (hk : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ k) :
      fieldInner N.datum.frame (q x) (orbitDirection he N.datum.field x k) = 0 := by
    have h3 := fieldInner_gradient_orbitDirection (he := he) hk hu h0 hq hx
    rwa [gradient_eq_add he N.datum.field q, fieldInner_add_left he
      (isSmoothField_gradient he hdir hx) (isSmoothField_apply hq.smooth hx)
      (isSmoothField_orbitDirection hk hdir hx),
      fieldInner_gradient_zero_orbitDirection hk hu h0 hx, zero_add] at h3
  have h4 := N'.hasDerivAt_comp_slice hv ht h1 hf hq.smooth h3
  obtain ⟨l, -, hl⟩ := hc.exists_gradient
  -- the functional near the time `t`
  have h5 (s : ℝ) (hs : s ∈ N.times) : perturbedValue he N.datum.field
      ((fun _ => (c, 0)) + β s • q) (N.slice v s) = N'.datum.functional (N.slice v s) -
        N'.datum.functional 0 + (β s - β t) * (f (N.slice v s) - f 0) := by
    have hx : IsSmoothField (N.slice v s) := isSmoothField_slice hv hs
    have h5 (r : ℝ) : IsGradientOf N.datum.frame (fun x => l x + r * f x)
        ((fun _ => (c, 0)) + r • q) := fun x h hx hh => by
      refine ((hl x h hx hh).add ((hf x h hx hh).const_mul r)).congr_deriv ?_
      rw [← fieldInner_smul_left]
      exact (fieldInner_add_left he (isSmoothField_apply (q := fun _ => (c, 0)) hc.smooth hx)
        (isSmoothField_apply (hq.smul r).smooth hx) hh).symm
    have h6 := N'.datum.perturbedValue_perturbation hx
    rw [perturbedValue_eq (h5 _) (hp _).smooth hx]
    change perturbedValue he N.datum.field ((fun _ => (c, 0)) + β t • q) (N.slice v s) = _ at h6
    rw [perturbedValue_eq (h5 _) (hp _).smooth hx] at h6
    linear_combination h6
  have h6 := (h2.sub_const (N'.datum.functional 0)).add ((hβ.hasDerivAt.sub_const (β t)).mul
    (h4.sub_const (f 0)))
  refine (h6.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [sub_self, zero_mul, add_zero]
    rfl
  · filter_upwards [N.isOpen_times.mem_nhds ht] with s hs using h5 s hs

omit [BoundarylessManifold I M] in
/-- The gradient along a neck is continuous in square mean. -/
theorem continuousOn_fieldNorm_gradient
    (hc : IsTame N.datum.isLocalFrameOn N.datum.field fun _ => (c, 0))
    (hq : IsTame N.datum.isLocalFrameOn N.datum.field q) (hβ : ContDiff ℝ ∞ β)
    (hv : S.pairs.IsSmooth v) : ContinuousOn (fun t => fieldNorm N.datum.frame 0
      (gradient N.datum.isLocalFrameOn N.datum.field ((fun _ => (c, 0)) + β t • q)
        (N.slice v t)) ^ 2) N.times := by
  intro t ht
  obtain ⟨_, z, hz, hzv⟩ := exists_path hv (N.isOpen_times.mem_nhds ht)
  have hz' : IsSmoothFamily z := ⟨(contDiff_fst.comp contDiff_snd).comp_contMDiff hz,
    (contDiff_snd.comp contDiff_snd).comp_contMDiff hz⟩
  have h1 := isSmoothFamily_add (isSmoothFamily_gradient N.datum.isLocalFrameOn
    (SeibergWitten.contMDiff_direction N.datum.isLocalFrameOn N.datum.field N.datum.contMDiff_field
      N.datum.field_ne_zero) hz') (isSmoothFamily_add
        (IsSmoothMap.isSmoothFamily_apply (q := fun _ => (c, 0)) hc.smooth hz')
        (isSmoothFamily_smul (IsSmoothMap.isSmoothFamily_apply (q := q) hq.smooth hz') hβ))
  refine ((continuous_fieldNorm_sq N.datum.isLocalFrameOn h1 0).continuousAt.congr
    ?_).continuousWithinAt
  filter_upwards [hzv] with s hs
  rw [← hs.2, gradient_eq_add N.datum.isLocalFrameOn N.datum.field ((fun _ => (c, 0)) + β s • q)]
  rfl

variable (N) in
/-- **The functional along a neck** decreases up to the change of the weight. -/
theorem exists_perturbedValue_add_le
    (hc : IsTame N.datum.isLocalFrameOn N.datum.field fun _ => (c, 0)) (B b : ℝ) : ∃ C, 0 < C ∧
    ∀ q, IsTame N.datum.isLocalFrameOn N.datum.field q → IsLinearlyBounded N.datum.frame B q →
      ∀ β : ℝ → ℝ, ContDiff ℝ ∞ β → (∀ t, β t ∈ Icc 0 1) → (∀ t, |deriv β t| ≤ b) →
        ∀ (v : M → PairSpace) (s t : ℝ), S.pairs.IsSmooth v → s ≤ t → Icc s t ⊆ N.times →
          N.SolvesOn (fun τ => (fun _ => (c, 0)) + β τ • q) (Icc s t) v →
          let f (τ : ℝ) := perturbedValue N.datum.isLocalFrameOn N.datum.field
            ((fun _ => (c, 0)) + β τ • q) (N.slice v τ)
          f t + C⁻¹ * ∫ τ in s..t, fieldNorm N.datum.frame 0
              (gradient N.datum.isLocalFrameOn N.datum.field ((fun _ => (c, 0)) + β τ • q)
                (N.slice v τ)) ^ 2 ≤ f s + C * ∫ τ in s..t, |deriv β τ| := by
  have he := N.datum.isLocalFrameOn
  have hu := N.datum.contMDiff_field
  have h0 := N.datum.field_ne_zero
  have hdir := SeibergWitten.contMDiff_direction he N.datum.field hu h0
  obtain ⟨B', hB'⟩ := hc.linear_bound
  set ε := 1 / (8 * (|b| + 1)) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨K, hK, h⟩ := exists_abs_sub_zero_le he hu h0 (|B| + |B'|) hε0
  refine ⟨max 8 K, by positivity, fun q hq hqB β hβ hβ1 hβb v s t hv hst hN hsol => ?_⟩
  obtain ⟨f, hf, hfq⟩ := hq.exists_gradient
  have hp (τ : ℝ) : IsTame he N.datum.field ((fun _ => (c, 0)) + β τ • q) :=
    isTame_add hu h0 hc (hq.smul _)
  have hpB (τ : ℝ) :
      IsLinearlyBounded N.datum.frame (|B| + |B'|) ((fun _ => (c, 0)) + β τ • q) := by
    intro x hx
    have h1 := isSmoothField_apply (q := q) hq.smooth hx
    have h2 := (fieldNorm_add_le he 0 (isSmoothField_apply (q := fun _ => (c, 0)) hc.smooth hx)
      (isSmoothField_smul h1 (β τ))).trans (add_le_add (hB' x hx) (fieldNorm_smul he 0 h1 (β τ)).le)
    rw [abs_of_nonneg (hβ1 τ).1] at h2
    have h3 := (mul_le_of_le_one_left (Real.sqrt_nonneg _) (hβ1 τ).2).trans (hqB x hx)
    set A := √(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume N.datum.frame) + 1 with hA
    have h4 : 0 ≤ A := by positivity
    refine h2.trans ((add_le_add_right h3 _).trans ?_)
    nlinarith [le_abs_self B, le_abs_self B']
  have hqB' : IsLinearlyBounded N.datum.frame (|B| + |B'|) q := fun x hx => (hqB x hx).trans
    (mul_le_mul_of_nonneg_right (by linarith [le_abs_self B, abs_nonneg B']) (by positivity))
  have h1 := (continuousOn_fieldNorm_gradient hc hq hβ hv).mono hN
  set g : ℝ → MonopoleFloer.Field N.datum.Slice := fun τ =>
    gradient he N.datum.field ((fun _ => (c, 0)) + β τ • q) (N.slice v τ)
  have h2 (τ : ℝ) (hτ : τ ∈ Icc s t) := hasDerivAt_perturbedValue hc hq hfq
    (hβ.differentiable (by simp) τ) hv (hN hτ) (hsol.mono (singleton_subset_iff.2 hτ))
  have h3 (τ : ℝ) (hτ : τ ∈ Icc s t) : -fieldInner N.datum.frame (g τ) (g τ) +
      deriv β τ * (f (N.slice v τ) - f 0) ≤
        K * |deriv β τ| - 1 / 8 * fieldNorm N.datum.frame 0 (g τ) ^ 2 := by
    have hx := isSmoothField_slice hv (hN hτ)
    have h3 : fieldNorm N.datum.frame 0 (g τ) ^ 2 ≤ 4 * fieldInner N.datum.frame (g τ) (g τ) :=
      fieldNorm_zero_sq_le_fieldInner he
        (isSmoothField_apply (isSmoothMap_gradient hdir (hp τ).smooth) hx)
    have h4 := h f q ((fun _ => (c, 0)) + β τ • q) hf hfq
      (fun x hx => isSmoothField_apply hq.smooth hx) hqB'
      (fun x hx => isSmoothField_apply (hp τ).smooth hx) (hpB τ) _ hx
    have h5 : deriv β τ * (f (N.slice v τ) - f 0) ≤
        |deriv β τ| * (ε * fieldNorm N.datum.frame 0 (g τ) ^ 2 + K) :=
      (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left h4 (abs_nonneg _)))
    have h6 : |deriv β τ| * ε ≤ 1 / 8 := by
      rw [hε, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [hβb τ, le_abs_self b]
    nlinarith [mul_le_mul_of_nonneg_right h6 (sq_nonneg (fieldNorm N.datum.frame 0 (g τ)))]
  have h4 : ContinuousOn (fun τ => |deriv β τ|) (Icc s t) :=
    (hβ.continuous_deriv (by simp)).abs.continuousOn
  have h5 := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hst
    (fun τ hτ => (h2 τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ => (h2 τ (Ioo_subset_Icc_self hτ)).hasDerivWithinAt)
    (φ := fun τ => K * |deriv β τ| - 1 / 8 * fieldNorm N.datum.frame 0 (g τ) ^ 2)
    ((h4.const_mul K).sub (h1.const_mul (1 / 8))).integrableOn_Icc
      fun τ hτ => h3 τ (Ioo_subset_Icc_self hτ)
  have h6 : 0 ≤ ∫ τ in s..t, fieldNorm N.datum.frame 0 (g τ) ^ 2 :=
    intervalIntegral.integral_nonneg hst fun τ _ => sq_nonneg _
  have h7 : 0 ≤ ∫ τ in s..t, |deriv β τ| :=
    intervalIntegral.integral_nonneg hst fun τ _ => abs_nonneg _
  rw [← uIcc_of_le hst] at h1 h4
  rw [intervalIntegral.integral_sub (h4.intervalIntegrable.const_mul K)
    (h1.intervalIntegrable.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h5
  have h8 := mul_le_mul_of_nonneg_right (inv_anti₀ (by norm_num) (le_max_left 8 K)) h6
  have h9 := mul_le_mul_of_nonneg_right (le_max_right 8 K) h7
  simp only
  linarith

end SpincBundle.Neck

end FurtherProofs.MonopoleKnot
