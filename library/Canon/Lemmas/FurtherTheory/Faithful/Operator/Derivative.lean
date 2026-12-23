/-
The derivative of a linear operator applied to a smooth family of functions.
-/
import Canon.Lemmas.Analysis.ParametricInterval
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linear operators and derivatives in a parameter

A linear operator on functions on a manifold that maps smooth families to continuous ones commutes
with the derivative in the parameter: the difference quotient of a smooth family is a smooth family.

## Main results

* `FurtherTheory.Faithful.contMDiff_deriv_family`: the derivative in the parameter of a smooth
  family is a smooth family.
* `FurtherTheory.Faithful.contMDiff_mean_family`: so is its mean over the segments from a parameter.
* `FurtherTheory.Faithful.hasDerivAt_apply_family`: the operator commutes with the derivative.
-/

open MeasureTheory Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {P : Type*} [TopologicalSpace P]
  [ChartedSpace H P] {s : ℝ → P → ℂ}

/-- The value at a point of a smooth family of functions is smooth in the parameter. -/
theorem contDiff_family (hs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, ℂ) ∞ fun q : ℝ × P => s q.1 q.2)
    (p : P) : ContDiff ℝ ∞ fun x => s x p :=
  contMDiff_iff_contDiff.1 (hs.comp (contMDiff_id.prodMk (contMDiff_const (c := p))))

variable [IsManifold I ∞ P]

/-- The derivative in the parameter of a smooth family of functions is a smooth family. -/
theorem contMDiff_deriv_family
    (hs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, ℂ) ∞ fun q : ℝ × P => s q.1 q.2) :
    ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, ℂ) ∞ fun q : ℝ × P => deriv (fun x => s x q.2) q.1 := by
  intro q
  have h := ContMDiffAt.mfderiv (I := 𝓘(ℝ)) (I' := 𝓘(ℝ, ℂ))
    (fun (r : ℝ × P) (x : ℝ) => s x r.2) Prod.fst (x₀ := q) (m := ∞)
    (ContMDiffAt.comp (g := fun q : ℝ × P => s q.1 q.2)
      (f := fun r : (ℝ × P) × ℝ => (r.2, r.1.2)) (q, q.1) (hs _)
      (contMDiff_snd.prodMk (contMDiff_snd.comp contMDiff_fst)).contMDiffAt)
    contMDiffAt_fst (by simp)
  erw [inTangentCoordinates_model_space] at h
  simp only [mfderiv_eq_fderiv] at h
  exact h.clm_apply (contMDiffAt_const (c := (1 : ℝ)))

/-- The mean of a smooth family over the segment from the parameter `b` to `b + h` is a smooth
family. -/
theorem contMDiff_mean_family [FiniteDimensional ℝ E] [I.Boundaryless]
    (hs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, ℂ) ∞ fun q : ℝ × P => s q.1 q.2) (b : ℝ) :
    ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, ℂ) ∞
      fun q : ℝ × P => ∫ t in (0 : ℝ)..1, s (b + t * q.1) q.2 := by
  intro q
  set φ := extChartAt I q.2 with hφ
  have hf : ContDiffOn ℝ ∞ (fun w : (ℝ × E) × ℝ => s (b + w.2 * w.1.1) (φ.symm w.1.2))
      ((univ ×ˢ φ.target) ×ˢ univ) := by
    rw [← contMDiffOn_iff_contDiffOn]
    refine hs.comp_contMDiffOn (ContMDiffOn.prodMk (I' := 𝓘(ℝ)) ?_
      ((contMDiffOn_extChartAt_symm q.2).comp
        (ContDiff.contMDiff (contDiff_snd.comp contDiff_fst)).contMDiffOn fun w hw => hw.1.2))
    exact (ContDiff.contMDiff (by fun_prop)).contMDiffOn
  have h1 := ParametricInterval.contDiffOn_integral (a := 0) (b := 1)
    (isOpen_univ.prod (isOpen_extChartAt_target q.2)) hf
  have h2 : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ, ℝ × E) ∞ (fun r : ℝ × P => (r.1, φ r.2)) q :=
    contMDiffAt_fst.prodMk_space ((contMDiffAt_extChartAt (x := q.2)).comp q contMDiffAt_snd)
  have h3 := (h1.contDiffAt (x := (q.1, φ q.2)) ((isOpen_univ.prod
    (isOpen_extChartAt_target q.2)).mem_nhds ⟨mem_univ _, mem_extChartAt_target q.2⟩)).contMDiffAt
  refine (h3.comp q h2).congr_of_eventuallyEq ?_
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := I) q.2)] with r hr
  simp only [Function.comp_apply, hφ, (extChartAt I q.2).left_inv hr]

omit [IsManifold I ∞ P] in
/-- The increment of a smooth family is that of the parameter times the mean of the derivative. -/
theorem family_add (hs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, ℂ) ∞ fun q : ℝ × P => s q.1 q.2)
    (b h : ℝ) (p : P) :
    s (b + h) p = s b p + h * ∫ t in (0 : ℝ)..1, deriv (fun x => s x p) (b + t * h) := by
  have hd := contDiff_family hs p
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => s (b + t * h) p)
      (h * deriv (fun x => s x p) (b + t * h)) t := fun t => by
    refine (((hd.differentiable (by simp)) (b + t * h)).hasDerivAt.scomp t
      (((hasDerivAt_id t).mul_const h).const_add b)).congr_deriv ?_
    simp
  have hc : Continuous fun t : ℝ => h * deriv (fun x => s x p) (b + t * h) :=
    continuous_const.mul ((ContDiff.continuous_deriv hd (by simp)).comp (by fun_prop))
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h1 t)
    (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at h2
  rw [h2]
  simp

/-- **A linear operator commutes with the derivative in a parameter** if it maps smooth families
with values in the space `A` to continuous ones. -/
theorem hasDerivAt_apply_family [FiniteDimensional ℝ E] [I.Boundaryless] {A : Submodule ℂ (P → ℂ)}
    {L : (P → ℂ) → P → ℂ} (hadd : ∀ f ∈ A, ∀ f' ∈ A, L (f + f') = L f + L f')
    (hsmul : ∀ a : ℂ, ∀ f ∈ A, L (a • f) = a • L f)
    (hL : ∀ f : ℝ → P → ℂ, (∀ x, f x ∈ A) →
      ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, ℂ) ∞ (fun q : ℝ × P => f q.1 q.2) →
        ∀ p, Continuous fun x => L (f x) p)
    (hsA : ∀ x, s x ∈ A) (hs : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, ℂ) ∞ fun q : ℝ × P => s q.1 q.2)
    {b : ℝ} (hA : ∀ h : ℝ, (fun p => ∫ t in (0 : ℝ)..1, deriv (fun x => s x p) (b + t * h)) ∈ A)
    (p : P) :
    HasDerivAt (fun x => L (s x) p) (L (fun q => deriv (fun x => s x q) b) p) b := by
  set R : ℝ → P → ℂ := fun h p => ∫ t in (0 : ℝ)..1, deriv (fun x => s x p) (b + t * h) with hR
  have h0 : R 0 = fun q => deriv (fun x => s x q) b := by
    funext q
    simp [hR]
  have h1 : ∀ x, L (s x) p = L (s b) p + (x - b : ℝ) * L (R (x - b)) p := fun x => by
    have : s x = s b + ((x - b : ℝ) : ℂ) • R (x - b) := by
      funext q
      have := family_add hs b (x - b) q
      rw [add_sub_cancel] at this
      exact this
    rw [this, hadd _ (hsA b) _ (A.smul_mem _ (hA _)), hsmul _ _ (hA _)]
    rfl
  have hc : Continuous fun h => L (R h) p :=
    hL R hA (contMDiff_mean_family (s := fun x p => deriv (fun x => s x p) x)
      (contMDiff_deriv_family hs) b) p
  have h2 : Filter.Tendsto (fun x => L (R (x - b)) p) (𝓝[≠] b) (𝓝 (L (R 0) p)) := by
    have h3 : Continuous fun x => L (R (x - b)) p := hc.comp (continuous_id.sub continuous_const)
    have h4 := h3.tendsto b
    rw [sub_self] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  rw [← h0, hasDerivAt_iff_tendsto_slope]
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : ((x - b : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 hx
  rw [slope_def_module, h1 x, add_sub_cancel_left, Complex.real_smul, Complex.ofReal_inv,
    inv_mul_cancel_left₀ hx']

end FurtherTheory.Faithful

end
