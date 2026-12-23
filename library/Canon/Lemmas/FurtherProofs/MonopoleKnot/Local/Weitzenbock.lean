/-
The formula of Weitzenböck at a point.
-/
import Canon.Lemmas.Manifold.LeviFormMaximum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Weitzenbock
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.Manifold.LeviFormMaximum.Basic

/-!
# The Laplacian of a section

The trace of the second covariant derivative is the Laplacian of a section of a metric bundle.  The
square of an operator of Dirac type with a parallel symbol differs from it by the curvature.

## Main definition

* `FurtherProofs.MonopoleKnot.laplacian`: the Laplacian of a section.

## Main results

* `FurtherProofs.MonopoleKnot.laplacian_nonpos`: the Laplacian of a function at a maximum.
* `FurtherProofs.MonopoleKnot.laplacian_norm_sq`: the Laplacian of the square of the length.
* `FurtherProofs.MonopoleKnot.laplacian_smul`: the Laplacian of a product.
* `FurtherProofs.MonopoleKnot.sum_adjoint_deriv`: the formula of Weitzenböck.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- **The second derivative test** along a smooth vector field. -/
theorem frameDeriv_frameDeriv_nonpos [BoundarylessManifold I M] {ι : Type*}
    {X : ι → (x : M) → TangentSpace I x} {i : ι} {f : M → ℝ} {x : M}
    (hX : ContMDiffAt I I.tangent ∞ (fun y => (⟨y, X i y⟩ : TangentBundle I M)) x)
    (hf : ContMDiffAt I 𝓘(ℝ) ∞ f x) (hx : IsLocalMax f x) :
    frameDeriv X i f x = 0 ∧ frameDeriv X i (frameDeriv X i f) x ≤ 0 := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨γ, rfl, hγ⟩ := exists_isMIntegralCurveAt_of_contMDiffAt (t₀ := 0)
    (hX.of_le (by simp)) (BoundarylessManifold.isInteriorPoint (I := I) (x := x))
  have hc : ContinuousAt γ 0 := hγ.self_of_nhds.continuousAt
  have hd {w : M → ℝ} {t : ℝ} (hw : MDifferentiableAt I 𝓘(ℝ) w (γ t))
      (ht : HasMFDerivAt 𝓘(ℝ, ℝ) I γ t ((1 : ℝ →L[ℝ] ℝ).smulRight (X i (γ t)))) :
      HasDerivAt (w ∘ γ) (frameDeriv X i w (γ t)) t := by
    have h : HasFDerivAt (w ∘ γ) ((mvfderiv I w (γ t)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X i (γ t)))) t :=
      hasMFDerivAt_iff_hasFDerivAt.1 (hw.hasMFDerivAt.comp t ht)
    have h1 := h.hasDerivAt
    have h2 : HasDerivAt (w ∘ γ) (mvfderiv I w (γ t) (X i (γ t))) t := by simpa using h1
    exact h2
  have hf' : ContMDiffAt I 𝓘(ℝ) 1 f (γ 0) := hf.of_le (by simp)
  have hf1 : ∀ᶠ y in 𝓝 (γ 0), MDifferentiableAt I 𝓘(ℝ) f y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hf').mono
      fun y hy => hy.mdifferentiableAt one_ne_zero
  exact (hx.comp_continuous hc).eq_zero_and_nonpos_of_hasDerivAt
    ((hγ.and (hc.eventually hf1)).mono fun t ht => hd ht.2 ht.1)
    (hd ((contMDiffAt_frameDeriv hX hf).mdifferentiableAt (by simp)) hγ.self_of_nhds)

variable {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T W}

/-- The Laplacian of a section: the trace of the second covariant derivative. -/
def laplacian (F : MetricBundle T V) (f : M → V) (x : M) : V := F.divergence (F.gradient f) x

theorem isSmoothAt_laplacian {f : M → V} {x : M} (hf : F.IsSmoothAt f x) :
    F.IsSmoothAt (laplacian F f) x := F.isParallel_traceForm.isSmoothAt hf.gradient.gradient

/-- At a local maximum the Laplacian of a function is not positive. -/
theorem laplacian_nonpos [BoundarylessManifold I M] {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) ∞ f x) (hx : IsLocalMax f x) :
    laplacian (MetricBundle.trivial T ℝ) f x ≤ 0 := by
  set F := MetricBundle.trivial T ℝ
  have hk := T.mem_source_index x
  have hs : F.IsSmoothAt f x := hf
  have h1 (i : Fin n) := frameDeriv_frameDeriv_nonpos
    ((T.isLocalFrameOn_gauge _).contMDiffAt (T.isOpen_source _) hk i) hf hx
  have h2 (i : Fin n) : (fun y => F.forms.read (T.index x) (F.gradient f) y i) =ᶠ[𝓝 x]
      frameDeriv (T.gauge (T.index x)) i f := by
    filter_upwards [hs.eventually_isDiffAt, (T.isOpen_source _).mem_nhds hk] with y hy hky
    refine (MetricBundle.forms_read_gradient hky hy i).trans ?_
    simp [F, MetricBundle.gaugeForm_apply]
    rfl
  have h3 := MetricBundle.turn_divergence hk hs.gradient.isDiffAt
  refine h3.trans_le (Finset.sum_nonpos fun i _ => ?_)
  have h4 : frameDeriv (T.gauge (T.index x)) i
      (fun y => F.forms.read (T.index x) (F.gradient f) y i) x =
        frameDeriv (T.gauge (T.index x)) i (frameDeriv (T.gauge (T.index x)) i f) x :=
    congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (T.gauge (T.index x) i x)) (h2 i).mfderiv_eq
  have h5 : F.forms.read (T.index x) (F.gradient f) x i = 0 := (h2 i).eq_of_nhds.trans (h1 i).1
  rw [h4, h5, smul_zero, add_zero]
  simpa [F] using (h1 i).2

/-- The Laplacian depends on the section near the point. -/
theorem laplacian_congr_of_eventuallyEq {f g : M → V} {x : M} (h : f =ᶠ[𝓝 x] g) :
    laplacian F f x = laplacian F g x := by
  have h1 : F.gradient f =ᶠ[𝓝 x] F.gradient g := by
    filter_upwards [h.eventuallyEq_nhds] with y hy
    ext i : 1
    exact MetricBundle.deriv_congr_of_eventuallyEq hy i
  rw [laplacian, laplacian, MetricBundle.divergence, MetricBundle.divergence]
  simp only [MetricBundle.deriv_congr_of_eventuallyEq h1]

/-- The Laplacian of the square of the length. -/
theorem laplacian_norm_sq {f : M → V} {x : M} (hf : F.IsSmoothAt f x) :
    laplacian (MetricBundle.trivial T ℝ) (fun y => ‖f y‖ ^ 2) x =
      2 * ⟪laplacian F f x, f x⟫ + 2 * ‖F.gradient f x‖ ^ 2 := by
  have h1 : (MetricBundle.trivial T ℝ).gradient (fun y => ‖f y‖ ^ 2) =ᶠ[𝓝 x]
      fun y => mapForm n (innerₗ V (f y)) ((2 : ℝ) • F.gradient f y) := by
    filter_upwards [hf.eventually_isDiffAt] with y hy
    ext i
    simp only [← real_inner_self_eq_norm_sq, MetricBundle.gradient_apply,
      MetricBundle.deriv_trivial, MetricBundle.frameDeriv_inner hy hy, mapForm_apply,
      innerₗ_apply_apply, PiLp.smul_apply, real_inner_smul_right, real_inner_comm (f y)]
    exact le_antisymm (le_rfl.trans_eq (two_mul _).symm) ((two_mul _).trans_le le_rfl)
  have h2 := hf.gradient.isDiffAt
  have h3 := F.isParallelPairing_inner.divergence hf.isDiffAt
    (b := fun y => (2 : ℝ) • F.gradient f y) (h2.smul (φ := fun _ => 2) mdifferentiableAt_const)
  have h4 : F.divergence (fun y => (2 : ℝ) • F.gradient f y) x = (2 : ℝ) • laplacian F f x := by
    simp only [laplacian, MetricBundle.divergence, MetricBundle.deriv_const_smul h2,
      PiLp.smul_apply, Finset.smul_sum]
  rw [laplacian, MetricBundle.divergence]
  simp only [MetricBundle.deriv_congr_of_eventuallyEq h1]
  refine h3.trans ?_
  rw [h4, innerₗ_apply_apply, real_inner_smul_right, real_inner_comm, add_comm,
    ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Finset.mul_sum]
  simp

/-- The Laplacian of the product of a function and a section. -/
theorem laplacian_smul {f : M → V} {θ : M → ℝ} {x : M} (hθ : ContMDiffAt I 𝓘(ℝ) ∞ θ x)
    (hf : F.IsSmoothAt f x) : laplacian F (fun y => θ y • f y) x = θ x • laplacian F f x +
      (2 : ℝ) • ∑ i, frameDeriv T.frame i θ x • F.deriv i f x +
        laplacian (MetricBundle.trivial T ℝ) θ x • f x := by
  have hθ' : (MetricBundle.trivial T ℝ).IsSmoothAt θ x := hθ
  have hp : IsParallelPairing F (MetricBundle.trivial T ℝ) F (LinearMap.lsmul ℝ V).flip :=
    ⟨fun hk p c => F.isParallelPairing_smul.turn hk c p, fun hk i p c => by simp⟩
  have h1 : F.gradient (fun y => θ y • f y) =ᶠ[𝓝 x]
      fun y => mapForm n (LinearMap.lsmul ℝ V (θ y)) (F.gradient f y) +
        mapForm n ((LinearMap.lsmul ℝ V).flip (f y)) ((MetricBundle.trivial T ℝ).gradient θ y) := by
    filter_upwards [hθ'.eventually_isDiffAt, hf.eventually_isDiffAt] with y hy hfy
    rw [MetricBundle.gradient_smul (θ := θ) hy hfy]
    ext i : 1
    simp [MetricBundle.deriv_trivial]
  have hθg := hθ'.gradient.isDiffAt
  have hfg := hf.gradient.isDiffAt
  have h2 := F.isParallelPairing_smul.divergence hθ'.isDiffAt hfg
  have h3 := hp.divergence hf.isDiffAt hθg
  have h4 (i : Fin n) := (MetricBundle.deriv_congr_of_eventuallyEq (F := F.forms) h1 i).trans
    (MetricBundle.deriv_add (F.isParallelPairing_smul.forms.isDiffAt hθ'.isDiffAt hfg)
      (hp.forms.isDiffAt hf.isDiffAt hθg))
  simp only [laplacian, MetricBundle.divergence] at h2 h3 ⊢
  simp only [h4, PiLp.add_apply, Finset.sum_add_distrib]
  refine (congrArg₂ (· + ·) h2 h3).trans ?_
  simp only [LinearMap.lsmul_apply, LinearMap.flip_apply, MetricBundle.deriv_trivial,
    MetricBundle.gradient_apply, two_smul]
  abel

/-- The formula of Weitzenböck at a point, for every parallel Dirac symbol. -/
theorem sum_adjoint_deriv [BoundarylessManifold I M] {γ : Fin n → V →L[ℝ] W}
    (hγ : IsParallelSymbol F F' γ) (h : PropertyP.IsDiracSymbol γ) {f : M → V} {x : M}
    (hf : F.IsSmoothAt f x) :
    ∑ i, ContinuousLinearMap.adjoint (γ i) (F'.deriv i (fun y => ∑ j, γ j (F.deriv j f y)) x) =
      laplacian F f x + (1 / 2 : ℝ) • ∑ i, ∑ j, ContinuousLinearMap.adjoint (γ i)
        (γ j (F.curvatureMap i j x (f x))) := by
  have h1 := two_smul_sum_adjoint_apply h fun j i => F.forms.deriv j (F.gradient f) x i
  have h2 (i : Fin n) : F'.deriv i (fun y => ∑ j, γ j (F.deriv j f y)) x =
      ∑ j, γ j (F.forms.deriv i (F.gradient f) x j) := by
    have h := (isParallelSymbol_iff.1 hγ).deriv hf.gradient.isDiffAt i
    simpa using h
  have h3 (i j : Fin n) : F.forms.deriv i (F.gradient f) x j - F.forms.deriv j (F.gradient f) x i =
      F.curvatureMap i j x (f x) := MetricBundle.extDeriv_gradient hf i j
  simp only [h3, map_sum] at h1
  refine smul_right_injective V (two_ne_zero (α := ℝ)) ?_
  simp only [h2, map_sum]
  rw [h1, smul_add, smul_smul]
  norm_num
  rfl

end FurtherProofs.MonopoleKnot
