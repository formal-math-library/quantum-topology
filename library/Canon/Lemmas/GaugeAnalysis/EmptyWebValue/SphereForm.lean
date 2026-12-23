/-
One-forms of length one on a Riemannian manifold which is locally a unit sphere.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FormsParallel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Trivial

/-!
# The Hopf form of a sphere

Let a map `f` from a Riemannian manifold to the unit sphere carry the frames to orthonormal ones.  A
skew isometry `J` of the surrounding space gives the one-form `⟪J f, df⟫`.  It has length one, and
its covariant derivative is skew.

## Main definition

* `GaugeAnalysis.EmptyWebValue.hopfForm`

## Main results

* `GaugeAnalysis.EmptyWebValue.norm_hopfForm`
* `GaugeAnalysis.EmptyWebValue.deriv_hopfForm`
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Manifold Module FurtherProofs.InstantonKnot

noncomputable section

namespace GaugeAnalysis.EmptyWebValue

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {W : Type*} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] {f : M → W} {J : W →ₗ[ℝ] W} {y : M}

variable (T) in
/-- The one-form of a map to a sphere and a linear map. -/
def hopfForm (J : W →ₗ[ℝ] W) (f : M → W) (y : M) : PiLp 2 fun _ : Fin n => ℝ :=
  WithLp.toLp 2 fun i => ⟪J (f y), frameDeriv T.frame i f y⟫

/-- The map `f` to the unit sphere carries the frames to orthonormal ones. -/
structure IsSphereImmersion (T : MetricFrame I M n) (f : M → W) : Prop where
  contMDiff : ContMDiff I 𝓘(ℝ, W) ∞ f
  norm_eq_one (y : M) : ‖f y‖ = 1
  inner_frameDeriv (i j : Fin n) (y : M) :
    ⟪frameDeriv T.frame i f y, frameDeriv T.frame j f y⟫ = if i = j then 1 else 0

namespace IsSphereImmersion

variable [FiniteDimensional ℝ W] (h : IsSphereImmersion T f)
include h

theorem inner_apply_frameDeriv (i : Fin n) (y : M) : ⟪f y, frameDeriv T.frame i f y⟫ = 0 := by
  have hd : (MetricBundle.trivial T W).IsDiffAt f y := h.contMDiff.mdifferentiable (by simp) y
  have h1 := MetricBundle.frameDeriv_inner (i := i) hd hd
  have h2 : (fun y => ⟪f y, f y⟫) = fun _ => (1 : ℝ) := funext fun y => by
    rw [real_inner_self_eq_norm_sq, h.norm_eq_one, one_pow]
  rw [h2, frameDeriv_fun_const, MetricBundle.deriv_trivial, real_inner_comm] at h1
  linarith

/-- The images of the frame are an orthonormal basis of the complement of the point. -/
theorem sum_inner_mul_inner (hW : finrank ℝ W = n + 1) (y : M) (p q : W) :
    ∑ i, ⟪p, frameDeriv T.frame i f y⟫ * ⟪q, frameDeriv T.frame i f y⟫ =
      ⟪p, q⟫ - ⟪p, f y⟫ * ⟪q, f y⟫ := by
  have h1 : Orthonormal ℝ (Fin.cons (f y) fun i => frameDeriv T.frame i f y : Fin (n + 1) → W) := by
    refine orthonormal_iff_ite.2 fun i j => ?_
    refine Fin.cases (Fin.cases ?_ (fun j => ?_) j) (fun i => Fin.cases ?_ (fun j => ?_) j) i
    · rw [if_pos rfl, real_inner_self_eq_norm_sq]
      exact (congrArg (· ^ 2) (h.norm_eq_one y)).trans (one_pow 2)
    · exact (h.inner_apply_frameDeriv j y).trans (if_neg (Fin.succ_ne_zero j).symm).symm
    · exact (real_inner_comm _ _).trans
        ((h.inner_apply_frameDeriv i y).trans (if_neg (Fin.succ_ne_zero i)).symm)
    · refine (h.inner_frameDeriv i j y).trans ?_
      simp
  have h2 := (OrthonormalBasis.mk h1 (h1.linearIndependent.span_eq_top_of_card_eq_finrank'
    (by simp [hW])).ge).sum_inner_mul_inner p q
  simp only [OrthonormalBasis.coe_mk, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    real_inner_comm q] at h2
  rw [real_inner_comm q p]
  linarith

omit h [FiniteDimensional ℝ W] in
private theorem isParallel_innerₗ (p : W) :
    IsParallel (MetricBundle.trivial T W) (MetricBundle.trivial T ℝ) (innerₗ W p) :=
  ⟨fun _ _ => rfl, fun _ _ _ => (map_zero (innerₗ W p)).symm⟩

variable [FiniteDimensional ℝ E]

theorem isSmooth_gradient :
    (MetricBundle.trivial T W).forms.IsSmooth ((MetricBundle.trivial T W).gradient f) :=
  MetricBundle.isSmooth_gradient (MetricBundle.isSmooth_trivial.2 h.contMDiff)

private theorem inner_frameDeriv_deriv_swap (hW : finrank ℝ W = n + 1) (m k j : Fin n) (x : M) :
    ⟪frameDeriv T.frame m f x,
      (MetricBundle.trivial T W).forms.deriv k ((MetricBundle.trivial T W).gradient f) x j⟫ =
    -⟪frameDeriv T.frame j f x,
      (MetricBundle.trivial T W).forms.deriv k ((MetricBundle.trivial T W).gradient f) x m⟫ := by
  set G := (MetricBundle.trivial T W).gradient f
  have hG : (MetricBundle.trivial T W).forms.IsDiffAt G x := h.isSmooth_gradient.isDiffAt x
  have h0 (y : M) (i : Fin n) : G y i = frameDeriv T.frame i f y :=
    MetricBundle.deriv_trivial i f y
  set p := frameDeriv T.frame m f x
  set q := frameDeriv T.frame j f x
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h1 (p : W) := (isParallel_innerₗ (T := T) p).forms.isDiffAt hG
  have h2 := MetricBundle.frameDeriv_inner (i := k) (h1 p) (h1 q)
  have e (a b : PiLp 2 fun _ : Fin n => W) :
      ⟪mapForm n (innerₗ W p) a, mapForm n (innerₗ W q) b⟫ = ∑ i, ⟪p, a i⟫ * ⟪q, b i⟫ :=
    (PiLp.inner_apply _ _).trans (Finset.sum_congr rfl fun i _ => mul_comm _ _)
  have h3 : (fun y => ⟪mapForm n (innerₗ W p) (G y), mapForm n (innerₗ W q) (G y)⟫) =
      fun y => ⟪p, q⟫ - ⟪p, f y⟫ * ⟪q, f y⟫ := funext fun y => by
    simp only [e, h0, h.sum_inner_mul_inner hW]
  have h4 : frameDeriv T.frame k (fun y => ⟪p, q⟫ - ⟪p, f y⟫ * ⟪q, f y⟫) x = 0 := by
    have h5 (i : Fin n) : ⟪frameDeriv T.frame i f x, f x⟫ = 0 :=
      (real_inner_comm _ _).trans (h.inner_apply_frameDeriv i x)
    have h6 : HasFDerivAt (fun w => ⟪p, q⟫ - innerSL ℝ p w * innerSL ℝ q w) (0 : W →L[ℝ] ℝ) (f x) :=
      (((innerSL ℝ p).hasFDerivAt.mul (innerSL ℝ q).hasFDerivAt).const_sub _).congr_fderiv
        (by simp [p, q, h5])
    have h7 := ((hasMFDerivAt_iff_hasFDerivAt.2 h6).comp x
      (h.contMDiff.mdifferentiable (by simp) x).hasMFDerivAt).mfderiv
    exact congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (T.frame k x)) h7
  rw [h3, h4, (isParallel_innerₗ p).forms.deriv hG, (isParallel_innerₗ q).forms.deriv hG, e,
    e] at h2
  simp only [h0, p, q, h.inner_frameDeriv] at h2
  simp at h2
  linarith

variable [BoundarylessManifold I M]

/-- The second derivatives have no tangential part. -/
theorem inner_frameDeriv_deriv (hW : finrank ℝ W = n + 1) (m k j : Fin n) (x : M) :
    ⟪frameDeriv T.frame m f x, (MetricBundle.trivial T W).forms.deriv k
      ((MetricBundle.trivial T W).gradient f) x j⟫ = 0 := by
  have h1 (k j : Fin n) : (MetricBundle.trivial T W).forms.deriv k
      ((MetricBundle.trivial T W).gradient f) x j = (MetricBundle.trivial T W).forms.deriv j
        ((MetricBundle.trivial T W).gradient f) x k :=
    sub_eq_zero.1 (MetricBundle.extDeriv_gradient_trivial h.contMDiff.contMDiffAt k j)
  have h2 := h.inner_frameDeriv_deriv_swap hW (x := x)
  have e1 := h2 m k j
  have e2 := h2 j m k
  have e3 := h2 k j m
  rw [h1 k m] at e1
  rw [h1 m j] at e2
  rw [h1 j k] at e3
  linarith

omit h [FiniteDimensional ℝ W] [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
private theorem isParallelPairing_innerₗ_comp (J : W →ₗ[ℝ] W) : IsParallelPairing
    (MetricBundle.trivial T W) (MetricBundle.trivial T W) (MetricBundle.trivial T ℝ)
      (innerₗ W ∘ₗ J) :=
  ⟨fun _ _ _ => rfl, fun _ _ p q => by simp⟩

omit h [FiniteDimensional ℝ W] [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
private theorem hopfForm_eq (J : W →ₗ[ℝ] W) : hopfForm T J f = fun y =>
    (mapForm n ∘ₗ innerₗ W ∘ₗ J) (f y) ((MetricBundle.trivial T W).gradient f y) :=
  funext fun y => PiLp.ext fun i => congrArg (⟪J (f y), ·⟫) (MetricBundle.deriv_trivial i f y).symm

omit [BoundarylessManifold I M] in
theorem isSmooth_hopfForm (J : W →ₗ[ℝ] W) :
    (MetricBundle.trivial T ℝ).forms.IsSmooth (hopfForm T J f) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  rw [hopfForm_eq]
  exact (isParallelPairing_innerₗ_comp J).forms.isSmooth
    (MetricBundle.isSmooth_trivial.2 h.contMDiff) h.isSmooth_gradient

variable (hW : finrank ℝ W = n + 1) {J : W →ₗ[ℝ] W} (hJ : ∀ p, ⟪J p, p⟫ = 0)
include hW hJ

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
theorem norm_hopfForm (hn : ∀ p, ‖J p‖ = ‖p‖) (y : M) : ‖hopfForm T J f y‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
  have h1 := h.sum_inner_mul_inner hW y (J (f y)) (J (f y))
  rw [hJ, real_inner_self_eq_norm_sq, hn, h.norm_eq_one] at h1
  rw [PiLp.norm_sq_eq_of_L2]
  simpa [hopfForm, sq] using h1

/-- **The derivative of the one-form** is the form of the linear map. -/
theorem deriv_hopfForm (i j : Fin n) (y : M) :
    (MetricBundle.trivial T ℝ).forms.deriv i (hopfForm T J f) y j =
      ⟪J (frameDeriv T.frame i f y), frameDeriv T.frame j f y⟫ := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h1 := (isParallelPairing_innerₗ_comp (T := T) J).forms.deriv
    (MetricBundle.isDiffAt_trivial.2 (h.contMDiff.mdifferentiable (by simp) y))
    (h.isSmooth_gradient.isDiffAt y) i
  rw [hopfForm_eq]
  refine (congrArg (fun a : PiLp 2 fun _ : Fin n => ℝ => a j) h1).trans ?_
  set p := (MetricBundle.trivial T W).forms.deriv i ((MetricBundle.trivial T W).gradient f) y j
  have h2 := h.sum_inner_mul_inner hW y (J (f y)) p
  simp only [real_inner_comm _ p, p, h.inner_frameDeriv_deriv hW, hJ, mul_zero, zero_mul,
    Finset.sum_const_zero, sub_zero] at h2
  refine (congrArg₂ (· + ·) (congrArg₂ (fun a b => ⟪J a, b⟫) (MetricBundle.deriv_trivial i f y)
    (MetricBundle.deriv_trivial j f y)) h2.symm).trans (add_zero _)

end IsSphereImmersion

end GaugeAnalysis.EmptyWebValue

end
