/-
Composition of paths from a base point.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Section
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Composition of paths

A path from `x₀` to the translate of `y` by `g` is composed with the translates by `g` of paths with
base point `y`.  The transports carried back by the group are multiplied, up to the sign which is
left open in a twist.

## Main definitions

* `FurtherProofs.PropertyP.PathSystem.append`: the composed paths.

## Main results

* `FurtherProofs.PropertyP.PathSystem.holonomy_append`: the transports.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- A smooth step over the first third of the unit interval. -/
def firstStep (s : ℝ) : ℝ := Real.smoothTransition (3 * s)

/-- A smooth step over the last third of the unit interval. -/
def lastStep (s : ℝ) : ℝ := Real.smoothTransition (3 * s - 2)

theorem contDiff_firstStep : ContDiff ℝ ∞ firstStep :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem contDiff_lastStep : ContDiff ℝ ∞ lastStep :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem firstStep_eq_one {s : ℝ} (hs : 1 / 3 ≤ s) : firstStep s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem firstStep_zero : firstStep 0 = 0 := by simp [firstStep]

theorem lastStep_one : lastStep 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)

theorem lastStep_eq_zero {s : ℝ} (hs : s ≤ 2 / 3) : lastStep s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem deriv_firstStep {s : ℝ} (hs : 1 / 3 < s) : deriv firstStep s = 0 := by
  have h : firstStep =ᶠ[𝓝 s] fun _ => 1 := by
    filter_upwards [lt_mem_nhds hs] with r hr
    exact firstStep_eq_one hr.le
  rw [h.deriv_eq, deriv_const]

theorem deriv_lastStep {s : ℝ} (hs : s < 2 / 3) : deriv lastStep s = 0 := by
  have h : lastStep =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [gt_mem_nhds hs] with r hr
    exact lastStep_eq_zero hr.le
  rw [h.deriv_eq, deriv_const]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {x₀ y : M}

/-- Changes of the parameter of a family of paths. -/
theorem contMDiffAt_step {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] {S : Set M} {f : ℝ × M → N}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod I) J ∞ f (univ ×ˢ S)) (hS : IsOpen S) {τ : ℝ → ℝ}
    (hτ : ContDiff ℝ ∞ τ) {s : ℝ} {x : M} (hx : x ∈ S) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) J ∞ (fun z : ℝ × M => f (τ z.1, z.2)) (s, x) :=
  (hf.contMDiffAt ((isOpen_univ.prod hS).mem_nhds ⟨mem_univ (τ s), hx⟩)).comp (s, x)
    (f := fun z : ℝ × M => (τ z.1, z.2))
    ((hτ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffAt

namespace HasVelocityAt

variable {p p' : ℝ → M} {v : ι → ℝ} {s : ℝ}

theorem congr (h : HasVelocityAt e p v s) (hp : p' =ᶠ[𝓝 s] p) : HasVelocityAt e p' v s := by
  have h1 := HasMFDerivAt.congr_of_eventuallyEq h hp
  have h2 : ∀ a : M, a = p s → (∑ i, v i • e i (p s) : E) = ∑ i, v i • (e i a : E) := by
    rintro a rfl
    rfl
  exact h1.congr_mfderiv (congrArg (ContinuousLinearMap.toSpanSingleton ℝ (M₁ := E))
    (h2 _ hp.self_of_nhds))

/-- Changes of the parameter. -/
theorem comp {τ : ℝ → ℝ} (h : HasVelocityAt e p v (τ s)) (hτ : DifferentiableAt ℝ τ s) :
    HasVelocityAt e (fun r => p (τ r)) (fun i => deriv τ s * v i) s := by
  refine (HasMFDerivAt.comp s h hτ.hasDerivAt.hasFDerivAt.hasMFDerivAt).congr_mfderiv ?_
  have h1 : ∀ w : ι → E, ((1 : ℝ) • deriv τ s) • ∑ i, v i • w i =
      (1 : ℝ) • ∑ i, (deriv τ s * v i) • w i := fun w => by
    simp only [one_smul, one_mul, Finset.smul_sum, smul_smul]
  exact ContinuousLinearMap.ext_ring (h1 fun i => e i (p (τ s)))

/-- Translation by an element of the group. -/
theorem smul (h : HasVelocityAt e p v s) (ht : IsTwist e q) (g : G) :
    HasVelocityAt e (fun r => g • p r) v s := by
  have h1 := ((ht.contMDiff_smul g).mdifferentiableAt (by simp) : MDifferentiableAt I I
    (fun x : M => g • x) (p s)).hasMFDerivAt
  refine (HasMFDerivAt.comp s h1 h).congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
  refine (congrArg (mfderiv I I (fun x : M => g • x) (p s)) (one_smul ℝ _)).trans ?_
  refine Eq.trans ?_ (one_smul ℝ _).symm
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).trans
    (congrArg (v i • ·) (ht.mfderiv_smul g i (p s)))

end HasVelocityAt

variable (e) in
/-- A smooth path, with the components of its velocity in the frame. -/
structure SmoothPath (x₀ y : M) where
  /-- The path. -/
  point : ℝ → M
  /-- The components of the velocity in the frame. -/
  velocity : ι → ℝ → ℝ
  contMDiff_point : ContMDiff 𝓘(ℝ, ℝ) I ∞ point
  contDiff_velocity (i : ι) : ContDiff ℝ ∞ (velocity i)
  hasVelocityAt (s : ℝ) : HasVelocityAt e point (fun i => velocity i s) s
  point_zero : point 0 = x₀
  point_one : point 1 = y

namespace SmoothPath

/-- The form with components `A` in the frame, evaluated along a path. -/
def along (δ : SmoothPath e x₀ y) (A : ι → M → ℍ[ℝ]) (s : ℝ) : ℍ[ℝ] :=
  ∑ i, δ.velocity i s • A i (δ.point s)

theorem continuous_along (δ : SmoothPath e x₀ y) {A : ι → M → ℍ[ℝ]} (hA : ∀ i, Continuous (A i)) :
    Continuous (δ.along A) :=
  continuous_finsetSum _ fun i _ =>
    (δ.contDiff_velocity i).continuous.smul ((hA i).comp δ.contMDiff_point.continuous)

end SmoothPath

namespace PathSystem

/-- The path of a path system to one point. -/
def path (γ : PathSystem e G x₀) {x : M} (hx : x ∈ γ.source) :
    SmoothPath e x₀ (γ.element • x) where
  point s := γ.point (s, x)
  velocity i s := γ.velocity i (s, x)
  contMDiff_point := γ.contMDiffOn_point.comp_contMDiff
    (f := fun s : ℝ => (s, x)) (contMDiff_id.prodMk contMDiff_const) fun _ => ⟨mem_univ _, hx⟩
  contDiff_velocity i := ((γ.contMDiffOn_velocity i).comp_contMDiff
    (f := fun s : ℝ => (s, x)) (contMDiff_id.prodMk contMDiff_const)
      fun _ => ⟨mem_univ _, hx⟩).contDiff
  hasVelocityAt := γ.hasVelocityAt hx
  point_zero := γ.point_zero hx
  point_one := γ.point_one hx

variable {g : G} (δ : SmoothPath e x₀ (g • y)) (ε : PathSystem e G y)

/-- The points of a path to `g y` and then the translates by `g` of those of the paths from `y`. -/
def appendPoint (z : ℝ × M) : M :=
  if z.1 < 1 / 2 then δ.point (firstStep z.1) else g • ε.point (lastStep z.1, z.2)

variable {δ ε} {s : ℝ} {x : M}

theorem appendPoint_of_lt (hs : s < 2 / 3) (hx : x ∈ ε.source) :
    appendPoint δ ε (s, x) = δ.point (firstStep s) := by
  rw [appendPoint]
  split_ifs with h
  · rfl
  · rw [lastStep_eq_zero hs.le, ε.point_zero hx, firstStep_eq_one (by linarith : 1 / 3 ≤ s),
      δ.point_one]

theorem appendPoint_of_gt (hs : 1 / 3 < s) (hx : x ∈ ε.source) :
    appendPoint δ ε (s, x) = g • ε.point (lastStep s, x) := by
  rw [appendPoint]
  split_ifs with h
  · rw [lastStep_eq_zero (by linarith : s ≤ 2 / 3), ε.point_zero hx, firstStep_eq_one hs.le,
      δ.point_one]
  · rfl

variable (δ ε) in
/-- A path to `g y` and then the translates by `g` of the paths from `y`. -/
def append (ht : IsTwist e q) : PathSystem e G x₀ where
  source := ε.source
  element := g * ε.element
  point := appendPoint δ ε
  velocity i z := deriv firstStep z.1 * δ.velocity i (firstStep z.1) +
    deriv lastStep z.1 * ε.velocity i (lastStep z.1, z.2)
  isOpen_source := ε.isOpen_source
  contMDiffOn_point := by
    rintro ⟨s, x⟩ ⟨-, hx⟩
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hx' : ∀ᶠ z in 𝓝 (s, x), z.2 ∈ ε.source :=
      continuousAt_snd.eventually_mem (ε.isOpen_source.mem_nhds hx)
    rcases lt_or_ge s (2 / 3) with hs | hs
    · refine ((δ.contMDiff_point.comp (contDiff_firstStep.contMDiff.comp
        contMDiff_fst)).contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [hx', continuousAt_fst.eventually (gt_mem_nhds hs)] with z hz hz'
      exact appendPoint_of_lt hz' hz
    · refine ((ht.contMDiff_smul g).contMDiffAt.comp (s, x) (contMDiffAt_step
        ε.contMDiffOn_point ε.isOpen_source contDiff_lastStep hx)).congr_of_eventuallyEq ?_
      filter_upwards [hx', continuousAt_fst.eventually
        (lt_mem_nhds (by linarith : 1 / 3 < s))] with z hz hz'
      exact appendPoint_of_gt hz' hz
  contMDiffOn_velocity i := by
    rintro ⟨s, x⟩ ⟨-, hx⟩
    refine ContMDiffAt.contMDiffWithinAt (ContMDiffAt.add ?_ ?_)
    · exact ((contDiff_firstStep.deriv'.mul ((δ.contDiff_velocity i).comp
        contDiff_firstStep)).contMDiff.comp contMDiff_fst).contMDiffAt
    · exact (contDiff_lastStep.deriv'.contMDiff.comp contMDiff_fst).contMDiffAt.smul
        (contMDiffAt_step (ε.contMDiffOn_velocity i) ε.isOpen_source contDiff_lastStep hx)
  hasVelocityAt {x} hx s := by
    rcases lt_or_ge s (2 / 3) with hs | hs
    · have h1 := (δ.hasVelocityAt (firstStep s)).comp
        (contDiff_firstStep.differentiable (by simp) s)
      have h2 := h1.congr (p' := fun r => appendPoint δ ε (r, x)) (by
        filter_upwards [gt_mem_nhds hs] with r hr
        exact appendPoint_of_lt hr hx)
      simpa only [deriv_lastStep hs, zero_mul, add_zero] using h2
    · have hs' : 1 / 3 < s := by linarith
      have h1 := ((ε.hasVelocityAt hx (lastStep s)).comp
        (contDiff_lastStep.differentiable (by simp) s)).smul ht g
      have h2 := h1.congr (p' := fun r => appendPoint δ ε (r, x)) (by
        filter_upwards [lt_mem_nhds hs'] with r hr
        exact appendPoint_of_gt hr hx)
      simpa only [deriv_firstStep hs', zero_mul, zero_add] using h2
  point_zero hx := by
    rw [appendPoint_of_lt (by norm_num) hx, firstStep, mul_zero, Real.smoothTransition.zero,
      δ.point_zero]
  point_one hx := by
    rw [appendPoint_of_gt (by norm_num) hx, lastStep, show (3 : ℝ) * 1 - 2 = 1 by norm_num,
      Real.smoothTransition.one, ε.point_one hx, mul_smul]

/-- A form along the first part of a composed path. -/
theorem along_append_of_lt {A : ι → M → ℍ[ℝ]} (ht : IsTwist e q) (hx : x ∈ ε.source)
    (hs : s < 2 / 3) :
    (append δ ε ht).along A x s = deriv firstStep s • δ.along A (firstStep s) := by
  have h : (append δ ε ht).point (s, x) = δ.point (firstStep s) := appendPoint_of_lt hs hx
  simp only [along, SmoothPath.along, h, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [append, deriv_lastStep hs, zero_mul, add_zero]

/-- A form along the second part of a composed path. -/
theorem along_append_of_gt {A : ι → M → ℍ[ℝ]} (ht : IsTwist e q) (hx : x ∈ ε.source)
    (hs : 1 / 3 < s) (hA : ∀ i, A i (g • ε.point (lastStep s, x)) =
      q g * A i (ε.point (lastStep s, x)) * (q g)⁻¹) : (append δ ε ht).along A x s =
      deriv lastStep s • (q g * ε.along A x (lastStep s) * (q g)⁻¹) := by
  have h : (append δ ε ht).point (s, x) = g • ε.point (lastStep s, x) := appendPoint_of_gt hs hx
  simp only [along, h, hA, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [append, deriv_firstStep hs, zero_mul, zero_add, mul_smul_comm, smul_mul_assoc,
    smul_smul]

/-- **The transport along a composed path** at all times. -/
theorem transport_append_apply {A : ι → M → ℍ[ℝ]} (hA : IsConnection I q A) (ht : IsTwist e q)
    (hx : x ∈ ε.source) (s : ℝ) : transport ((append δ ε ht).along A x) s =
      q g * transport (ε.along A x) (lastStep s) * (q g)⁻¹ *
        transport (δ.along A) (firstStep s) := by
  have h0 := ht.ne_zero g
  have hc : ∀ i, Continuous (A i) := fun i => (hA i).1.continuous
  have hre : ∀ i y, (A i y).re = 0 := fun i => (hA i).2.1
  have hδ := δ.continuous_along hc
  have hε := continuous_along hc hx
  have h1 := (isImaginaryPath_along (γ := append δ ε ht) hc hre hx).eq_transport_mul
    (u := fun s => q g * transport (ε.along A x) (lastStep s) * (q g)⁻¹ *
      transport (δ.along A) (firstStep s)) (fun s => by
      have h2 := (hasDerivAt_transport hδ (firstStep s)).scomp s
        (contDiff_firstStep.differentiable (by simp) s).hasDerivAt
      have h3 := (hasDerivAt_transport hε (lastStep s)).scomp s
        (contDiff_lastStep.differentiable (by simp) s).hasDerivAt
      refine (((h3.const_mul (q g)).mul_const (q g)⁻¹).mul h2).congr_deriv ?_
      simp only [Function.comp_apply]
      rcases lt_or_ge s (2 / 3) with hs | hs
      · rw [along_append_of_lt ht hx hs, deriv_lastStep hs, lastStep_eq_zero hs.le,
          transport_zero hε]
        simp [h0]
      · have hs' : 1 / 3 < s := by linarith
        rw [along_append_of_gt ht hx hs' fun i => (hA i).2.2 g _, deriv_firstStep hs',
          firstStep_eq_one hs'.le]
        simp [h0, mul_assoc]) s
  have h2 : lastStep 0 = 0 := lastStep_eq_zero (by norm_num)
  simpa [firstStep_zero, h2, transport_zero hδ, transport_zero hε, h0] using h1.symm

/-- The transport along a composed path. -/
theorem transport_append {A : ι → M → ℍ[ℝ]} (hA : IsConnection I q A) (ht : IsTwist e q)
    (hx : x ∈ ε.source) : transport ((append δ ε ht).along A x) 1 =
      q g * transport (ε.along A x) 1 * (q g)⁻¹ * transport (δ.along A) 1 := by
  rw [transport_append_apply hA ht hx, lastStep_one, firstStep_eq_one (by norm_num)]

end PathSystem

/-- The transport along a path to a translate by `g`, carried back by `g`. -/
def SmoothPath.holonomy (q : G → ℍ[ℝ]) {g : G} (δ : SmoothPath e x₀ (g • y)) (A : ι → M → ℍ[ℝ]) :
    ℍ[ℝ] :=
  (q g)⁻¹ * transport (δ.along A) 1

/-- **The transports are multiplicative** up to sign. -/
theorem PathSystem.holonomy_append {g : G} {δ : SmoothPath e x₀ (g • y)} {ε : PathSystem e G y}
    {A : ι → M → ℍ[ℝ]} (hA : IsConnection I q A) (ht : IsTwist e q) {x : M} (hx : x ∈ ε.source) :
    (append δ ε ht).holonomy q A x = ε.holonomy q A x * δ.holonomy q A ∨
      (append δ ε ht).holonomy q A x = -(ε.holonomy q A x * δ.holonomy q A) := by
  have h0 := ht.ne_zero g
  have h1 : (append δ ε ht).element = g * ε.element := rfl
  rw [holonomy, holonomy, SmoothPath.holonomy, transport_append hA ht hx, h1]
  rcases ht.mul g ε.element with h2 | h2 <;> rw [h2]
  · left
    simp [mul_assoc, h0]
  · right
    simp [mul_assoc, h0, inv_neg]

end FurtherProofs.PropertyP
