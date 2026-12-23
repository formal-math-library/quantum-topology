/-
Short paths in coordinates.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Section
import Canon.Lemmas.FurtherProofs.PropertyP.Parallel.Pullback
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Short paths in coordinates

In a convex part of a chart the segments from a point `y` to the translates by an element of the
group are a path system with base point `y`.  The transport along a constant segment is trivial, and
the derivative of the transport along short segments is the connection.

## Main definitions

* `FurtherProofs.PropertyP.IsConvexPart I x₁ B`: the set `B` is a convex part of the chart at
  `x₁`.
* `FurtherProofs.PropertyP.PathSystem.segment`: the segments.

## Main results

* `FurtherProofs.PropertyP.PathSystem.holonomy_segment_self`: constant segments.
* `FurtherProofs.PropertyP.PathSystem.frameDeriv_holonomy_segment`: the derivative.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

/-- The segments from `y` to the translates by `g` of points, in the chart at `x₁`. -/
def segmentCoord (x₁ y : M) (g : G) (z : ℝ × M) : E :=
  extChartAt I x₁ y +
    Real.smoothTransition z.1 • (extChartAt I x₁ (g • z.2) - extChartAt I x₁ y)

/-- A convex open set in the image of the chart at `x₁`. -/
structure IsConvexPart (x₁ : M) (B : Set E) : Prop where
  convex : Convex ℝ B
  isOpen : IsOpen B
  subset_target : B ⊆ (extChartAt I x₁).target

variable {I} {x₁ y : M} {B : Set E} {g : G} {z : ℝ × M}

/-- The part of the manifold over a set in a chart. -/
def chartPart (I : ModelWithCorners ℝ E H) (x₁ : M) (B : Set E) : Set M :=
  (extChartAt I x₁).source ∩ extChartAt I x₁ ⁻¹' B

theorem IsConvexPart.segmentCoord_mem (hB : IsConvexPart I x₁ B) (hy : y ∈ chartPart I x₁ B)
    (hz : g • z.2 ∈ chartPart I x₁ B) : segmentCoord I x₁ y g z ∈ B :=
  hB.convex.add_smul_sub_mem hy.2 hz.2
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

variable [IsManifold I ∞ M]

section Coordinates

omit [Fintype ι]

theorem contMDiffAt_extChartAt_smul (ht : IsTwist e q) {x : M}
    (hx : g • x ∈ (extChartAt I x₁).source) :
    ContMDiffAt I 𝓘(ℝ, E) ∞ (fun x => extChartAt I x₁ (g • x)) x :=
  (contMDiffAt_extChartAt' ((extChartAt_source I x₁) ▸ hx)).comp x (ht.contMDiff_smul g x)

theorem contMDiffAt_segmentCoord (ht : IsTwist e q) (hz : g • z.2 ∈ (extChartAt I x₁).source) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) ∞ (segmentCoord I x₁ y g) z :=
  contMDiffAt_const.add ((Real.smoothTransition.contDiff.contMDiff.comp
    contMDiff_fst).contMDiffAt.smul (((contMDiffAt_extChartAt_smul ht hz).comp z
      contMDiffAt_snd).sub contMDiffAt_const))

end Coordinates

/-- The coefficients of a tangent vector in the frame as values of forms. -/
theorem realPart_formPullback_single [FiniteDimensional ℝ E] [DecidableEq ι]
    (he : IsLocalFrameOn I E ∞ e univ) (p : E → M) (i : ι) (x v : E) :
    realPart (formPullback he p (fun k _ => if k = i then (1 : ℍ[ℝ]) else 0) x v) =
      he.coeff i (p x) (mfderiv 𝓘(ℝ, E) I p x v) := by
  rw [formPullback_apply]
  simp only [smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, map_smul]
  simp

/-- The pull-back of a form to a chart, on the images of the fields of the frame. -/
theorem formPullback_extChartAt_symm [FiniteDimensional ℝ E]
    (he : IsLocalFrameOn I E ∞ e univ) {A : ι → M → ℍ[ℝ]} (hB : IsConvexPart I x₁ B)
    (hy : y ∈ chartPart I x₁ B) (i : ι) :
    formPullback he (extChartAt I x₁).symm A (extChartAt I x₁ y)
      (mfderiv I 𝓘(ℝ, E) (extChartAt I x₁) y (e i y)) = A i y := by
  have h1 : range I ∈ 𝓝 (extChartAt I x₁ y) := mem_of_superset (hB.isOpen.mem_nhds hy.2)
    (hB.subset_target.trans (extChartAt_target_subset_range x₁))
  have h2 := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hy.1
  rw [mfderivWithin_of_mem_nhds h1] at h2
  have key : ∀ (p : M) (z : E), p = y → z = e i y → ∑ k, he.coeff k p z • A k p = A i y := by
    rintro p z rfl rfl
    exact Manifold.ofFrame_apply_frame he A i p
  exact key _ _ ((extChartAt I x₁).left_inv hy.1) (DFunLike.congr_fun h2 (e i y))

namespace PathSystem

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M]
  (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)

/-- The paths from `y` to the translates of points by `g` which are segments in a convex part of the
chart at `x₁`. -/
def segment (hB : IsConvexPart I x₁ B) (hy : y ∈ chartPart I x₁ B) (g : G) :
    PathSystem e G y where
  source := (fun x => g • x) ⁻¹' chartPart I x₁ B
  element := g
  point z := (extChartAt I x₁).symm (segmentCoord I x₁ y g z)
  velocity i z := he.coeff i ((extChartAt I x₁).symm (segmentCoord I x₁ y g z))
    (mfderiv 𝓘(ℝ, E) I (extChartAt I x₁).symm (segmentCoord I x₁ y g z)
      (deriv Real.smoothTransition z.1 • (extChartAt I x₁ (g • z.2) - extChartAt I x₁ y)))
  isOpen_source := (isOpen_extChartAt_preimage' _ hB.isOpen).preimage
    (ht.contMDiff_smul g).continuous
  contMDiffOn_point := fun z hz =>
    (((contMDiffOn_extChartAt_symm x₁).mono hB.subset_target).contMDiffAt
      (hB.isOpen.mem_nhds (hB.segmentCoord_mem hy hz.2))).comp z
        (contMDiffAt_segmentCoord ht hz.2.1) |>.contMDiffWithinAt
  contMDiffOn_velocity i := fun z hz => by
    classical
    have h1 := ((contDiffOn_formPullback (he := he) hB.isOpen ((contMDiffOn_extChartAt_symm x₁).mono
      hB.subset_target) (A := fun k _ => if k = i then (1 : ℍ[ℝ]) else 0)
        fun k => contMDiff_const).contDiffAt
          (hB.isOpen.mem_nhds (hB.segmentCoord_mem hy hz.2))).contMDiffAt.comp z
            (contMDiffAt_segmentCoord ht hz.2.1)
    have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E) ∞ (fun z : ℝ × M =>
        deriv Real.smoothTransition z.1 • (extChartAt I x₁ (g • z.2) - extChartAt I x₁ y)) z :=
      (Real.smoothTransition.contDiff.deriv'.contMDiff.comp contMDiff_fst).contMDiffAt.smul
        (((contMDiffAt_extChartAt_smul ht hz.2.1).comp z contMDiffAt_snd).sub contMDiffAt_const)
    exact (realPart.contMDiff.contMDiffAt.comp z (h1.clm_apply h2)).contMDiffWithinAt.congr_of_mem
      (fun z _ => (realPart_formPullback_single he _ i _ _).symm) hz
  hasVelocityAt {x} hx s := by
    have h1 : HasDerivAt (fun r => segmentCoord I x₁ y g (r, x))
        (deriv Real.smoothTransition s • (extChartAt I x₁ (g • x) - extChartAt I x₁ y)) s :=
      (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) s).hasDerivAt.smul_const
        (extChartAt I x₁ (g • x) - extChartAt I x₁ y)).const_add (extChartAt I x₁ y)
    have h2 := (((contMDiffOn_extChartAt_symm (n := ∞) x₁).mono hB.subset_target).contMDiffAt
      (hB.isOpen.mem_nhds (hB.segmentCoord_mem (z := (s, x)) hy hx))).mdifferentiableAt (by simp)
    refine (HasMFDerivAt.comp s h2.hasMFDerivAt h1.hasFDerivAt.hasMFDerivAt).congr_mfderiv
      (ContinuousLinearMap.ext_ring ?_)
    refine (congrArg (mfderiv 𝓘(ℝ, E) I (extChartAt I x₁).symm (segmentCoord I x₁ y g (s, x)))
      (one_smul ℝ _)).trans ((eq_sum_coeff he _).trans (one_smul ℝ _).symm)
  point_zero hx := by
    rw [segmentCoord, Real.smoothTransition.zero, zero_smul, add_zero,
      (extChartAt I x₁).left_inv hy.1]
  point_one {x} hx := by
    rw [segmentCoord, Real.smoothTransition.one, one_smul, add_sub_cancel,
      (extChartAt I x₁).left_inv hx.1]

variable {he ht} {A : ι → M → ℍ[ℝ]} {x : M}

/-- A form along a segment is its pull-back to the chart. -/
theorem along_segment (hB : IsConvexPart I x₁ B) (hy : y ∈ chartPart I x₁ B) (s : ℝ) :
    (segment he ht hB hy g).along A x s =
      formPullback he (extChartAt I x₁).symm A (segmentCoord I x₁ y g (s, x))
        (deriv Real.smoothTransition s • (extChartAt I x₁ (g • x) - extChartAt I x₁ y)) := rfl

/-- The transport along a constant segment. -/
theorem holonomy_segment_self (hB : IsConvexPart I x₁ B) (hy : y ∈ chartPart I x₁ B)
    (hx : g • x = y) : (segment he ht hB hy g).holonomy q A x = (q g)⁻¹ := by
  have h1 : (segment he ht hB hy g).along A x = 0 := funext fun s => by
    rw [along_segment, hx, sub_self, smul_zero, map_zero, Pi.zero_apply]
  rw [holonomy, h1, transport_const_zero, mul_one]
  rfl

/-- **The derivative of the transports along segments** at their beginning. -/
theorem frameDeriv_holonomy_segment (hB : IsConvexPart I x₁ B) (hy : y ∈ chartPart I x₁ B)
    (hA : IsConnection I q A) (i : ι) :
    frameDeriv e i ((segment he ht hB hy 1).holonomy q A) y = -((q 1)⁻¹ * A i y) := by
  set φ := extChartAt I x₁ with hφ
  set α := formPullback he φ.symm A with hα
  let b : E → ℝ → ℍ[ℝ] := fun v s => α (φ y + Real.smoothTransition s • (v - φ y))
    (deriv Real.smoothTransition s • (v - φ y))
  have hαB : ContDiffOn ℝ ∞ α B := contDiffOn_formPullback hB.isOpen
    ((contMDiffOn_extChartAt_symm x₁).mono hB.subset_target) fun i => (hA i).1
  have h1 : ∀ x, (segment he ht hB hy 1).holonomy q A x = (q 1)⁻¹ * transport (b (φ x)) 1 :=
    fun x => by
      have h2 : (segment he ht hB hy 1).along A x = b (φ x) := funext fun s => by
        rw [along_segment, segmentCoord, one_smul]
      rw [holonomy, h2]
      rfl
  have hb : ∀ᶠ v in 𝓝 (φ y), IsImaginaryPath (b v) := by
    filter_upwards [hB.isOpen.mem_nhds hy.2] with v hv
    have hτ := (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
    exact ⟨(hαB.continuousOn.comp_continuous (f := fun s => φ y + Real.smoothTransition s •
      (v - φ y)) (continuous_const.add (Real.smoothTransition.continuous.smul continuous_const))
        fun s => hB.convex.add_smul_sub_mem hy.2 hv ⟨Real.smoothTransition.nonneg _,
          Real.smoothTransition.le_one _⟩).clm_apply (hτ.smul continuous_const),
      fun s => re_formPullback (fun i => (hA i).2.1) _⟩
  have hαy : ContDiffAt ℝ ∞ α (φ y) := hαB.contDiffAt (hB.isOpen.mem_nhds hy.2)
  have hs : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 (fun p : E × ℝ => b p.1 p.2) (φ y, s) :=
    fun s _ => by
      have h2 : ContDiffAt ℝ 1 α (φ y + Real.smoothTransition s • (φ y - φ y)) := by
        rw [sub_self, smul_zero, add_zero]
        exact hαy.of_le (by simp)
      exact (h2.comp (φ y, s) (f := fun p : E × ℝ => φ y + Real.smoothTransition p.2 • (p.1 - φ y))
        (contDiffAt_const.add ((Real.smoothTransition.contDiff.comp contDiff_snd).contDiffAt.smul
          (contDiffAt_fst.sub contDiffAt_const)))).clm_apply
            (((Real.smoothTransition.contDiff (n := 2)).deriv'.comp contDiff_snd).contDiffAt.smul
              (contDiffAt_fst.sub contDiffAt_const))
  have h2 : ∀ w, fderiv ℝ (fun v => transport (b v) 1) (φ y) w = -(α (φ y) w) := fun w => by
    have h3 : b (φ y) = 0 := funext fun s => by simp [b]
    have h4 : ∀ s, fderiv ℝ (fun v => b v s) (φ y) w =
        deriv Real.smoothTransition s • α (φ y) w := fun s => by
      have h5 : DifferentiableAt ℝ (fun v => α (φ y + Real.smoothTransition s • (v - φ y))) (φ y) :=
        DifferentiableAt.comp (φ y) (g := α) (f := fun v => φ y + Real.smoothTransition s •
          (v - φ y)) (by simpa using hαy.differentiableAt (by simp)) (by fun_prop)
      have h6 := h5.hasFDerivAt.clm_apply (((hasFDerivAt_id (φ y)).sub_const (φ y)).const_smul
        (deriv Real.smoothTransition s))
      refine (DFunLike.congr_fun h6.fderiv w).trans ?_
      simp
    rw [fderiv_transport hb hs w, h3, transportDeriv_const_zero]
    simp only [h4]
    rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_deriv_eq_sub (fun s _ =>
      (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) s)
      (((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).intervalIntegrable _ _)]
    simp
  have h3 := (ContinuousLinearMap.mul ℝ ℍ[ℝ] (q 1)⁻¹).hasFDerivAt.comp (φ y)
    ((contDiffAt_transport 1 hb (by simpa using hs)).differentiableAt (by simp)).hasFDerivAt
  have h4 : MDifferentiableAt I 𝓘(ℝ, E) φ y :=
    mdifferentiableAt_extChartAt ((extChartAt_source I x₁) ▸ hy.1)
  have h5 := HasMFDerivAt.comp y h3.hasMFDerivAt h4.hasMFDerivAt
  rw [show (segment he ht hB hy 1).holonomy q A = _ from funext h1]
  refine (DFunLike.congr_fun h5.mfderiv (e i y)).trans ?_
  refine (congrArg ((q 1)⁻¹ * ·) (h2 (mfderiv I 𝓘(ℝ, E) φ y (e i y)))).trans ?_
  rw [hα, formPullback_extChartAt_symm he hB hy, mul_neg]

end PathSystem

end FurtherProofs.PropertyP
