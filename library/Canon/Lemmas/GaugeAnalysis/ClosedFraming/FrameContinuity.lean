/-
The extended Hessians of a smooth path of frames, read on one space, form a path of symmetric
operators that is continuous relative to each of its values.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.FrameTransport
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.FrameVariation
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.RegularKernel
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.SymmetricWindow
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.HomotopyInverse

/-!
# Continuity of the moving Hessian

The isometries between the fields of three frames compose.  The operators of a path of frames are
continuous relative to each of their values, so near every time the path has a window with a Green
operator.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.movingHessian e F`: the path of operators of the equation.

## Main results

* `FarTopology.InstantonClosed.Cylinder.eventually_norm_movingHessian_sub_le`: the bound.
* `FarTopology.InstantonClosed.Cylinder.exists_window_movingHessian`: the windows.
-/

open Set Module MeasureTheory Filter Topology UniformSpace InstantonFloer.Closed
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The root is that of the ratio of the volumes. -/
theorem rootDensity_eq_sqrt (e f : OrientedFrame o) (x : M) :
    rootDensity e f x = √|(e.transition f x).det|⁻¹ := by
  rw [rootDensity, frameScale, inv_inv]
  rfl

/-- The roots of three frames multiply. -/
theorem rootDensity_mul (e g f : OrientedFrame o) (x : M) :
    rootDensity e g x * rootDensity g f x = rootDensity e f x := by
  have h : e.transition f x = g.transition f x * e.transition g x :=
    Matrix.ext fun a b => by rw [Matrix.mul_apply, transition_apply_eq_sum g e f x a b]
  simp only [rootDensity_eq_sqrt, h, Matrix.det_mul, abs_mul, mul_inv]
  rw [Real.sqrt_mul (by positivity)]
  ring

/-- The root of a frame in itself is one. -/
theorem rootDensity_self (e : OrientedFrame o) (x : M) : rootDensity e e x = 1 :=
  mul_left_cancel₀ (rootDensity_pos e e x).ne' (by rw [rootDensity_mul, mul_one])

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M]

/-- The isometries of three frames compose. -/
theorem frameFields_frameFields (e g f : OrientedFrame o) (u : PairFields f) :
    frameFields e g (frameFields g f u) = frameFields e f u :=
  FrameFields.ext' <| funext fun x => by simp [smul_smul, rootDensity_mul]

/-- The isometry of a frame with itself is the identity. -/
theorem frameFields_self (e : OrientedFrame o) (u : PairFields e) : frameFields e e u = u :=
  FrameFields.ext' <| funext fun x => by simp [rootDensity_self]

/-- The operator read through a third frame. -/
theorem frameHessian_frameFields (e g f : OrientedFrame o) (v : PairFields g) :
    frameHessian e f (frameFields e g v) = frameFields e g (frameHessian g f v) := by
  obtain ⟨u, rfl⟩ := (frameFields g f).surjective v
  rw [frameFields_frameFields]
  simp only [frameHessian_apply, LinearIsometryEquiv.symm_apply_apply, frameFields_frameFields]

/-- The operator of the base frame is the extended Hessian. -/
theorem frameHessian_self (e : OrientedFrame o) :
    frameHessian e e = extendedHessianEnd isConnection_trivial :=
  LinearMap.ext fun v => by
    obtain ⟨u, rfl⟩ := (frameFields e e).surjective v
    rw [frameHessian_apply, LinearIsometryEquiv.symm_apply_apply, frameFields_self,
      frameFields_self]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- The roots of a family of frames are smooth in the parameter and the point. -/
theorem contMDiff_rootDensity_family {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {e : OrientedFrame o} (F : P → OrientedFrame o)
    (hF : ∀ a b, ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun q : P × M => e.transition (F q.1) q.2 a b) :
    ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) 𝓘(ℝ) ∞ fun q : P × M => rootDensity e (F q.1) q.2 := by
  have hd : ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun q : P × M => (e.transition (F q.1) q.2).det := by
    simp only [Matrix.det_fin_three]
    exact ((((((hF 0 0).mul (hF 1 1)).mul (hF 2 2)).sub (((hF 0 0).mul (hF 1 2)).mul (hF 2 1))).sub
      (((hF 0 1).mul (hF 1 0)).mul (hF 2 2))).add (((hF 0 1).mul (hF 1 2)).mul (hF 2 0))).add
        (((hF 0 2).mul (hF 1 0)).mul (hF 2 1)) |>.sub (((hF 0 2).mul (hF 1 1)).mul (hF 2 0))
  intro p
  have h0 := det_transition_pos e (F p.1) p.2
  refine ((Real.contDiffAt_sqrt (inv_ne_zero h0.ne')).comp_contMDiffAt
    (f := fun q : P × M => ((e.transition (F q.1) q.2).det)⁻¹)
    ((hd p).inv₀ h0.ne')).congr_of_eventuallyEq (.of_forall fun q => ?_)
  simp only [Function.comp_apply]
  rw [rootDensity_eq_sqrt, abs_of_pos (det_transition_pos e (F q.1) q.2)]

variable {e : OrientedFrame o} (F : ℝ → OrientedFrame o)
  (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)

include hF in
omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- The roots along the path are smooth in time and point. -/
theorem isSmoothFamily_rootDensity : IsSmoothFamily fun t => rootDensity e (F t) :=
  contMDiff_rootDensity_family F hF

variable [T2Space M]

variable (e) in
/-- **The moving Hessian**: the operators of the equation along a path of frames, with values in
the completion of the fields of `e`. -/
def movingHessian (t : ℝ) : PairFields e →ₗ[ℝ] Completion (PairFields e) :=
  -(toCompletion ∘ₗ frameHessian e (F t))

/-- The moving Hessian is symmetric. -/
theorem inner_movingHessian (t : ℝ) (φ ψ : PairFields e) :
    ⟪movingHessian e F t φ, toCompletion ψ⟫ = ⟪toCompletion φ, movingHessian e F t ψ⟫ := by
  simp only [movingHessian, LinearMap.neg_apply, LinearMap.comp_apply, toCompletion_apply,
    inner_neg_left, inner_neg_right, Completion.inner_coe, inner_frameHessian]

include hF in
/-- The moving Hessian is relatively continuous. -/
theorem eventually_norm_movingHessian_sub_le (s ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 s, ∀ φ : PairFields e, ‖movingHessian e F t φ - movingHessian e F s φ‖ ≤
      ε * (‖movingHessian e F s φ‖ + ‖toCompletion φ‖) := by
  filter_upwards [eventually_norm_frameHessian_sub_le F hF s hε] with t ht φ
  simp only [movingHessian, LinearMap.neg_apply, LinearMap.comp_apply, neg_sub_neg, norm_neg,
    toCompletion_apply, ← Completion.coe_sub, Completion.norm_coe]
  rw [norm_sub_rev]
  exact ht φ

/-- The moving Hessian has an eigenbasis at every time. -/
theorem exists_eigenBasis_movingHessian (t : ℝ) :
    ∃ (κ : Type) (b : HilbertBasis κ ℝ (Completion (PairFields e))) (ev : κ → PairFields e)
      (lam : κ → ℝ), (∀ k, toCompletion (ev k) = b k) ∧
        (∀ k, movingHessian e F t (ev k) = lam k • b k) ∧
        ∀ N, ∃ S : Finset κ, ∀ k ∉ S, N ≤ |lam k| := by
  obtain ⟨κ, b, ev, lam, hb, heig, hfin⟩ := exists_eigenBasis_frameHessian e (F t)
  exact ⟨κ, b, ev, fun k => -lam k, hb, fun k => by
    simp [movingHessian, heig, hb, neg_smul],
    fun N => by simpa using hfin N⟩

include hF in
/-- **Windows of the moving Hessian.**  Near every time the path agrees with one which has a Green
operator. -/
theorem exists_window_movingHessian (t₀ : ℝ) :
    ∃ η > 0, ∃ (A' : ℝ → PairFields e →ₗ[ℝ] Completion (PairFields e))
      (B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (G : (ℝ →ᵇ Completion (PairFields e)) →L[ℝ] (ℝ →ᵇ Completion (PairFields e))),
      IsPathOperator toCompletion A' B' G ∧
        ∀ t, |t - t₀| < η → movingHessian e F t = A' t := by
  obtain ⟨κ, b, ev, lam, hb, heig, hfin⟩ := exists_eigenBasis_movingHessian F t₀
  exact exists_window_pathOperator (inner_movingHessian F)
    (eventually_norm_movingHessian_sub_le F hF) hb heig hfin

end FarTopology.InstantonClosed.Cylinder
