/-
From weighted Fredholm theory to framings on spaces of sections over the cylinder.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.FramingExistence
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.SectionSubmodules
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.WeightFactor
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.FieldPathExists
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.RegularKernel

/-!
# Sections and weighted paths

An operator `d/dt - T + K(t)` on paths of pairs, `T` the extended Hessian of a fixed connection
and `K(t)` a path of order zero, is read in the completion as the weak equation.  Where a space of
sections consists of the paths that are bounded with some of the weights, and weighted solutions
gain the weights of their right hand sides, the operator has kernel and cokernel of finite
dimension on it, so a framing.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.IsZeroOrderPath hA K B`: a path of order zero.
* `FarTopology.InstantonClosed.Cylinder.smoothField`: the fields of a smooth path.

## Main results

* `FarTopology.InstantonClosed.Cylinder.IsZeroOrderPath.exists_weightedSolution`: weighted weak
  solutions are weighted smooth paths.
* `FarTopology.InstantonClosed.Cylinder.IsZeroOrderPath.exists_finite_kernel_cokernel`: kernel and
  cokernel of finite dimension on a space of sections.
* `FarTopology.InstantonClosed.Cylinder.IsZeroOrderPath.exists_isFraming`: framings.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SingularInstanton (Border)
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

/-- A smooth function that is constant before `-1` and after `1` is bounded smooth. -/
theorem isBddSmooth_of_eventually_const {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {p q : ℝ}
    (hm : ∀ t < -1, h t = p) (hp : ∀ t, 1 < t → h t = q) (j : ℕ) : IsBddSmooth j h := by
  have hb : ∀ {g : ℝ → ℝ}, Continuous g → ∀ {p q : ℝ}, (∀ t < -1, g t = p) →
      (∀ t, 1 < t → g t = q) → ∃ C, ∀ t, ‖g t‖ ≤ C := fun {g} hg {p q} hm hp => by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hg.continuousOn
    refine ⟨max C (max ‖p‖ ‖q‖), fun t => ?_⟩
    rcases lt_or_ge t (-1) with ht | ht
    · rw [hm t ht]; exact le_max_of_le_right (le_max_left _ _)
    rcases lt_or_ge 1 t with ht' | ht'
    · rw [hp t ht']; exact le_max_of_le_right (le_max_right _ _)
    · exact (hC t ⟨ht, ht'⟩).trans (le_max_left _ _)
  induction j generalizing h p q with
  | zero => exact ⟨hh.continuous, hb hh.continuous hm hp⟩
  | succ j ih =>
    refine ⟨hb hh.continuous hm hp, deriv h,
      fun t => ((hh.differentiable (by simp)) t).hasDerivAt,
      ih (p := 0) (q := 0) (contDiff_infty_iff_deriv.1 hh).2 (fun t ht => ?_) fun t ht => ?_⟩
    · rw [(Filter.eventuallyEq_of_mem (Iio_mem_nhds ht) hm).deriv_eq, deriv_const]
    · rw [(Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) hp).deriv_eq, deriv_const]

/-- The rate of a weight is bounded smooth. -/
theorem isBddSmooth_deriv_weightExponent (a b : ℝ) (j : ℕ) :
    IsBddSmooth j (deriv (weightExponent a b)) := by
  refine isBddSmooth_of_eventually_const (p := a) (q := b)
    (contDiff_infty_iff_deriv.1 (contDiff_weightExponent a b)).2 (fun t ht => ?_) (fun t ht => ?_) j
  · rw [(weightExponent_eventuallyEq_atBot a b t ht).deriv_eq, deriv_const_mul_field, deriv_id'',
      mul_one]
  · rw [(weightExponent_eventuallyEq_atTop a b t ht).deriv_eq, deriv_const_mul_field, deriv_id'',
      mul_one]

section Weights

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {a b c d : ℝ} {v : ℝ → H}

/-- Weights compare up to the exponential of their differences. -/
theorem weightExponent_sub_le (a b c d t : ℝ) :
    weightExponent a b t - weightExponent c d t ≤ max (max (c - a) (b - d)) 0 * |t| := by
  set s := max (max (c - a) (b - d)) 0
  have hca : c - a ≤ s := (le_max_left _ _).trans (le_max_left _ _)
  have hbd : b - d ≤ s := (le_max_right _ _).trans (le_max_left _ _)
  have hs : 0 ≤ s := le_max_right _ _
  simp only [weightExponent]
  rcases le_total t 0 with ht | ht
  · rw [Real.smoothTransition.zero_of_nonpos ht, abs_of_nonpos ht]
    have h0 := Real.smoothTransition.nonneg (-t)
    have h1 := Real.smoothTransition.le_one (-t)
    nlinarith [mul_nonneg (mul_nonneg hs (neg_nonneg.2 ht)) (sub_nonneg.2 h1),
      mul_nonneg (mul_nonneg (sub_nonneg.2 hca) (neg_nonneg.2 ht)) h0]
  · rw [Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 ht), abs_of_nonneg ht]
    have h0 := Real.smoothTransition.nonneg t
    have h1 := Real.smoothTransition.le_one t
    nlinarith [mul_nonneg (mul_nonneg hs ht) (sub_nonneg.2 h1),
      mul_nonneg (mul_nonneg (sub_nonneg.2 hbd) ht) h0]

/-- A stronger weight on both halves of the times bounds more. -/
theorem weightedBounded_weightExponent_mono (hca : c ≤ a) (hbd : b ≤ d)
    (hv : v ∈ weightedBounded (weightExponent c d)) : v ∈ weightedBounded (weightExponent a b) := by
  obtain ⟨hc, C, hC⟩ := hv
  refine ⟨hc, C, fun t => le_trans ?_ (hC t)⟩
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp, Real.abs_exp]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
  have h := weightExponent_sub_le a b c d t
  rw [max_eq_right (max_le (by linarith) (by linarith)), zero_mul] at h
  linarith

/-- Weights weaker than `(a, b)` by less than the gap give slow paths. -/
theorem mem_slowBounded_weightExponent {μ : ℝ} (hμ : 0 < μ) (hca : c - a < μ) (hbd : b - d < μ)
    (hv : v ∈ weightedBounded (weightExponent c d)) : v ∈ slowBounded (weightExponent a b) μ := by
  obtain ⟨hc, C, hC⟩ := hv
  refine ⟨hc, max (max (c - a) (b - d)) 0, max_lt (max_lt hca hbd) hμ, C, fun t => ?_⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC t)
  have h : Real.exp (weightExponent a b t) • v t = Real.exp (weightExponent a b t -
      weightExponent c d t) • Real.exp (weightExponent c d t) • v t := by
    rw [smul_smul, ← Real.exp_add, sub_add_cancel]
  rw [h, norm_smul, Real.norm_eq_abs, Real.abs_exp, mul_comm C]
  exact mul_le_mul (Real.exp_le_exp.2 (weightExponent_sub_le a b c d t)) (hC t) (norm_nonneg _)
    (Real.exp_nonneg _)

/-- Unique coefficients modulo the weighted range give weighted solutions. -/
theorem exists_complement_solutions {S : Type*} [AddCommGroup S] [Module ℝ S] {i A : S →ₗ[ℝ] H}
    {B : ℝ → H →L[ℝ] H} {φ : ℝ → ℝ} {T₀ : Submodule ℝ (ℝ → H)}
    (h : ∃ (n : ℕ) (z : Fin n → ℝ → H), (∀ j, z j ∈ T₀) ∧
      ∀ f ∈ T₀, ∃! c : Fin n → ℝ, f - ∑ j, c j • z j ∈ weightedRange i A B φ) :
    ∃ (n : ℕ) (z : Fin n → ℝ → H), (∀ j, z j ∈ T₀) ∧
      ∀ f ∈ T₀, ∃ c : Fin n → ℝ, ∃ x ∈ weightedBounded φ, IsWeak i A B (f - ∑ j, c j • z j) x :=
  let ⟨n, z, hz, hc⟩ := h
  ⟨n, z, hz, fun f hf => let ⟨c, hc', _⟩ := hc f hf; ⟨c, hc'⟩⟩

end Weights

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

variable (e) in
/-- The fields of a smooth path of pairs. -/
def smoothField : smoothPaths M →ₗ[ℝ] ℝ → PairFields e where
  toFun u t := ofPair e ((u : PairPath M) t) (isSmoothPair_slice u.2 t)
  map_add' u v := funext fun t => toPair_injective (by simp)
  map_smul' c u := funext fun t => toPair_injective (by simp)

omit [MeasurableSpace M] [BorelSpace M] in
/-- The pairs of the fields. -/
@[simp]
theorem toPair_smoothField (u : smoothPaths M) (t : ℝ) :
    toPair (smoothField e u t) = (u : PairPath M) t :=
  toPair_ofPair _ (isSmoothPair_slice u.2 t)

omit [MeasurableSpace M] [BorelSpace M] in
/-- A path that is bounded with a weight is smooth. -/
theorem mem_smoothPaths_of_exp_smul {a b : ℝ} {u : PairPath M}
    (h : IsBddPairPath e fun t => Real.exp (weightExponent a b t) • u t) : u ∈ smoothPaths M :=
  let ⟨hs, hre, _⟩ := (isBddPairPath_exp_smul_iff a b).1 h
  ⟨hs, hre⟩

omit [MeasurableSpace M] [BorelSpace M] in
/-- The fields of a path bounded with a weight. -/
theorem fieldPath_exp_smul {a b : ℝ} {u : smoothPaths M}
    (h : IsBddPairPath e fun t => Real.exp (weightExponent a b t) • (u : PairPath M) t) (t : ℝ) :
    h.fieldPath t = Real.exp (weightExponent a b t) • smoothField e u t :=
  toPair_injective (by rw [h.toPair_fieldPath, map_smul, toPair_smoothField])

variable [CompactSpace M] [T2Space M] {A : Form M} (hA : IsConnection A)

include hA in
/-- The fields of a weighted path are weighted in the completion. -/
theorem coe_smoothField_mem_weightedBounded {a b : ℝ} {u : smoothPaths M}
    (hu : IsBddPairPath e fun t => Real.exp (weightExponent a b t) • (u : PairPath M) t) :
    (fun t => (smoothField e u t : Completion (PairFields e))) ∈
      weightedBounded (weightExponent a b) := by
  have hb := hu.isBddFieldPath_fieldPath hA 0 0
  obtain ⟨C, hC⟩ := hb.exists_bound
  simp only [SolvableOperator.embed_zero, fieldPath_exp_smul hu, Completion.coe_smul] at hb hC
  refine ⟨?_, C, hC⟩
  refine ((contDiff_weightExponent a b).continuous.neg.rexp.smul hb.continuous).congr fun t => ?_
  simp [smul_smul, ← Real.exp_add]

/-- The path `K` has order zero: its extensions `B` are continuous and bounded and have lifts,
bounded smooth in the time, to every order from the second. -/
structure IsZeroOrderPath (K : ℝ → End ℝ (PairFields e))
    (B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))) : Prop where
  /-- The extensions. -/
  apply_coe : ∀ t (u : PairFields e), B t (u : Completion (PairFields e)) = (K t u : Completion (PairFields e))
  /-- The lifts. -/
  exists_lifts : ∃ Bs : ℕ → ℝ → Completion (PairFields e) →L[ℝ] Completion (PairFields e),
    (∀ n, 2 ≤ n → ∀ j, IsBddSmooth j (Bs n)) ∧
      ∀ n, 2 ≤ n → ∀ t x, ((solvableOperator_extendedHessianEnd hA).inclusion ^ n) (Bs n t x) =
        B t (((solvableOperator_extendedHessianEnd hA).inclusion ^ n) x)

/-- The extended Hessian of a bounded path of fields is one. -/
theorem isBddFieldPath_extendedHessianEnd {p : ℝ → PairFields e}
    (hp : IsBddFieldPath (solvableOperator_extendedHessianEnd hA) p) :
    IsBddFieldPath (solvableOperator_extendedHessianEnd hA)
      fun t => extendedHessianEnd hA (p t) := fun n j => by
  simpa only [SolvableOperator.scaleMap_embed] using (hp (n + 1) j).map
    (SolvableOperator.scaleMap ((solvableOperator_extendedHessianEnd hA).isScaleBounded_self n))

namespace IsZeroOrderPath

variable {K : ℝ → End ℝ (PairFields e)}
  {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))} {a b : ℝ}

/-- A path of order zero keeps bounded paths of fields. -/
theorem isBddFieldPath (hK : IsZeroOrderPath hA K B) {p : ℝ → PairFields e}
    (hp : IsBddFieldPath (solvableOperator_extendedHessianEnd hA) p) :
    IsBddFieldPath (solvableOperator_extendedHessianEnd hA) fun t => K t (p t) := fun n j => by
  obtain ⟨Bs, hBs, hB⟩ := hK.exists_lifts
  set hT := solvableOperator_extendedHessianEnd (e := e) hA
  have hemb : ∀ t, Bs (2 + n) t (hT.embed (2 + n) (p t)) = hT.embed (2 + n) (K t (p t)) :=
    fun t => hT.injective_inclusion_pow (2 + n) (by
      rw [hB _ (by omega), inclusion_pow_embed_self, inclusion_pow_embed_self, hK.apply_coe])
  have h := (((hBs (2 + n) (by omega) j).clmApply (hp (2 + n) j)).map (hT.inclusion ^ 2))
  refine Eq.mp ?_ h
  congr 1
  funext t
  rw [hemb, Nat.add_comm, hT.inclusion_pow_embed]

/-- **The equation of a weighted path.**  The value of the operator is bounded with the same
weight, and the fields of the path solve weakly. -/
theorem exists_value [ConnectedSpace M] (hK : IsZeroOrderPath hA K B) {u : smoothPaths M}
    (hu : IsBddPairPath e fun t => Real.exp (weightExponent a b t) • (u : PairPath M) t) :
    ∃ q : ℝ → PairFields e,
      IsBddFieldPath (solvableOperator_extendedHessianEnd hA)
        (fun t => Real.exp (weightExponent a b t) • q t) ∧
      IsBddPairPath e (fun t => Real.exp (weightExponent a b t) • toPair (q t)) ∧
      (∀ t, toPair (q t) = timeDeriv (u : PairPath M) t +
        toPair (K t (smoothField e u t) - extendedHessianEnd hA (smoothField e u t))) ∧
      IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA)) B
        (fun t => (q t : Completion (PairFields e)))
        (fun t => (smoothField e u t : Completion (PairFields e))) := by
  set hT := solvableOperator_extendedHessianEnd (e := e) hA
  set φ := weightExponent a b with hφ
  have hd : ∀ t, HasDerivAt φ (deriv φ t) t := fun t =>
    ((contDiff_weightExponent a b).differentiable (by simp) t).hasDerivAt
  set p := hu.fieldPath
  set p' := hu.timeDeriv.fieldPath
  have hp := hu.isBddFieldPath_fieldPath hA
  set r : ℝ → PairFields e := fun t =>
    p' t - deriv φ t • p t + (K t (p t) - extendedHessianEnd hA (p t)) with hr
  have hrb : IsBddFieldPath hT r := fun n j => by
    simp only [r, map_add, map_sub, map_smul]
    exact ((hu.timeDeriv.isBddFieldPath_fieldPath hA n j).sub
      ((isBddSmooth_deriv_weightExponent a b j).bilinear (hp n j)
        (ContinuousLinearMap.lsmul ℝ ℝ))).add
      ((hK.isBddFieldPath hA hp n j).sub (isBddFieldPath_extendedHessianEnd hA hp n j))
  set q : ℝ → PairFields e := fun t => Real.exp (-φ t) • r t with hq
  have hexp : ∀ t, Real.exp (φ t) • q t = r t := fun t => by
    simp [q, smul_smul, ← Real.exp_add]
  have hqb : IsBddFieldPath hT fun t => Real.exp (φ t) • q t := by
    rwa [funext hexp]
  refine ⟨q, hqb, by simpa only [← map_smul] using isBddPairPath_toPair hA hqb, fun t => ?_,
    IsWeak.of_expSmul hd fun ψ t => ?_⟩
  · have hu0 : IsSmoothPairPath (u : PairPath M) := u.2.1
    have hp' : toPair (p' t) =
        deriv (fun s => Real.exp (φ s)) t • (u : PairPath M) t +
          Real.exp (φ t) • InstantonFloer.Closed.timeDeriv (u : PairPath M) t := by
      rw [IsBddPairPath.toPair_fieldPath, timeDeriv_smul_time hu0 (contDiff_weightExponent a b).exp]
      rfl
    have hp1 : p t = Real.exp (φ t) • smoothField e u t := fieldPath_exp_smul hu t
    simp only [q, r, map_smul, map_add, map_sub, hp', hp1, toPair_smoothField, (hd t).exp.deriv]
    rw [smul_add, smul_sub, smul_sub, smul_add]
    simp only [smul_smul, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
      one_smul, mul_comm (deriv φ t) (Real.exp (φ t))]
    abel
  · have hp1 : ∀ s, Real.exp (φ s) • (smoothField e u s : Completion (PairFields e)) =
        (p s : Completion (PairFields e)) := fun s => by
      rw [← Completion.coe_smul, ← fieldPath_exp_smul hu s]
    simp only [toCompletion_apply, hp1, ← Completion.coe_smul, hexp]
    refine (((hu.hasDerivAt_fieldPath hA 0 t)).inner ℝ (hasDerivAt_const t _)).congr_deriv ?_
    simp only [SolvableOperator.embed_zero, inner_zero_right, zero_add, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, LinearMap.neg_apply, LinearMap.comp_apply, toCompletion_apply,
      inner_neg_right, hK.apply_coe, r, Completion.coe_add, Completion.coe_sub, Completion.coe_smul,
      inner_add_left, inner_sub_left, real_inner_smul_left, Completion.inner_coe,
      isSymmetric_extendedHessianEnd hA (p t) ψ]
    ring

variable {D : PairPath M → PairPath M}
  (hD : ∀ (u : smoothPaths M) t, D u t = timeDeriv (u : PairPath M) t +
    toPair (K t (smoothField e u t) - extendedHessianEnd hA (smoothField e u t)))

include hD

/-- The operator keeps a weighted space. -/
theorem isBddPairPath_apply [ConnectedSpace M] (hK : IsZeroOrderPath hA K B) {u : smoothPaths M}
    (hu : IsBddPairPath e fun t => Real.exp (weightExponent a b t) • (u : PairPath M) t) :
    IsBddPairPath e fun t => Real.exp (weightExponent a b t) • D u t := by
  obtain ⟨q, -, hq, hval, -⟩ := hK.exists_value hA hu
  simpa only [hD u, hval] using hq

/-- The fields of a weighted path solve weakly for the fields of the value. -/
theorem isWeak_smoothField [ConnectedSpace M] (hK : IsZeroOrderPath hA K B) {u f : smoothPaths M}
    (hu : IsBddPairPath e fun t => Real.exp (weightExponent a b t) • (u : PairPath M) t)
    (hf : D u = f) :
    IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA)) B
      (fun t => (smoothField e f t : Completion (PairFields e)))
      (fun t => (smoothField e u t : Completion (PairFields e))) := by
  obtain ⟨q, -, -, hval, hweak⟩ := hK.exists_value hA hu
  rwa [show smoothField e f = q from funext fun t => toPair_injective (by
    rw [toPair_smoothField, ← hf, hD, hval])]

/-- **Weighted solutions are weighted paths.** -/
theorem exists_weightedSolution [ConnectedSpace M] (hK : IsZeroOrderPath hA K B)
    {f : smoothPaths M}
    (hf : IsBddPairPath e fun t => Real.exp (weightExponent a b t) • (f : PairPath M) t)
    {x : ℝ → Completion (PairFields e)} (hx : x ∈ weightedBounded (weightExponent a b))
    (hw : IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA)) B
      (fun t => (smoothField e f t : Completion (PairFields e))) x) :
    ∃ u : smoothPaths M,
      IsBddPairPath e (fun t => Real.exp (weightExponent a b t) • (u : PairPath M) t) ∧
        D u = f ∧ ∀ t, (smoothField e u t : Completion (PairFields e)) = x t := by
  set hT := solvableOperator_extendedHessianEnd (e := e) hA
  obtain ⟨Bs, hBs, hB⟩ := hK.exists_lifts
  obtain ⟨p, hp, hpx⟩ := exists_isBddFieldPath_of_isWeak_weight hT
    (exists_jetNorm_le_extendedHessian hA) hBs hB
    (φ := weightExponent a b) (d := deriv (weightExponent a b))
    (fun t => ((contDiff_weightExponent a b).differentiable (by simp) t).hasDerivAt)
    (isBddSmooth_deriv_weightExponent a b) (q := smoothField e f)
    (by
      have h := hf.isBddFieldPath_fieldPath hA
      rwa [funext (fieldPath_exp_smul hf)] at h)
    hx.1 hx.2 hw
  have hu : IsBddPairPath e fun t => Real.exp (weightExponent a b t) • toPair (p t) := by
    simpa only [← map_smul] using isBddPairPath_toPair hA hp
  set u : smoothPaths M := ⟨fun t => toPair (p t), mem_smoothPaths_of_exp_smul hu⟩
  have hup : smoothField e u = p := funext fun t => toPair_injective (toPair_smoothField u t)
  have hDu := hK.isBddPairPath_apply hA hD (u := u) hu
  set g : smoothPaths M := ⟨D u, mem_smoothPaths_of_exp_smul hDu⟩
  have hweak := hK.isWeak_smoothField hA hD (u := u) (f := g) hu rfl
  refine ⟨u, hu, ?_, fun t => by rw [hup, hpx]⟩
  rw [hup] at hweak
  simp only [hpx] at hweak
  show (g : PairPath M) = f
  funext t
  rw [← toPair_smoothField (e := e) g, ← toPair_smoothField (e := e) f]
  congr 1
  refine Completion.coe_injective _ (ext_inner_right ℝ fun y => ?_)
  induction y using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih ψ =>
    have h := (hweak ψ t).unique (hw ψ t)
    simp only [toCompletion_apply] at h
    linarith

variable {U₀ : Submodule ℝ (PairPath M)} (hsm : U₀ ≤ smoothPaths M)
  {Φ : U₀ →ₗ[ℝ] ℝ → Completion (PairFields e)}
  (hΦ : ∀ u : U₀, Φ u = fun t =>
    (smoothField e ⟨u, hsm u.2⟩ t : Completion (PairFields e)))
  (hmaps : ∀ u ∈ U₀, D u ∈ U₀) {P : Submodule ℝ (ℝ → Completion (PairFields e))}
  (hP : ∀ u : U₀, Φ u ∈ P)
  {I J : Type*} {lo hi : I → J → ℝ}
  (hU : ∀ u, u ∈ U₀ ↔
    ∃ i, ∀ j, IsBddPairPath e fun t => Real.exp (weightExponent (lo i j) (hi i j) t) • u t)

include hΦ

omit [T2Space M] hD in
/-- The fields determine the path. -/
theorem injective_of_eq_smoothField : Function.Injective Φ := fun u v h =>
  Subtype.ext (funext fun t => by
    rw [hΦ, hΦ] at h
    simpa using congrArg toPair (Completion.coe_injective _ (congrFun h t)))

include hU hP hmaps

/-- The kernel on the space has finite dimension. -/
theorem exists_kernel_le [ConnectedSpace M] [Nonempty J] (hK : IsZeroOrderPath hA K B)
    (hker : ∃ W : Submodule ℝ (ℝ → Completion (PairFields e)), FiniteDimensional ℝ W ∧
      ∀ x ∈ P, IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA)) B 0 x → x ∈ W) :
    ∃ N : Submodule ℝ (PairPath M), FiniteDimensional ℝ N ∧ ∀ u ∈ U₀, D u = 0 → u ∈ N := by
  obtain ⟨W, hW, hmem⟩ := hker
  have hinj : Function.Injective Φ := injective_of_eq_smoothField hsm hΦ
  have : FiniteDimensional ℝ (W.comap Φ) :=
    FiniteDimensional.of_injective ((Φ ∘ₗ (W.comap Φ).subtype).codRestrict W fun u => u.2)
      fun u v h => Subtype.ext (hinj (congrArg Subtype.val h))
  refine ⟨(W.comap Φ).map U₀.subtype, inferInstance,
    fun u hu h0 => ⟨⟨u, hu⟩, hmem _ (hP ⟨u, hu⟩) ?_, rfl⟩⟩
  obtain ⟨i, hi'⟩ := (hU u).1 hu
  have h := hK.isWeak_smoothField hA hD (u := ⟨u, hsm hu⟩) (f := ⟨D u, hsm (hmaps u hu)⟩)
    (hi' (Classical.arbitrary J)) rfl
  rw [← hΦ ⟨u, hu⟩, ← hΦ ⟨D u, hmaps u hu⟩,
    show (⟨D u, hmaps u hu⟩ : U₀) = 0 from Subtype.ext h0, map_zero] at h
  exact h

omit hmaps hP in
/-- A weak solution in `P` which gains the weights of its right hand side from the space is the
path of fields of a solution in the space. -/
theorem exists_eq_of_isWeak [ConnectedSpace M] [Nonempty J] (hK : IsZeroOrderPath hA K B)
    (hdecay : ∀ i f x, (∀ j, f ∈ weightedBounded (weightExponent (lo i j) (hi i j))) →
      x ∈ P → IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA)) B f x →
      ∃ i', ∀ j, x ∈ weightedBounded (weightExponent (lo i' j) (hi i' j)) ∧
        ∃ k, lo i k ≤ lo i' j ∧ hi i' j ≤ hi i k)
    (g : U₀) {x : ℝ → Completion (PairFields e)} (hx : x ∈ P)
    (hw : IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA)) B (Φ g) x) :
    ∃ u : U₀, D u = g ∧ Φ u = x := by
  rw [hΦ g] at hw
  obtain ⟨i, hi'⟩ := (hU g).1 g.2
  obtain ⟨i', hi''⟩ := hdecay i _ x (fun j =>
    coe_smoothField_mem_weightedBounded hA (u := ⟨g, hsm g.2⟩) (hi' j)) hx hw
  have hsol : ∀ j, ∃ u : smoothPaths M,
      IsBddPairPath e (fun t => Real.exp (weightExponent (lo i' j) (hi i' j) t) •
        (u : PairPath M) t) ∧
      D u = (g : PairPath M) ∧
        ∀ t, (smoothField e u t : Completion (PairFields e)) = x t := fun j => by
    obtain ⟨hxj, k, hk1, hk2⟩ := hi'' j
    exact hK.exists_weightedSolution hA hD (f := ⟨g, hsm g.2⟩)
      (isBddPairPath_exp_smul_of_le hk1 hk2 (hi' k)) hxj hw
  obtain ⟨u, -, hDu, hux⟩ := hsol (Classical.arbitrary J)
  have hu : (u : PairPath M) ∈ U₀ := (hU _).2 ⟨i', fun j => by
    obtain ⟨v, hv, -, hvx⟩ := hsol j
    rwa [show (u : PairPath M) = v from funext fun t => by
      rw [← toPair_smoothField (e := e) u, ← toPair_smoothField (e := e) v,
        Completion.coe_injective _ ((hux t).trans (hvx t).symm)]]⟩
  refine ⟨⟨u, hu⟩, hDu, ?_⟩
  rw [hΦ]
  exact funext hux

omit hmaps in
/-- The range on the space has a complement of finite dimension. -/
theorem exists_complement [ConnectedSpace M] [Nonempty J] (hK : IsZeroOrderPath hA K B)
    (hcok : ∀ T₀ : Submodule ℝ (ℝ → Completion (PairFields e)), T₀ ≤ P →
      ∃ (n : ℕ) (z : Fin n → ℝ → Completion (PairFields e)), (∀ j, z j ∈ T₀) ∧
        ∀ f ∈ T₀, ∃ c : Fin n → ℝ, ∃ x ∈ P, IsWeak toCompletion
          (-(toCompletion ∘ₗ extendedHessianEnd hA)) B (f - ∑ j, c j • z j) x)
    (hdecay : ∀ i f x, (∀ j, f ∈ weightedBounded (weightExponent (lo i j) (hi i j))) →
      x ∈ P → IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA)) B f x →
      ∃ i', ∀ j, x ∈ weightedBounded (weightExponent (lo i' j) (hi i' j)) ∧
        ∃ k, lo i k ≤ lo i' j ∧ hi i' j ≤ hi i k) :
    ∃ V : Submodule ℝ (PairPath M), FiniteDimensional ℝ V ∧ V ≤ U₀ ∧
      ∀ f ∈ U₀, ∃ u ∈ U₀, f - D u ∈ V := by
  obtain ⟨n, z, hz, hsolve⟩ := hcok (LinearMap.range Φ) (by rintro _ ⟨u, rfl⟩; exact hP u)
  choose w hw using hz
  refine ⟨Submodule.span ℝ (range fun k => (w k : PairPath M)),
    FiniteDimensional.span_of_finite ℝ (finite_range _),
    Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact (w k).2), fun f hf => ?_⟩
  obtain ⟨c, x, hxb, hxw⟩ := hsolve (Φ ⟨f, hf⟩) (LinearMap.mem_range_self Φ ⟨f, hf⟩)
  set g : U₀ := ⟨f, hf⟩ - ∑ k, c k • w k with hg
  rw [show Φ ⟨f, hf⟩ - ∑ k, c k • z k = Φ g by simp [g, map_sum, hw]] at hxw
  obtain ⟨u, hDu, -⟩ := exists_eq_of_isWeak hA hD hsm hΦ hU hK hdecay g hxb hxw
  refine ⟨u, u.2, ?_⟩
  rw [hDu, hg, Submodule.coe_sub, sub_sub_cancel, Submodule.coe_sum]
  exact Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

omit hΦ hP hmaps in
/-- **Finite kernel and cokernel.**  Let `U₀` be the paths that are for some `i` bounded with all
the weights `(lo i j, hi i j)` and let `P` be a space of weak paths which holds them, on which the
kernel has finite dimension and the range finite codimension and whose solutions gain the weights
of their right hand sides.  Then the operator keeps `U₀` and has finite dimensional kernel and
cokernel on it. -/
theorem exists_finite_kernel_cokernel [ConnectedSpace M] [Nonempty J]
    (hK : IsZeroOrderPath hA K B)
    (hPU : ∀ i x, (∀ j, x ∈ weightedBounded (weightExponent (lo i j) (hi i j))) → x ∈ P)
    (hker : ∃ W : Submodule ℝ (ℝ → Completion (PairFields e)), FiniteDimensional ℝ W ∧
      ∀ x ∈ P, IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA)) B 0 x → x ∈ W)
    (hcok : ∀ T₀ : Submodule ℝ (ℝ → Completion (PairFields e)), T₀ ≤ P →
      ∃ (n : ℕ) (z : Fin n → ℝ → Completion (PairFields e)), (∀ j, z j ∈ T₀) ∧
        ∀ f ∈ T₀, ∃ c : Fin n → ℝ, ∃ x ∈ P, IsWeak toCompletion
          (-(toCompletion ∘ₗ extendedHessianEnd hA)) B (f - ∑ j, c j • z j) x)
    (hdecay : ∀ i f x, (∀ j, f ∈ weightedBounded (weightExponent (lo i j) (hi i j))) →
      x ∈ P → IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA)) B f x →
      ∃ i', ∀ j, x ∈ weightedBounded (weightExponent (lo i' j) (hi i' j)) ∧
        ∃ k, lo i k ≤ lo i' j ∧ hi i' j ≤ hi i k) :
    (∀ u ∈ U₀, D u ∈ U₀) ∧
      (∃ N : Submodule ℝ (PairPath M), FiniteDimensional ℝ N ∧ ∀ u ∈ U₀, D u = 0 → u ∈ N) ∧
      ∃ V : Submodule ℝ (PairPath M), FiniteDimensional ℝ V ∧ V ≤ U₀ ∧
        ∀ f ∈ U₀, ∃ u ∈ U₀, f - D u ∈ V := by
  have hsm : U₀ ≤ smoothPaths M := fun u hu => by
    obtain ⟨i, hi'⟩ := (hU u).1 hu
    exact mem_smoothPaths_of_exp_smul (hi' (Classical.arbitrary J))
  let Φ : U₀ →ₗ[ℝ] ℝ → Completion (PairFields e) :=
    (toCompletion : PairFields e →ₗ[ℝ] _).compLeft ℝ ∘ₗ smoothField e ∘ₗ Submodule.inclusion hsm
  have hΦ : ∀ u : U₀, Φ u = fun t =>
      (smoothField e ⟨u, hsm u.2⟩ t : Completion (PairFields e)) := fun u => rfl
  have hP : ∀ u : U₀, Φ u ∈ P := fun u => by
    obtain ⟨i, hi'⟩ := (hU u).1 u.2
    exact hPU i _ fun j => coe_smoothField_mem_weightedBounded hA (hi' j)
  have hmaps : ∀ u ∈ U₀, D u ∈ U₀ := fun u hu => by
    obtain ⟨i, hi'⟩ := (hU u).1 hu
    exact (hU _).2 ⟨i, fun j => hK.isBddPairPath_apply hA hD (u := ⟨u, hsm hu⟩) (hi' j)⟩
  exact ⟨hmaps, exists_kernel_le hA hD hsm hΦ hmaps hP hU hK hker,
    exists_complement hA hD hsm hΦ hP hU hK hcok hdecay⟩

omit hsm hΦ hP hmaps in
/-- **Framings.**  A space `U₀` of the paths that are for some `i` bounded with all the weights
`(lo i j, hi i j)`, one of them at least as strong as `(a, b)`, has a framing of the operator, if
the weighted kernel for `(a, b)` has finite dimension and the range finite codimension, and a
solution bounded with `(a, b)` gains the weights of its right hand side. -/
theorem exists_isFraming [ConnectedSpace M] [Nonempty J] (hK : IsZeroOrderPath hA K B)
    (hlin : IsLinearMap ℝ fun u : U₀ => D u)
    (hne : ∀ i, ∃ j, lo i j ≤ a ∧ b ≤ hi i j)
    (hker : FiniteDimensional ℝ (weightedKernel toCompletion
      (-(toCompletion ∘ₗ extendedHessianEnd hA)) B (weightExponent a b)))
    (hcok : ∀ T₀ : Submodule ℝ (ℝ → Completion (PairFields e)),
      T₀ ≤ weightedBounded (weightExponent a b) →
      ∃ (n : ℕ) (z : Fin n → ℝ → Completion (PairFields e)), (∀ j, z j ∈ T₀) ∧
        ∀ f ∈ T₀, ∃! c : Fin n → ℝ, f - ∑ j, c j • z j ∈ weightedRange toCompletion
          (-(toCompletion ∘ₗ extendedHessianEnd hA)) B (weightExponent a b))
    (hdecay : ∀ i f x, (∀ j, f ∈ weightedBounded (weightExponent (lo i j) (hi i j))) →
      x ∈ weightedBounded (weightExponent a b) →
      IsWeak toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA)) B f x →
      ∃ i', ∀ j, x ∈ weightedBounded (weightExponent (lo i' j) (hi i' j)) ∧
        ∃ k, lo i k ≤ lo i' j ∧ hi i' j ≤ hi i k)
    {Q₀ : Set (PairPath M → ℝ)} (hQ : ∀ q ∈ Q₀, IsLinearMap ℝ fun u : U₀ => q u)
    (hsep : ∀ u ∈ U₀, (∀ q ∈ Q₀, q u = 0) → u = 0) :
    ∃ β : Border (PairPath M) (PairPath M), β.IsFraming D U₀ U₀ Q₀ := by
  obtain ⟨hmaps, hk, hc⟩ := hK.exists_finite_kernel_cokernel hA hD hU
    (P := weightedBounded (weightExponent a b))
    (fun i x hx => let ⟨j, h1, h2⟩ := hne i; weightedBounded_weightExponent_mono h1 h2 (hx j))
    ⟨weightedKernel toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA)) B (weightExponent a b),
      hker, fun x hx h => ⟨hx, h⟩⟩
    (fun T₀ hT₀ => exists_complement_solutions (hcok T₀ hT₀))
    hdecay
  exact Cylinder.exists_isFraming hlin hmaps hk hc hQ hsep

end IsZeroOrderPath

end FarTopology.InstantonClosed.Cylinder

end
