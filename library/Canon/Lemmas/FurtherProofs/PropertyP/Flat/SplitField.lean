/-
Fields of a frame which split off from an operator of Dirac type.
-/
import Canon.Lemmas.Manifold.Divergence.Frame
import Canon.Lemmas.Manifold.FrameCommutator
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.Bianchi
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.FormalAdjoint

/-!
# Fields which split off from an operator of Dirac type

Let `D u = ∑ i, γ i (e i u) + B u` be an operator of Dirac type on a framed manifold, and let the
field `e p` commute with all fields of the frame and with `B`.  If the rest of the operator is
symmetric after multiplication by the adjoint of `γ p`, the square of the norm of `D u` is the sum
of those of `e p u` and of the rest.  So the derivative along `e p` is bounded by the operator.

## Main definitions

* `FurtherProofs.PropertyP.IsSplitField he γ B p`: the condition.

## Main results

* `FurtherProofs.PropertyP.IsSplitField.norm_jetDeriv_le`: the estimate.
* `FurtherProofs.PropertyP.IsSplitField.adjoint`: the field splits off from the formal adjoint.
-/

open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace
open Set Manifold MeasureTheory
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {γ : ι → V →L[ℝ] W} {B : M → V →L[ℝ] W} {p : ι}

/-- The field `p` of the frame commutes with the other fields and with the part `B` of order zero
of an operator with the symbol `γ`, and the rest of the operator is symmetric after multiplication
by the adjoint of `γ p`. -/
structure IsSplitField (he : IsLocalFrameOn I E ∞ e univ) (γ : ι → V →L[ℝ] W) (B : M → V →L[ℝ] W)
    (p : ι) : Prop where
  structureFunction_eq_zero (i j : ι) (x : M) : structureFunction he p i j x = 0
  contMDiff : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ B
  frameDeriv_eq_zero (x : M) : frameDeriv e p B x = 0
  inner_sub_inner (x : M) (u v : V) : ⟪γ p u, B x v⟫ - ⟪γ p v, B x u⟫ =
    ∑ i, frameDivergence he i x * ⟪γ p u, γ i v⟫

/-- The adjoint as a bounded linear map. -/
private def adjointL : (V →L[ℝ] W) →L[ℝ] W →L[ℝ] V :=
  AddMonoidHom.toRealLinearMap
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := V) (F := W)).toLinearEquiv.toAddMonoidHom
    ContinuousLinearMap.adjoint.continuous

/-- The rest of the operator, without the derivative along the field `p`. -/
def restOperator (e : ι → (x : M) → TangentSpace I x) (γ : ι → V →L[ℝ] W) (B : M → V →L[ℝ] W)
    (p : ι) (u : M → V) (x : M) : W :=
  ∑ i ∈ Finset.univ.erase p, γ i (frameDeriv e i u x) + B x (u x)

omit [DecidableEq ι] in
/-- The structure functions are constant along a field which commutes with all fields. -/
theorem frameDeriv_structureFunction_eq_zero {he : IsLocalFrameOn I E ∞ e univ}
    (h : ∀ i j x, structureFunction he p i j x = 0) (i j k : ι) (x : M) :
    frameDeriv e p (structureFunction he i j k) x = 0 := by
  have h0 : ∀ i j x, structureFunction he i p j x = 0 := fun i j x => by
    rw [structureFunction_neg, h, neg_zero]
  have h1 := sum_structureFunction_mul he p i j k x
  rw [show structureFunction he j p k = fun _ => 0 from funext (h0 j k),
    show structureFunction he p i k = fun _ => 0 from funext (h i k), frameDeriv_fun_const,
    frameDeriv_fun_const] at h1
  simpa [h, h0] using h1

namespace IsSplitField

variable {he : IsLocalFrameOn I E ∞ e univ} (h : IsSplitField he γ B p) {u v w : M → V}
include h

omit [FiniteDimensional ℝ E] [DecidableEq ι] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The divergence of the field vanishes. -/
theorem frameDivergence_eq_zero (x : M) : frameDivergence he p x = 0 :=
  Finset.sum_eq_zero fun j _ => by
    rw [structureFunction, VectorField.mlieBracket_swap_apply, map_neg]
    exact neg_eq_zero.2 (h.structureFunction_eq_zero j j x)

omit [DecidableEq ι] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The divergences are constant along the field. -/
theorem frameDeriv_frameDivergence (i : ι) (x : M) :
    frameDeriv e p (frameDivergence he i) x = 0 := by
  refine (frameDeriv_finsetSum e p _ fun j _ =>
    (contMDiff_structureFunction he j i j x).mdifferentiableAt (by simp)).trans ?_
  exact Finset.sum_eq_zero fun j _ =>
    frameDeriv_structureFunction_eq_zero h.structureFunction_eq_zero j i j x

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem contMDiff_restOperator (hu : ContMDiff I 𝓘(ℝ, V) ∞ u) :
    ContMDiff I 𝓘(ℝ, W) ∞ (restOperator e γ B p u) :=
  (ContMDiff.sum fun i _ => (γ i).contMDiff.comp
    (contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn i)) hu)).add
      (contMDiff_bilin (.id ℝ (V →L[ℝ] W)) h.contMDiff hu)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The rest of the operator is symmetric up to divergences. -/
theorem inner_restOperator_sub (hγ : IsDiracSymbol γ) (hu : ContMDiff I 𝓘(ℝ, V) ∞ u)
    (hv : ContMDiff I 𝓘(ℝ, V) ∞ v) (x : M) :
    ⟪γ p (u x), restOperator e γ B p v x⟫ - ⟪γ p (v x), restOperator e γ B p u x⟫ =
      ∑ i ∈ Finset.univ.erase p, (frameDeriv e i (fun y => ⟪γ p (u y), γ i (v y)⟫) x +
        frameDivergence he i x • ⟪γ p (u x), γ i (v x)⟫) := by
  have hd : ∀ i, frameDeriv e i (fun y => ⟪γ p (u y), γ i (v y)⟫) x =
      ⟪γ p (frameDeriv e i u x), γ i (v x)⟫ + ⟪γ p (u x), γ i (frameDeriv e i v x)⟫ := fun i =>
    frameDeriv_fun_bilin e i ((innerSL ℝ : W →L[ℝ] W →L[ℝ] ℝ).bilinearComp (γ p) (γ i))
      ((hu x).mdifferentiableAt (by simp)) ((hv x).mdifferentiableAt (by simp))
  have hB := h.inner_sub_inner x (u x) (v x)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), h.frameDivergence_eq_zero, zero_mul,
    zero_add] at hB
  simp only [restOperator, inner_add_right, inner_sum, hd, Finset.sum_add_distrib, smul_eq_mul,
    ← hB]
  have h1 : ∀ i ∈ Finset.univ.erase p, ⟪γ p (v x), γ i (frameDeriv e i u x)⟫ =
      -⟪γ p (frameDeriv e i u x), γ i (v x)⟫ := fun i hi => by
    have h2 := hγ.inner_add_inner p i (v x) (frameDeriv e i u x)
    rw [if_neg (Finset.ne_of_mem_erase hi).symm] at h2
    rw [eq_neg_of_add_eq_zero_left h2, real_inner_comm]
  rw [Finset.sum_congr rfl h1, Finset.sum_neg_distrib]
  ring

omit h [FiniteDimensional ℝ E] [IsManifold I ∞ M] [Fintype ι] [DecidableEq ι] in
private theorem contMDiff_adjoint (hB : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ B) :
    ContMDiff I 𝓘(ℝ, W →L[ℝ] V) ∞ fun x => ContinuousLinearMap.adjoint (B x) :=
  (adjointL (V := V) (W := W)).contDiff.comp_contMDiff hB

omit h [FiniteDimensional ℝ E] [IsManifold I ∞ M] [Fintype ι] [DecidableEq ι] in
private theorem frameDeriv_adjoint (hB : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ B) (x : M) :
    frameDeriv e p (fun x => ContinuousLinearMap.adjoint (B x)) x =
      ContinuousLinearMap.adjoint (frameDeriv e p B x) :=
  frameDeriv_clm_apply e p (adjointL (V := V) (W := W)) ((hB x).mdifferentiableAt (by simp))

omit [DecidableEq ι] in
private theorem frameDeriv_divergence (x : M) :
    frameDeriv e p (fun x => ∑ i, frameDivergence he i x • ContinuousLinearMap.adjoint (γ i)) x =
      0 := by
  have hd : ∀ i, MDifferentiableAt I 𝓘(ℝ) (frameDivergence he i) x := fun i =>
    (ContMDiff.sum fun j _ => contMDiff_structureFunction he j i j).mdifferentiableAt (by simp)
  refine (frameDeriv_finsetSum e p _ fun i _ => (hd i).smul mdifferentiableAt_const).trans ?_
  refine Finset.sum_eq_zero fun i _ => ?_
  refine (frameDeriv_fun_smul e p (hd i) (mdifferentiableAt_const
    (c := ContinuousLinearMap.adjoint (γ i)))).trans ?_
  rw [h.frameDeriv_frameDivergence, frameDeriv_fun_const, smul_zero, zero_smul, add_zero]

/-- **The field splits off from the formal adjoint.** -/
theorem adjoint (hγ : IsDiracSymbol γ) :
    IsSplitField he (fun i => -ContinuousLinearMap.adjoint (γ i))
      (fun x => ContinuousLinearMap.adjoint (B x) -
        ∑ i, frameDivergence he i x • ContinuousLinearMap.adjoint (γ i)) p := by
  have h1 := contMDiff_adjoint h.contMDiff
  have h2 : ContMDiff I 𝓘(ℝ, W →L[ℝ] V) ∞ fun x =>
      ∑ i, frameDivergence he i x • ContinuousLinearMap.adjoint (γ i) := ContMDiff.sum fun i _ =>
    (ContMDiff.sum fun j _ => contMDiff_structureFunction he j i j).smul contMDiff_const
  refine ⟨h.structureFunction_eq_zero, h1.sub h2, fun x => ?_, fun x u v => ?_⟩
  · have h3 := (((h1 x).mdifferentiableAt (by simp)).hasMFDerivAt.sub
      ((h2 x).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    refine (congrArg (fun L : TangentSpace I x →L[ℝ] (W →L[ℝ] V) => L (e p x)) h3).trans ?_
    show frameDeriv e p (fun x => ContinuousLinearMap.adjoint (B x)) x - frameDeriv e p
      (fun x => ∑ i, frameDivergence he i x • ContinuousLinearMap.adjoint (γ i)) x = 0
    rw [frameDeriv_adjoint h.contMDiff, h.frameDeriv_eq_zero, h.frameDeriv_divergence, map_zero,
      sub_zero]
  · obtain ⟨u, rfl⟩ := hγ.surjective p u
    obtain ⟨v, rfl⟩ := hγ.surjective p v
    have h3 : ⟪B x v, γ p u⟫ - ⟪B x u, γ p v⟫ =
        ∑ i, frameDivergence he i x * ⟪γ i v, γ p u⟫ := by
      rw [real_inner_comm (γ p u) (B x v), real_inner_comm (γ p v) (B x u), h.inner_sub_inner]
      exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]
    simp only [_root_.neg_apply, hγ.adjoint_apply_apply, _root_.sub_apply, inner_neg_left,
      inner_neg_right, inner_sub_right, ContinuousLinearMap.adjoint_inner_right, FunLike.coe_sum,
      Finset.sum_apply, _root_.smul_apply, inner_sum, real_inner_smul_right, map_neg,
      Finset.sum_neg_distrib, neg_neg]
    linarith

variable [BoundarylessManifold I M]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The rest of the operator commutes with the derivative along the field. -/
theorem frameDeriv_restOperator (hu : ContMDiff I 𝓘(ℝ, V) ∞ u) (x : M) :
    frameDeriv e p (restOperator e γ B p u) x = restOperator e γ B p (frameDeriv e p u) x := by
  have hd : ∀ i, ContMDiff I 𝓘(ℝ, V) ∞ (frameDeriv e i u) := fun i =>
    contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn i)) hu
  have hc : ∀ i, frameDeriv e p (frameDeriv e i u) x = frameDeriv e i (frameDeriv e p u) x :=
    fun i => by
      rw [← sub_eq_zero, frameDeriv_frameDeriv_sub he p i hu x]
      exact Finset.sum_eq_zero fun k _ => by rw [h.structureFunction_eq_zero, zero_smul]
  have h1 : frameDeriv e p (fun y => B y (u y)) x = B x (frameDeriv e p u x) := by
    refine (frameDeriv_fun_bilin e p (.id ℝ (V →L[ℝ] W)) ((h.contMDiff x).mdifferentiableAt
      (by simp)) ((hu x).mdifferentiableAt (by simp))).trans ?_
    rw [h.frameDeriv_eq_zero]
    simp
  have h2 : ∀ i, MDifferentiableAt I 𝓘(ℝ, W) (fun y => γ i (frameDeriv e i u y)) x := fun i =>
    (((γ i).contMDiff.comp (hd i)) x).mdifferentiableAt (by simp)
  unfold restOperator
  rw [frameDeriv_fun_add e p, h1, frameDeriv_finsetSum e p _ fun i _ => h2 i]
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [frameDeriv_clm_apply e p (γ i) ((hd i x).mdifferentiableAt (by simp)), hc]
  · exact ((ContMDiff.sum fun i _ => (γ i).contMDiff.comp (hd i)) x).mdifferentiableAt (by simp)
  · exact (contMDiff_bilin (.id ℝ (V →L[ℝ] W)) h.contMDiff hu x).mdifferentiableAt (by simp)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] h
  [BoundarylessManifold I M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [SigmaCompactSpace M] in
theorem hasCompactSupport_restOperator (hu : HasCompactSupport u) :
    HasCompactSupport (restOperator e γ B p u) :=
  hu.mono' fun x hx => by
    by_contra hxn
    refine hx ?_
    simp [restOperator, frameDeriv_eq_zero_of_notMem_tsupport e _ hxn,
      image_eq_zero_of_notMem_tsupport hxn]

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ V]
  [FiniteDimensional ℝ W] in
theorem integrable_inner_restOperator (hu : ContMDiff I 𝓘(ℝ, V) ∞ u) (huc : HasCompactSupport u)
    (hv : ContMDiff I 𝓘(ℝ, V) ∞ v) :
    Integrable (fun x => ⟪γ p (u x), restOperator e γ B p v x⟫) (frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  exact (((γ p).continuous.comp hu.continuous).inner
    (h.contMDiff_restOperator hv).continuous).integrable_of_hasCompactSupport
      (huc.mono' fun x hx => by
        by_contra hxn
        exact hx (by simp [image_eq_zero_of_notMem_tsupport hxn]))

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- **The rest of the operator is symmetric.** -/
theorem integral_inner_restOperator (hγ : IsDiracSymbol γ) (hu : ContMDiff I 𝓘(ℝ, V) ∞ u)
    (huc : HasCompactSupport u) (hv : ContMDiff I 𝓘(ℝ, V) ∞ v) (hvc : HasCompactSupport v) :
    ∫ x, ⟪γ p (u x), restOperator e γ B p v x⟫ ∂frameVolume e =
      ∫ x, ⟪γ p (v x), restOperator e γ B p u x⟫ ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hs : ∀ i, ContMDiff I 𝓘(ℝ) ∞ fun x => ⟪γ p (u x), γ i (v x)⟫ := fun i =>
    contMDiff_bilin ((innerSL ℝ : W →L[ℝ] W →L[ℝ] ℝ).bilinearComp (γ p) (γ i)) hu hv
  have hsc : ∀ i, HasCompactSupport fun x => ⟪γ p (u x), γ i (v x)⟫ := fun i =>
    huc.mono' fun x hx => by
      by_contra hxn
      exact hx (by simp [image_eq_zero_of_notMem_tsupport hxn])
  rw [← sub_eq_zero, ← integral_sub (h.integrable_inner_restOperator hu huc hv)
    (h.integrable_inner_restOperator hv hvc hu)]
  simp only [h.inner_restOperator_sub hγ hu hv]
  rw [integral_finsetSum]
  · exact Finset.sum_eq_zero fun i _ => integral_frameDeriv_add_frameDivergence_smul he i
      ((hs i).of_le (by simp)) (hsc i)
  · intro i _
    have hd : ContMDiff I 𝓘(ℝ) ∞ (frameDeriv e i fun x => ⟪γ p (u x), γ i (v x)⟫) :=
      contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn i)) (hs i)
    exact (hd.continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_frameDeriv e i (hsc i))).add
        (((continuous_frameDivergence he i).smul (hs i).continuous).integrable_of_hasCompactSupport
          ((hsc i).smul_left))

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The derivative along the field and the rest of the operator are orthogonal. -/
theorem integral_inner_eq_zero (hγ : IsDiracSymbol γ) (hw : ContMDiff I 𝓘(ℝ, V) ∞ w)
    (hwc : HasCompactSupport w) :
    ∫ x, ⟪γ p (frameDeriv e p w x), restOperator e γ B p w x⟫ ∂frameVolume e = 0 := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hp : ContMDiff I 𝓘(ℝ, V) ∞ (frameDeriv e p w) :=
    contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn p)) hw
  have hpc := hasCompactSupport_frameDeriv e p hwc
  have h1 := integral_frameDeriv_add_frameDivergence_smul he p
    (h := fun x => ⟪γ p (w x), restOperator e γ B p w x⟫)
    ((contMDiff_bilin ((innerSL ℝ : W →L[ℝ] W →L[ℝ] ℝ).comp (γ p)) hw
      (h.contMDiff_restOperator hw)).of_le (by simp)) (hwc.mono' fun x hx => by
        by_contra hxn
        exact hx (by simp [image_eq_zero_of_notMem_tsupport hxn]))
  have h2 : ∀ x, frameDeriv e p (fun x => ⟪γ p (w x), restOperator e γ B p w x⟫) x =
      ⟪γ p (frameDeriv e p w x), restOperator e γ B p w x⟫ +
        ⟪γ p (w x), restOperator e γ B p (frameDeriv e p w) x⟫ := fun x => by
    rw [← h.frameDeriv_restOperator hw]
    exact frameDeriv_fun_bilin e p ((innerSL ℝ : W →L[ℝ] W →L[ℝ] ℝ).comp (γ p))
      ((hw x).mdifferentiableAt (by simp))
      ((h.contMDiff_restOperator hw x).mdifferentiableAt (by simp))
  simp only [h.frameDivergence_eq_zero, zero_smul, add_zero, h2] at h1
  rw [integral_add (h.integrable_inner_restOperator hp hpc hw)
    (h.integrable_inner_restOperator hw hwc hp),
    h.integral_inner_restOperator hγ hw hwc hp hpc] at h1
  linarith

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- **The derivative along the field is bounded by the operator.** -/
theorem integral_norm_sq_le (hγ : IsDiracSymbol γ) (hw : ContMDiff I 𝓘(ℝ, V) ∞ w)
    (hwc : HasCompactSupport w) : ∫ x, ‖frameDeriv e p w x‖ ^ 2 ∂frameVolume e ≤
      ∫ x, ‖∑ i, γ i (frameDeriv e i w x) + B x (w x)‖ ^ 2 ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hp : ContMDiff I 𝓘(ℝ, V) ∞ (frameDeriv e p w) :=
    contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn p)) hw
  have hpc := hasCompactSupport_frameDeriv e p hwc
  have hr := (h.contMDiff_restOperator hw).continuous
  have hrc : HasCompactSupport (restOperator e γ B p w) := hasCompactSupport_restOperator hwc
  have hs : ∀ x, ‖∑ i, γ i (frameDeriv e i w x) + B x (w x)‖ ^ 2 = ‖frameDeriv e p w x‖ ^ 2 +
      (2 * ⟪γ p (frameDeriv e p w x), restOperator e γ B p w x⟫ +
        ‖restOperator e γ B p w x‖ ^ 2) := fun x => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p), add_assoc, ← add_assoc (_ ^ 2),
      ← hγ.norm_map p (frameDeriv e p w x)]
    exact norm_add_sq_real (γ p (frameDeriv e p w x)) (restOperator e γ B p w x)
  have i1 : Integrable (fun x => ‖frameDeriv e p w x‖ ^ 2) (frameVolume e) :=
    (hp.continuous.memLp_of_hasCompactSupport hpc).norm.integrable_sq
  have i2 : Integrable (fun x => ‖restOperator e γ B p w x‖ ^ 2) (frameVolume e) :=
    (hr.memLp_of_hasCompactSupport hrc).norm.integrable_sq
  have i3 := (h.integrable_inner_restOperator hp hpc hw).const_mul 2
  have i4 : Integrable (fun x => 2 * ⟪γ p (frameDeriv e p w x), restOperator e γ B p w x⟫ +
      ‖restOperator e γ B p w x‖ ^ 2) (frameVolume e) := i3.add i2
  simp only [hs]
  rw [integral_add i1 i4, integral_add i3 i2, integral_const_mul,
    h.integral_inner_eq_zero hγ hw hwc, mul_zero, zero_add]
  exact le_add_of_nonneg_right (integral_nonneg fun x => sq_nonneg _)

omit [FiniteDimensional ℝ W] in
/-- **The derivative of a jet along the field is bounded by the operator.** -/
theorem norm_jetDeriv_le {τ : M → ℝ} (hτ : IsExhaustion e τ) (hγ : IsDiracSymbol γ)
    (hB : MemLp B ∞ (frameVolume e)) (J : ↥(frameSobolevJets V he)) :
    ‖jetDeriv he V p J‖ ≤ ‖diracOperator he γ (fieldMulL (frameVolume e) B hB) J‖ := by
  refine hτ.induction_on_smooth (isClosed_le (jetDeriv he V p).continuous.norm
    (diracOperator he γ (fieldMulL (frameVolume e) B hB)).continuous.norm)
    (fun J w hw hwc hJ => ?_) J
  have h1 : jetDeriv he V p J =ᵐ[frameVolume e] frameDeriv e p w := by
    filter_upwards [coeFn_jetDeriv (he := he) p J, hJ] with x hx hx'
    rw [hx, hx']
  have h2 : diracOperator he γ (fieldMulL (frameVolume e) B hB) J =ᵐ[frameVolume e]
      fun x => ∑ i, γ i (frameDeriv e i w x) + B x (w x) := by
    rw [diracOperator_eq_add]
    filter_upwards [coeFn_diracOperator_zero (γ := γ) J, hJ, coeFn_jetValue he J,
      coeFn_fieldMulL hB (jetValue he V J), Lp.coeFn_add (diracOperator he γ 0 J)
        (fieldMulL (frameVolume e) B hB (jetValue he V J))] with x a1 a2 a3 a4 a5
    rw [a5, Pi.add_apply, a1, a4, a3, a2]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_eq_integral h1, norm_sq_eq_integral h2]
  exact h.integral_norm_sq_le hγ hw hwc

end IsSplitField

end FurtherProofs.PropertyP
