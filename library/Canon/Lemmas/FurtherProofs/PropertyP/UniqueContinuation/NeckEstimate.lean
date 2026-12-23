/-
A weighted estimate for operators of Dirac type on necks of framed manifolds.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.UniqueContinuation.Interior
import Canon.Lemmas.FurtherProofs.PropertyP.UniqueContinuation.NeckTime
import Canon.Lemmas.SeibergWitten.Generic.FieldsOfMaps

/-!
# The weighted estimate on a neck

On a neck with time `t` an operator of Dirac type `∑ i, γ i (e i u)` becomes, after multiplication
by the adjoint of its symbol at `dt`, the sum `T + S` of the derivative along the gradient of `t`
and an operator on the slices, which commutes with `T` and is symmetric up to order zero.  So
weights which are functions of `t` give a lower bound on it with no condition on the size of the
support.

## Main definitions

* `FurtherProofs.PropertyP.crossSymbol γ j i`: the skew part of `(γ j)† γ i`.
* `FurtherProofs.PropertyP.alongSlices e γ t x`: the operator on the slices, on derivatives.
* `FurtherProofs.PropertyP.crossPotential he γ t`: the part of order zero of its adjoint.

## Main results

* `FurtherProofs.PropertyP.IsNeckTime.integral_deriv_mul_le`: the estimate.
-/

open Set MeasureTheory Filter Topology Manifold
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherProofs.PropertyP

variable {ι : Type*}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {γ : ι → V →L[ℝ] W}

/-- The skew part of the product of an adjoint and a map of the symbol. -/
def crossSymbol (γ : ι → V →L[ℝ] W) (j i : ι) : V →L[ℝ] V :=
  (2⁻¹ : ℝ) • (ContinuousLinearMap.adjoint (γ j) ∘L γ i - ContinuousLinearMap.adjoint (γ i) ∘L γ j)

/-- It is skew. -/
theorem inner_crossSymbol (γ : ι → V →L[ℝ] W) (j i : ι) (p q : V) :
    ⟪crossSymbol γ j i p, q⟫ = -⟪p, crossSymbol γ j i q⟫ := by
  simp only [crossSymbol, _root_.smul_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply,
    real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  ring

/-- The product of an adjoint and a map of the symbol. -/
theorem IsDiracSymbol.adjoint_apply [DecidableEq ι] (hγ : IsDiracSymbol γ) (j i : ι) (p : V) :
    ContinuousLinearMap.adjoint (γ j) (γ i p) =
      (if i = j then (1 : ℝ) else 0) • p + crossSymbol γ j i p := by
  have h := hγ.adjoint_apply_add j i p
  simp only [crossSymbol, _root_.smul_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply]
  rw [eq_sub_of_add_eq' h]
  simp only [eq_comm (a := j)]
  split_ifs <;> module

variable [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : ι → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ} {t : M → ℝ} {N : Set M}

/-- The operator on the slices of the neck, with the derivatives `w` of a function. -/
def alongSlices (e : ι → (x : M) → TangentSpace I x) (γ : ι → V →L[ℝ] W) (t : M → ℝ) (x : M)
    (w : ι → V) : V :=
  ∑ i, ∑ j, frameDeriv e j t x • crossSymbol γ j i (w i)

omit [IsManifold I ∞ M] in
/-- **The splitting of the operator** by the adjoint of its symbol at `dt`. -/
theorem IsDiracSymbol.adjoint_sum_apply [DecidableEq ι] (hγ : IsDiracSymbol γ) (x : M)
    (w : ι → V) :
    ContinuousLinearMap.adjoint (∑ j, frameDeriv e j t x • γ j) (∑ i, γ i (w i)) =
      ∑ i, frameDeriv e i t x • w i + alongSlices e γ t x w := by
  have h1 : ContinuousLinearMap.adjoint (∑ j, frameDeriv e j t x • γ j) =
      ∑ j, frameDeriv e j t x • ContinuousLinearMap.adjoint (γ j) := by
    simp [map_sum]
  rw [h1, map_sum, alongSlices, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply, hγ.adjoint_apply, smul_add,
    Finset.sum_add_distrib, ite_smul, one_smul, zero_smul, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- The symbol at `dt` is an isometry on the neck. -/
theorem IsNeckTime.norm_sum_smul [DecidableEq ι] (h : IsNeckTime he t N) (hγ : IsDiracSymbol γ)
    {x : M} (hx : x ∈ N) (v : V) : ‖∑ j, frameDeriv e j t x • γ j v‖ = ‖v‖ := by
  have h1 := hγ.norm_sum_smul_sq (fun j => frameDeriv e j t x) v
  rw [h.sum_sq x hx, one_mul] at h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1

/-- The operator on the slices takes smooth functions to smooth functions. -/
theorem contMDiff_alongSlices (he : IsLocalFrameOn I E ∞ e univ) (γ : ι → V →L[ℝ] W)
    (ht : ContMDiff I 𝓘(ℝ) ∞ t) {v : M → V} (hv : ContMDiff I 𝓘(ℝ, V) ∞ v) :
    ContMDiff I 𝓘(ℝ, V) ∞ fun x => alongSlices e γ t x fun i => frameDeriv e i v x :=
  ContMDiff.sum fun i _ => ContMDiff.sum fun j _ =>
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he j) ht).smul
      ((crossSymbol γ j i).contMDiff.comp
        (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hv))

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M]

/-- **The operator on the slices is invariant under translation.** -/
theorem IsNeckTime.timeDeriv_alongSlices (h : IsNeckTime he t N) (γ : ι → V →L[ℝ] W) {v : M → V}
    (hv : ContMDiff I 𝓘(ℝ, V) ∞ v) {x : M} (hx : x ∈ N) :
    timeDeriv e t (fun y => alongSlices e γ t y fun i => frameDeriv e i v y) x =
      alongSlices e γ t x fun i => frameDeriv e i (timeDeriv e t v) x := by
  have hei := contMDiff_totalSpace_of_isLocalFrameOn he
  have hn := fun j => (contMDiff_frameDeriv (hei j) h.contMDiff).mdifferentiableAt (x := x)
    (by simp)
  have hd := fun i => (contMDiff_frameDeriv (hei i) hv).mdifferentiableAt (x := x) (by simp)
  have hA : ∀ i j, ContMDiff I 𝓘(ℝ, V) ∞ fun y => crossSymbol γ j i (frameDeriv e i v y) :=
    fun i j => (crossSymbol γ j i).contMDiff.comp (contMDiff_frameDeriv (hei i) hv)
  have hs : ∀ i j, ContMDiff I 𝓘(ℝ, V) ∞
      fun y => frameDeriv e j t y • crossSymbol γ j i (frameDeriv e i v y) :=
    fun i j => (contMDiff_frameDeriv (hei j) h.contMDiff).smul (hA i j)
  refine (timeDeriv_finsetSum _ fun i _ => (ContMDiff.sum fun j _ =>
    hs i j).mdifferentiableAt (by simp)).trans (Finset.sum_congr rfl fun i _ => ?_)
  refine (timeDeriv_finsetSum _ fun j _ => (hs i j).mdifferentiableAt (by simp)).trans
    (Finset.sum_congr rfl fun j _ => ?_)
  refine (timeDeriv_bilin (ContinuousLinearMap.lsmul ℝ ℝ) (hn j)
    ((hA i j).mdifferentiableAt (by simp))).trans ?_
  rw [h.timeDeriv_frameDeriv_self hx, timeDeriv_clm_apply _ (hd i),
    h.timeDeriv_frameDeriv hv hx, map_zero, _root_.zero_apply, zero_add]
  rfl

/-- The part of order zero in the adjoint of the operator on the slices. -/
def crossPotential (he : IsLocalFrameOn I E ∞ e univ) (γ : ι → V →L[ℝ] W) (t : M → ℝ) (x : M) :
    V →L[ℝ] V :=
  ∑ i, ∑ j, (frameDeriv e i (frameDeriv e j t) x + frameDivergence he i x * frameDeriv e j t x) •
    crossSymbol γ j i

omit [BoundarylessManifold I M] in
/-- It is continuous. -/
theorem continuous_crossPotential (he : IsLocalFrameOn I E ∞ e univ) (γ : ι → V →L[ℝ] W)
    (ht : ContMDiff I 𝓘(ℝ) ∞ t) : Continuous (crossPotential he γ t) := by
  have hei := contMDiff_totalSpace_of_isLocalFrameOn he
  have hn := fun j => contMDiff_frameDeriv (hei j) ht
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((contMDiff_frameDeriv (hei i) (hn j)).continuous.add
      ((contMDiff_frameDivergence he i).continuous.mul (hn j).continuous)).smul continuous_const

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M]

/-- **The operator on the slices is symmetric up to order zero.** -/
theorem integral_inner_alongSlices (he : IsLocalFrameOn I E ∞ e univ) (γ : ι → V →L[ℝ] W)
    (ht : ContMDiff I 𝓘(ℝ) ∞ t) {u v : M → V} (hu : ContMDiff I 𝓘(ℝ, V) ∞ u)
    (hv : ContMDiff I 𝓘(ℝ, V) ∞ v) (huc : HasCompactSupport u) :
    ∫ x, ⟪v x, alongSlices e γ t x fun i => frameDeriv e i u x⟫ ∂frameVolume e =
      ∫ x, ⟪alongSlices e γ t x (fun i => frameDeriv e i v x) + crossPotential he γ t x (v x),
        u x⟫ ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hei := contMDiff_totalSpace_of_isLocalFrameOn he
  have hn := fun j => contMDiff_frameDeriv (hei j) ht
  have hw : ∀ i j, ContMDiff I 𝓘(ℝ, V) ∞ fun y => frameDeriv e j t y • crossSymbol γ j i (v y) :=
    fun i j => (hn j).smul ((crossSymbol γ j i).contMDiff.comp hv)
  have h1 : ∀ i j, ∫ x, ⟪frameDeriv e i u x, frameDeriv e j t x • crossSymbol γ j i (v x)⟫
      ∂frameVolume e = -∫ x, ⟪u x, frameDeriv e i (fun y => frameDeriv e j t y •
        crossSymbol γ j i (v y)) x + frameDivergence he i x • frameDeriv e j t x •
          crossSymbol γ j i (v x)⟫ ∂frameVolume e := fun i j =>
    FrameDiracType.integral_inner_frameDeriv he i hu (hw i j) huc
  have e1 : ∀ x, ⟪v x, alongSlices e γ t x fun i => frameDeriv e i u x⟫ =
      -∑ i, ∑ j, ⟪frameDeriv e i u x, frameDeriv e j t x • crossSymbol γ j i (v x)⟫ := fun x => by
    simp only [alongSlices, inner_sum, ← Finset.sum_neg_distrib, real_inner_smul_right]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_comm, inner_crossSymbol, mul_neg]
  have e2 : ∀ x, ⟪alongSlices e γ t x (fun i => frameDeriv e i v x) +
        crossPotential he γ t x (v x), u x⟫ =
      ∑ i, ∑ j, ⟪u x, frameDeriv e i (fun y => frameDeriv e j t y • crossSymbol γ j i (v y)) x +
        frameDivergence he i x • frameDeriv e j t x • crossSymbol γ j i (v x)⟫ := fun x => by
    rw [real_inner_comm]
    simp only [alongSlices, crossPotential, _root_.sum_apply, _root_.smul_apply,
      ← Finset.sum_add_distrib, inner_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg _ ?_
    rw [frameDeriv_fun_smul e i (f := fun y => crossSymbol γ j i (v y))
      ((hn j).mdifferentiableAt (by simp))
      (((crossSymbol γ j i).contMDiff.comp hv).mdifferentiableAt (by simp)),
      frameDeriv_clm_apply e i (crossSymbol γ j i) (hv.mdifferentiableAt (by simp))]
    module
  have i1 : ∀ i j, Integrable (fun x => ⟪frameDeriv e i u x,
      frameDeriv e j t x • crossSymbol γ j i (v x)⟫) (frameVolume e) := fun i j =>
    ((contMDiff_frameDeriv (hei i) hu).continuous.inner
      (hw i j).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.intro huc fun x hx => by
          rw [frameDeriv_eq_zero_of_notMem_tsupport e i hx, inner_zero_left])
  have i2 : ∀ i j, Integrable (fun x => ⟪u x, frameDeriv e i (fun y => frameDeriv e j t y •
      crossSymbol γ j i (v y)) x + frameDivergence he i x • frameDeriv e j t x •
        crossSymbol γ j i (v x)⟫) (frameVolume e) := fun i j =>
    (hu.continuous.inner ((contMDiff_frameDeriv (hei i) (hw i j)).continuous.add
      ((continuous_frameDivergence he i).smul (hw i j).continuous))).integrable_of_hasCompactSupport
        (HasCompactSupport.intro huc fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport hx, inner_zero_left])
  simp only [e1, e2]
  rw [integral_neg, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i1 i j,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i2 i j,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => i1 i j, integral_finsetSum _ fun j _ => i2 i j,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [h1 i j, neg_neg]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M] [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- The operator bounds its split form, with a multiple of the time added. -/
theorem IsNeckTime.norm_split_le [DecidableEq ι] (h : IsNeckTime he t N) (hγ : IsDiracSymbol γ)
    {x : M} (hx : x ∈ N) (w : ι → V) (c : ℝ) (v : V) :
    ‖∑ i, frameDeriv e i t x • w i + alongSlices e γ t x w - c • v‖ ≤
      ‖∑ i, γ i (w i) - c • ∑ j, frameDeriv e j t x • γ j v‖ := by
  set K : V →L[ℝ] W := ∑ j, frameDeriv e j t x • γ j with hK
  have hKv : ∀ v, K v = ∑ j, frameDeriv e j t x • γ j v := fun v => by simp [hK]
  have hn : ∀ v, ‖K v‖ = ‖v‖ := fun v => by rw [hKv, h.norm_sum_smul hγ hx]
  set L : V →ₗᵢ[ℝ] W := ⟨K.toLinearMap, hn⟩
  have h1 : ContinuousLinearMap.adjoint K (K v) = v := ext_inner_right ℝ fun u => by
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact L.inner_map_map v u
  have h2 : ‖ContinuousLinearMap.adjoint K‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact K.opNorm_le_bound zero_le_one fun v => by rw [hn, one_mul]
  have h3 := (ContinuousLinearMap.adjoint K).le_of_opNorm_le h2 (∑ i, γ i (w i) - c • K v)
  rwa [map_sub, map_smul, h1, hγ.adjoint_sum_apply, one_mul, hKv] at h3

/-- **The estimate with a multiplier.**  For a function `v` with compact support in the neck and a
function `p` of the time, the operator with `p` added bounds the derivative of `p`. -/
theorem IsNeckTime.integral_deriv_mul_le [DecidableEq ι] (h : IsNeckTime he t N)
    (hγ : IsDiracSymbol γ) {v : M → V} (hv : ContMDiff I 𝓘(ℝ, V) ∞ v) (hvc : HasCompactSupport v)
    (hvN : tsupport v ⊆ N) {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) :
    ∫ x, deriv p (t x) * ‖v x‖ ^ 2 ∂frameVolume e ≤
      ∫ x, ‖∑ i, γ i (frameDeriv e i v x) - p (t x) • ∑ j, frameDeriv e j t x • γ j (v x)‖ ^ 2
        ∂frameVolume e + 4⁻¹ * ∫ x, ‖crossPotential he γ t x (v x)‖ ^ 2 ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hei := contMDiff_totalSpace_of_isLocalFrameOn he
  set T : M → V := timeDeriv e t v
  set S : M → V := fun x => alongSlices e γ t x fun i => frameDeriv e i v x
  have hT : ContMDiff I 𝓘(ℝ, V) ∞ T := contMDiff_timeDeriv he h.contMDiff hv
  have hS : ContMDiff I 𝓘(ℝ, V) ∞ S := contMDiff_alongSlices he γ h.contMDiff hv
  have hT0 : ∀ x ∉ tsupport v, T x = 0 := fun x hx => timeDeriv_eq_zero hx
  have hTc : HasCompactSupport T := HasCompactSupport.intro hvc hT0
  have hpt : ContMDiff I 𝓘(ℝ) ∞ fun x => p (t x) := hp.contMDiff.comp h.contMDiff
  set B : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ
  have hB : ∀ q r, B q r = ⟪q, r⟫ := fun q r => rfl
  have hint : ∀ {f : M → ℝ}, Continuous f → (∀ x ∉ tsupport v, f x = 0) →
      Integrable f (frameVolume e) := fun hf hf0 =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.intro hvc hf0)
  have hZ : Continuous fun x => crossPotential he γ t x (v x) :=
    (continuous_crossPotential he γ h.contMDiff).clm_apply hv.continuous
  -- the multiplier
  have h1 : ∫ x, (deriv p (t x) * ‖v x‖ ^ 2 + 2 * (p (t x) * ⟪T x, v x⟫)) ∂frameVolume e = 0 := by
    have hg : ContMDiff I 𝓘(ℝ) ∞ fun x => p (t x) * ⟪v x, v x⟫ :=
      hpt.mul (contMDiff_bilin B hv hv)
    have hg0 : ∀ x ∉ tsupport v, p (t x) * ⟪v x, v x⟫ = 0 := fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, inner_zero_left, mul_zero]
    have hgs : tsupport (fun x => p (t x) * ⟪v x, v x⟫) ⊆ tsupport v :=
      closure_minimal (fun x hx => by_contra fun hx' => hx (hg0 x hx')) (isClosed_tsupport v)
    rw [← h.integral_timeDeriv hg (HasCompactSupport.intro hvc hg0) (hgs.trans hvN)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ tsupport v
    · refine Eq.symm ((timeDeriv_bilin (ContinuousLinearMap.mul ℝ ℝ)
        (hpt.mdifferentiableAt (x := x) (by simp))
        ((contMDiff_bilin B hv hv).mdifferentiableAt (by simp))).trans ?_)
      rw [h.timeDeriv_comp (hp.differentiable (by simp)) (hvN hx), timeDeriv_bilin B
        (hv.mdifferentiableAt (by simp)) (hv.mdifferentiableAt (by simp))]
      simp only [ContinuousLinearMap.mul_apply', hB, real_inner_self_eq_norm_sq]
      rw [real_inner_comm (timeDeriv e t v x) (v x)]
      ring
    · simp only [timeDeriv_eq_zero fun h' => hx (hgs h'), image_eq_zero_of_notMem_tsupport hx]
      simp
  -- the operator on the slices
  have h2 : ∫ x, (2 * ⟪T x, S x⟫ + ⟪crossPotential he γ t x (v x), T x⟫) ∂frameVolume e = 0 := by
    have hg0 : ∀ x ∉ tsupport v, ⟪v x, S x⟫ = 0 := fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, inner_zero_left]
    have hgs : tsupport (fun x => B (v x) (S x)) ⊆ tsupport v :=
      closure_minimal (fun x hx => by_contra fun hx' => hx (hg0 x hx')) (isClosed_tsupport v)
    have h3 := h.integral_timeDeriv (contMDiff_bilin B hv hS) (HasCompactSupport.intro hvc hg0)
      (hgs.trans hvN)
    have h4 := integral_inner_alongSlices he γ h.contMDiff hT hv hTc
    have e1 : ∀ x, timeDeriv e t (fun x => B (v x) (S x)) x =
        ⟪T x, S x⟫ + ⟪v x, alongSlices e γ t x fun i => frameDeriv e i T x⟫ := fun x => by
      by_cases hx : x ∈ tsupport v
      · rw [timeDeriv_bilin B (hv.mdifferentiableAt (by simp)) (hS.mdifferentiableAt (by simp)),
          h.timeDeriv_alongSlices γ hv (hvN hx)]
        rfl
      · rw [timeDeriv_eq_zero fun h' => hx (hgs h'), hT0 x hx, image_eq_zero_of_notMem_tsupport hx,
          inner_zero_left, inner_zero_left, add_zero]
    simp only [e1] at h3
    have i1 : Integrable (fun x => ⟪T x, S x⟫) (frameVolume e) :=
      hint (hT.continuous.inner hS.continuous) fun x hx => by rw [hT0 x hx, inner_zero_left]
    have i2 : Integrable (fun x => ⟪S x + crossPotential he γ t x (v x), T x⟫) (frameVolume e) :=
      hint ((hS.continuous.add hZ).inner hT.continuous) fun x hx => by
        rw [hT0 x hx, inner_zero_right]
    have i3 : Integrable (fun x => ⟪v x, alongSlices e γ t x fun i => frameDeriv e i T x⟫)
        (frameVolume e) :=
      hint (hv.continuous.inner (contMDiff_alongSlices he γ h.contMDiff hT).continuous)
        fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, inner_zero_left]
    rw [integral_add i1 i3, h4] at h3
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) ((integral_add i1 i2).trans h3)
    simp only [inner_add_left]
    rw [real_inner_comm (T x) (S x)]
    ring
  -- the pointwise inequality
  set F : M → ℝ := fun x =>
    ‖∑ i, γ i (frameDeriv e i v x) - p (t x) • ∑ j, frameDeriv e j t x • γ j (v x)‖ ^ 2
  have hle : ∀ x, deriv p (t x) * ‖v x‖ ^ 2 ≤
      (deriv p (t x) * ‖v x‖ ^ 2 + 2 * (p (t x) * ⟪T x, v x⟫)) -
        (2 * ⟪T x, S x⟫ + ⟪crossPotential he γ t x (v x), T x⟫) +
        (F x + 4⁻¹ * ‖crossPotential he γ t x (v x)‖ ^ 2) := fun x => by
    by_cases hx : x ∈ tsupport v
    · have h3 := pow_le_pow_left₀ (norm_nonneg _)
        (h.norm_split_le hγ (hvN hx) (fun i => frameDeriv e i v x) (p (t x)) (v x)) 2
      have h4 : ‖T x + (S x - p (t x) • v x)‖ ^ 2 ≤ F x := by
        rw [← add_sub_assoc]
        exact h3
      rw [norm_add_sq_real, inner_sub_right, real_inner_smul_right] at h4
      have h5 := real_inner_le_norm (crossPotential he γ t x (v x)) (T x)
      have h6 := sq_nonneg (‖crossPotential he γ t x (v x)‖ / 2 - ‖T x‖)
      have h7 := sq_nonneg ‖S x - p (t x) • v x‖
      linarith
    · have h3 : v x = 0 := image_eq_zero_of_notMem_tsupport hx
      have h4 : 0 ≤ F x := sq_nonneg _
      simp only [h3, hT0 x hx, norm_zero, map_zero, inner_zero_left]
      linarith
  have hv0 : ∀ x ∉ tsupport v, v x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hd0 : ∀ i, ∀ x ∉ tsupport v, frameDeriv e i v x = 0 := fun i x hx =>
    frameDeriv_eq_zero_of_notMem_tsupport e i hx
  have hp' : Continuous fun x => deriv p (t x) :=
    (hp.continuous_deriv (by simp)).comp h.contMDiff.continuous
  have j1 : Integrable (fun x => deriv p (t x) * ‖v x‖ ^ 2) (frameVolume e) :=
    hint (hp'.mul (hv.continuous.norm.pow 2)) fun x hx => by simp [hv0 x hx]
  have j2 : Integrable (fun x => 2 * (p (t x) * ⟪T x, v x⟫)) (frameVolume e) :=
    hint (continuous_const.mul (hpt.continuous.mul (hT.continuous.inner hv.continuous)))
      fun x hx => by simp [hv0 x hx]
  have j3 : Integrable (fun x => 2 * ⟪T x, S x⟫ + ⟪crossPotential he γ t x (v x), T x⟫)
      (frameVolume e) :=
    hint ((continuous_const.mul (hT.continuous.inner hS.continuous)).add (hZ.inner hT.continuous))
      fun x hx => by simp [hT0 x hx]
  have j4 : Integrable F (frameVolume e) :=
    hint (((continuous_finsetSum _ fun i _ => (γ i).continuous.comp
      (contMDiff_frameDeriv (hei i) hv).continuous).sub (hpt.continuous.smul
        (continuous_finsetSum _ fun j _ =>
          (contMDiff_frameDeriv (hei j) h.contMDiff).continuous.smul
            ((γ j).continuous.comp hv.continuous)))).norm.pow 2)
      fun x hx => by simp [F, hv0 x hx, hd0 _ x hx]
  have j5 : Integrable (fun x => 4⁻¹ * ‖crossPotential he γ t x (v x)‖ ^ 2) (frameVolume e) :=
    hint (continuous_const.mul (hZ.norm.pow 2)) fun x hx => by simp [hv0 x hx]
  have j6 : Integrable (fun x => (deriv p (t x) * ‖v x‖ ^ 2 + 2 * (p (t x) * ⟪T x, v x⟫)) -
      (2 * ⟪T x, S x⟫ + ⟪crossPotential he γ t x (v x), T x⟫)) (frameVolume e) :=
    (j1.add j2).sub j3
  have h3 := integral_mono j1 (j6.add (j4.add j5)) hle
  have h4 : ∫ x, ((deriv p (t x) * ‖v x‖ ^ 2 + 2 * (p (t x) * ⟪T x, v x⟫)) -
        (2 * ⟪T x, S x⟫ + ⟪crossPotential he γ t x (v x), T x⟫) +
        (F x + 4⁻¹ * ‖crossPotential he γ t x (v x)‖ ^ 2)) ∂frameVolume e =
      ∫ x, F x ∂frameVolume e + 4⁻¹ * ∫ x, ‖crossPotential he γ t x (v x)‖ ^ 2 ∂frameVolume e := by
    rw [integral_add j6 (j4.fun_add j5), integral_sub (j1.fun_add j2) j3,
      h1, h2, integral_add j4 j5, integral_const_mul, sub_zero, zero_add]
  exact h3.trans_eq h4

end FurtherProofs.PropertyP
