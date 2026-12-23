/-
Operators of Dirac type on closed manifolds whose curvature has a sign.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.CurvatureBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Fredholm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Parallel

/-!
# The index on closed manifolds of non-negative curvature

On a closed manifold the index of an operator of Dirac type does not depend on the part of order
zero.  If the curvature terms in the formulas of Weitzenböck for the operator and for its adjoint
are not negative, the two kernels consist of the parallel sections.  So the index is the difference
of the numbers of parallel sections.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricBundle.parallelSections`: the parallel sections.
* `FurtherProofs.InstantonKnot.MetricBundle.IsNonneg`: the curvature term is not negative.

## Main results

* `FurtherProofs.InstantonKnot.IsParallelSymbol.norm_jetGradient_le`: the inequality of Bochner.
* `FurtherProofs.InstantonKnot.IsParallelSymbol.index_eq_of_isNonneg`: the index.
-/

open scoped Manifold ContDiff ENNReal RealInnerProductSpace
open Set Manifold MeasureTheory Module
open ContinuousLinearMap (IsFredholm)
open FurtherProofs.PropertyP (IsDiracSymbol IsExhaustion norm_sq_eq_integral)
open FurtherProofs.InstantonKnot.MetricBundle

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {x : M} {k : T.Index}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {γ : Fin n → V →L[ℝ] W} {F : MetricBundle T V} {F' : MetricBundle T W}

namespace MetricBundle

variable (F) in
/-- The parallel sections of a metric bundle. -/
def parallelSections : Submodule ℝ (M → V) where
  carrier := {w | F.IsSmooth w ∧ F.gradient w = 0}
  add_mem' := fun {w v} hw hv => ⟨hw.1.add hv.1, funext fun x =>
    (gradient_add (hw.1.isDiffAt x) (hv.1.isDiffAt x)).trans (by simp [hw.2, hv.2])⟩
  zero_mem' := ⟨isSmooth_zero, funext fun _ =>
    gradient_eq_zero_of_notMem_tsupport (by simp [tsupport])⟩
  smul_mem' := fun c w hw => ⟨hw.1.const_smul c, funext fun x =>
    (gradient_const_smul (hw.1.isDiffAt x) c).trans (by simp [hw.2])⟩

theorem mem_parallelSections {w : M → V} :
    w ∈ F.parallelSections ↔ F.IsSmooth w ∧ F.gradient w = 0 := Iff.rfl

/-- Parallel maps preserve parallel sections. -/
theorem _root_.FurtherProofs.InstantonKnot.IsParallel.mem_parallelSections {L : V →ₗ[ℝ] W}
    (hL : IsParallel F F' L) {w : M → V} (hw : w ∈ F.parallelSections) :
    (fun x => L (w x)) ∈ F'.parallelSections :=
  ⟨hL.isSmooth hw.1, funext fun x => PiLp.ext fun i => (hL.deriv (hw.1.isDiffAt x) i).trans <| by
    rw [← gradient_apply, hw.2]
    exact map_zero L⟩

/-- Two bundles have the same number of parallel sections if a parallel map and its adjoint are
inverse to each other on them. -/
theorem _root_.FurtherProofs.InstantonKnot.IsParallel.finrank_parallelSections {L : V →L[ℝ] W}
    (hL : IsParallel F F' L) (h1 : ∀ v, L (ContinuousLinearMap.adjoint L v) = v)
    (h2 : ∀ w ∈ F.parallelSections, ∀ x, ContinuousLinearMap.adjoint L (L (w x)) = w x) :
    finrank ℝ F.parallelSections = finrank ℝ F'.parallelSections :=
  LinearEquiv.finrank_eq
    { toFun := fun w => ⟨fun x => L (w.1 x), hL.mem_parallelSections w.2⟩
      map_add' := fun w v => Subtype.ext <| funext fun x => map_add L (w.1 x) (v.1 x)
      map_smul' := fun c w => Subtype.ext <| funext fun x => map_smul L c (w.1 x)
      invFun := fun v => ⟨fun x => ContinuousLinearMap.adjoint L (v.1 x),
        hL.adjoint.mem_parallelSections v.2⟩
      left_inv := fun w => Subtype.ext <| funext fun x => h2 w.1 w.2 x
      right_inv := fun v => Subtype.ext <| funext fun x => h1 (v.1 x) }

/-- The curvature term in the formula of Weitzenböck is not negative. -/
def IsNonneg (F : MetricBundle T V) (γ : Fin n → V →L[ℝ] W) : Prop :=
  ∀ x, ∃ k, x ∈ T.source k ∧ ∀ p, ∑ j, ∑ i, ⟪γ j p, γ i (F.gaugeCurvature k j i x p)⟫ ≤ 0

end MetricBundle

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- Inner products of the values of a parallel symbol, summed over the frame, in a gauge. -/
theorem IsParallelSymbol.sum_inner_turn (h : IsParallelSymbol F F' γ) (hk : x ∈ T.source k) (p : V)
    {c c' : Fin n → Fin n → V} (hc : ∀ a b, c' a b =
      ∑ j, ∑ i, (T.turn k x a j * T.turn k x b i) • F.turn k x (c j i)) :
    ∑ j, ∑ i, ⟪γ j p, γ i (c j i)⟫ = ∑ j, ∑ i, ⟪γ j (F.turn k x p), γ i (c' j i)⟫ := by
  have h1 (j i : Fin n) : ⟪γ j p, γ i (c j i)⟫ = ∑ a, ∑ b, T.turn k x a j * T.turn k x b i *
      ⟪γ a (F.turn k x p), γ b (F.turn k x (c j i))⟫ := by
    rw [← (F'.turn k x).inner_map_map, h.turn hk, h.turn hk, sum_inner]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [inner_sum]
    exact Finset.sum_congr rfl fun b _ => by
      rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]
  simp only [h1, hc, map_sum, map_smul, inner_sum, real_inner_smul_right]
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M]

omit [FiniteDimensional ℝ W] in
/-- The curvature term in the formula of Weitzenböck in a gauge. -/
theorem IsParallelSymbol.sum_inner_curvatureMap (h : IsParallelSymbol F F' γ)
    (hk : x ∈ T.source k) (p : V) : ∑ j, ∑ i, ⟪γ j p, γ i (F.curvatureMap j i x p)⟫ =
      ∑ j, ∑ i, ⟪γ j (F.turn k x p), γ i (F.gaugeCurvature k j i x (F.turn k x p))⟫ :=
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  h.sum_inner_turn hk p fun a b => (F.sum_turn_curvatureMap hk a b p).symm

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

omit [BoundarylessManifold I M] in
private theorem jetValue_eq_zero {J : F.jets} {u : M → V} (hJ : F.IsJet J.1 u)
    (hu : ∀ x, x ∉ tsupport u) : F.jetValue J = 0 := Lp.ext <| by
  filter_upwards [hJ.fst_ae_eq, Lp.coeFn_zero V 2 T.volume] with x h1 h2
  rw [h2]
  exact h1.trans (image_eq_zero_of_notMem_tsupport (hu x))

/-- The parallel sections of a closed manifold in the space of sections of class `L²_1`. -/
theorem MetricBundle.finrank_ker_jetGradient [SigmaCompactSpace M] [T2Space M] [CompactSpace M]
    (F : MetricBundle T V) :
    finrank ℝ F.jetGradient.ker = finrank ℝ F.parallelSections := by
  have hJ (w : F.parallelSections) : ∃ J : F.jets, F.IsJet J.1 w.1 :=
    w.2.1.exists_isJet (HasCompactSupport.of_compactSpace _)
  choose J hJ using hJ
  have h1 (w : F.parallelSections) : F.jetGradient (J w) = 0 := Lp.ext <| by
    filter_upwards [(hJ w).snd_ae_eq, Lp.coeFn_zero (PiLp 2 fun _ : Fin n => V) 2 T.volume]
      with x h1 h2
    rw [h2]
    exact h1.trans (congrFun w.2.2 x)
  let Φ : F.parallelSections →ₗ[ℝ] F.jetGradient.ker :=
    { toFun := fun w => ⟨J w, h1 w⟩
      map_add' := fun w v => Subtype.ext <| Subtype.ext <|
        (hJ (w + v)).eq ((hJ w).add (hJ v))
      map_smul' := fun c w => Subtype.ext <| Subtype.ext <| (hJ (c • w)).eq ((hJ w).smul c) }
  refine (LinearEquiv.ofBijective Φ ⟨fun w v hwv => Subtype.ext ?_, fun K => ?_⟩).finrank_eq.symm
  · have h2 : J w = J v := congrArg Subtype.val hwv
    exact (hJ w).section_eq (h2 ▸ hJ v)
  · have h2 : F.jetGradient K.1 = 0 := K.2
    obtain ⟨w, hw, hKw, h0⟩ := ((isLocalJet_jet K.1).congr (ae_eq_refl _)
      (show _ =ᵐ[T.volume] 0 by rw [h2]; exact Lp.coeFn_zero _ _ _)).exists_parallel
    refine ⟨⟨w, hw, h0⟩, Subtype.ext <| Subtype.ext <| (hJ ⟨w, hw, h0⟩).eq ⟨hw, hKw, ?_⟩⟩
    rw [h0]
    exact (show K.1.1.snd = 0 from h2) ▸ Lp.coeFn_zero _ _ _

namespace IsParallelSymbol

variable [SigmaCompactSpace M] [T2Space M] (h : IsParallelSymbol F F' γ) (hγ : IsDiracSymbol γ)
include h hγ

/-- **The inequality of Bochner.** -/
theorem norm_jetGradient_le (hF : F.IsNonneg γ) (J : F.jets) :
    ‖F.jetGradient J‖ ≤ ‖F.diracOperator γ 0 J‖ := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine jets_induction (isClosed_le F.jetGradient.continuous.norm
    (F.diracOperator γ 0).continuous.norm) (fun J u hc hJ => ?_) J
  have hu := hJ.isSmooth
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  have e2 : F.jetGradient J =ᵐ[T.volume] F.gradient u := hJ.snd_ae_eq
  rw [norm_sq_eq_integral e2, norm_sq_eq_integral (hJ.coeFn_diracOperator γ),
    h.integral_norm_sq hγ hu hc]
  have h1 : ∫ x, ⟪u x, ∑ j, ContinuousLinearMap.adjoint (γ j)
      (∑ i, γ i (F.extDeriv (F.gradient u) j i x))⟫ ∂T.volume ≤ 0 := by
    refine integral_nonpos fun x => ?_
    obtain ⟨k, hk, hx⟩ := hF x
    have h2 := hx (F.turn k x (u x))
    rw [← h.sum_inner_curvatureMap hk] at h2
    simpa only [inner_sum, ContinuousLinearMap.adjoint_inner_right, Pi.zero_apply,
      F.extDeriv_gradient (hu.isSmoothAt x)] using h2
  linarith

/-- The kernel of the principal part consists of the parallel sections. -/
theorem ker_diracOperator (hF : F.IsNonneg γ) : (F.diracOperator γ 0).ker = F.jetGradient.ker := by
  ext J
  refine ⟨fun hJ => ?_, fun hJ => ?_⟩
  · have h1 := h.norm_jetGradient_le hγ hF J
    rw [show F.diracOperator γ 0 J = 0 from hJ, norm_zero] at h1
    exact norm_le_zero_iff.1 h1
  · show F.diracOperator γ 0 J = 0
    simp [diracOperator, show F.jetGradient J = 0 from hJ]

variable [CompactSpace M]

/-- **Operators of Dirac type on closed manifolds are Fredholm**, and the index does not depend on
the part of order zero. -/
theorem isFredholm_of_compactSpace (B : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume) :
    IsFredholm (F.diracOperator γ B) ∧ (F.diracOperator γ B).toLinearMap.index =
      (finrank ℝ (F.diracOperator γ 0).ker : ℤ) - finrank ℝ (F'.formalAdjoint γ 0).ker := by
  have hd (c : ℝ) (x : M) (i : Fin n) : frameDeriv T.frame i (fun _ => c) x = 0 := by
    unfold frameDeriv
    rw [mfderiv_const]
    rfl
  have hτ : IsExhaustion T.frame fun _ : M => (0 : ℝ) := ⟨contMDiff_const,
    fun R => (isClosed_le continuous_const continuous_const).isCompact, 0, by simp [hd]⟩
  have hθ : IsBoundedCutoff T.frame fun _ : M => (1 : ℝ) := ⟨contMDiff_const, 1, by simp [hd]⟩
  obtain ⟨N, hN⟩ := F.exists_isCurvatureBound
  obtain ⟨N', hN'⟩ := F'.exists_isCurvatureBound
  obtain ⟨h1, h2⟩ := h.isFredholm hγ hN hτ hN' (B := 0) ⟨0, by simp⟩ (R := 0) (C := 0)
    (fun J u hJ _ hu => by simp [jetValue_eq_zero hJ fun x hx => lt_irrefl (0 : ℝ) (hu hx)])
    fun J u hJ _ hu => by simp [jetValue_eq_zero hJ fun x hx => lt_irrefl (0 : ℝ) (hu hx)]
  have h3 : F.jetValue ∘L F.jetSmul hθ = F.jetValue := ContinuousLinearMap.ext fun J => Lp.ext <| by
    filter_upwards [coeFn_jetValue_jetSmul hθ J] with x hx
    exact hx.trans (one_smul _ _)
  have h4 : IsCompactOperator (B ∘L F.jetValue) := by
    rw [← h3]
    exact (F.isCompactOperator_jetValue_jetSmul hθ (HasCompactSupport.of_compactSpace _)).clm_comp B
  have h5 : F.diracOperator γ B = F.diracOperator γ 0 + B ∘L F.jetValue :=
    ContinuousLinearMap.ext fun J => diracOperator_eq_add J
  rw [← h2, h5]
  exact FloerAnalysis.isFredholm_add_compact h1 h4

/-- **The index on closed manifolds of non-negative curvature** is the difference of the numbers of
parallel sections. -/
theorem index_eq_of_isNonneg (hF : F.IsNonneg γ)
    (hF' : F'.IsNonneg fun i => -ContinuousLinearMap.adjoint (γ i))
    (B : Lp V 2 T.volume →L[ℝ] Lp W 2 T.volume) : (F.diracOperator γ B).toLinearMap.index =
      (finrank ℝ F.parallelSections : ℤ) - finrank ℝ F'.parallelSections := by
  have h1 : F'.formalAdjoint γ 0 =
      F'.diracOperator (fun i => -ContinuousLinearMap.adjoint (γ i)) 0 := by simp [formalAdjoint]
  rw [(h.isFredholm_of_compactSpace hγ B).2, h.ker_diracOperator hγ hF, h1,
    h.adjoint.ker_diracOperator hγ.adjoint hF', finrank_ker_jetGradient, finrank_ker_jetGradient]

end IsParallelSymbol

end FurtherProofs.InstantonKnot
