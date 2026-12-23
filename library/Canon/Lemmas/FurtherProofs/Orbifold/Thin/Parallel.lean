/-
Parallel sections over orbifolds off thin sets.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Carried
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.CircleStabilizer
import Canon.Lemmas.FurtherProofs.Orbifold.ThinComplement

/-!
# Parallel sections off thin sets

A bounded parallel section over an open set of a Riemannian manifold or orbifold which is given off
a thin set extends over the thin set.

## Main results

* `FurtherProofs.InstantonKnot.IsThin.exists_isSmooth_eventually_eq`: manifolds, near one point.
* `FurtherProofs.Orbifold.MetricBundle.exists_gradient_eq_zero_of_isThin`: orbifolds.
-/

open scoped ContDiff Topology NNReal
open Set Filter

noncomputable section

namespace FurtherProofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace InstantonKnot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T : MetricFrame I M n} {F : MetricBundle T V} {S O : Set M} {f : M → V} {C : ℝ≥0} {x : M}

/-- The derivatives of a parallel section vanish. -/
private theorem orderSize_eq_of_gradient (h : F.gradient f =ᶠ[𝓝 x] 0) (m : ℕ) :
    F.orderSize m f x = ‖f x‖ₑ := by
  cases m with
  | zero => rfl
  | succ m =>
    rw [MetricBundle.orderSize_succ, MetricBundle.orderSize_eq_zero_of_notMem_tsupport m
      (notMem_tsupport_iff_eventuallyEq.2 h), add_zero]

variable [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **Bounded parallel sections** off a thin set agree near each point with smooth sections. -/
theorem IsThin.exists_isSmooth_eventually_eq (hS : IsThin T S) (hO : IsOpen O)
    (hf : ∀ y ∈ O \ S, F.IsSmoothAt f y ∧ F.gradient f y = 0) (hC : ∀ y ∈ O \ S, ‖f y‖ₑ ≤ C)
    (hx : x ∈ O) : ∃ g, F.IsSmooth g ∧ ∀ᶠ y in 𝓝 x, y ∉ S → g y = f y := by
  have hOS : IsOpen (O \ S) := hO.sdiff hS.isClosed
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1
    (hO.mem_nhds hx)
  have hχs := (MetricBundle.isSmooth_trivial (T := T)).2 χ.contMDiff
  have h0 {y : M} (hy : y ∉ O) : (fun z => χ z • f z) =ᶠ[𝓝 y] 0 := by
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds fun h' => hy (hχ h')] with z hz
    rw [image_eq_zero_of_notMem_tsupport hz, zero_smul, Pi.zero_apply]
  have hb (m : ℕ) (K : Set M) (hK : IsCompact K) : ∃ B : ℝ≥0, ∀ y ∈ K, y ∉ S →
      F.orderSize m (fun z => χ z • f z) y ≤ B := by
    obtain ⟨Q, hQ⟩ := hχs.exists_orderSize_le_of_isCompact hK m
    obtain ⟨B, hB⟩ := F.isParallelPairing_smul.exists_orderSize_le m
    refine ⟨B * Q * C, fun y hyK hy => ?_⟩
    by_cases hyO : y ∈ O
    · obtain ⟨w, hw, hwf⟩ := MetricBundle.exists_isSmooth_eventuallyEq isClosed_singleton hOS
        (singleton_subset_iff.2 ⟨hyO, hy⟩) fun z hz => (hf z hz).1
      replace hwf := hwf y rfl
      have h1 := hB χ w hχs hw y 1 Q C le_rfl (fun i hi => by
        rw [one_pow, mul_one]
        exact (MetricBundle.orderSize_le_orderSize hi).trans (hQ y hyK)) fun i hi => by
        rw [one_pow, mul_one, MetricBundle.orderSize_congr_of_eventuallyEq i hwf,
          orderSize_eq_of_gradient (eventually_of_mem (hOS.mem_nhds ⟨hyO, hy⟩) fun z hz =>
            (hf z hz).2)]
        exact hC y ⟨hyO, hy⟩
      rw [one_pow, mul_one] at h1
      push_cast
      refine le_trans (le_of_eq ?_) h1
      refine MetricBundle.orderSize_congr_of_eventuallyEq m ?_
      filter_upwards [hwf] with z hz
      rw [hz]
      rfl
    · rw [MetricBundle.orderSize_eq_zero_of_notMem_tsupport m
        (notMem_tsupport_iff_eventuallyEq.2 (h0 hyO))]
      exact zero_le
  obtain ⟨g, hg, hgf⟩ := hS.exists_isSmooth_of_orderSize (F := F) (u := fun z => χ z • f z)
    (fun y hy => by
      by_cases hyO : y ∈ O
      · exact .smul χ.contMDiff.contMDiffAt (hf y ⟨hyO, hy⟩).1
      · exact (MetricBundle.isSmooth_zero.isSmoothAt y).congr_of_eventuallyEq (h0 hyO)) hb
  refine ⟨g, hg, ?_⟩
  filter_upwards [χ.eventuallyEq_one] with y hy hyS
  rw [hgf y hyS, hy, Pi.one_apply, one_smul]

end InstantonKnot

namespace Orbifold

open OrbifoldSpace
open InstantonKnot (IsThin)

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X n} {F : MetricBundle T V} {D R : Set X}
  {f : X → V} {C : ℝ≥0}

/-- **Bounded parallel sections** over an open set off a thin set extend over the set. -/
theorem MetricBundle.exists_gradient_eq_zero_of_isThin (hD : IsThin T.cover (proj ⁻¹' D)ᶜ)
    (hR : IsOpen R) (hf : ∀ x ∈ R ∩ D, F.IsSmoothAt f x ∧ F.gradient f x = 0)
    (hC : ∀ x ∈ R ∩ D, ‖f x‖ₑ ≤ C) :
    ∃ g, (∀ x ∈ R, F.IsSmoothAt g x ∧ F.gradient g x = 0) ∧ EqOn g f (R ∩ D) := by
  have hO := hR.preimage (continuous_proj (I := I))
  have hd : Dense (proj ⁻¹' D : Set (Cover I X)) :=
    compl_compl (proj ⁻¹' D : Set (Cover I X)) ▸ hD.dense_compl
  have hf' {y : Cover I X} (hy : y ∈ proj ⁻¹' R \ (proj ⁻¹' D)ᶜ) : proj y ∈ R ∩ D :=
    ⟨hy.1, not_not.1 hy.2⟩
  obtain ⟨g, hg⟩ := exists_isSmoothAt_of_dense (F := F) hd hR (s := f) fun x hx => by
    obtain ⟨σ, hσ, hσf⟩ := hD.exists_isSmooth_eventually_eq (F := F.cover) hO (f := f ∘ proj)
      (C := C) (fun y hy => ⟨isSmoothAt_proj.1 (hf _ (hf' hy)).1, PiLp.ext fun i =>
        ((hf _ (hf' hy)).1.isDiffAt.deriv_proj i).trans
          (congrArg (fun v : PiLp 2 fun _ : Fin n => V => v i) (hf _ (hf' hy)).2)⟩)
      (fun y hy => hC _ (hf' hy)) (x := lift x) (by rwa [mem_preimage, proj_lift])
    exact ⟨σ, hσ.isSmoothAt _, hσf.mono fun y hy hyD => hy (not_not.2 hyD)⟩
  refine ⟨g, fun x hx => ⟨(hg x hx).1, ?_⟩, fun x hx => (hg x hx.1).2 hx.2⟩
  have hRD := hR.inter (isOpen_of_isThin hD)
  have h1 := InstantonKnot.MetricBundle.IsSmoothAt.eq_of_dense (IsSmoothAt.gradient (hg x hx).1)
    (InstantonKnot.MetricBundle.isSmooth_zero.isSmoothAt _) hd <| by
      filter_upwards [hO.mem_nhds (show proj (lift x) ∈ R by rwa [proj_lift])] with y hy hyD
      refine Eq.trans (PiLp.ext fun i => ?_) (hf _ ⟨hy, hyD⟩).2
      exact deriv_congr_of_eventuallyEq (eventually_of_mem (hRD.mem_nhds ⟨hy, hyD⟩)
        fun z hz => (hg z hz.1).2 hz.2) i
  rwa [Function.comp_apply, proj_lift] at h1

end Orbifold

end FurtherProofs
