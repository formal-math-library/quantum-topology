/-
The hypotheses of the analysis for frames which are close.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Spaces
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Deformation
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Nearby

/-!
# Conditions for frames which are close

The hypotheses which the analysis of the equation of anti-self-duality makes on the frame hold for
all frames which are close to a frame with this property, with uniform constants.

## Main results

* `FurtherProofs.PropertyP.IsFrameNear.isComplexField`: fields of complex structures.
* `FurtherProofs.PropertyP.IsFrameNear.isEmbedded`: the embedding of `L²_1` in `L⁴`.
* `FurtherProofs.PropertyP.IsFrameNear.denseRange_smoothJet`: smooth functions are dense.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open MeasureTheory Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e f : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {he : IsLocalFrameOn I E ∞ e univ} {hf : IsLocalFrameOn I E ∞ f univ} {K : Set M} {δ : ℝ}

namespace IsFrameNear

variable (h : IsFrameNear he f K δ) {x : M}

include h

/-- The derivatives along a frame close to `e`. -/
theorem norm_frameDeriv_sub_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {C : ℝ}
    {w : M → V} (hC : ∀ i, ‖frameDeriv e i w x‖ ≤ C) (i : Fin 4) :
    ‖frameDeriv f i w x - frameDeriv e i w x‖ ≤ 4 * (δ * C) := by
  rw [frameDeriv_eq_sum_frameMatrix_smul he f i w x]
  exact (h.isNearOne x).norm_sum_smul_sub_le hC i

theorem norm_frameDeriv_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {C : ℝ}
    (hδ : δ ≤ 1 / 8) {w : M → V} (hC : ∀ i, ‖frameDeriv e i w x‖ ≤ C) (i : Fin 4) :
    ‖frameDeriv f i w x‖ ≤ 2 * C := by
  have h1 := norm_add_le_of_le (hC i) (h.norm_frameDeriv_sub_le hC i)
  rw [add_sub_cancel] at h1
  have h2 : δ * C ≤ 1 / 8 * C := mul_le_mul_of_nonneg_right hδ ((norm_nonneg _).trans (hC i))
  linarith [(norm_nonneg _).trans (hC i)]

/-- Outside `K` the structure functions are the same. -/
theorem structureFunction_eq [CompleteSpace E] (hf : IsLocalFrameOn I E ∞ f univ)
    (hK : IsClosed K) (hx : x ∉ K) (i j k : Fin 4) :
    structureFunction hf i j k x = structureFunction he i j k x := by
  have h1 : ∀ i j n, frameDeriv f i (fun y => frameMatrix he f y j n) x = 0 := fun i j n => by
    have h2 : (fun y => frameMatrix he f y j n) =ᶠ[𝓝 x]
        fun _ => (1 : Matrix (Fin 4) (Fin 4) ℝ) j n := by
      filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
      rw [h.frameMatrix_of_notMem hy]
    rw [frameDeriv, h2.mfderiv_eq]
    exact frameDeriv_fun_const f i _ x
  have h2 := sum_structureFunction_mul_frameMatrix he hf i j k x
  rw [h1, h1, h.frameMatrix_of_notMem hx] at h2
  simpa [Matrix.one_apply] using h2

/-- Outside `K` the part of order zero of the deformation operator is the same. -/
theorem deformationPotential_eq [CompleteSpace E] (hf : IsLocalFrameOn I E ∞ f univ)
    (hK : IsClosed K) (hx : x ∉ K) {A B : Fin 4 → M → ℍ[ℝ]} (hAB : ∀ i, B i x = A i x) :
    deformationPotential hf B x = deformationPotential he A x := by
  have h1 := norm_deformationPotential_sub_le (hf := hf) (he := he) (A := A) (B := B) (x := x)
    (N := 0) (K := 0) (fun i j k => by simp [h.structureFunction_eq hf hK hx])
    fun i => by simp [hAB]
  rw [add_zero, mul_zero] at h1
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)

/-- **Fields of complex structures** for a frame close to `e`. -/
theorem isComplexField [CompleteSpace E] [T2Space M] (hf : IsLocalFrameOn I E ∞ f univ)
    (hK : IsCompact K) (hδ : δ ≤ 1 / 8) {s : M → ℍ[ℝ]} (hs : IsComplexField he G s) :
    IsComplexField hf G s where
  contMDiff := hs.contMDiff
  mul_self := hs.mul_self
  smul := hs.smul
  exists_bound := by
    obtain ⟨C, hC⟩ := hs.exists_bound
    exact ⟨2 * C, fun i x => h.norm_frameDeriv_le hδ (fun i => hC i x) i⟩
  hasCompactSupport := by
    refine HasCompactSupport.intro (hK.union hs.hasCompactSupport.isCompact) fun x hx => ?_
    rw [mem_union, not_or] at hx
    have h1 : leftCommutator hf s x = leftCommutator he s x := by
      simp only [leftCommutator, h.deformationPotential_eq hf hK.isClosed hx.1 (A := 0) (B := 0)
        fun _ => rfl, frameDeriv, h.eq_of_notMem _ hx.1]
    rw [h1]
    exact image_eq_zero_of_notMem_tsupport hx.2

/-- Exhaustions for a frame close to `e`. -/
theorem isExhaustion (hδ : δ ≤ 1 / 8) {τ : M → ℝ} (hτ : IsExhaustion e τ) : IsExhaustion f τ where
  contMDiff := hτ.contMDiff
  isCompact_le := hτ.isCompact_le
  exists_bound := by
    obtain ⟨B, hB⟩ := hτ.exists_bound
    exact ⟨2 * B, fun x i => (Real.norm_eq_abs _).symm.trans_le (h.norm_frameDeriv_le hδ
      (fun i => (Real.norm_eq_abs _).trans_le (hB x i)) i)⟩

section Sobolev

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]

/-- Slow cut-offs for a frame close to `e`. -/
theorem isSlowCutoff (hf : IsLocalFrameOn I E ∞ f univ) (hδ : δ ≤ 1 / 8) {χ : ℕ → M → ℝ}
    (hχ : IsSlowCutoff e G χ) : IsSlowCutoff f G χ where
  contMDiff := hχ.contMDiff
  hasCompactSupport := hχ.hasCompactSupport
  smul := hχ.smul
  abs_le_one := hχ.abs_le_one
  tendsto := hχ.tendsto
  tendsto_deriv i := by
    have h1 : Tendsto (fun n => ((64 : ℝ≥0) : ℝ≥0∞) * ∑ j, ((2 : ℝ≥0) : ℝ≥0∞) *
        eLpNorm (frameDeriv e j (χ n)) 2 (frameVolume e)) atTop (𝓝 0) := by
      have h2 := ENNReal.Tendsto.const_mul (a := ((64 : ℝ≥0) : ℝ≥0∞)) (tendsto_finsetSum Finset.univ
        fun j _ => ENNReal.Tendsto.const_mul (a := ((2 : ℝ≥0) : ℝ≥0∞)) (hχ.tendsto_deriv j)
          (.inr ENNReal.coe_ne_top)) (.inr ENNReal.coe_ne_top)
      simpa using h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun n => ?_
    have hc : ∀ j, Continuous (frameDeriv e j (χ n)) := fun j =>
      continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he j).continuous
        (hχ.contMDiff n) (by simp)
    refine (eLpNorm_le_mul_of_le_smul (h.frameVolume_le hf hδ) (by norm_num) one_le_two _).trans
      (mul_le_mul_right ?_ _)
    have h2 : frameDeriv f i (χ n) =
        ∑ j, fun x => frameMatrix he f x i j • frameDeriv e j (χ n) x := by
      funext x
      rw [frameDeriv_eq_sum_frameMatrix_smul he f i, Finset.sum_apply]
    rw [h2]
    refine (eLpNorm_sum_le (fun j _ => ?_) one_le_two).trans (Finset.sum_le_sum fun j _ => ?_)
    · exact ((contMDiff_frameMatrix he hf i j).continuous.smul (hc j)).aestronglyMeasurable
    · refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (g := frameDeriv e j (χ n)) (c := 2)
        (ae_of_all _ fun x => NNReal.coe_le_coe.1 ?_) 2).trans_eq (ENNReal.smul_def _ _)
      rw [NNReal.coe_mul, coe_nnnorm, coe_nnnorm, norm_smul]
      exact mul_le_mul_of_nonneg_right (((h.isNearOne x).abs_apply_le i j).trans
        (by norm_num; linarith)) (norm_nonneg _)

variable [T2Space M]

/-- **Smooth functions are dense** for a frame close to `e`. -/
theorem denseRange_smoothJet (ht : IsTwist e q) (ht' : IsTwist f q)
    (hf : IsLocalFrameOn I E ∞ f univ) (hδ : δ ≤ 1 / 8)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]
    {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V} (hd : DenseRange (smoothJet r V₀ he)) :
    DenseRange (smoothJet r V₀ hf) := by
  obtain ⟨T, -, -, hT⟩ := h.exists_equivJets (r := r) (V₀ := V₀) hδ ht ht' hf
  refine (T.surjective.denseRange.comp hd T.continuous).mono ?_
  rintro - ⟨w, rfl⟩
  have h1 : IsSmoothJet (T (smoothJet r V₀ he w)) w.1 :=
    (isSmoothJet_smoothJet w).of_jetTurn (h.absolutelyContinuous hf hδ) (hT _)
  exact ⟨⟨w.1, _, h1⟩, (isSmoothJet_smoothJet _).jet_eq h1⟩

/-- **The embedding of `L²_1` in `L⁴`** for a frame close to `e`. -/
theorem isEmbedded (ht : IsTwist e q) (ht' : IsTwist f q)
    (hf : IsLocalFrameOn I E ∞ f univ) (hδ : δ ≤ 1 / 8) {C : ℝ≥0} (hC : IsEmbedded he q C) :
    IsEmbedded hf q (2 ^ 15 * C) := fun J => by
  obtain ⟨T, -, hT, hT'⟩ := h.exists_equivJets (r := twistForm q) (V₀ := imaginaryForms) hδ ht
    ht' hf
  have h1 : ‖T.symm J‖ₑ ≤ (512 : ℝ≥0) * ‖J‖ₑ := by
    rw [enorm_eq_nnnorm, enorm_eq_nnnorm]
    exact_mod_cast hT J
  have h2 : (fun x => (J.1.1 x).1) =ᵐ[frameVolume f] fun x => ((T.symm J).1.1 x).1 := by
    have h3 := hT' (T.symm J)
    rw [T.apply_symm_apply] at h3
    filter_upwards [h3] with x hx
    rw [hx, jetTurn_apply]
  rw [eLpNorm_congr_ae h2]
  refine (eLpNorm_le_mul_of_le_smul (h.frameVolume_le hf hδ) (by norm_num) (by norm_num) _).trans
    ((mul_le_mul_right ((hC _).trans (mul_le_mul_right h1 _)) _).trans_eq ?_)
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.coe_mul, ← ENNReal.coe_mul]
  congr 2
  ring

end Sobolev

end IsFrameNear

end FurtherProofs.PropertyP
