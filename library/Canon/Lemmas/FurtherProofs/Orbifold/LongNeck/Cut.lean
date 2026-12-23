/-
Sections over one orbifold cut off and carried to another orbifold.
-/
import Canon.Lemmas.MeasureTheory.FieldMulL
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FrameDeriv
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Gradient
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationVolume
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothAt
import Canon.Lemmas.FurtherProofs.Orbifold.Partition

/-!
# Cutting off

Open sets of two orbifolds with bundles are identified, and a cut-off lives on both.  Then the
product of a section over one orbifold with the cut-off is a section over the other one.

## Main definitions

* `FurtherProofs.Orbifold.MetricFrame.IsSharedCutoff`: a cut-off on two orbifolds.
* `FurtherProofs.Orbifold.MetricFrame.IsSharedCutoff.cutLp`: cutting off square
  integrable functions.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.IsSharedCutoff.cutLp_symm_cutLp_add`: if the squares of
  two cut-offs have the sum one, a function is glued from its two parts.
* `FurtherProofs.Orbifold.MetricFrame.IsSharedCutoff.isSmooth_smul_comp`,
  `FurtherProofs.Orbifold.MetricFrame.IsSharedCutoff.gradient_smul_comp`: smooth sections and
  their derivatives.
-/

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I' N] {n : ℕ} {T : MetricFrame I M n}
  {T' : MetricFrame I' N n} {j : OpenPartialHomeomorph N M} {δ : ℝ} {χ : N → ℝ} {χ' : M → ℝ}

namespace MetricFrame

/-- The function `χ` on `N` is the function `χ'` on `M` seen through the identification `j`, and it
is a cut-off with gradient at most `δ`. -/
structure IsSharedCutoff (T' : MetricFrame I' N n) (T : MetricFrame I M n)
    (j : OpenPartialHomeomorph N M) (δ : ℝ) (χ : N → ℝ) (χ' : M → ℝ) : Prop where
  toIsIdentification : T'.IsIdentification T j
  contMDiff : IsSmoothFunction I' χ
  contMDiff' : IsSmoothFunction I χ'
  tsupport_subset : tsupport χ ⊆ j.source
  tsupport_subset' : tsupport χ' ⊆ j.target
  apply_eq (x : N) : x ∈ j.source → χ' (j x) = χ x
  abs_le (y : M) : |χ' y| ≤ 1
  nonneg : 0 ≤ δ
  sum_sq_frameDeriv_le (y : M) : ∑ i, T.frameDeriv i χ' y ^ 2 ≤ δ ^ 2

namespace IsSharedCutoff

variable (h : T'.IsSharedCutoff T j δ χ χ') {x : N}
include h

/-- It vanishes off the source. -/
theorem eq_zero (hx : x ∉ j.source) : χ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h' => hx (h.tsupport_subset h')

/-- Its absolute value is at most one on both orbifolds. -/
theorem abs_le_left (x : N) : |χ x| ≤ 1 := by
  by_cases hx : x ∈ j.source
  · rw [← h.apply_eq x hx]
    exact h.abs_le _
  · rw [h.eq_zero hx, abs_zero]
    exact zero_le_one

/-- Its derivatives on both orbifolds agree. -/
theorem frameDeriv_eq (hx : x ∈ j.source) (i : Fin n) :
    T'.frameDeriv i χ x = T.frameDeriv i χ' (j x) := by
  rw [← h.toIsIdentification.frameDeriv_comp hx i (h.contMDiff'.isDiffFunctionAt _)]
  have h1 : χ =ᶠ[𝓝 x] χ' ∘ j := by
    filter_upwards [j.open_source.mem_nhds hx] with z hz
    exact (h.apply_eq z hz).symm
  exact T'.frameDeriv_congr i h1

/-- Its gradient is at most `δ` on both orbifolds. -/
theorem sum_sq_frameDeriv_left_le (x : N) : ∑ i, T'.frameDeriv i χ x ^ 2 ≤ δ ^ 2 := by
  by_cases hx : x ∈ j.source
  · simp only [h.frameDeriv_eq hx]
    exact h.sum_sq_frameDeriv_le _
  · have h1 : ∀ i, T'.frameDeriv i χ x = 0 := fun i =>
      T'.frameDeriv_eq_zero_of_notMem_tsupport i fun h' => hx (h.tsupport_subset h')
    simpa [h1] using sq_nonneg δ

/-- Its derivatives vanish off the source. -/
theorem tensorDeriv_eq_zero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (hx : x ∉ j.source) : T'.tensorDeriv V χ x = 0 := by
  ext p i
  rw [MetricFrame.tensorDeriv_apply, T'.frameDeriv_eq_zero_of_notMem_tsupport i fun h' =>
    hx (h.tsupport_subset h'), zero_smul]
  rfl

/-- The cut-off seen from the other orbifold. -/
theorem symm : T.IsSharedCutoff T' j.symm δ χ' χ where
  toIsIdentification := h.toIsIdentification.symm
  contMDiff := h.contMDiff'
  contMDiff' := h.contMDiff
  tsupport_subset := h.tsupport_subset'
  tsupport_subset' := h.tsupport_subset
  apply_eq y hy := by
    rw [← h.apply_eq _ (j.map_target hy), j.right_inv hy]
  abs_le := h.abs_le_left
  nonneg := h.nonneg
  sum_sq_frameDeriv_le := h.sum_sq_frameDeriv_left_le

omit h

section Lp

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [I.Boundaryless]
  [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N] [I'.Boundaryless]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [I.Boundaryless]
  [I'.Boundaryless] in
private theorem memLp_smul_id (h : T'.IsSharedCutoff T j δ χ χ') :
    MemLp (fun x => χ x • ContinuousLinearMap.id ℝ W) ∞ T'.volume :=
  memLp_top_of_bound (h.contMDiff.continuous.aestronglyMeasurable.smul aestronglyMeasurable_const) 1
    (ae_of_all _ fun x => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_one₀ (h.abs_le_left x) (norm_nonneg _) ContinuousLinearMap.norm_id_le)

variable (W) in
/-- **Cutting off square integrable functions.** -/
def cutLp (h : T'.IsSharedCutoff T j δ χ χ') : Lp W 2 T.volume →L[ℝ] Lp W 2 T'.volume :=
  fieldMulL T'.volume _ h.memLp_smul_id ∘L h.toIsIdentification.carryLp W

theorem coeFn_cutLp (h : T'.IsSharedCutoff T j δ χ χ') (f : Lp W 2 T.volume) :
    h.cutLp W f =ᵐ[T'.volume] fun x => χ x • f (j x) := by
  filter_upwards [coeFn_fieldMulL h.memLp_smul_id (h.toIsIdentification.carryLp W f),
    h.toIsIdentification.coeFn_carryLp f] with x hx hx'
  refine hx.trans ?_
  rw [hx']
  by_cases hxj : x ∈ j.source
  · rw [indicator_of_mem hxj]
    rfl
  · simp [h.eq_zero hxj]

theorem norm_cutLp_le (h : T'.IsSharedCutoff T j δ χ χ') (f : Lp W 2 T.volume) :
    ‖h.cutLp W f‖ ≤ ‖f‖ := by
  refine (Lp.norm_le_norm_of_ae_le ?_).trans (h.toIsIdentification.norm_carryLp_le f)
  filter_upwards [h.coeFn_cutLp f, h.toIsIdentification.coeFn_carryLp f] with x hx hx'
  rw [hx, hx', norm_smul, Real.norm_eq_abs]
  by_cases hxj : x ∈ j.source
  · rw [indicator_of_mem hxj]
    exact mul_le_of_le_one_left (norm_nonneg _) (h.abs_le_left x)
  · simp [h.eq_zero hxj]

variable {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {N₂ : Type*} [TopologicalSpace N₂] [OrbifoldSpace I₂ N₂]
  [MeasurableSpace N₂] [BorelSpace N₂] [I₂.Boundaryless] {T₂ : MetricFrame I₂ N₂ n} {δ₂ : ℝ}
  {χ₂ : N₂ → ℝ}

/-- Cutting off twice. -/
theorem coeFn_cutLp_cutLp {j₂ : OpenPartialHomeomorph N₂ N} {χ₂' : N → ℝ}
    (h : T'.IsSharedCutoff T j δ χ χ') (h₂ : T₂.IsSharedCutoff T' j₂ δ₂ χ₂ χ₂')
    (f : Lp W 2 T.volume) :
    h₂.cutLp W (h.cutLp W f) =ᵐ[T₂.volume] fun x => (χ₂ x * χ (j₂ x)) • f (j (j₂ x)) := by
  filter_upwards [h₂.coeFn_cutLp (h.cutLp W f),
    h₂.toIsIdentification.ae_comp (h.coeFn_cutLp f)] with x hx hx'
  by_cases hxj : x ∈ j₂.source
  · rw [hx, hx' hxj, smul_smul]
  · rw [hx, h₂.eq_zero hxj, zero_smul, zero_mul, zero_smul]

/-- Cutting off and going back multiplies with the square of the cut-off. -/
theorem coeFn_cutLp_symm_cutLp (h : T'.IsSharedCutoff T j δ χ χ') (f : Lp W 2 T.volume) :
    h.symm.cutLp W (h.cutLp W f) =ᵐ[T.volume] fun y => χ' y ^ 2 • f y := by
  filter_upwards [h.coeFn_cutLp_cutLp h.symm f] with y hy
  by_cases hyj : y ∈ j.target
  · rw [hy, j.right_inv hyj, ← h.apply_eq _ (j.map_target hyj), j.right_inv hyj, sq]
  · rw [hy, h.symm.eq_zero hyj, zero_mul, sq, zero_mul, zero_smul, zero_smul]

/-- **A function is glued from its two parts** if the squares of the cut-offs have the sum one. -/
theorem cutLp_symm_cutLp_add {j₂ : OpenPartialHomeomorph N₂ M} {χ₂' : M → ℝ}
    (h : T'.IsSharedCutoff T j δ χ χ') (h₂ : T₂.IsSharedCutoff T j₂ δ₂ χ₂ χ₂')
    (hsum : ∀ y, χ' y ^ 2 + χ₂' y ^ 2 = 1) (f : Lp W 2 T.volume) :
    h.symm.cutLp W (h.cutLp W f) + h₂.symm.cutLp W (h₂.cutLp W f) = f := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (h.symm.cutLp W (h.cutLp W f))
    (h₂.symm.cutLp W (h₂.cutLp W f)), h.coeFn_cutLp_symm_cutLp f,
    h₂.coeFn_cutLp_symm_cutLp f] with y hy hy₁ hy₂
  rw [hy, Pi.add_apply, hy₁, hy₂, ← add_smul, hsum, one_smul]

end Lp

section Sections

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [I.Boundaryless] [I'.Boundaryless] {F : MetricBundle T V} {F' : MetricBundle T' V} {w : M → V}

/-- **Smooth sections are cut off to smooth sections.** -/
theorem isSmooth_smul_comp (h : T'.IsSharedCutoff T j δ χ χ') (hF : F'.IsIdentification F j)
    (hw : F.IsSmooth w) : F'.IsSmooth fun x => χ x • w (j x) := by
  refine MetricBundle.isSmooth_iff.2 fun x => ?_
  by_cases hx : x ∈ j.source
  · exact MetricBundle.IsSmoothAt.smul (h.contMDiff.isSmoothFunctionAt x)
      ((hF.isSmoothAt_comp_iff hx).2 (hw.isSmoothAt (j x)))
  · refine (MetricBundle.isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds fun h' => hx (h.tsupport_subset h')]
      with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_smul, Pi.zero_apply]

/-- **The derivative of a section that is cut off.** -/
theorem gradient_smul_comp (h : T'.IsSharedCutoff T j δ χ χ') (hF : F'.IsIdentification F j)
    (hw : F.IsSmooth w) (x : N) : F'.gradient (fun x => χ x • w (j x)) x =
      χ x • F.gradient w (j x) + T'.tensorDeriv V χ x (w (j x)) := by
  by_cases hx : x ∈ j.source
  · have h1 : F'.IsDiffAt (w ∘ j) x := (hF.isDiffAt_comp_iff hx).2 (hw.isDiffAt (j x))
    refine (MetricBundle.gradient_smul (h.contMDiff.isDiffFunctionAt _) h1).trans ?_
    congr 2
    ext i
    exact hF.deriv_comp hx (hw.isDiffAt (j x)) i
  · have hx' : x ∉ tsupport χ := fun h' => hx (h.tsupport_subset h')
    rw [h.tensorDeriv_eq_zero hx, h.eq_zero hx, zero_smul]
    exact (MetricBundle.gradient_eq_zero_of_notMem_tsupport fun h' =>
      hx' (tsupport_smul_subset_left χ _ h')).trans (add_zero 0).symm

omit [FiniteDimensional ℝ V] [I.Boundaryless] [I'.Boundaryless] in
/-- Sections with compact support are cut off to sections with compact support. -/
theorem hasCompactSupport_smul_comp [T2Space N] (h : T'.IsSharedCutoff T j δ χ χ')
    (hw : HasCompactSupport w) : HasCompactSupport fun x => χ x • w (j x) := by
  have h1 : IsCompact (tsupport χ' ∩ tsupport w) := hw.inter_left (isClosed_tsupport χ')
  refine HasCompactSupport.intro (h1.image_of_continuousOn (f := j.symm)
    (j.continuousOn_symm.mono fun y hy => h.tsupport_subset' hy.1)) fun x hx => ?_
  by_contra hne
  obtain ⟨hx1, hx2⟩ := smul_ne_zero_iff.1 hne
  have hxj : x ∈ j.source := by
    by_contra hxj
    exact hx1 (h.eq_zero hxj)
  refine hx ⟨j x, ⟨subset_tsupport _ ?_, subset_tsupport _ hx2⟩, j.left_inv hxj⟩
  rwa [Function.mem_support, h.apply_eq x hxj]

end Sections

end IsSharedCutoff

end MetricFrame

end FurtherProofs.Orbifold
