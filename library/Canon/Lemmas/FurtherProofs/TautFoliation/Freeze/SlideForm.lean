/-
One-forms moved by a slide in a chart of a three-manifold.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Freeze.Slide

/-!
# One-forms moved by a slide

A slide in a chart of a three-manifold pulls back a one-form.  The pull-back differs much from the
form where the slide is steep.  The differential of a small function makes up for this, and the
exterior derivative is just pulled back.

## Main definitions

* `formIn`, `covectorIn`: forms read in a chart;
* `IsSlide`: a slide in a chart;
* `slideMap`, `slideForm`: the slide as a map of the manifold, and the moved form.

## Main results

* `IsSlide.covectorIn_slideForm`, `IsSlide.formIn_extDeriv_slideForm`: the moved form and its
  exterior derivative in the chart.
-/

open Set Filter Topology
open scoped ContDiff Manifold
open GaugeAnalysis.ContactExistence

noncomputable section

namespace FurtherProofs.TautFoliation.Slide

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M]
  {φ : OpenPartialHomeomorph M Space3}

/-- A form read in a chart. -/
def formIn {k : ℕ} (φ : OpenPartialHomeomorph M Space3)
    (η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] ℝ) (y : Space3) :
    Space3 [⋀^Fin k]→L[ℝ] ℝ := Manifold.pullback (𝓡 3) (𝓡 3) φ.symm η y

/-- A one-form read in a chart, as a covector. -/
def covectorIn (φ : OpenPartialHomeomorph M Space3)
    (η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (y : Space3) : Space3 →L[ℝ] ℝ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Space3) (F := ℝ) (0 : Fin 1)).symm
    (formIn φ η y)

theorem covectorIn_apply (η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (y v : Space3) :
    covectorIn φ η y v = η (φ.symm y) ![mfderiv (𝓡 3) (𝓡 3) φ.symm y v] := by
  change η (φ.symm y) _ = _
  congr 1
  ext i
  fin_cases i
  rfl

/-- A slide in a chart: a function on three-space with compact support in the image of the chart,
by which the points are moved upwards and stay in this image. -/
structure IsSlide (φ : OpenPartialHomeomorph M Space3) (C : Set Space3) (s : Space3 → ℝ) :
    Prop where
  contDiff : ContDiff ℝ ∞ s
  isCompact : IsCompact C
  subset_target : C ⊆ φ.target
  eq_zero : ∀ y ∉ C, s y = 0
  mem_target : ∀ y ∈ φ.target, y + s y • unit 2 ∈ φ.target

open Classical in
/-- A slide in a chart, as a map of the manifold. -/
def slideMap (φ : OpenPartialHomeomorph M Space3) (s : Space3 → ℝ) (x : M) : M :=
  if x ∈ φ.source then φ.symm (φ x + s (φ x) • unit 2) else x

omit [ChartedSpace Space3 M] in
theorem slideMap_symm (s : Space3 → ℝ) {y : Space3} (hy : y ∈ φ.target) :
    slideMap φ s (φ.symm y) = φ.symm (y + s y • unit 2) := by
  rw [slideMap, if_pos (φ.map_target hy), φ.right_inv hy]

open Classical in
/-- The function whose differential makes up for the slope of a slide. -/
def slideFunction (φ : OpenPartialHomeomorph M Space3)
    (l : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (s : Space3 → ℝ) (x : M) : ℝ :=
  if x ∈ φ.source then s (φ x) * covectorIn φ l (φ x + s (φ x) • unit 2) (unit 2) else 0

variable [IsManifold (𝓡 3) ∞ M]

/-- A one-form moved by a slide. -/
def slideForm (φ : OpenPartialHomeomorph M Space3)
    (l : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (s : Space3 → ℝ) :
    (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ :=
  Manifold.pullback (𝓡 3) (𝓡 3) (slideMap φ s) l -
    Manifold.differential (𝓡 3) (slideFunction φ l s)

theorem contDiffAt_formIn {k : ℕ} {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin k]→L[ℝ] ℝ}
    (hη : Manifold.IsSmoothForm (𝓡 3) η) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    {y : Space3} (hy : y ∈ φ.target) : ContDiffAt ℝ ∞ (formIn φ η) y := by
  have h1 : ∀ᶠ z in 𝓝 y, ContMDiffAt (𝓡 3) (𝓡 3) ∞ φ.symm z := by
    filter_upwards [φ.open_target.mem_nhds hy] with z hz
    exact contMDiffAt_symm_of_mem_maximalAtlas hφ hz
  have h2 := Manifold.contDiffWithinAt_formInChart_pullback h1 (hη.contDiffWithinAt _)
  rw [Manifold.formInChart_modelSpace] at h2
  have h3 : extChartAt (𝓡 3) y y = y := by simp [chartAt_self_eq]
  rw [h3, modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at h2
  exact h2

theorem contDiffAt_covectorIn {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hη : Manifold.IsSmoothForm (𝓡 3) η) (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    {y : Space3} (hy : y ∈ φ.target) : ContDiffAt ℝ ∞ (covectorIn φ η) y :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Space3) (F := ℝ) (0 : Fin 1)).symm
    |>.toContinuousLinearEquiv.contDiff.contDiffAt.comp y (contDiffAt_formIn hη hφ hy)

/-- The contact volume on the frame of a chart. -/
theorem contactVolume_apply_chart (l : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (y : Space3) : (contactVolume l (φ.symm y) fun i => mfderiv (𝓡 3) (𝓡 3) φ.symm y (unit i)) =
      covectorIn φ l y (dualVector (formIn φ (Manifold.extDeriv (𝓡 3) l) y)) := by
  have h1 : (contactVolume l (φ.symm y) fun i => mfderiv (𝓡 3) (𝓡 3) φ.symm y (unit i)) =
      Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) (formIn φ l y)
        (formIn φ (Manifold.extDeriv (𝓡 3) l) y) unit :=
    congrArg (fun Ω : Space3 [⋀^Fin 3]→L[ℝ] ℝ => Ω unit) (congrFun (Manifold.pullback_wedgeOne
      (I := 𝓡 3) (I' := 𝓡 3) φ.symm (ContinuousLinearMap.mul ℝ ℝ) l
        (Manifold.extDeriv (𝓡 3) l)) y)
  have h2 (v : Space3) : covectorIn φ l y v = formIn φ l y ![v] := by
    rw [covectorIn_apply]
    refine congrArg (l (φ.symm y)) (funext fun i => ?_)
    fin_cases i
    rfl
  rw [h1, wedgeOneAt_eq, h2]
  rfl

/-- A three-form with the sign of a positive one is positive. -/
theorem isPositiveAt_of_mul_pos {o : Manifold.Orientation (𝓡 3) M}
    {Ω Ω' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ} {x : M} (h : IsPositiveAt o Ω x)
    {v : Fin 3 → TangentSpace (𝓡 3) x} (hv : 0 < Ω x v * Ω' x v) : IsPositiveAt o Ω' x := by
  obtain ⟨b₀, h₀⟩ := exists_positive_basis o x
  let e := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
  have hf : (⇑(b₀.reindex e) : Fin 3 → TangentSpace (𝓡 3) x) = frame b₀ :=
    funext fun i => by simp [frame, e]
  have h1 (Ω : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ) :
      Ω x v = (b₀.reindex e).det v * Ω x (frame b₀) := by
    have h2 := DFunLike.congr_fun ((Ω x).toAlternatingMap.eq_smul_basis_det (b₀.reindex e)) v
    rw [AlternatingMap.smul_apply, smul_eq_mul, hf] at h2
    exact h2.trans (mul_comm _ _)
  refine (isPositiveAt_iff Ω' h₀).2 ?_
  have h3 := h b₀ h₀
  rw [h1 Ω, h1 Ω'] at hv
  by_contra! h4
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg ((b₀.reindex e).det v)) h3.le) (neg_nonneg.2 h4)]

namespace IsSlide

variable {l : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {s : Space3 → ℝ} {C : Set Space3}
  {x : M} {y : Space3} (h : IsSlide φ C s)
include h

omit [IsManifold (𝓡 3) ∞ M]

omit [ChartedSpace Space3 M] in
theorem hasFDerivAt (y : Space3) :
    HasFDerivAt (fun y : Space3 => y + s y • unit 2) (slideDeriv (fderiv ℝ s y)) y :=
  (hasFDerivAt_id y).add ((h.contDiff.differentiable (by simp) y).hasFDerivAt.smul_const (unit 2))

omit [ChartedSpace Space3 M] in
theorem slideMap_of_notMem (hx : x ∉ φ.symm '' C) : slideMap φ s x = x := by
  by_cases hxs : x ∈ φ.source
  · rw [slideMap, if_pos hxs, h.eq_zero _ fun h' => hx ⟨_, h', φ.left_inv hxs⟩, zero_smul, add_zero,
      φ.left_inv hxs]
  · exact if_neg hxs

theorem slideFunction_of_notMem (hx : x ∉ φ.symm '' C) : slideFunction φ l s x = 0 := by
  by_cases hxs : x ∈ φ.source
  · rw [slideFunction, if_pos hxs, h.eq_zero _ fun h' => hx ⟨_, h', φ.left_inv hxs⟩, zero_mul]
  · exact if_neg hxs

variable [T2Space M]

omit [ChartedSpace Space3 M] in
theorem isClosed_image : IsClosed (φ.symm '' C) :=
  (h.isCompact.image_of_continuousOn (φ.continuousOn_symm.mono h.subset_target)).isClosed

/-- A map is smooth if it is so in the chart and equal to a smooth one off the slide. -/
theorem contMDiff_of_eqOn {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
    {F F₀ : M → N} (h0 : ContMDiff (𝓡 3) I ∞ F₀) (hF : ∀ x ∈ φ.source, ContMDiffAt (𝓡 3) I ∞ F x)
    (hout : ∀ x ∉ φ.symm '' C, F x = F₀ x) : ContMDiff (𝓡 3) I ∞ F := fun x => by
  by_cases hx : x ∈ φ.source
  · exact hF x hx
  refine h0.contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [h.isClosed_image.isOpen_compl.mem_nhds fun ⟨y, hy, hyx⟩ => hx (hyx ▸
    φ.map_target (h.subset_target hy))] with z hz using hout z hz

theorem mfderiv_slideMap_of_notMem (hx : x ∉ φ.symm '' C) (v : TangentSpace (𝓡 3) x) :
    mfderiv (𝓡 3) (𝓡 3) (slideMap φ s) x v = v := by
  have h1 : slideMap φ s =ᶠ[𝓝 x] id := by
    filter_upwards [h.isClosed_image.isOpen_compl.mem_nhds hx] with z hz
      using h.slideMap_of_notMem hz
  exact DFunLike.congr_fun (h1.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3) |>.trans mfderiv_id) v

variable (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
include hφ

theorem contMDiff_slideMap : ContMDiff (𝓡 3) (𝓡 3) ∞ (slideMap φ s) := by
  refine h.contMDiff_of_eqOn contMDiff_id (fun x hx => ?_) fun x hx => h.slideMap_of_notMem hx
  have h1 : ContDiff ℝ ∞ fun y : Space3 => y + s y • unit 2 :=
    contDiff_id.add (h.contDiff.smul contDiff_const)
  refine ((contMDiffAt_symm_of_mem_maximalAtlas hφ (h.mem_target _ (φ.map_source hx))).comp x
    (h1.contMDiff.contMDiffAt.comp x (contMDiffAt_of_mem_maximalAtlas hφ hx))).congr_of_eventuallyEq
      ?_
  filter_upwards [φ.open_source.mem_nhds hx] with z hz using if_pos hz

/-- The derivative of a slide. -/
theorem mfderiv_slideMap (hy : y ∈ φ.target) (v : Space3) :
    mfderiv (𝓡 3) (𝓡 3) (slideMap φ s) (φ.symm y) (mfderiv (𝓡 3) (𝓡 3) φ.symm y v) =
      mfderiv (𝓡 3) (𝓡 3) φ.symm (y + s y • unit 2) (slideDeriv (fderiv ℝ s y) v) := by
  have h1 : ∀ z ∈ φ.target, MDifferentiableAt (𝓡 3) (𝓡 3) φ.symm z := fun z hz =>
    (contMDiffAt_symm_of_mem_maximalAtlas hφ hz).mdifferentiableAt (by simp)
  have h2 := (h.hasFDerivAt y).hasMFDerivAt
  have h3 : slideMap φ s ∘ φ.symm =ᶠ[𝓝 y] φ.symm ∘ fun y : Space3 => y + s y • unit 2 := by
    filter_upwards [φ.open_target.mem_nhds hy] with z hz using slideMap_symm s hz
  have h4 := h3.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)
  rw [mfderiv_comp y ((h.contMDiff_slideMap hφ).mdifferentiable (by simp) _) (h1 y hy),
    mfderiv_comp y (h1 _ (h.mem_target y hy)) h2.mdifferentiableAt, h2.mfderiv] at h4
  exact DFunLike.congr_fun h4 v

variable [IsManifold (𝓡 3) ∞ M] (hl : Manifold.IsSmoothForm (𝓡 3) l)
include hl

theorem contMDiff_slideFunction : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (slideFunction φ l s) := by
  refine h.contMDiff_of_eqOn (contMDiff_const (c := (0 : ℝ))) (fun x hx => ?_)
    fun x hx => h.slideFunction_of_notMem hx
  have h1 : ContDiff ℝ ∞ fun y : Space3 => y + s y • unit 2 :=
    contDiff_id.add (h.contDiff.smul contDiff_const)
  have h2 : ContDiffAt ℝ ∞ (fun y : Space3 => s y * covectorIn φ l (y + s y • unit 2) (unit 2))
      (φ x) :=
    h.contDiff.contDiffAt.mul (((contDiffAt_covectorIn hl hφ (h.mem_target _
      (φ.map_source hx))).comp (φ x) h1.contDiffAt).clm_apply contDiffAt_const)
  refine (h2.contMDiffAt.comp x (contMDiffAt_of_mem_maximalAtlas hφ hx)).congr_of_eventuallyEq ?_
  filter_upwards [φ.open_source.mem_nhds hx] with z hz using if_pos hz

/-- The derivative of the function that makes up for the slope of a slide. -/
theorem differential_slideFunction (hy : y ∈ φ.target) (v : Space3) :
    Manifold.differential (𝓡 3) (slideFunction φ l s) (φ.symm y)
        ![mfderiv (𝓡 3) (𝓡 3) φ.symm y v] =
      fderiv ℝ s y v * covectorIn φ l (y + s y • unit 2) (unit 2) + s y *
        fderiv ℝ (fun z => covectorIn φ l z (unit 2)) (y + s y • unit 2)
          (slideDeriv (fderiv ℝ s y) v) := by
  have h1 := (h.contMDiff_slideFunction hφ hl).mdifferentiable (by simp) (φ.symm y)
  have h2 : DifferentiableAt ℝ (fun z => covectorIn φ l z (unit 2)) (y + s y • unit 2) :=
    ((contDiffAt_covectorIn hl hφ (h.mem_target y hy)).clm_apply
      contDiffAt_const).differentiableAt (by simp)
  have h3 : slideFunction φ l s ∘ φ.symm =ᶠ[𝓝 y]
      fun y => s y * covectorIn φ l (y + s y • unit 2) (unit 2) := by
    filter_upwards [φ.open_target.mem_nhds hy] with z hz
    simp only [Function.comp_apply, slideFunction]
    rw [if_pos (φ.map_target hz), φ.right_inv hz]
  have h4 := h3.mfderiv_eq (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ))
  have h5 : HasFDerivAt (fun y => covectorIn φ l (y + s y • unit 2) (unit 2))
      ((fderiv ℝ (fun z => covectorIn φ l z (unit 2)) (y + s y • unit 2)).comp
        (slideDeriv (fderiv ℝ s y))) y :=
    HasFDerivAt.comp (g := fun z => covectorIn φ l z (unit 2)) y h2.hasFDerivAt (h.hasFDerivAt y)
  have h6 : HasFDerivAt (fun y => s y * covectorIn φ l (y + s y • unit 2) (unit 2)) _ y :=
    (h.contDiff.differentiable (by simp) y).hasFDerivAt.mul h5
  rw [mfderiv_comp y h1 ((contMDiffAt_symm_of_mem_maximalAtlas hφ hy).mdifferentiableAt
    (by simp))] at h4
  rw [Manifold.differential_apply h1]
  refine (DFunLike.congr_fun (h4.trans h6.hasMFDerivAt.mfderiv) v).trans ?_
  rw [add_comm, mul_comm (fderiv ℝ s y v)]
  rfl

theorem isSmoothForm_slideForm : Manifold.IsSmoothForm (𝓡 3) (slideForm φ l s) :=
  (hl.pullback (h.contMDiff_slideMap hφ)).sub
    (Manifold.isSmoothForm_differential (h.contMDiff_slideFunction hφ hl))

/-- The exterior derivative is pulled back by the slide. -/
theorem extDeriv_slideForm : Manifold.extDeriv (𝓡 3) (slideForm φ l s) =
    Manifold.pullback (𝓡 3) (𝓡 3) (slideMap φ s) (Manifold.extDeriv (𝓡 3) l) := by
  have h1 := h.contMDiff_slideMap hφ
  have h2 := h.contMDiff_slideFunction hφ hl
  have h3 : slideForm φ l s = Manifold.pullback (𝓡 3) (𝓡 3) (slideMap φ s) l +
      (-1 : ℝ) • Manifold.differential (𝓡 3) (slideFunction φ l s) := by
    rw [slideForm, neg_one_smul ℝ (Manifold.differential (𝓡 3) (slideFunction φ l s)),
      sub_eq_add_neg]
  rw [h3, Manifold.extDeriv_add (hl.pullback h1)
      ((Manifold.isSmoothForm_differential h2).const_smul _), Manifold.extDeriv_smul,
    Manifold.extDeriv_pullback hl h1, Manifold.differential,
    Manifold.extDeriv_extDeriv (Manifold.isSmoothForm_functionForm h2), smul_zero, add_zero]

/-- The moved form in the chart. -/
theorem covectorIn_slideForm (hy : y ∈ φ.target) :
    covectorIn φ (slideForm φ l s) y = slideCovector (covectorIn φ l) y (s y) (fderiv ℝ s y) := by
  ext v
  have h1 : Manifold.pullback (𝓡 3) (𝓡 3) (slideMap φ s) l (φ.symm y)
      ![mfderiv (𝓡 3) (𝓡 3) φ.symm y v] =
        covectorIn φ l (y + s y • unit 2) (slideDeriv (fderiv ℝ s y) v) := by
    rw [covectorIn_apply]
    refine congrArg₂ (fun (x : M) (v : Fin 1 → Space3) => l x v) (slideMap_symm s hy)
      (funext fun i => ?_)
    fin_cases i
    exact h.mfderiv_slideMap hφ hy v
  rw [covectorIn_apply]
  change Manifold.pullback (𝓡 3) (𝓡 3) (slideMap φ s) l (φ.symm y) _ -
    Manifold.differential (𝓡 3) (slideFunction φ l s) (φ.symm y) _ = _
  rw [h.differential_slideFunction hφ hl hy v, h1]
  simp only [slideCovector, sub_apply, ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul]
  ring

/-- The exterior derivative of the moved form in the chart. -/
theorem formIn_extDeriv_slideForm (hy : y ∈ φ.target) :
    formIn φ (Manifold.extDeriv (𝓡 3) (slideForm φ l s)) y =
      (formIn φ (Manifold.extDeriv (𝓡 3) l) (y + s y • unit 2)).compContinuousLinearMap
        (slideDeriv (fderiv ℝ s y)) := by
  ext v
  rw [h.extDeriv_slideForm hφ hl]
  exact congrArg₂ (fun (x : M) (v : Fin 2 → Space3) => Manifold.extDeriv (𝓡 3) l x v)
    (slideMap_symm s hy) (funext fun i => h.mfderiv_slideMap hφ hy (v i))

/-- Off the slide the form is not changed. -/
theorem slideForm_of_notMem (hx : x ∉ φ.symm '' C) : slideForm φ l s x = l x ∧
    Manifold.extDeriv (𝓡 3) (slideForm φ l s) x = Manifold.extDeriv (𝓡 3) l x := by
  have h1 := h.slideMap_of_notMem hx
  have h2 := h.mfderiv_slideMap_of_notMem hx
  have h3 : slideFunction φ l s =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [h.isClosed_image.isOpen_compl.mem_nhds hx] with z hz
      using h.slideFunction_of_notMem hz
  constructor
  · ext v
    have h4 : Manifold.differential (𝓡 3) (slideFunction φ l s) x v = 0 := by
      have hv : v = ![v 0] := by
        ext i
        fin_cases i
        rfl
      rw [hv, Manifold.differential_apply ((h.contMDiff_slideFunction hφ hl).mdifferentiable
        (by simp) x), h3.mfderiv_eq, mfderiv_const]
      rfl
    change l (slideMap φ s x) _ - Manifold.differential (𝓡 3) (slideFunction φ l s) x v = _
    rw [h4, sub_zero]
    exact congrArg₂ (fun (x : M) (v : Fin 1 → Space3) => l x v) h1 (funext fun i => h2 _)
  · ext v
    rw [h.extDeriv_slideForm hφ hl]
    exact congrArg₂ (fun (x : M) (v : Fin 2 → Space3) => Manifold.extDeriv (𝓡 3) l x v) h1
      (funext fun i => h2 _)

end IsSlide

end FurtherProofs.TautFoliation.Slide
