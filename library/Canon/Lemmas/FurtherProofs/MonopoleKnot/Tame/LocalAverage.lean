/-
Averages over segments in a chart of a three-manifold.
-/
import Canon.Lemmas.Analysis.ParametricManifoldIntegral
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.Manifold.SobolevEmbedding.ChartDeriv
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.SegmentAverage
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Averages over segments in a chart

On a three-manifold a function is cut off in a chart, averaged there over segments, and the average
is cut off again.

## Main definition

* `FurtherProofs.MonopoleKnot.localAverage`: the operator.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open MeasureTheory Set Manifold Manifold.SobolevEmbedding

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The family of functions is smooth in the parameter and the point together. -/
def IsSmoothFunctionFamily (u : P → Y → V) : Prop :=
  ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) 𝓘(ℝ, V) ∞ fun p : P × Y => u p.1 p.2

/-- The function is cut off by `η`, averaged in the chart at `x₀` over the segments, and cut off by
`ζ`. -/
def localAverage (x₀ : Y) (ζ η : Y → ℝ) (R : ℝ) (κ : Space × Space × ℝ → ℝ) (u : Y → V) (y : Y) :
    V :=
  ζ y • segmentAverage R κ (chartExtend (𝓡 3) x₀ fun x => η x • u x) (extChartAt (𝓡 3) x₀ y)

/-- A smooth function with compact support in the domain of the chart at `x₀`. -/
structure IsChartCutoff (x₀ : Y) (η : Y → ℝ) : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ η
  hasCompactSupport : HasCompactSupport η
  tsupport_subset : tsupport η ⊆ (extChartAt (𝓡 3) x₀).source

variable {x₀ : Y} {ζ η : Y → ℝ} {R : ℝ} {κ : Space × Space × ℝ → ℝ}

/-- The image of the support in the chart is compact. -/
theorem IsChartCutoff.isCompact_image (hη : IsChartCutoff x₀ η) :
    IsCompact (extChartAt (𝓡 3) x₀ '' tsupport η) :=
  hη.hasCompactSupport.isCompact.image_of_continuousOn
    ((continuousOn_extChartAt x₀).mono hη.tsupport_subset)

theorem IsChartCutoff.image_subset (hη : IsChartCutoff x₀ η) :
    extChartAt (𝓡 3) x₀ '' tsupport η ⊆ (extChartAt (𝓡 3) x₀).target := by
  rintro _ ⟨x, hx, rfl⟩
  exact (extChartAt (𝓡 3) x₀).map_source (hη.tsupport_subset hx)

variable [IsManifold (𝓡 3) ∞ Y]

/-- The reading of a smooth family that is cut off in a chart is a smooth family. -/
theorem contDiff_chartExtend_family (hη : IsChartCutoff x₀ η) {u : P → Y → V}
    (hu : IsSmoothFunctionFamily u) :
    ContDiff ℝ ∞ fun q : P × Space => chartExtend (𝓡 3) x₀ (fun x => η x • u q.1 x) q.2 := by
  set K := extChartAt (𝓡 3) x₀ '' tsupport η
  have hK : IsCompact K := hη.isCompact_image
  have hT : IsOpen (extChartAt (𝓡 3) x₀).target := isOpen_extChartAt_target_of_boundaryless x₀
  refine contMDiff_iff_contDiff.1 fun q => ?_
  by_cases hq : q.2 ∈ K
  · have hqT : q.2 ∈ (extChartAt (𝓡 3) x₀).target := hη.image_subset hq
    have hsymm : ContMDiffAt 𝓘(ℝ, P × Space) (𝓡 3) ∞
        (fun q : P × Space => (extChartAt (𝓡 3) x₀).symm q.2) q :=
      ((contMDiffOn_extChartAt_symm (I := 𝓡 3) (n := ∞) x₀).contMDiffAt (hT.mem_nhds hqT)).comp q
        contDiff_snd.contMDiff.contMDiffAt
    have h1 : ContMDiffAt 𝓘(ℝ, P × Space) 𝓘(ℝ, V) ∞ (fun q : P × Space =>
        η ((extChartAt (𝓡 3) x₀).symm q.2) • u q.1 ((extChartAt (𝓡 3) x₀).symm q.2)) q :=
      (hη.contMDiff.contMDiffAt.comp q hsymm).smul ((hu.contMDiffAt).comp q
        ((contDiff_fst.contMDiff.contMDiffAt).prodMk hsymm))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds (hT.mem_nhds hqT)] with r hr
    exact chartExtend_apply x₀ _ hr
  · refine contMDiffAt_const (c := (0 : V)) |>.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.preimage_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds hq)]
      with r hr
    exact chartExtend_eq_zero x₀ (S := tsupport η)
      (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]) hr

variable [FiniteDimensional ℝ P]

/-- Smooth families go to smooth families. -/
theorem isSmoothFunctionFamily_localAverage [CompleteSpace V] (hζ : IsChartCutoff x₀ ζ)
    (hη : IsChartCutoff x₀ η) (hκ : ContDiff ℝ ∞ κ) {u : P → Y → V}
    (hu : IsSmoothFunctionFamily u) :
    IsSmoothFunctionFamily fun p => localAverage x₀ ζ η R κ (u p) := by
  have hG := contDiff_segmentAverage (R := R) hκ (contDiff_chartExtend_family hη hu)
  intro q
  by_cases hq : q.2 ∈ (extChartAt (𝓡 3) x₀).source
  · have hφ : ContMDiffAt (𝓘(ℝ, P).prod (𝓡 3)) 𝓘(ℝ, Space) ∞
        (fun q : P × Y => extChartAt (𝓡 3) x₀ q.2) q :=
      (contMDiffAt_extChartAt' (n := ∞) (by rwa [← extChartAt_source (𝓡 3)])).comp q
        contMDiffAt_snd
    exact (hζ.contMDiff.contMDiffAt.comp q contMDiffAt_snd).smul
      (hG.contMDiff.contMDiffAt.comp q (contMDiffAt_fst.prodMk_space hφ))
  · refine (contMDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
    have h0 : q.2 ∉ tsupport ζ := fun h => hq (hζ.tsupport_subset h)
    filter_upwards [continuousAt_snd.preimage_mem_nhds
      ((isClosed_tsupport ζ).isOpen_compl.mem_nhds h0)] with r hr
    simp [localAverage, image_eq_zero_of_notMem_tsupport hr]

/-- The derivative in the time of a smooth family is a smooth family. -/
theorem IsSmoothFunctionFamily.deriv {u : ℝ → Y → V} (hu : IsSmoothFunctionFamily u) :
    IsSmoothFunctionFamily fun t y => deriv (fun s => u s y) t := by
  have h := ParametricManifoldIntegral.contMDiffOn_fderiv isOpen_univ
    (hu.contMDiffOn (s := univ ×ˢ univ))
  rw [univ_prod_univ, contMDiffOn_univ] at h
  exact h.clm_apply contMDiff_const

/-- The derivative in the time of the reading of a cut off family. -/
theorem fderiv_chartExtend_family (hη : IsChartCutoff x₀ η) {u : ℝ → Y → V}
    (hu : IsSmoothFunctionFamily u) (t : ℝ) (x : Space) :
    fderiv ℝ (fun q : ℝ × Space => chartExtend (𝓡 3) x₀ (fun x => η x • u q.1 x) q.2)
        (t, x) (1, 0) =
      chartExtend (𝓡 3) x₀ (fun y => η y • deriv (fun s => u s y) t) x := by
  have h := (((contDiff_chartExtend_family hη hu).differentiable (by simp)
    (t, x)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).deriv
  rw [← h]
  by_cases hx : x ∈ (extChartAt (𝓡 3) x₀).target
  · have hd : DifferentiableAt ℝ (fun s => u s ((extChartAt (𝓡 3) x₀).symm x)) t :=
      ((hu.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp)) t
    simp only [Function.comp_def, id_eq, chartExtend_apply x₀ _ hx]
    exact deriv_fun_const_smul _ hd
  · simp only [Function.comp_def, id_eq, chartExtend, indicator_of_notMem hx, deriv_const]

/-- Averages commute with the derivative in the time. -/
theorem deriv_localAverage [CompleteSpace V] (hη : IsChartCutoff x₀ η) (hκ : ContDiff ℝ ∞ κ)
    {u : ℝ → Y → V} (hu : IsSmoothFunctionFamily u) (t : ℝ) (y : Y) :
    deriv (fun s => localAverage x₀ ζ η R κ (u s) y) t =
      localAverage x₀ ζ η R κ (fun y => deriv (fun s => u s y) t) y := by
  have hf := contDiff_chartExtend_family hη hu
  have h := ((contDiff_segmentAverage (R := R) hκ hf).differentiable (by simp)
    (t, extChartAt (𝓡 3) x₀ y)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (extChartAt (𝓡 3) x₀ y)))
  rw [fderiv_segmentAverage (R := R) hκ hf] at h
  simp only [fderiv_chartExtend_family hη hu] at h
  refine ((h.const_smul (ζ y)).deriv).trans ?_
  have h0 : segmentAverage R (fun r => fderiv ℝ κ r (0, 0))
      (fun x => chartExtend (𝓡 3) x₀ (fun x => η x • u t x) x) (extChartAt (𝓡 3) x₀ y) = 0 := by
    simp [segmentAverage, Prod.mk_zero_zero]
  rw [h0, zero_add, localAverage]

omit [IsManifold (𝓡 3) ∞ Y] [FiniteDimensional ℝ P] in
/-- A constant family. -/
theorem isSmoothFunctionFamily_const {u : Y → V} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ u) :
    IsSmoothFunctionFamily fun _ : P => u :=
  hu.comp contMDiff_snd

variable {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The support of a derivative. -/
theorem tsupport_frameDeriv_subset (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x) (i : Fin 3)
    (u : Y → V) : tsupport (frameDeriv e i u) ⊆ tsupport u :=
  closure_minimal (fun _ hx => by_contra fun h =>
    hx (frameDeriv_eq_zero_of_notMem_tsupport e i h)) (isClosed_tsupport u)

omit [FiniteDimensional ℝ P] in
/-- The derivatives of a cut-off function along a frame are cut-off functions. -/
theorem IsChartCutoff.frameDeriv (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
    (hη : IsChartCutoff x₀ η) (i : Fin 3) : IsChartCutoff x₀ (frameDeriv e i η) where
  contMDiff := contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hη.contMDiff
  hasCompactSupport := hasCompactSupport_frameDeriv e i hη.hasCompactSupport
  tsupport_subset := (tsupport_frameDeriv_subset e i η).trans hη.tsupport_subset

/-- Coefficients of constant vectors in the frame, read in a chart and cut off. -/
theorem exists_coefficients (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ) (hη : IsChartCutoff x₀ η) :
    ∃ C : Fin 3 → Space × Space → ℝ, (∀ m, ContDiff ℝ ∞ (C m)) ∧
      ∀ u : Y → V, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ u → ∀ z v : Space,
        fderiv ℝ (chartExtend (𝓡 3) x₀ fun y => η y • u y) z v =
          ∑ m, C m (v, z) •
            chartExtend (𝓡 3) x₀ (Manifold.frameDeriv e m fun y => η y • u y) z := by
  have hT : IsOpen (extChartAt (𝓡 3) x₀).target := isOpen_extChartAt_target_of_boundaryless x₀
  obtain ⟨θ, hθ, -, hθs, -, W, -, hKW, hθ1⟩ :=
    DiracSystem.exists_cutoff hη.isCompact_image hT hη.image_subset
  choose c hc hcv using fun l : Fin 3 => exists_coordinates he x₀ (EuclideanSpace.single l (1 : ℝ))
  refine ⟨fun m p => ∑ l, p.1 l * (θ p.2 • c l m p.2), fun m => ?_, fun u hu z v => ?_⟩
  · refine ContDiff.sum fun l _ => ContDiff.mul (by fun_prop) ?_
    exact (DiracSystem.contDiff_smul_of_contDiffOn hT hθ hθs (hc l m)).comp contDiff_snd
  · have hηu : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ fun y => η y • u y := hη.contMDiff.smul hu
    by_cases hz : z ∈ extChartAt (𝓡 3) x₀ '' tsupport η
    · have hzT := hη.image_subset hz
      have hev : (chartExtend (𝓡 3) x₀ fun y => η y • u y) =ᶠ[𝓝 z]
          (fun y => η y • u y) ∘ (extChartAt (𝓡 3) x₀).symm := by
        filter_upwards [hT.mem_nhds hzT] with w hw using chartExtend_apply x₀ _ hw
      have hv : v = ∑ m, (∑ l, v l * c l m z) • chartVectorField (e m) x₀ z := by
        have h1 : v = ∑ l, v l • EuclideanSpace.single l (1 : ℝ) := by
          ext i
          simp [Pi.single_apply]
        simp_rw [Finset.sum_smul, mul_smul]
        rw [Finset.sum_comm]
        simp_rw [← Finset.smul_sum]
        conv_lhs => rw [h1]
        exact Finset.sum_congr rfl fun l _ => by rw [hcv l z hzT]
      rw [hev.fderiv_eq]
      conv_lhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_smul, fderiv_comp_extChartAt_symm_chartVectorField (e m) x₀ hzT
        (hηu.mdifferentiable (by simp) _), chartExtend_apply x₀ _ hzT]
      simp [hθ1 z (hKW hz), Manifold.frameDeriv]
    · have h0 : (chartExtend (𝓡 3) x₀ fun y => η y • u y) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [hη.isCompact_image.isClosed.isOpen_compl.mem_nhds hz] with w hw
        exact chartExtend_eq_zero x₀ (S := tsupport η)
          (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]) hw
      rw [h0.fderiv_eq, fderiv_fun_const]
      refine (Finset.sum_eq_zero fun m _ => ?_).symm
      rw [chartExtend_eq_zero x₀ (S := tsupport η) (fun x hx => ?_) hz, smul_zero]
      refine frameDeriv_eq_zero_of_notMem_tsupport e m fun h => hx ?_
      exact (closure_mono (Function.support_smul_subset_left η u)) h

omit [IsManifold (𝓡 3) ∞ Y] [FiniteDimensional ℝ P] in
/-- Averages vanish off the support of the second cut-off. -/
theorem localAverage_eq_zero {u : Y → V} {y : Y} (hy : y ∉ tsupport ζ) :
    localAverage x₀ ζ η R κ u y = 0 := by
  rw [localAverage, image_eq_zero_of_notMem_tsupport hy, zero_smul]

/-- **The derivative of an average along a frame** is a sum of averages of the function and of its
derivatives. -/
theorem exists_frameDeriv_localAverage [CompleteSpace V]
    (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ) (hζ : IsChartCutoff x₀ ζ) (hη : IsChartCutoff x₀ η)
    (hκ : ContDiff ℝ ∞ κ) (i : Fin 3) :
    ∃ (κ₀ : Space × Space × ℝ → ℝ) (κ₁ : Fin 3 → Space × Space × ℝ → ℝ), ContDiff ℝ ∞ κ₀ ∧
      (∀ m, ContDiff ℝ ∞ (κ₁ m)) ∧ ∀ u : Y → V, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ u → ∀ y,
        frameDeriv e i (localAverage x₀ ζ η R κ u) y =
          localAverage x₀ (frameDeriv e i ζ) η R κ u y + localAverage x₀ ζ η R κ₀ u y +
            ∑ m, (localAverage x₀ ζ (frameDeriv e m η) R (κ₁ m) u y +
              localAverage x₀ ζ η R (κ₁ m) (frameDeriv e m u) y) := by
  have hT : IsOpen (extChartAt (𝓡 3) x₀).target := isOpen_extChartAt_target_of_boundaryless x₀
  obtain ⟨χ, hχ, -, hχs, -, W, -, hKW, hχ1⟩ :=
    DiracSystem.exists_cutoff hζ.isCompact_image hT hζ.image_subset
  obtain ⟨C, hC, hfC⟩ := exists_coefficients (V := V) he hη
  set X : Space → Space := fun x => χ x • chartVectorField (e i) x₀ x
  have hX : ContDiff ℝ ∞ X := DiracSystem.contDiff_smul_of_contDiffOn hT hχ hχs
    (contDiffOn_chartVectorField (contMDiff_totalSpace_of_isLocalFrameOn he i) x₀)
  refine ⟨fun r => fderiv ℝ κ r (X r.1, 0), fun m r => κ r * C m (X r.1, r.1 - r.2.2 • r.2.1),
    (hκ.fderiv_right (by simp)).clm_apply (by fun_prop),
    fun m => hκ.mul ((hC m).comp (by fun_prop)),
    fun u hu y => ?_⟩
  by_cases hy : y ∈ tsupport ζ
  · have hyS := hζ.tsupport_subset hy
    set x := extChartAt (𝓡 3) x₀ y with hx
    have hxT : x ∈ (extChartAt (𝓡 3) x₀).target := (extChartAt (𝓡 3) x₀).map_source hyS
    have hsx : (extChartAt (𝓡 3) x₀).symm x = y := (extChartAt (𝓡 3) x₀).left_inv hyS
    set f := chartExtend (𝓡 3) x₀ fun y => η y • u y with hfdef
    have hf : ContDiff ℝ ∞ f := (contDiff_chartExtend_family hη
      (isSmoothFunctionFamily_const (P := ℝ) hu)).comp (contDiff_const (c := (0 : ℝ)).prodMk
        contDiff_id)
    obtain ⟨hF, hFd⟩ := hasFDerivAt_segmentAverage (R := R) hκ hf
    have hφ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Space) (extChartAt (𝓡 3) x₀) y :=
      mdifferentiableAt_extChartAt (by rwa [← extChartAt_source (𝓡 3)])
    have hFφ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V)
        (fun y => segmentAverage R κ f (extChartAt (𝓡 3) x₀ y)) y :=
      (hF.contMDiff.mdifferentiable (by simp) x).comp y hφ
    have h1 : frameDeriv e i (fun y => segmentAverage R κ f (extChartAt (𝓡 3) x₀ y)) y =
        fderiv ℝ (segmentAverage R κ f) x (X x) := by
      have h := fderiv_comp_extChartAt_symm_chartVectorField (V := V) (e i) x₀ hxT
        (h := fun y => segmentAverage R κ f (extChartAt (𝓡 3) x₀ y)) (by rwa [hsx])
      rw [hsx] at h
      have hev : (fun y => segmentAverage R κ f (extChartAt (𝓡 3) x₀ y)) ∘
          (extChartAt (𝓡 3) x₀).symm =ᶠ[𝓝 x] segmentAverage R κ f := by
        filter_upwards [hT.mem_nhds hxT] with w hw
        rw [Function.comp_apply, (extChartAt (𝓡 3) x₀).right_inv hw]
      rw [hev.fderiv_eq] at h
      simp only [X, hχ1 x (hKW ⟨y, hy, rfl⟩), one_smul]
      exact h.symm
    have h2 : frameDeriv e i (localAverage x₀ ζ η R κ u) y = ζ y •
        fderiv ℝ (segmentAverage R κ f) x (X x) + frameDeriv e i ζ y • segmentAverage R κ f x := by
      rw [← h1]
      exact frameDeriv_fun_smul e i (hζ.contMDiff.mdifferentiable (by simp) y) hFφ
    -- the derivatives of the function in the chart
    set g := fun m => chartExtend (𝓡 3) x₀ fun y => frameDeriv e m η y • u y
    set g' := fun m => chartExtend (𝓡 3) x₀ fun y => η y • frameDeriv e m u y
    have hg : ∀ m, Continuous (g m) := fun m => ((contDiff_chartExtend_family (hη.frameDeriv he m)
      (isSmoothFunctionFamily_const (P := ℝ) hu)).comp (contDiff_const (c := (0 : ℝ)).prodMk
        contDiff_id)).continuous
    have hg' : ∀ m, Continuous (g' m) := fun m => ((contDiff_chartExtend_family hη
      (isSmoothFunctionFamily_const (P := ℝ) (contMDiff_frameDeriv
        (contMDiff_totalSpace_of_isLocalFrameOn he m) hu))).comp
        (contDiff_const (c := (0 : ℝ)).prodMk contDiff_id)).continuous
    have hgg : ∀ m z, chartExtend (𝓡 3) x₀ (frameDeriv e m fun y => η y • u y) z =
        g m z + g' m z := fun m z => by
      by_cases hz : z ∈ (extChartAt (𝓡 3) x₀).target
      · simp only [g, g', chartExtend_apply x₀ _ hz]
        rw [frameDeriv_fun_smul e m (hη.contMDiff.mdifferentiable (by simp) _)
          (hu.mdifferentiable (by simp) _), add_comm]
      · simp only [g, g', chartExtend, indicator_of_notMem hz, add_zero]
    set κ₁ : Fin 3 → Space × Space × ℝ → ℝ := fun m r => κ r * C m (X r.1, r.1 - r.2.2 • r.2.1)
    have hκ₁ : ∀ m, Continuous (κ₁ m) := fun m =>
      hκ.continuous.mul ((hC m).continuous.comp (by fun_prop))
    have h3 : segmentAverage R κ (fun z => fderiv ℝ f z (X x)) x =
        ∑ m, (segmentAverage R (κ₁ m) (g m) x + segmentAverage R (κ₁ m) (g' m) x) := by
      simp only [segmentAverage, ← integral_add (integrableOn_integrand (hκ₁ _) (hg _) x)
        (integrableOn_integrand (hκ₁ _) (hg' _) x)]
      have hint : ∀ m ∈ Finset.univ, Integrable (fun r : Space × ℝ =>
          κ₁ m (x, r) • g m (x - r.2 • r.1) + κ₁ m (x, r) • g' m (x - r.2 • r.1))
          (volume.restrict (segments R)) := fun m _ =>
        (integrableOn_integrand (hκ₁ m) (hg m) x).add (integrableOn_integrand (hκ₁ m) (hg' m) x)
      rw [← integral_finsetSum _ hint]
      refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
      simp only [hfdef, hfC u hu, hgg, Finset.smul_sum, κ₁, mul_smul, smul_add]
    rw [h2, hFd, h3, add_comm, smul_add, Finset.smul_sum, ← add_assoc]
    simp only [smul_add]
    rfl
  · have h0 : localAverage x₀ ζ η R κ u =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport ζ).isOpen_compl.mem_nhds hy] with w hw
      exact localAverage_eq_zero hw
    have h1 : frameDeriv e i (localAverage x₀ ζ η R κ u) y = 0 := by
      rw [frameDeriv, h0.mfderiv_eq, mfderiv_const]
      rfl
    have h2 : y ∉ tsupport (frameDeriv e i ζ) := fun h => hy (tsupport_frameDeriv_subset e i ζ h)
    simp [h1, localAverage_eq_zero hy, localAverage_eq_zero h2]

end FurtherProofs.MonopoleKnot
