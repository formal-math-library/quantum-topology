/-
A co-oriented smooth curve on a compact surface is a finite family of circles.
-/
import Canon.Lemmas.HeegaardFloer.CurveFamily
import Canon.Lemmas.Manifold.OneManifold.Oriented

/-!
# A co-oriented smooth curve on a compact surface is a finite family of circles

Let `X` be a closed subset of a compact Riemann surface that near each of its points is the zero
set of a smooth function with non-vanishing differential, positive exactly on a given set `W` off
`X`.  The sign makes the differentials of two such functions positive multiples of each other, so
a partition of unity gives one smooth function `G` with these properties.  A field in the kernel
of `dG`, turned to the left of the side where `G` increases, is complete, and its orbits through
`X` are finitely many embedded circles that make up `X`.

## Main results

* `FarFloer.Sutured.exists_smoothCircles`: such a set is the union of a family of smooth circles.
-/

open Set Filter Function Topology Bundle
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FarFloer.Sutured

namespace LevelCircles

section Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `g` is non-negative where `f` is positive and both vanish at `a`, the derivative of `g` is
non-negative in the directions in which that of `f` is positive. -/
theorem apply_nonneg_of_eventually {f g : E → ℝ} {a w : E} {L K : E →L[ℝ] ℝ}
    (hf : HasFDerivAt f L a) (hg : HasFDerivAt g K a) (hf0 : f a = 0) (hg0 : g a = 0)
    (h : ∀ᶠ z in 𝓝 a, 0 < f z → 0 ≤ g z) (hw : 0 < L w) : 0 ≤ K w := by
  have hline : HasDerivAt (fun t : ℝ => a + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add a
  have hfd : HasDerivAt (fun t : ℝ => f (a + t • w)) (L w) 0 :=
    hf.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hgd : HasDerivAt (fun t : ℝ => g (a + t • w)) (K w) 0 :=
    hg.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f (a + t • w) → 0 ≤ g (a + t • w) :=
    nhdsWithin_le_nhds ((show Tendsto (fun t : ℝ => a + t • w) (𝓝 0) (𝓝 a) by
      simpa using hline.continuousAt.tendsto).eventually h)
  refine ge_of_tendsto hgd.tendsto_slope_zero_right ?_
  filter_upwards [hfd.tendsto_slope_zero_right.eventually (lt_mem_nhds hw), hnear,
    self_mem_nhdsWithin] with t ht hpos (ht0 : 0 < t)
  simp only [zero_add, zero_smul, add_zero, hf0, hg0, sub_zero, smul_eq_mul] at ht ⊢
  exact mul_nonneg (inv_nonneg.2 ht0.le) (hpos ((mul_pos_iff_of_pos_left (inv_pos.2 ht0)).1 ht))

end Model

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]

/-- The differential of a real function in the preferred coordinate at the point. -/
def differential (G : Y → ℝ) (y : Y) : ℂ →L[ℝ] ℝ :=
  mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) G y

/-- The differential of a real function on a quarter turn of a vector. -/
def turnedDifferential (G : Y → ℝ) (y : Y) : ℂ →L[ℝ] ℝ :=
  (differential G y).comp (ContinuousLinearMap.mul ℝ ℂ Complex.I)

/-- A smooth function read in a chart is smooth. -/
theorem contDiffOn_chart {g : Y → ℝ} {V : Set Y}
    (hg : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ g V) (x : Y) :
    ContDiffOn ℝ ∞ (g ∘ (chartAt ℂ x).symm)
      ((chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' V) :=
  contMDiffOn_iff_contDiffOn.1
    (hg.comp ((contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := (∞ : ℕ∞ω))
      (IsManifold.chart_mem_maximalAtlas x)).mono inter_subset_left) inter_subset_right)

/-- The differential of a function is its derivative in a chart after the coordinate change. -/
theorem differential_eq {G : Y → ℝ} {x y : Y} (hy : y ∈ (chartAt ℂ x).source)
    (hG : DifferentiableAt ℝ (G ∘ (chartAt ℂ x).symm) (chartAt ℂ x y)) :
    differential G y = (fderiv ℝ (G ∘ (chartAt ℂ x).symm) (chartAt ℂ x y)).comp
      (tangentCoordChange 𝓘(ℝ, ℂ) y x y) := by
  have he : G =ᶠ[𝓝 y] (G ∘ (chartAt ℂ x).symm) ∘ chartAt ℂ x :=
    Filter.eventually_of_mem ((chartAt ℂ x).open_source.mem_nhds hy)
      fun z hz => (congrArg G ((chartAt ℂ x).left_inv hz)).symm
  have hc : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ x) y :=
    (contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := (∞ : ℕ∞ω))
      (IsManifold.chart_mem_maximalAtlas x) hy).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp (I'' := 𝓘(ℝ, ℝ)) y hG.mdifferentiableAt hc
  rw [mfderiv_eq_fderiv, mfderiv_chartAt_eq_tangentCoordChange hy] at hcomp
  exact he.mfderiv_eq.trans hcomp

/-- The coordinate changes of a Riemann surface commute with a quarter turn. -/
theorem tangentCoordChange_I_mul {x y z : Y} (hx : z ∈ (chartAt ℂ x).source)
    (hy : z ∈ (chartAt ℂ y).source) (w : ℂ) :
    tangentCoordChange 𝓘(ℝ, ℂ) x y z (Complex.I * w) =
      Complex.I * tangentCoordChange 𝓘(ℝ, ℂ) x y z w := by
  have hR := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℝ, ℂ)) (x := x) (y := y) (z := z)
    ⟨by rwa [extChartAt_source], by rwa [extChartAt_source]⟩
  have hC := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℂ)) (x := x) (y := y) (z := z)
    ⟨by rwa [extChartAt_source], by rwa [extChartAt_source]⟩
  simp only [mfld_simps, hasFDerivWithinAt_univ] at hR hC
  rw [hR.unique (hC.restrictScalars ℝ), ContinuousLinearMap.coe_restrictScalars',
    ← smul_eq_mul, map_smul, smul_eq_mul]

/-- The coordinate changes in the two directions are inverse. -/
theorem tangentCoordChange_comp_symm {x y z : Y} (hx : z ∈ (chartAt ℂ x).source)
    (hy : z ∈ (chartAt ℂ y).source) (w : ℂ) :
    tangentCoordChange 𝓘(ℝ, ℂ) y x z (tangentCoordChange 𝓘(ℝ, ℂ) x y z w) = w :=
  (tangentCoordChange_comp (I := 𝓘(ℝ, ℂ)) (v := w) ⟨⟨by rwa [extChartAt_source],
    by rwa [extChartAt_source]⟩, by rwa [extChartAt_source]⟩).trans
    (tangentCoordChange_self (by rwa [extChartAt_source]))

variable [CompactSpace Y] {X W : Set Y}

/-- A closed co-oriented smooth curve is the regular zero set of one function near itself. -/
theorem exists_levelFunction (hX : IsClosed X)
    (hloc : ∀ x ∈ X, ∃ (V : Set Y) (g : Y → ℝ), IsOpen V ∧ x ∈ V ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ g V ∧ mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) g x ≠ 0 ∧
      ∀ y ∈ V, (y ∈ X ↔ g y = 0) ∧ (y ∈ W ↔ 0 ≤ g y)) :
    ∃ (G : Y → ℝ) (N : Set Y), ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ G ∧ IsOpen N ∧ X ⊆ N ∧
      (∀ y ∈ N, G y = 0 ↔ y ∈ X) ∧ ∀ x ∈ X, differential G x ≠ 0 := by
  classical
  choose V g hV hxV hg hd hsign using hloc
  -- shrink each neighbourhood until the differential vanishes nowhere in the chart of its centre
  let O : X → Set ℂ := fun x => (chartAt ℂ (x : Y)).target ∩ (chartAt ℂ (x : Y)).symm ⁻¹' V x x.2
  have hO : ∀ x : X, IsOpen (O x) := fun x =>
    (chartAt ℂ (x : Y)).isOpen_inter_preimage_symm (hV x x.2)
  have hD : ∀ x : X, ContDiffOn ℝ ∞ (g x x.2 ∘ (chartAt ℂ (x : Y)).symm) (O x) := fun x =>
    contDiffOn_chart (hg x x.2) x
  let U : X → Set Y := fun x => (chartAt ℂ (x : Y)).source ∩ chartAt ℂ (x : Y) ⁻¹'
    (O x ∩ fderiv ℝ (g x x.2 ∘ (chartAt ℂ (x : Y)).symm) ⁻¹' {0}ᶜ)
  have hUopen : ∀ x, IsOpen (U x) := fun x => (chartAt ℂ (x : Y)).isOpen_inter_preimage
    (((hD x).continuousOn_fderiv_of_isOpen (hO x) (by simp)).isOpen_inter_preimage (hO x)
      isOpen_compl_singleton)
  have hUV : ∀ x y, y ∈ U x → y ∈ V x x.2 := fun x y hy => by
    simpa [(chartAt ℂ (x : Y)).left_inv hy.1] using hy.2.1.2
  have hself : ∀ x : X, (x : Y) ∈ U x := fun x => by
    have hmem : chartAt ℂ (x : Y) x ∈ O x := ⟨mem_chart_target ℂ (x : Y), by
      simpa [(chartAt ℂ (x : Y)).left_inv (mem_chart_source ℂ (x : Y))] using hxV x x.2⟩
    refine ⟨mem_chart_source ℂ _, hmem, fun h0 => hd x x.2 ?_⟩
    have hdiff : DifferentiableAt ℝ (g x x.2 ∘ (chartAt ℂ (x : Y)).symm) (chartAt ℂ (x : Y) x) :=
      ((hD x).differentiableOn (by simp)).differentiableAt ((hO x).mem_nhds hmem)
    have h := differential_eq (mem_chart_source ℂ (x : Y)) hdiff
    rw [show fderiv ℝ (g x x.2 ∘ (chartAt ℂ (x : Y)).symm) (chartAt ℂ (x : Y) x) = 0 from h0,
      ContinuousLinearMap.zero_comp] at h
    exact h
  obtain ⟨t, ht⟩ := hX.isCompact.elim_finite_subcover U hUopen
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hself ⟨x, hx⟩⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓘(ℝ, ℂ)) hX
    (fun i : t => U i) (fun i => hUopen i) fun x hx => by
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht hx)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩
  have hsub : ∀ (i : t) y, ρ i y ≠ 0 → y ∈ U i := fun i y hy => hρ i (subset_tsupport _ hy)
  let G : Y → ℝ := fun y => ∑ i : t, ρ i y * g (i : X) (i : X).2 y
  have hterm : ∀ i : t, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ fun y => ρ i y • g (i : X) (i : X).2 y :=
    fun i => ρ.contMDiff_smul fun x hx =>
      (hg _ (i : X).2).contMDiffAt ((hV _ (i : X).2).mem_nhds (hUV _ x (hρ i hx)))
  have hG : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ G := by
    refine contMDiff_finsetSum fun i _ => ?_
    simpa only [smul_eq_mul] using hterm i
  have hsum : ∀ x ∈ X, ∑ i : t, ρ i x = 1 := fun x hx => by
    rw [← finsum_eq_sum_of_fintype]
    exact ρ.sum_eq_one hx
  refine ⟨G, {y | 0 < ∑ i : t, ρ i y}, hG,
    isOpen_lt continuous_const (continuous_finsetSum _ fun i _ => (ρ i).contMDiff.continuous),
    fun x hx => show 0 < ∑ i : t, ρ i x by rw [hsum x hx]; exact one_pos,
    fun y hy => ⟨fun hGy => ?_, fun hyX => ?_⟩, fun x hx => ?_⟩
  · by_contra hyX
    obtain ⟨i₀, -, hi₀⟩ :=
      Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt (show 0 < ∑ i : t, ρ i y from hy))
    have hne : ∀ i : t, ρ i y ≠ 0 → g (i : X) (i : X).2 y ≠ 0 ∧
        (y ∈ W ↔ 0 ≤ g (i : X) (i : X).2 y) := fun i hi =>
      have h := hsign _ (i : X).2 y (hUV _ y (hsub i y hi))
      ⟨fun h0 => hyX (h.1.2 h0), h.2⟩
    have hρpos : 0 < ρ i₀ y := lt_of_le_of_ne (ρ.nonneg i₀ y) (Ne.symm hi₀)
    by_cases hyW : y ∈ W
    · refine absurd hGy (ne_of_gt (Finset.sum_pos' (fun i _ => ?_) ⟨i₀, Finset.mem_univ _,
        mul_pos hρpos (lt_of_le_of_ne ((hne i₀ hi₀).2.1 hyW) (Ne.symm (hne i₀ hi₀).1))⟩))
      by_cases hi : ρ i y = 0
      · simp [hi]
      · exact mul_nonneg (ρ.nonneg i y) ((hne i hi).2.1 hyW)
    · refine absurd hGy (ne_of_lt (Finset.sum_neg' (fun i _ => ?_) ⟨i₀, Finset.mem_univ _,
        mul_neg_of_pos_of_neg hρpos (not_le.1 (mt (hne i₀ hi₀).2.2 hyW))⟩))
      by_cases hi : ρ i y = 0
      · simp [hi]
      · exact mul_nonpos_of_nonneg_of_nonpos (ρ.nonneg i y)
          (not_le.1 (mt (hne i hi).2.2 hyW)).le
  · refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : ρ i y = 0
    · simp [hi]
    · rw [(hsign _ (i : X).2 y (hUV _ y (hsub i y hi))).1.1 hyX, mul_zero]
  -- the differential in the chart of a centre with positive weight
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (s := Finset.univ) (f := fun i : t => ρ i x) (by rw [hsum x hx]; exact one_ne_zero)
  obtain ⟨hxs, hxO, hxD⟩ := hsub i₀ x hi₀
  set φ := chartAt ℂ ((i₀ : X) : Y) with hφ
  set z := φ x with hz
  have hzx : φ.symm z = x := φ.left_inv hxs
  set D : t → ℂ →L[ℝ] ℝ := fun i => fderiv ℝ (g (i : X) (i : X).2 ∘ φ.symm) z with hDdef
  have hgi : ∀ i : t, x ∈ U i → g (i : X) (i : X).2 x = 0 ∧
      HasFDerivAt (g (i : X) (i : X).2 ∘ φ.symm) (D i) z := fun i hi => by
    have hi' := hUV _ x hi
    refine ⟨((hsign _ (i : X).2 x hi').1).1 hx, DifferentiableAt.hasFDerivAt ?_⟩
    exact ((contDiffOn_chart (hg _ (i : X).2) _).differentiableOn (by simp)).differentiableAt
      ((φ.isOpen_inter_preimage_symm (hV _ (i : X).2)).mem_nhds
        ⟨φ.map_source hxs, by simpa [hzx] using hi'⟩)
  have hderiv : ∀ i : t, HasFDerivAt (fun u => ρ i (φ.symm u) * g (i : X) (i : X).2 (φ.symm u))
      (ρ i x • D i) z := fun i => by
    by_cases hi : x ∈ tsupport (ρ i)
    · obtain ⟨h0, h1⟩ := hgi i (hρ i hi)
      have hP : HasFDerivAt (ρ i ∘ φ.symm) (fderiv ℝ (ρ i ∘ φ.symm) z) z :=
        (((contDiffOn_chart (ρ i).contMDiff.contMDiffOn _).differentiableOn
          (by simp)).differentiableAt
          ((φ.isOpen_inter_preimage_symm isOpen_univ).mem_nhds
            ⟨φ.map_source hxs, mem_univ _⟩)).hasFDerivAt
      refine (hP.mul h1).congr_fderiv ?_
      simp [hzx, h0]
    · rw [image_eq_zero_of_notMem_tsupport hi, zero_smul]
      refine (hasFDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq ?_
      have h := (φ.continuousAt_symm (φ.map_source hxs)).eventually
        ((isClosed_tsupport (ρ i)).isOpen_compl.mem_nhds (show φ.symm z ∉ tsupport (ρ i) by
          rwa [hzx]))
      filter_upwards [h] with u hu
      simp [image_eq_zero_of_notMem_tsupport hu]
  have hGd : HasFDerivAt (G ∘ φ.symm) (∑ i : t, ρ i x • D i) z :=
    HasFDerivAt.fun_sum fun i _ => hderiv i
  obtain ⟨w, hw⟩ : ∃ w, 0 < D i₀ w := by
    obtain ⟨u, hu⟩ := DFunLike.ne_iff.1 (show D i₀ ≠ 0 from hxD)
    rcases lt_or_gt_of_ne (show D i₀ u ≠ 0 from hu) with h | h
    · exact ⟨-u, by simpa using h⟩
    · exact ⟨u, h⟩
  have hpos : 0 < (∑ i : t, ρ i x • D i) w := by
    rw [_root_.sum_apply]
    refine Finset.sum_pos' (fun i _ => ?_) ⟨i₀, Finset.mem_univ _, ?_⟩
    · by_cases hi : ρ i x = 0
      · simp [hi]
      refine mul_nonneg (ρ.nonneg i x) ?_
      obtain ⟨h0, h1⟩ := hgi i (hsub i x hi)
      obtain ⟨h0', h1'⟩ := hgi i₀ (hsub i₀ x hi₀)
      refine apply_nonneg_of_eventually h1' h1 (by simpa [hzx] using h0')
        (by simpa [hzx] using h0) ?_ hw
      have hboth : V _ (i : X).2 ∩ V _ (i₀ : X).2 ∈ 𝓝 (φ.symm z) :=
        ((hV _ _).inter (hV _ _)).mem_nhds
          (by rw [hzx]; exact ⟨hUV _ x (hsub i x hi), hUV _ x (hsub i₀ x hi₀)⟩)
      filter_upwards [(φ.continuousAt_symm (φ.map_source hxs)).eventually hboth] with u hu hu'
      exact (hsign _ (i : X).2 _ hu.1).2.1 ((hsign _ (i₀ : X).2 _ hu.2).2.2 hu'.le)
    · exact mul_pos (lt_of_le_of_ne (ρ.nonneg i₀ x) (Ne.symm hi₀)) hw
  intro h0
  have h := differential_eq hxs hGd.differentiableAt
  rw [h0, ← hφ, hGd.fderiv] at h
  have hw' := DFunLike.congr_fun h (tangentCoordChange 𝓘(ℝ, ℂ) ((i₀ : X) : Y) x x w)
  rw [ContinuousLinearMap.comp_apply,
    tangentCoordChange_comp_symm hxs (mem_chart_source ℂ x)] at hw'
  exact hpos.ne hw'

/-- A smooth field in the kernel of the differential, with the increase on its right along `X`. -/
theorem exists_tangentField {G : Y → ℝ} (hG : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ G)
    (hd : ∀ x ∈ X, differential G x ≠ 0) :
    ∃ v : (y : Y) → TangentSpace 𝓘(ℝ, ℂ) y,
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞
        (fun y => (⟨y, v y⟩ : TangentBundle 𝓘(ℝ, ℂ) Y)) ∧
      (∀ y, differential G y (v y) = 0) ∧
      ∀ x ∈ X, turnedDifferential G x (v x) < 0 := by
  let C : Y → Set ℂ := fun y =>
    {w | differential G y w = 0 ∧ (y ∈ X → turnedDifferential G y w < 0)}
  have hconv : ∀ y, Convex ℝ (C y) := fun y w₁ h₁ w₂ h₂ a b ha hb hab => by
    refine ⟨?_, fun hy => ?_⟩
    · show differential G y (a • w₁ + b • w₂) = 0
      rw [map_add, map_smul, map_smul, h₁.1, h₂.1, smul_zero, smul_zero, add_zero]
    exact (convex_halfSpace_lt (turnedDifferential G y).toLinearMap.isLinear 0)
      (h₁.2 hy) (h₂.2 hy) ha hb hab
  have hlocal : ∀ x : Y, ∃ U ∈ 𝓝 x, ∃ w : (y : Y) → TangentSpace 𝓘(ℝ, ℂ) y,
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞
        (fun y => (⟨y, w y⟩ : TangentBundle 𝓘(ℝ, ℂ) Y)) U ∧ ∀ y ∈ U, w y ∈ C y := fun x => by
    set φ := chartAt ℂ x with hφ
    set e := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) x with he
    set f : ℂ → ℝ := G ∘ φ.symm with hf
    let turn : ℂ → ℂ := fun u =>
      ⟨-fderiv ℝ f u Complex.I, fderiv ℝ f u 1⟩
    have hfd : ContDiffOn ℝ ∞ f φ.target :=
      (contDiffOn_chart (hG.contMDiffOn (s := univ)) x).mono fun u hu => ⟨hu, mem_univ _⟩
    have hturn : ContDiffOn ℝ ∞ turn φ.target := by
      have h := hfd.fderiv_of_isOpen φ.open_target (m := (∞ : ℕ∞ω)) le_rfl
      refine (Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn
        ((h.clm_apply (contDiffOn_const (c := Complex.I))).neg.prodMk
          (h.clm_apply (contDiffOn_const (c := (1 : ℂ)))))).congr ?_
      exact fun u _ => rfl
    refine ⟨φ.source, φ.open_source.mem_nhds (mem_chart_source ℂ x),
      fun y => tangentCoordChange 𝓘(ℝ, ℂ) x y y (turn (φ y)), ?_, fun y hy => ?_⟩
    · have hb : e.baseSet = φ.source := rfl
      rw [← hb]
      refine e.contMDiffOn_section_baseSet_iff.2 ?_
      have hc : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (turn ∘ φ) φ.source :=
        hturn.contMDiffOn.comp (contMDiffOn_of_mem_maximalAtlas (I := 𝓘(ℝ, ℂ))
          (IsManifold.chart_mem_maximalAtlas x)) fun y hy => φ.map_source hy
      exact hc.congr fun y hy => tangentCoordChange_comp_symm hy (mem_chart_source ℂ y) _
    have hdiff : DifferentiableAt ℝ f (φ y) :=
      (hfd.differentiableOn (by simp)).differentiableAt (φ.open_target.mem_nhds (φ.map_source hy))
    have hval : ∀ u, differential G y (tangentCoordChange 𝓘(ℝ, ℂ) x y y u) =
        fderiv ℝ f (φ y) u := fun u => by
      rw [differential_eq hy hdiff, ContinuousLinearMap.comp_apply,
        tangentCoordChange_comp_symm hy (mem_chart_source ℂ y)]
    have hre : ∀ u : ℂ, fderiv ℝ f (φ y) u =
        u.re * fderiv ℝ f (φ y) 1 + u.im * fderiv ℝ f (φ y) Complex.I := fun u => by
      have h : u.re • (1 : ℂ) + u.im • Complex.I = u := by simp
      conv_lhs => rw [← h]
      simp only [map_add, map_smul, smul_eq_mul]
    refine ⟨?_, fun hyX => ?_⟩
    · rw [hval, hre]
      simp only [turn]
      ring
    change differential G y (Complex.I * tangentCoordChange 𝓘(ℝ, ℂ) x y y (turn (φ y))) < 0
    rw [← tangentCoordChange_I_mul hy (mem_chart_source ℂ y), hval, hre]
    have hne : fderiv ℝ f (φ y) 1 ≠ 0 ∨ fderiv ℝ f (φ y) Complex.I ≠ 0 := by
      by_contra! h
      refine hd y hyX ?_
      rw [differential_eq hy hdiff, show fderiv ℝ f (φ y) = 0 from
        ContinuousLinearMap.ext fun u => by rw [hre, h.1, h.2]; simp, ContinuousLinearMap.zero_comp]
    simp only [turn, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      zero_sub, zero_add]
    rcases hne with h | h <;> nlinarith [sq_pos_of_ne_zero h,
      mul_self_nonneg (fderiv ℝ f (φ y) 1), mul_self_nonneg (fderiv ℝ f (φ y) Complex.I)]
  obtain ⟨v, hv⟩ := exists_contMDiffSection_forall_mem_convex_of_local 𝓘(ℝ, ℂ)
    (n := (⊤ : ℕ∞)) (F_fiber := ℂ) (TangentSpace 𝓘(ℝ, ℂ) (M := Y)) C hconv hlocal
  exact ⟨fun y => v y, v.contMDiff, fun y => (hv y).1, fun x hx => (hv x).2 hx⟩

variable {G : Y → ℝ} {N : Set Y} {v : (y : Y) → TangentSpace 𝓘(ℝ, ℂ) y} {γ : ℝ → Y}

omit [RiemannSurface Y] [CompactSpace Y] in
/-- An orbit that meets the curve stays in it. -/
theorem mem_of_isMIntegralCurve (hX : IsClosed X) (hG : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ G)
    (hN : IsOpen N) (hXN : X ⊆ N) (hzero : ∀ y ∈ N, G y = 0 ↔ y ∈ X)
    (hker : ∀ y, differential G y (v y) = 0) (hγ : IsMIntegralCurve γ v) {t₀ : ℝ}
    (h₀ : γ t₀ ∈ X) (t : ℝ) : γ t ∈ X := by
  have hconst : ∀ s, HasDerivAt (G ∘ γ) 0 s := fun s => by
    have h := ((hG (γ s)).mdifferentiableAt (by simp)).hasMFDerivAt.comp s (hγ s)
    have h' : HasFDerivAt (G ∘ γ) ((differential G (γ s)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (show ℂ from v (γ s)))) s :=
      hasMFDerivAt_iff_hasFDerivAt.1 h
    refine h'.hasDerivAt.congr_deriv ?_
    show differential G (γ s) ((1 : ℝ) • (show ℂ from v (γ s))) = 0
    rw [one_smul]
    exact hker (γ s)
  have h : ∀ s, G (γ s) = 0 := fun s => by
    rw [← (hzero _ (hXN h₀)).2 h₀]
    exact is_const_of_deriv_eq_zero (fun r => (hconst r).differentiableAt)
      (fun r => (hconst r).deriv) s t₀
  have hpre : γ ⁻¹' X = γ ⁻¹' N := Subset.antisymm (fun s hs => hXN hs)
    fun s hs => (hzero _ hs).1 (h s)
  have hclopen : IsClopen (γ ⁻¹' X) :=
    ⟨hX.preimage hγ.continuous, hpre ▸ hN.preimage hγ.continuous⟩
  exact eq_univ_iff_forall.1 (hclopen.eq_univ ⟨t₀, h₀⟩) t

omit [CompactSpace Y] in
/-- The velocity of an orbit in a chart at its point. -/
theorem hasDerivAt_chart (hγ : IsMIntegralCurve γ v) (t : ℝ) :
    HasDerivAt (fun s => chartAt ℂ (γ t) (γ s)) (v (γ t)) t := by
  have hc : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ (γ t)) (γ t)
      (tangentCoordChange 𝓘(ℝ, ℂ) (γ t) (γ t) (γ t)) := by
    have h : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ (γ t)) (γ t) :=
      (contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := (∞ : ℕ∞ω))
        (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source ℂ _)).mdifferentiableAt (by simp)
    rw [← mfderiv_chartAt_eq_tangentCoordChange (mem_chart_source ℂ (γ t))]
    exact h.hasMFDerivAt
  have h' : HasFDerivAt (fun s => chartAt ℂ (γ t) (γ s))
      ((tangentCoordChange 𝓘(ℝ, ℂ) (γ t) (γ t) (γ t)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (show ℂ from v (γ t)))) t :=
    hasMFDerivAt_iff_hasFDerivAt.1 (hc.comp t (hγ t))
  refine h'.hasDerivAt.congr_deriv ?_
  show tangentCoordChange 𝓘(ℝ, ℂ) (γ t) (γ t) (γ t) ((1 : ℝ) • (v (γ t) : ℂ)) = v (γ t)
  rw [one_smul]
  exact tangentCoordChange_self (mem_extChartAt_source _)

omit [CompactSpace Y] in
/-- An orbit covers a neighbourhood in the curve of each of its points. -/
theorem image_mem_nhdsWithin (hG : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ G) (hXN : X ⊆ N)
    (hzero : ∀ y ∈ N, G y = 0 ↔ y ∈ X)
    (hv : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞
      (fun y => (⟨y, v y⟩ : TangentBundle 𝓘(ℝ, ℂ) Y)))
    (hker : ∀ y, differential G y (v y) = 0)
    (hside : ∀ x ∈ X, turnedDifferential G x (v x) < 0)
    (hγ : IsMIntegralCurve γ v) (hγX : ∀ t, γ t ∈ X) {t₀ : ℝ} {O : Set ℝ} (hO : O ∈ 𝓝 t₀) :
    γ '' O ∈ 𝓝[X] γ t₀ := by
  set p := γ t₀ with hp
  set φ := chartAt ℂ p with hφ
  set b : ℂ := v p with hb
  have hps : p ∈ φ.source := mem_chart_source ℂ p
  have hfd : ContDiffOn ℝ ∞ (G ∘ φ.symm) φ.target :=
    (contDiffOn_chart (hG.contMDiffOn (s := univ)) p).mono fun u hu => ⟨hu, mem_univ _⟩
  have hf : ContDiffAt ℝ ∞ (G ∘ φ.symm) (φ p) :=
    hfd.contDiffAt (φ.open_target.mem_nhds (φ.map_source hps))
  set L := fderiv ℝ (G ∘ φ.symm) (φ p) with hL
  have hLd : ∀ u, differential G p u = L u := fun u => by
    rw [differential_eq hps (hf.differentiableAt (by simp)), ContinuousLinearMap.comp_apply,
      tangentCoordChange_self (mem_extChartAt_source _)]
  have hLI : L (Complex.I * b) < 0 := hLd _ ▸ hside p (hγX t₀)
  have hLb : L b = 0 := hLd b ▸ hker p
  have hb0 : b ≠ 0 := fun h => by simp [h] at hLI
  -- straighten the curve by the function and the component along the field
  set ℓ : ℂ →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (conj b)) with hℓ
  have hℓb : ℓ b = ‖b‖ ^ 2 := by simp [hℓ, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  set A : ℂ →L[ℝ] ℝ × ℝ := ℓ.prod L with hA
  have hinj : Injective A := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have h1 : ℓ u = 0 := congrArg Prod.fst hu
    have h2 : L u = 0 := congrArg Prod.snd hu
    obtain ⟨s, r, rfl⟩ : ∃ s r : ℝ, u = s • b + r • (Complex.I * b) :=
      ⟨(u / b).re, (u / b).im, by
        rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, ← add_mul, Complex.re_add_im,
          div_mul_cancel₀ _ hb0]⟩
    have hℓI : ℓ (Complex.I * b) = 0 := by simp [hℓ]; ring
    simp only [map_add, map_smul, hℓI, hℓb, hLb, smul_eq_mul, mul_zero, add_zero, zero_add,
      mul_eq_zero, pow_eq_zero_iff two_ne_zero, norm_eq_zero, hb0, hLI.ne, or_false] at h1 h2
    simp [h1, h2]
  have hsurj : Surjective A := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_prod, Complex.finrank_real_complex]) (f := A.toLinearMap)).1 hinj
  let A' : ℂ ≃L[ℝ] ℝ × ℝ :=
    (LinearEquiv.ofBijective A.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  have hΦ : HasStrictFDerivAt (fun u => (ℓ u, G (φ.symm u))) (A' : ℂ →L[ℝ] ℝ × ℝ) (φ p) :=
    (ℓ.hasStrictFDerivAt.prodMk (hf.hasStrictFDerivAt (by simp))).congr_fderiv
      (ContinuousLinearMap.ext fun _ => rfl)
  set P := hΦ.toOpenPartialHomeomorph _ with hP
  -- the component along the field is open on the orbit
  have hsm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ t₀ :=
    Manifold.contMDiff_of_isMIntegralCurve (n := (⊤ : ℕ∞)) hγ hv t₀
  have hchart : ContDiffAt ℝ ∞ (fun s => φ (γ s)) t₀ :=
    contMDiffAt_iff_contDiffAt.1
      ((contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := (∞ : ℕ∞ω))
        (IsManifold.chart_mem_maximalAtlas _) hps).comp t₀ hsm)
  have ha : HasStrictDerivAt (fun s => ℓ (φ (γ s))) (ℓ b) t₀ :=
    (ℓ.contDiff.contDiffAt.comp t₀ hchart).hasStrictDerivAt'
      (ℓ.hasFDerivAt.comp_hasDerivAt t₀ (hasDerivAt_chart hγ t₀)) (by simp)
  have hsrc : ∀ᶠ s in 𝓝 t₀, γ s ∈ φ.source ∧ φ (γ s) ∈ P.source :=
    (hγ.continuous.continuousAt.eventually_mem (φ.open_source.mem_nhds hps)).and
      (hchart.continuousAt.eventually_mem
        (P.open_source.mem_nhds hΦ.mem_toOpenPartialHomeomorph_source))
  obtain ⟨O', hO', hO'sub⟩ := Filter.eventually_iff_exists_mem.1 (hsrc.and hO)
  have hopen : (fun s => ℓ (φ (γ s))) '' O' ∈ 𝓝 (ℓ (φ p)) := by
    rw [← ha.map_nhds_eq (by rw [hℓb]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 hb0))]
    exact image_mem_map hO'
  have hφc : ContinuousAt φ p := φ.continuousAt hps
  have hnear : ∀ᶠ y in 𝓝 p, y ∈ φ.source ∧ φ y ∈ P.source ∧
      ℓ (φ y) ∈ (fun s => ℓ (φ (γ s))) '' O' :=
    Filter.Eventually.and (φ.open_source.mem_nhds hps) ((hφc.eventually_mem
      (P.open_source.mem_nhds hΦ.mem_toOpenPartialHomeomorph_source)).and
        ((ℓ.continuous.continuousAt.comp hφc).eventually_mem hopen))
  filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with y ⟨hys, hyP, s, hs, hys'⟩ hyX
  obtain ⟨⟨hss, hsP⟩, hsO⟩ := hO'sub s hs
  refine ⟨s, hsO, φ.injOn hss hys (P.injOn hsP hyP ?_)⟩
  simp only [hP, hΦ.toOpenPartialHomeomorph_coe, φ.left_inv hss, φ.left_inv hys]
  rw [(hzero _ (hXN (hγX s))).2 (hγX s), (hzero _ (hXN hyX)).2 hyX]
  exact Prod.ext hys' rfl

end LevelCircles

open LevelCircles HeegaardFloer.CurveFamily

/-- **A co-oriented smooth curve on a compact surface is a family of smooth circles.**  A closed
set that near each point is the zero set of a smooth function with non-vanishing differential,
which is non-negative exactly on `W`, is the union of finitely many disjoint embedded smooth
circles. -/
theorem exists_smoothCircles {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [RiemannSurface Y] [CompactSpace Y] {X W : Set Y} (hX : IsClosed X)
    (hloc : ∀ x ∈ X, ∃ (V : Set Y) (g : Y → ℝ), IsOpen V ∧ x ∈ V ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ g V ∧ mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) g x ≠ 0 ∧
      ∀ y ∈ V, (y ∈ X ↔ g y = 0) ∧ (y ∈ W ↔ 0 ≤ g y)) :
    ∃ (n : ℕ) (c : Fin n → Circle → Y), IsCurveFamily c ∧
      (∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c i (Circle.exp θ)) ∧
      ⋃ i, range (c i) = X := by
  classical
  obtain ⟨G, N, hG, hN, hXN, hzero, hd⟩ := exists_levelFunction hX hloc
  obtain ⟨v, hv, hker, hside⟩ := exists_tangentField hG hd
  have hv1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent 1
      (fun y => (⟨y, v y⟩ : TangentBundle 𝓘(ℝ, ℂ) Y)) := hv.of_le (by simp)
  have hv0 : ∀ x ∈ X, v x ≠ 0 := fun x hx h => by
    exact (hside x hx).ne ((congrArg (turnedDifferential G x) h).trans (map_zero _))
  choose γ hγ₀ hγ using fun y : Y => Manifold.exists_isMIntegralCurve_of_compactSpace hv1 y
  have hstay : ∀ x ∈ X, ∀ t, γ x t ∈ X := fun x hx =>
    mem_of_isMIntegralCurve hX hG hN hXN hzero hker (hγ x) ((hγ₀ x).symm ▸ hx : γ x 0 ∈ X)
  have hcover : ∀ x ∈ X, ∀ (t₀ : ℝ) {O : Set ℝ}, O ∈ 𝓝 t₀ →
      γ x '' O ∈ 𝓝[X] γ x t₀ := fun x hx t₀ _ hO =>
    image_mem_nhdsWithin hG hXN hzero hv hker hside (hγ x) (hstay x hx) hO
  have hmeet : ∀ x y z, z ∈ range (γ x) → z ∈ range (γ y) → range (γ x) = range (γ y) := by
    rintro x y _ ⟨s, rfl⟩ ⟨t, ht⟩
    have heq : γ y ∘ (· + t) = γ x ∘ (· + s) :=
      isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) hv1 ((hγ y).comp_add t)
        ((hγ x).comp_add s) (by simp [ht])
    have h := congrArg range heq
    rwa [(add_right_surjective t).range_comp, (add_right_surjective s).range_comp, eq_comm] at h
  have hnhds : ∀ x ∈ X, ∀ z ∈ range (γ x), range (γ x) ∈ 𝓝[X] z := by
    rintro x hx _ ⟨t, rfl⟩
    simpa [image_univ] using hcover x hx t univ_mem
  have hcompact : ∀ x ∈ X, IsCompact (range (γ x)) := fun x hx => by
    refine (isClosed_iff_clusterPt.2 fun z hz => ?_).isCompact
    have hzX : z ∈ X := hX.closure_subset_iff.2 (range_subset_iff.2 (hstay x hx))
      (mem_closure_iff_clusterPt.2 hz)
    obtain ⟨U, hU, hzU, hUsub⟩ := mem_nhdsWithin.1 (hnhds z hzX z ⟨0, hγ₀ z⟩)
    obtain ⟨w, hwU, t, rfl⟩ := mem_closure_iff.1 (mem_closure_iff_clusterPt.2 hz) U hU hzU
    rw [hmeet x z _ ⟨t, rfl⟩ (hUsub ⟨hwU, hstay x hx t⟩)]
    exact ⟨0, hγ₀ z⟩
  have hninj : ∀ x ∈ X, ¬ Injective (γ x) := fun x hx hinj => by
    have hopen : IsOpenMap (rangeFactorization (γ x)) := IsOpenMap.of_nhds_le fun t => by
      intro S hS
      obtain ⟨O, hO, hOS⟩ : ∃ O ∈ 𝓝 t, rangeFactorization (γ x) '' O ⊆ S :=
        ⟨_, hS, image_preimage_subset _ _⟩
      rw [nhds_subtype, mem_comap]
      obtain ⟨U, hU, hUsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hcover x hx t hO)
      refine ⟨U, hU, fun w hw => hOS ?_⟩
      obtain ⟨s, rfl⟩ := rangeFactorization_surjective (f := γ x) w
      obtain ⟨s', hs', he⟩ := hUsub ⟨hw, hstay x hx s⟩
      exact ⟨s', hs', Subtype.ext he⟩
    let e : ℝ ≃ₜ range (γ x) := (Equiv.ofBijective _ ⟨fun a b h => hinj (congrArg Subtype.val h),
      rangeFactorization_surjective⟩).toHomeomorphOfContinuousOpen
        ((hγ x).continuous.subtype_mk _) hopen
    have := isCompact_iff_compactSpace.1 (hcompact x hx)
    exact not_compactSpace_iff.2 inferInstance e.symm.compactSpace
  -- finitely many orbits make up the curve
  have hopen : ∀ x : X, ∃ U : Set Y, IsOpen U ∧ (x : Y) ∈ U ∧ U ∩ X ⊆ range (γ x) :=
    fun x => mem_nhdsWithin.1 (hnhds x x.2 x ⟨0, hγ₀ _⟩)
  choose U hU hxU hUsub using hopen
  obtain ⟨t, ht⟩ := hX.isCompact.elim_finite_subcover U hU
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  let orbits : Finset (Set Y) := t.image fun x : X => range (γ x)
  let orbit : Fin orbits.card → Set Y := fun i => (orbits.equivFin.symm i).1
  have horbit : ∀ i, ∃ x ∈ X, range (γ x) = orbit i := fun i => by
    obtain ⟨x, -, hx⟩ := Finset.mem_image.1 (orbits.equivFin.symm i).2
    exact ⟨x, x.2, hx⟩
  choose base hbase hrange using horbit
  have hperiod : ∀ i, ∃ T > (0 : ℝ), ∀ s r, γ (base i) s = γ (base i) r ↔
      ∃ k : ℤ, s - r = k * T := fun i =>
    Manifold.exists_pos_forall_eq_iff_of_isMIntegralCurve (hγ _) hv1
      (by rw [hγ₀]; exact hv0 _ (hbase i)) (hninj _ (hbase i))
  choose T hT hper using hperiod
  -- each orbit run at the speed for which its period is a turn
  let a : Fin orbits.card → ℝ := fun i => T i / (2 * Real.pi)
  have ha : ∀ i, 0 < a i := fun i => div_pos (hT i) Real.two_pi_pos
  have haT : ∀ i, a i * (2 * Real.pi) = T i := fun i => div_mul_cancel₀ _ Real.two_pi_pos.ne'
  let line : Fin orbits.card → ℝ → Y := fun i => γ (base i) ∘ (· * a i)
  have hlinePer : ∀ i, Periodic (line i) (2 * Real.pi) := fun i θ => by
    refine (hper i _ _).2 ⟨1, ?_⟩
    rw [← haT i]
    push_cast
    ring
  have hlineInj : ∀ i s r, line i s = line i r → ∃ k : ℤ, s - r = k * (2 * Real.pi) := by
    intro i s r h
    obtain ⟨k, hk⟩ := (hper i _ _).1 h
    refine ⟨k, mul_right_cancel₀ (ha i).ne' ?_⟩
    rw [← haT i] at hk
    linear_combination hk
  let c : Fin orbits.card → Circle → Y := fun i => Manifold.circleDescent (line i)
  have hexp : ∀ i θ, c i (Circle.exp θ) = line i θ := fun i =>
    Manifold.circleDescent_exp (hlinePer i)
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c i (Circle.exp θ) := fun i => by
    simp only [hexp]
    exact (Manifold.contMDiff_of_isMIntegralCurve (n := (⊤ : ℕ∞)) (hγ _) hv).comp
      (contDiff_id.mul contDiff_const).contMDiff
  have hrangec : ∀ i, range (c i) = orbit i := fun i => by
    rw [← hrange i, ← Circle.exp_surjective.range_comp (c i),
      show c i ∘ Circle.exp = line i from funext (hexp i)]
    exact Surjective.range_comp (fun r => ⟨r / a i, div_mul_cancel₀ r (ha i).ne'⟩) _
  have hvel : ∀ i s, HeegaardFloer.velocity (c i) s ≠ 0 := fun i s => by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
    have h1 := hasDerivAt_velocity ((hsm i).of_le (by simp)) θ
    simp only [hexp, line, comp_apply] at h1
    have h2 := (hasDerivAt_chart (hγ (base i)) (θ * a i)).scomp θ
      ((hasDerivAt_id θ).mul_const (a i))
    simp only [id_eq, one_mul, Function.comp_def] at h2
    rw [h1.unique h2]
    exact smul_ne_zero (ha i).ne' (hv0 _ (hstay _ (hbase i) _))
  refine ⟨orbits.card, c, ⟨fun i => Manifold.injective_circleDescent (hlineInj i), ?_,
    fun i => (hsm i).of_le (by simp), hvel⟩, hsm, ?_⟩
  · intro i j hij
    refine disjoint_left.2 fun z hzi hzj => hij (orbits.equivFin.symm.injective (Subtype.ext ?_))
    simp only [comp_apply, hrangec, ← hrange] at hzi hzj
    exact (hrange i).symm.trans ((hmeet _ _ z hzi hzj).trans (hrange j))
  · simp only [hrangec]
    refine Subset.antisymm (iUnion_subset fun i => ?_) fun y hy => ?_
    · rw [← hrange i]
      exact range_subset_iff.2 (hstay _ (hbase i))
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht hy)
    refine mem_iUnion.2 ⟨orbits.equivFin ⟨_, Finset.mem_image_of_mem _ hx⟩, ?_⟩
    simpa [orbit] using hUsub x ⟨hyx, hy⟩

end FarFloer.Sutured

end
