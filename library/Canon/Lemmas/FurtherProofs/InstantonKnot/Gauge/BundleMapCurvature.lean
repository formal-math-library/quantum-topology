/-
Maps of bundles over isometries carry curvatures and divergences.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BySections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CarryIsometry
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.RecentreCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.RegaugeDivergence

/-!
# Maps of bundles over isometries

Let an isomorphism of two bundles of quaternion algebras be given over an isometry.  It carries the
connections of one bundle to those of the other one, up to the difference of the reference
connections, and curvatures and divergences correspond.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsBundleMap.curvature_eq`: curvatures.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsBundleMap.divergence_eq`: covariant divergences.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology MeasureTheory Matrix
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.IsBundleMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {j : OpenPartialHomeomorph N M} {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {x : N}

section Forms

variable {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {B : N → Matrix (Fin n) (Fin n) ℝ}
  {b : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (h : IsBundleMap F' F j U B b)
include h

/-- After a change of the frames and of the identifications of the fibres the frames and the fibres
correspond. -/
private theorem exists_regauge
    (hB : ∀ x ∈ j.source, B x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    ∃ (S : M → Matrix (Fin n) (Fin n) ℝ)
      (hS : ∀ y, S y ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
      (hm : ∀ i l, Measurable[borel M] fun y => S y i l) (V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      (∀ k p, @Measurable M ℍ[ℝ] (borel M) (borel ℍ[ℝ]) fun y => F.turn k y ((V y).symm p)) ∧
        (∀ y p q, V y (p * q) = V y p * V y q) ∧ T'.IsIdentification (T.regauge S hS hm) j ∧
          ∀ x ∈ j.source, S (j x) = B x ∧ V (j x) = (U x).symm := by
  classical
  obtain ⟨S, hS, hm, hT, -⟩ := MetricFrame.IsIsometry.exists_regauge (T' := T') (T := T) (j := j)
    ⟨h.contMDiffOn, h.contMDiffOn_symm, fun x hx => ⟨B x, hB x hx, fun i => h.mfderiv_frame i hx⟩⟩
  let V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := fun y =>
    if y ∈ j.target then (U (j.symm y)).symm else .refl ℝ ℍ[ℝ]
  refine ⟨S, hS, hm, V, fun k p => ?_, fun y p q => ?_, hT, fun x hx => ⟨?_, ?_⟩⟩
  · obtain ⟨w, hw, hw1⟩ := MetricBundle.measurable_of_isCovered h.isCovered p
    borelize M ℍ[ℝ]
    have h2 : (fun y => (V y).symm p) = fun y => if y ∈ j.target then w y else p :=
      funext fun y => by
        by_cases hy : y ∈ j.target
        · simp only [V, if_pos hy, hw1 y hy, LinearIsometryEquiv.symm_symm]
        · simp only [V, if_neg hy]
          rfl
    have h1 : Measurable fun y => (V y).symm p := by
      rw [h2]
      exact hw.ite j.open_target.measurableSet measurable_const
    exact (F.stronglyMeasurable_turn k h1.stronglyMeasurable).measurable
  · by_cases hy : y ∈ j.target
    · simp only [V, if_pos hy]
      exact (U (j.symm y)).injective (by simp [h.map_mul])
    · simp only [V, if_neg hy]
      rfl
  · exact T.eq_of_sum_smul_frame_eq fun i =>
      (hT.mfderiv_frame i x hx).symm.trans (h.mfderiv_frame i hx)
  · simp only [V, if_pos (j.map_source hx), j.left_inv hx]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [T2Space N]

/-- A connection which is the difference of the reference connections near a point. -/
private theorem exists_isConnection (hx : x ∈ j.source) :
    ∃ b', F'.IsConnection b' ∧ b' =ᶠ[𝓝 x] b := by
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I') x).mem_iff.1
    (j.open_source.mem_nhds hx)
  refine ⟨fun y => f y • b y, ⟨MetricBundle.isSmooth_iff.2 fun y => ?_, fun y i => ?_⟩, ?_⟩
  · by_cases hy : y ∈ j.source
    · exact MetricBundle.IsSmoothAt.smul (f.contMDiff y) (h.isSmoothAt_shift hy)
    · refine (MetricBundle.isSmooth_zero.isSmoothAt y).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 (mt (@hf y) hy)] with z hz
      rw [hz, Pi.zero_apply, zero_smul, Pi.zero_apply]
  · rw [PiLp.smul_apply, Quaternion.re_smul, h.re_eq_zero, smul_zero]
  · filter_upwards [f.eventuallyEq_one] with y hy
    rw [hy, Pi.one_apply, one_smul]

/-- Near each point the map of bundles is an identification of other descriptions. -/
theorem exists_isIdentification
    (hB : ∀ x ∈ j.source, B x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) (hx : x ∈ j.source) :
    ∃ (S : M → Matrix (Fin n) (Fin n) ℝ)
      (hS : ∀ y, S y ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
      (hm : ∀ i l, Measurable[borel M] fun y => S y i l) (V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (hV : ∀ k p, @Measurable M ℍ[ℝ] (borel M) (borel ℍ[ℝ]) fun y => F.turn k y ((V y).symm p))
      (hVmul : ∀ y p q, V y (p * q) = V y p * V y q) (b' : N → PiLp 2 fun _ : Fin n => ℍ[ℝ])
      (hb' : F'.IsConnection b') (s : Set N) (hs : IsOpen s), x ∈ (j.restrOpen s hs).source ∧
        b' =ᶠ[𝓝 x] b ∧ (∀ x ∈ j.source, S (j x) = B x ∧ V (j x) = (U x).symm) ∧
          (F'.recentre hb'.1).IsIdentification (F.regauge hS hm V hV hVmul).toMetricBundle
            (j.restrOpen s hs) := by
  obtain ⟨S, hS, hm, V, hV, hVmul, hT, hSV⟩ := h.exists_regauge hB
  obtain ⟨b', hb', hbb'⟩ := h.exists_isConnection hx
  obtain ⟨s, hbs, hs, hxs⟩ := eventually_nhds_iff.1 hbb'
  refine ⟨S, hS, hm, V, hV, hVmul, b', hb', s, hs, ⟨hx, hxs⟩, hbb', hSV,
    MetricBundle.isIdentification_of_forall ⟨hT.contMDiffOn.mono inter_subset_left,
      hT.contMDiffOn_symm.mono inter_subset_left, fun i y hy => hT.mfderiv_frame i y hy.1⟩
        fun φ y hy hφ => ?_⟩
  set φ₀ : M → ℍ[ℝ] := fun z => (V z).symm (φ z)
  have h1 : φ = fun z => V z (φ₀ z) := funext fun z => ((V z).apply_symm_apply _).symm
  have h2 : F.IsSmoothAt φ₀ (j y) := hφ
  have h3 : φ ∘ j =ᶠ[𝓝 y] fun z => (U z).symm (φ₀ (j z)) := by
    filter_upwards [j.open_source.mem_nhds hy.1] with z hz
    rw [← (hSV z hz).2]
    exact congrFun h1 (j z)
  refine ⟨(h.isSmoothAt_comp hy.1 h2).congr_of_eventuallyEq h3, fun i => ?_⟩
  have h4 : (F.regauge hS hm V hV hVmul).deriv i φ (j y) =
      (U y).symm (∑ l, B y i l • F.deriv l φ₀ (j y)) := by
    rw [← (hSV y hy.1).2, ← (hSV y hy.1).1, h1]
    exact F.toMetricBundle.deriv_regauge hS hm V hV i φ₀ (j y)
  have h5 : (φ ∘ j) y = (U y).symm (φ₀ (j y)) := h3.eq_of_nhds
  show (F'.recentre hb'.1).deriv i (φ ∘ j) y = (F.regauge hS hm V hV hVmul).deriv i φ (j y)
  rw [deriv_recentre, MetricBundle.deriv_congr_of_eventuallyEq h3, h.deriv_comp i hy.1 h2.isDiffAt,
    hbs y hy.2, h5, h4, sub_add_cancel]

/-- **Divergences correspond.** -/
theorem divergence_eq (hB : ∀ x ∈ j.source, B x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hx : x ∈ j.source) {a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (ha : F.forms.IsDiffAt a (j x)) :
    F'.divergence (fun y => formMap (B y) (U y).symm (a (j y))) x =
      (U x).symm (F.divergence a (j x)) - ∑ i, ⁅b x i, formMap (B x) (U x).symm (a (j x)) i⁆ := by
  obtain ⟨S, hS, hm, V, hV, hVmul, b', hb', s, hs, hxs, hbb', hSV, h1⟩ :=
    h.exists_isIdentification hB hx
  set a₁ : M → PiLp 2 fun _ : Fin n => ℍ[ℝ] := fun z => WithLp.toLp 2 fun i =>
    V z (∑ l, S z i l • a z l)
  have h2 : a₁ ∘ j.restrOpen s hs =ᶠ[𝓝 x] fun y => formMap (B y) (U y).symm (a (j y)) := by
    filter_upwards [j.open_source.mem_nhds hx] with y hy
    show a₁ (j y) = _
    simp only [a₁, (hSV y hy).1, (hSV y hy).2]
    exact PiLp.ext fun i => (formMap_apply_eq _ _ _ i).symm
  have h3 : (F.regauge hS hm V hV hVmul).forms.IsDiffAt a₁ (j x) :=
    (F.toMetricBundle.isDiffAt_forms_regauge hS hm V hV).2 ha
  have h4 := h1.divergence_comp hxs h3
  have h5 : (F.regauge hS hm V hV hVmul).divergence a₁ (j x) = (U x).symm (F.divergence a (j x)) :=
    (F.toMetricBundle.divergence_regauge hS hm V hV ha).trans (by rw [(hSV x hx).2])
  rw [divergence_recentre, h2.eq_of_nhds, hbb'.eq_of_nhds] at h4
  refine eq_sub_of_add_eq (Eq.trans ?_ (h4.trans h5))
  simp only [MetricBundle.divergence, MetricBundle.deriv_congr_of_eventuallyEq h2]

end Forms

section Curvature

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [T2Space N] [BoundarylessManifold I M]
  [BoundarylessManifold I' N]

section

variable {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {B : N → Matrix (Fin n) (Fin n) ℝ}
  {b : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- **Curvatures correspond.** -/
theorem curvature_eq (h : IsBundleMap F' F j U B b)
    (hB : ∀ x ∈ j.source, B x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) (hx : x ∈ j.source)
    {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.forms.IsDiffAt A (j x)) (i m : Fin n) :
    F'.curvature (fun y => formMap (B y) (U y).symm (A (j y)) + b y) i m x =
      (U x).symm (∑ k, ∑ l, (B x i k * B x m l) • F.curvature A k l (j x)) := by
  obtain ⟨S, hS, hm, V, hV, hVmul, b', hb', s, hs, hxs, hbb', hSV, h1⟩ :=
    h.exists_isIdentification hB hx
  have h2 : b' + turnForm S V A ∘ j.restrOpen s hs =ᶠ[𝓝 x]
      fun y => formMap (B y) (U y).symm (A (j y)) + b y := by
    filter_upwards [j.open_source.mem_nhds hx, hbb'] with y hy hy'
    rw [Pi.add_apply, hy', add_comm]
    show turnForm S V A (j y) + b y = _
    simp only [turnForm, (hSV y hy).1, (hSV y hy).2]
    exact congrArg (· + b y) (PiLp.ext fun i => (formMap_apply_eq _ _ _ i).symm)
  have h3 : (F.regauge hS hm V hV hVmul).forms.IsDiffAt (turnForm S V A) (j x) :=
    (F.toMetricBundle.isDiffAt_forms_regauge hS hm V hV).2 hA
  have h4 := curvature_comp h1 hxs h3 i m
  rw [curvature_recentre hb', curvature_congr h2] at h4
  refine h4.trans ((F.curvature_regauge hS hm V hV hVmul A i m (j x)).trans ?_)
  rw [(hSV x hx).1, (hSV x hx).2]

end

variable {T : MetricFrame I M 4} {T' : MetricFrame I' N 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {B : N → Matrix (Fin 4) (Fin 4) ℝ}
  {b : N → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} (h : IsBundleMap F' F j U B b)
  (hB : ∀ x ∈ j.source, B x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (hx : x ∈ j.source)
  {A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} (hA : F.forms.IsDiffAt A (j x))
include h hB hx hA

/-- **Self-dual parts correspond.** -/
theorem selfDualCurvature_eq (i : Fin 3) :
    F'.selfDualCurvature (fun y => formMap (B y) (U y).symm (A (j y)) + b y) i x =
      (U x).symm (∑ k, PropertyP.selfDualTurn (B x) i k • F.selfDualCurvature A k (j x)) := by
  have h1 := PropertyP.selfDual_rotated_eq (hB x hx)
    (F := fun p q => F.curvature A p q (j x)) (fun p q => F.curvature_swap A p q (j x)) i
  refine Eq.trans ?_ (congrArg (U x).symm h1)
  simp only [selfDualCurvature, h.curvature_eq hB hx hA, PropertyP.selfDual, PropertyP.rotated,
    map_add]

/-- The densities of the energy correspond. -/
theorem energyDensity_eq :
    F'.energyDensity (fun y => formMap (B y) (U y).symm (A (j y)) + b y) x =
      F.energyDensity A (j x) :=
  energyDensity_eq_of_curvature (hB x hx) (h.curvature_eq hB hx hA)

/-- The densities of the charge correspond. -/
theorem chargeDensity_eq :
    F'.chargeDensity (fun y => formMap (B y) (U y).symm (A (j y)) + b y) x =
      F.chargeDensity A (j x) :=
  chargeDensity_eq_of_curvature (hB x hx) (h.curvature_eq hB hx hA)

end Curvature

end FurtherProofs.InstantonKnot.QuaternionBundle.IsBundleMap
