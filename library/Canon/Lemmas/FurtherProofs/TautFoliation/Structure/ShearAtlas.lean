/-
Atlases whose changes of charts shift the last coordinate by functions of the other two.
-/
import Canon.Lemmas.Manifold.AngularForm.Algebra
import Canon.Lemmas.FurtherProofs.TautFoliation.LipschitzFoliation

/-!
# Shear atlases

A family of charts in the product of the plane and the line is a smooth structure if the changes of
charts are smooth in the plane and shift the line by smooth functions of the plane.  This structure
is oriented, and the transverse direction is a smooth field.

## Main definitions

* `FurtherProofs.TautFoliation.IsShearAtlas ψ`: the charts `ψ x` change in this way.

## Main results

* `FurtherProofs.TautFoliation.IsShearAtlas.exists_chartedSpace`: the smooth structure.
* `FurtherProofs.TautFoliation.IsShearAtlas.orientation`: its orientation.
* `FurtherProofs.TautFoliation.IsShearAtlas.contMDiff_transverse`: the transverse field.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology
open GaugeAnalysis.ContactExistence (Space3)

noncomputable section

namespace FurtherProofs.TautFoliation

/-- The charts `ψ x` around the points `x` change by smooth orientation preserving maps of the
first two coordinates and shifts of the last one. -/
structure IsShearAtlas {M : Type*} [TopologicalSpace M]
    (ψ : M → OpenPartialHomeomorph M (Plane × ℝ)) : Prop where
  /-- The chart `ψ x` is around `x`. -/
  mem_source : ∀ x, x ∈ (ψ x).source
  /-- The changes of charts. -/
  exists_eq : ∀ x x' y, y ∈ (ψ x).source → y ∈ (ψ x').source → ∃ (τ : Plane → Plane)
    (c : Plane → ℝ), ContDiffAt ℝ ∞ τ (ψ x y).1 ∧ 0 < (fderiv ℝ τ (ψ x y).1).det ∧
    ContDiffAt ℝ ∞ c (ψ x y).1 ∧
    ∀ᶠ z in 𝓝 y, ψ x' z = (τ (ψ x z).1, (ψ x z).2 + c (ψ x z).1)

/-- Coordinates of space: two along the leaves and a transverse one. -/
def spaceEquiv : (Plane × ℝ) ≃L[ℝ] Space3 :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

/-- The charts in space. -/
def spaceChart {M : Type*} [TopologicalSpace M] (ψ : OpenPartialHomeomorph M (Plane × ℝ)) :
    OpenPartialHomeomorph M Space3 :=
  ψ.transHomeomorph spaceEquiv.toHomeomorph

/-- The differential of a shear. -/
def shearDeriv (A : Plane →L[ℝ] Plane) (b : Plane →L[ℝ] ℝ) : Space3 →L[ℝ] Space3 :=
  (spaceEquiv : Plane × ℝ →L[ℝ] Space3) ∘L
    ((A ∘L .fst ℝ Plane ℝ).prod (.snd ℝ Plane ℝ + b ∘L .fst ℝ Plane ℝ)) ∘L
      (spaceEquiv.symm : Space3 →L[ℝ] Plane × ℝ)

variable {M : Type*} [TopologicalSpace M] {ψ : M → OpenPartialHomeomorph M (Plane × ℝ)}

/-- The changes of charts are smooth, and their differentials are shears. -/
theorem contDiffAt_change {ψ ψ' : OpenPartialHomeomorph M (Plane × ℝ)} {y : M} (hy : y ∈ ψ.source)
    {τ : Plane → Plane} {c : Plane → ℝ} (hτ : ContDiffAt ℝ ∞ τ (ψ y).1)
    (hc : ContDiffAt ℝ ∞ c (ψ y).1) (h : ∀ᶠ z in 𝓝 y, ψ' z = (τ (ψ z).1, (ψ z).2 + c (ψ z).1)) :
    ContDiffAt ℝ ∞ (spaceChart ψ' ∘ (spaceChart ψ).symm) (spaceChart ψ y) ∧
      HasFDerivAt (spaceChart ψ' ∘ (spaceChart ψ).symm)
        (shearDeriv (fderiv ℝ τ (ψ y).1) (fderiv ℝ c (ψ y).1)) (spaceChart ψ y) := by
  have heq : spaceChart ψ' ∘ (spaceChart ψ).symm =ᶠ[𝓝 (spaceChart ψ y)] fun v =>
      spaceEquiv (τ (spaceEquiv.symm v).1, (spaceEquiv.symm v).2 + c (spaceEquiv.symm v).1) := by
    have hy' : y ∈ (spaceChart ψ).source := hy
    filter_upwards [((spaceChart ψ).tendsto_symm hy').eventually h,
      (spaceChart ψ).eventually_right_inverse' hy'] with v h1 h2
    have h3 : ψ ((spaceChart ψ).symm v) = spaceEquiv.symm v :=
      spaceEquiv.injective (h2.trans (spaceEquiv.apply_symm_apply v).symm)
    rw [← h3]
    exact congrArg spaceEquiv h1
  have he : spaceEquiv.symm (spaceChart ψ y) = ψ y := spaceEquiv.symm_apply_apply _
  rw [← he] at hτ hc ⊢
  have h1 : HasFDerivAt (fun v => (spaceEquiv.symm v).1)
      (.fst ℝ Plane ℝ ∘L (spaceEquiv.symm : Space3 →L[ℝ] Plane × ℝ)) (spaceChart ψ y) :=
    hasFDerivAt_fst.comp _ spaceEquiv.symm.hasFDerivAt
  have h2 : HasFDerivAt (fun v => (spaceEquiv.symm v).2)
      (.snd ℝ Plane ℝ ∘L (spaceEquiv.symm : Space3 →L[ℝ] Plane × ℝ)) (spaceChart ψ y) :=
    hasFDerivAt_snd.comp _ spaceEquiv.symm.hasFDerivAt
  refine ⟨.congr_of_eventuallyEq ?_ heq, .congr_of_eventuallyEq ?_ heq⟩
  · have h3 : ContDiffAt ℝ ∞ (fun v => (spaceEquiv.symm v).1) (spaceChart ψ y) :=
      (contDiff_fst.comp spaceEquiv.symm.contDiff).contDiffAt
    exact spaceEquiv.contDiff.contDiffAt.comp _ ((hτ.comp (spaceChart ψ y) h3).prodMk
      ((contDiff_snd.comp spaceEquiv.symm.contDiff).contDiffAt.add (hc.comp (spaceChart ψ y) h3)))
  · exact spaceEquiv.hasFDerivAt.comp _
      (((hτ.differentiableAt (by simp)).hasFDerivAt.comp (spaceChart ψ y) h1).prodMk
        (h2.add ((hc.differentiableAt (by simp)).hasFDerivAt.comp (spaceChart ψ y) h1)))

/-- The charts are a smooth structure. -/
theorem IsShearAtlas.exists_chartedSpace (h : IsShearAtlas ψ) : ∃ _ : ChartedSpace Space3 M,
    IsManifold (𝓡 3) ∞ M ∧ ∀ x, chartAt Space3 x = spaceChart (ψ x) := by
  let A : ChartedSpace Space3 M :=
    { atlas := range fun x => spaceChart (ψ x)
      chartAt x := spaceChart (ψ x)
      mem_chart_source := h.mem_source
      chart_mem_atlas := mem_range_self }
  refine ⟨A, isManifold_of_contDiffOn _ _ _ ?_, fun x => rfl⟩
  rintro _ _ ⟨x, rfl⟩ ⟨x', rfl⟩ p ⟨hp, -⟩
  have hp' : p ∈ (spaceChart (ψ x)).target := hp.1
  obtain ⟨τ, c, hτ, -, hc, he⟩ := h.exists_eq x x' ((spaceChart (ψ x)).symm p)
    ((spaceChart (ψ x)).map_target hp') hp.2
  have := (contDiffAt_change ((spaceChart (ψ x)).map_target hp') hτ hc he).1
  rw [(spaceChart (ψ x)).right_inv hp'] at this
  exact this.contDiffWithinAt

/-- The transverse direction. -/
def transverse : Space3 := spaceEquiv (0, 1)

theorem shearDeriv_transverse (A : Plane →L[ℝ] Plane) (b : Plane →L[ℝ] ℝ) :
    shearDeriv A b transverse = transverse := by
  simp [shearDeriv, transverse]

/-- The determinant of a shear is the one of its plane part. -/
theorem det_shearDeriv (A : Plane →L[ℝ] Plane) (b : Plane →L[ℝ] ℝ) :
    (shearDeriv A b).det = A.det := by
  have h : ((shearDeriv A b : Space3 →L[ℝ] Space3) : Space3 →ₗ[ℝ] Space3) =
      (spaceEquiv.toLinearEquiv : Plane × ℝ →ₗ[ℝ] Space3) ∘ₗ
        ((A : Plane →ₗ[ℝ] Plane).prodMap .id ∘ₗ ((.fst ℝ Plane ℝ + 0 ∘ₗ .snd ℝ Plane ℝ).prod
          ((b : Plane →ₗ[ℝ] ℝ) ∘ₗ .fst ℝ Plane ℝ + .id ∘ₗ .snd ℝ Plane ℝ))) ∘ₗ
        (spaceEquiv.toLinearEquiv.symm : Space3 →ₗ[ℝ] Plane × ℝ) := by
    ext v
    simp [shearDeriv, add_comm]
  rw [ContinuousLinearMap.det, h, LinearMap.det_conj, LinearMap.det_comp, LinearMap.det_prodMap,
    AngularForm.det_prodBlock]
  simp

variable [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]

omit [IsManifold (𝓡 3) ∞ M] in
theorem extChartAt_eq (hψ : ∀ x, chartAt Space3 x = spaceChart (ψ x)) (x : M) :
    extChartAt (𝓡 3) x = (spaceChart (ψ x)).toPartialEquiv := by
  simp [extChartAt, hψ]

/-- The changes of coordinates of tangent vectors are shears. -/
theorem tangentCoordChange_eq (hψ : ∀ x, chartAt Space3 x = spaceChart (ψ x)) {x x' y : M}
    (hy : y ∈ (ψ x).source) {τ : Plane → Plane} {c : Plane → ℝ} (hτ : ContDiffAt ℝ ∞ τ (ψ x y).1)
    (hc : ContDiffAt ℝ ∞ c (ψ x y).1)
    (h : ∀ᶠ z in 𝓝 y, ψ x' z = (τ (ψ x z).1, (ψ x z).2 + c (ψ x z).1)) :
    tangentCoordChange (𝓡 3) x x' y =
      shearDeriv (fderiv ℝ τ (ψ x y).1) (fderiv ℝ c (ψ x y).1) := by
  rw [tangentCoordChange_def, ModelWithCorners.range_eq_univ, fderivWithin_univ,
    extChartAt_eq hψ, extChartAt_eq hψ]
  exact (contDiffAt_change hy hτ hc h).2.fderiv

/-- The smooth structure is oriented. -/
def IsShearAtlas.orientation (h : IsShearAtlas ψ) (hψ : ∀ x, chartAt Space3 x = spaceChart (ψ x)) :
    Manifold.Orientation (𝓡 3) M where
  toFun _ := (finBasis ℝ Space3).orientation
  locally_const x₀ := by
    filter_upwards [(ψ x₀).open_source.mem_nhds (h.mem_source x₀)] with x hx
    obtain ⟨τ, c, hτ, hd, hc, he⟩ := h.exists_eq x x₀ x (h.mem_source x) hx
    have hdet := (det_shearDeriv _ (fderiv ℝ c (ψ x x).1)).trans_gt hd
    let A : Space3 ≃ₗ[ℝ] Space3 := LinearMap.equivOfDetNeZero _ hdet.ne'
    refine ⟨A, fun v => ?_, ?_⟩
    · rw [tangentCoordChange_eq hψ (h.mem_source x) hτ hc he]
      rfl
    · exact ((finBasis ℝ Space3).orientation.map_eq_iff_det_pos A (by simp)).2 hdet

/-- The transverse direction is the same in all charts. -/
theorem IsShearAtlas.tangentCoordChange_transverse (h : IsShearAtlas ψ)
    (hψ : ∀ x, chartAt Space3 x = spaceChart (ψ x)) {x x' y : M} (hy : y ∈ (ψ x).source)
    (hy' : y ∈ (ψ x').source) : tangentCoordChange (𝓡 3) x x' y transverse = transverse := by
  obtain ⟨τ, c, hτ, -, hc, he⟩ := h.exists_eq x x' y hy hy'
  rw [tangentCoordChange_eq hψ hy hτ hc he, shearDeriv_transverse]

/-- The transverse direction is a smooth field. -/
theorem IsShearAtlas.contMDiff_transverse (h : IsShearAtlas ψ)
    (hψ : ∀ x, chartAt Space3 x = spaceChart (ψ x)) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, transverse⟩ : TangentBundle (𝓡 3) M) := by
  refine fun x₀ => (Bundle.contMDiffAt_section (IB := 𝓡 3) (E := TangentSpace (𝓡 3) (M := M))
    (s := fun x => (show TangentSpace (𝓡 3) x from transverse)) x₀).2 ?_
  refine (contMDiffAt_const (c := transverse)).congr_of_eventuallyEq ?_
  filter_upwards [(ψ x₀).open_source.mem_nhds (h.mem_source x₀)] with x hx
  exact h.tangentCoordChange_transverse hψ (h.mem_source x) hx

omit [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M] in
/-- A function given in the coordinates, in the charts of space. -/
theorem comp_spaceChart_symm_eventuallyEq {ψ : OpenPartialHomeomorph M (Plane × ℝ)} {x : M}
    (hx : x ∈ ψ.source) {V : Type*} {g : M → V} {G : Plane × ℝ → V} (h : g =ᶠ[𝓝 x] G ∘ ψ) :
    g ∘ (spaceChart ψ).symm =ᶠ[𝓝 (spaceChart ψ x)] G ∘ spaceEquiv.symm := by
  have hx' : x ∈ (spaceChart ψ).source := hx
  filter_upwards [((spaceChart ψ).tendsto_symm hx').eventually h,
    (spaceChart ψ).eventually_right_inverse' hx'] with v h1 h2
  exact h1.trans (congrArg G (spaceEquiv.injective (h2.trans (spaceEquiv.apply_symm_apply v).symm)))

omit [IsManifold (𝓡 3) ∞ M] in
/-- A function that is differentiable in the coordinates at a point. -/
theorem hasMFDerivAt_of_eventuallyEq (hψ : ∀ x, chartAt Space3 x = spaceChart (ψ x)) {x : M}
    (hx : x ∈ (ψ x).source) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : M → V}
    {G : Plane × ℝ → V} {G' : Plane × ℝ →L[ℝ] V} (hG : HasFDerivAt G G' (ψ x x))
    (h : g =ᶠ[𝓝 x] G ∘ ψ x) :
    HasMFDerivAt (𝓡 3) 𝓘(ℝ, V) g x (G' ∘L (spaceEquiv.symm : Space3 →L[ℝ] Plane × ℝ)) := by
  refine ⟨(hG.continuousAt.comp ((ψ x).continuousAt hx)).congr h.symm, ?_⟩
  rw [← spaceEquiv.symm_apply_apply (ψ x x)] at hG
  have h1 := ((hG.comp (spaceChart (ψ x) x) spaceEquiv.symm.hasFDerivAt).congr_of_eventuallyEq
    (comp_spaceChart_symm_eventuallyEq hx h)).hasFDerivWithinAt (s := range (𝓡 3))
  have h2 : writtenInExtChartAt (𝓡 3) 𝓘(ℝ, V) x g = g ∘ (spaceChart (ψ x)).symm := by
    rw [writtenInExtChartAt, extChartAt_eq hψ]
    rfl
  have h3 : extChartAt (𝓡 3) x x = spaceChart (ψ x) x := by
    rw [extChartAt_eq hψ]
    rfl
  rw [h2, h3]
  exact h1

omit [IsManifold (𝓡 3) ∞ M] in
/-- A function that is smooth in the coordinates at a point. -/
theorem contMDiffAt_of_eventuallyEq (hψ : ∀ x, chartAt Space3 x = spaceChart (ψ x)) {x : M}
    (hx : x ∈ (ψ x).source) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : M → V}
    {G : Plane × ℝ → V} (hG : ContDiffAt ℝ ∞ G (ψ x x)) (h : g =ᶠ[𝓝 x] G ∘ ψ x) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, V) ∞ g x := by
  refine contMDiffAt_iff.2
    ⟨(hG.continuousAt.comp ((ψ x).continuousAt hx)).congr h.symm, ?_⟩
  rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ, extChartAt_eq hψ]
  rw [← spaceEquiv.symm_apply_apply (ψ x x)] at hG
  exact (hG.comp (spaceChart (ψ x) x) spaceEquiv.symm.contDiff.contDiffAt).congr_of_eventuallyEq
    (comp_spaceChart_symm_eventuallyEq hx h)

section Into

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {σ : V → M} {u : V}
  {G : V → Plane × ℝ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A map into the manifold that is differentiable in the coordinates at a point. -/
theorem hasMFDerivAt_into (hψ : ∀ x, chartAt Space3 x = spaceChart (ψ x)) (hσ : ContinuousAt σ u)
    {G' : V →L[ℝ] Plane × ℝ} (hG : HasFDerivAt G G' u) (h : ∀ᶠ v in 𝓝 u, ψ (σ u) (σ v) = G v) :
    HasMFDerivAt 𝓘(ℝ, V) (𝓡 3) σ u ((spaceEquiv : Plane × ℝ →L[ℝ] Space3) ∘L G') := by
  have h1 := ((spaceEquiv.hasFDerivAt.comp u hG).congr_of_eventuallyEq
    (h.mono fun v hv => congrArg spaceEquiv hv)).hasFDerivWithinAt (s := range 𝓘(ℝ, V))
  have h2 : writtenInExtChartAt 𝓘(ℝ, V) (𝓡 3) u σ = fun v => spaceEquiv (ψ (σ u) (σ v)) := by
    rw [writtenInExtChartAt, extChartAt_eq hψ]
    rfl
  refine ⟨hσ, ?_⟩
  rw [h2]
  exact h1

omit [IsManifold (𝓡 3) ∞ M] in
/-- A map into the manifold that is smooth in the coordinates at a point. -/
theorem contMDiffAt_into (hψ : ∀ x, chartAt Space3 x = spaceChart (ψ x)) (hσ : ContinuousAt σ u)
    (hG : ContDiffAt ℝ ∞ G u) (h : ∀ᶠ v in 𝓝 u, ψ (σ u) (σ v) = G v) :
    ContMDiffAt 𝓘(ℝ, V) (𝓡 3) ∞ σ u := by
  refine contMDiffAt_iff.2 ⟨hσ, ?_⟩
  rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ, extChartAt_eq hψ]
  exact (spaceEquiv.contDiff.contDiffAt.comp u hG).congr_of_eventuallyEq
    (h.mono fun v hv => congrArg spaceEquiv hv)

end Into

end FurtherProofs.TautFoliation
