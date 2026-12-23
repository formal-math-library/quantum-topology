/-
The parallel coframe, the orientation and the flat charts of `T³ × [0, 1]`.
-/
import Canon.Lemmas.FurtherTheory.Gauge.IntervalProduct
import Canon.Lemmas.Gauge.NahmPole.AdaptedChart
import Canon.Lemmas.Manifold.FlatTorus

/-!
# The flat slab `T³ × [0, 1]`

The slab carries the parallel one-forms `dx⁰, dx¹, dx², dt`.  Round each of its points there are
charts in which they are the differentials of the coordinates, or, near the end `t = 1`, of
`-x⁰, x¹, x², 1 - y`.

## Main definitions

* `KapustinWitten.NahmSlab.coframe`: the four one-forms.
* `KapustinWitten.NahmSlab.orientation`: the orientation in which they are positive.
* `KapustinWitten.NahmSlab.IsFlatChart σ φ`: a chart of the first (`σ = 1`) or second (`σ = -1`)
  kind.

## Main results

* `KapustinWitten.NahmSlab.exists_isFlatChart`: the charts surround every point.
* `KapustinWitten.NahmSlab.IsFlatChart.isOrientedChart`,
  `KapustinWitten.NahmSlab.IsFlatChart.isProductChart`: they are oriented product charts.
-/

open Set Filter Module FurtherTheory.IntervalProduct
open scoped Manifold ContDiff Bundle Topology

noncomputable section

namespace KapustinWitten.NahmSlab

/-- The slab `T³ × [0, 1]` over the half space. -/
abbrev Slab : Type := Space (Manifold.FlatTorus 3)

/-- The flat metric of the slab. -/
abbrev flatMetric : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : Slab => TangentSpace (𝓡∂ 4) x) :=
  metric (Manifold.FlatTorus.metric 3)

/-- The one-forms `dx⁰, dx¹, dx², dt` at a point. -/
def coframe (q : Slab) : E4 →L[ℝ] Coord :=
  ContinuousLinearMap.pi (Fin.snoc (fun a : Fin 3 =>
    (EuclideanSpace.proj a : E3 →L[ℝ] ℝ).comp (dProj q)) (dHeight q) : Fin 4 → E4 →L[ℝ] ℝ)

/-- The values of `dx⁰, dx¹, dx²`. -/
theorem coframe_castSucc (q : Slab) (v : E4) (a : Fin 3) :
    coframe q v a.castSucc = dProj q v a := by
  simp [coframe]

/-- The values of `dt`. -/
theorem coframe_last (q : Slab) (v : E4) : coframe q v 3 = dHeight q v := by
  show (Fin.snoc (fun a : Fin 3 => (EuclideanSpace.proj a : E3 →L[ℝ] ℝ).comp (dProj q))
    (dHeight q) : Fin 4 → E4 →L[ℝ] ℝ) (Fin.last 3) v = _
  rw [Fin.snoc_last]

/-- The forms are linearly independent. -/
theorem coframe_injective (q : Slab) : Function.Injective (coframe q) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  refine eq_zero_of_differentials (q := q) (PiLp.ext fun a => ?_) ?_
  · rw [← coframe_castSucc, hv]; rfl
  · rw [← coframe_last, hv]; rfl

/-- The forms as coordinates of the tangent space. -/
def coframeEquiv (q : Slab) : E4 ≃ₗ[ℝ] Coord :=
  LinearMap.linearEquivOfInjective (coframe q : E4 →ₗ[ℝ] Coord) (coframe_injective q) (by simp)

/-- They are the forms. -/
theorem coframeEquiv_apply (q : Slab) (v : E4) : coframeEquiv q v = coframe q v := rfl

/-- The forms on the coordinate vectors of a preferred chart. -/
theorem coframe_frame_chartAt (p : Slab) {z : Coord}
    (hz : z ∈ domain (chartAt (EuclideanHalfSpace 4) p)) (μ : Fin 4) :
    coframe (param (chartAt (EuclideanHalfSpace 4) p) z)
        (frame (chartAt (EuclideanHalfSpace 4) p) z μ) =
      (if μ = 3 ∧ ¬height p < 1 then -1 else 1 : ℝ) • Pi.single μ 1 := by
  have hd : ∀ x v, mfderiv (𝓡 3) (𝓡 3) (chartAt E3 (proj p)).symm x v = v := fun x v => by
    rw [show ((chartAt E3 (proj p)).symm : E3 → Manifold.FlatTorus 3) = Manifold.FlatTorus.proj from
      funext fun w => by simpa using Manifold.FlatTorus.extChartAt_symm_apply (proj p) w,
      Manifold.FlatTorus.mfderiv_proj]
    rfl
  funext ν
  induction ν using Fin.lastCases with
  | last =>
    refine (coframe_last _ _).trans ((dHeight_frame p hz μ).trans ?_)
    rcases eq_or_ne μ 3 with rfl | h
    · by_cases h : height p < 1 <;> simp [h]
    · simp [h, h.symm]
  | cast a =>
    refine (coframe_castSucc _ _ a).trans ((congrArg (fun v : E3 => v a)
      ((dProj_frame p hz μ).trans (hd _ _))).trans ((tangential_apply _ a).trans ?_))
    rcases eq_or_ne μ 3 with rfl | h
    · simp [Pi.single_eq_of_ne (show a.castSucc ≠ (3 : Fin 4) from (Fin.castSucc_lt_last a).ne)]
    · simp [h]

/-- The parallel frame, dual to the forms. -/
def parallelFrame (q : Slab) : Basis (Fin 4) ℝ E4 :=
  (Pi.basisFun ℝ (Fin 4)).map (coframeEquiv q).symm

/-- The forms on the parallel frame. -/
theorem coframe_parallelFrame (q : Slab) (μ : Fin 4) :
    coframe q (parallelFrame q μ) = Pi.single μ 1 := by
  rw [← coframeEquiv_apply, parallelFrame, Basis.map_apply, LinearEquiv.apply_symm_apply,
    Pi.basisFun_apply]

/-- Read in the preferred chart at `p₀`, the frame of that chart is the standard one. -/
theorem tangentCoordChange_frame_chartAt (p₀ : Slab) {q : Slab}
    (hq : q ∈ (chartAt (EuclideanHalfSpace 4) p₀).source) (μ : Fin 4) :
    tangentCoordChange (𝓡∂ 4) q p₀ q (show E4 from frame (chartAt (EuclideanHalfSpace 4) p₀)
      (coords (chartAt (EuclideanHalfSpace 4) p₀) q) μ) = reorder (Pi.single μ 1) := by
  have h := tangentCoordChange_frame (IsManifold.chart_mem_maximalAtlas p₀) subset_rfl
    (.refl ℝ Coord) (fun _ _ => rfl) (coords_mem_domain hq) μ
  rwa [param_coords hq] at h

/-- The forms at the centre of a preferred chart. -/
theorem coframe_reorder_single (p : Slab) (μ : Fin 4) :
    coframe p (reorder (Pi.single μ 1)) =
      (if μ = 3 ∧ ¬height p < 1 then -1 else 1 : ℝ) • Pi.single μ 1 := by
  have hp := mem_chart_source (EuclideanHalfSpace 4) p
  have h := coframe_frame_chartAt p (coords_mem_domain hp) μ
  rw [param_coords hp] at h
  rw [← tangentCoordChange_frame_chartAt p hp, tangentCoordChange_self (mem_extChartAt_source p)]
  exact h

/-- The forms are constant in preferred charts. -/
theorem coframe_tangentCoordChange {q₀ q : Slab}
    (hq : q ∈ (chartAt (EuclideanHalfSpace 4) q₀).source) (v : E4) :
    coframe q₀ (tangentCoordChange (𝓡∂ 4) q q₀ q v) = coframe q v := by
  set φ := chartAt (EuclideanHalfSpace 4) q₀
  have hb : ∀ μ, parallelFrame q μ = (if μ = 3 ∧ ¬height q₀ < 1 then -1 else 1 : ℝ) •
      (show E4 from frame φ (coords φ q) μ) := fun μ => coframe_injective q (by
    have h := coframe_frame_chartAt q₀ (coords_mem_domain hq) μ
    rw [param_coords hq] at h
    rw [coframe_parallelFrame, map_smul, h, smul_smul]
    split_ifs <;> simp)
  refine DFunLike.congr_fun ((parallelFrame q).ext (f₁ := (coframe q₀ : E4 →ₗ[ℝ] Coord) ∘ₗ
    (tangentCoordChange (𝓡∂ 4) q q₀ q : E4 →ₗ[ℝ] E4)) (f₂ := (coframe q : E4 →ₗ[ℝ] Coord))
    fun μ => ?_) v
  show coframe q₀ (tangentCoordChange (𝓡∂ 4) q q₀ q (parallelFrame q μ)) =
    coframe q (parallelFrame q μ)
  rw [coframe_parallelFrame, hb, map_smul, tangentCoordChange_frame_chartAt q₀ hq, map_smul,
    coframe_reorder_single, smul_smul]
  split_ifs <;> simp

/-- The orientation in which the parallel frame is positive. -/
def orientation : Manifold.Orientation (𝓡∂ 4) Slab where
  toFun q := ((parallelFrame q).reindex (finCongr finrank_euclideanSpace_fin).symm).orientation
  locally_const q₀ := by
    filter_upwards [(chartAt (EuclideanHalfSpace 4) q₀).open_source.mem_nhds
      (mem_chart_source _ q₀)] with q hq
    refine ⟨(coframeEquiv q).trans (coframeEquiv q₀).symm, fun v => ?_, ?_⟩
    · exact (coframeEquiv q₀).symm_apply_eq.2 (coframe_tangentCoordChange hq v).symm
    · refine (Basis.orientation_map _ _).symm.trans (congrArg Basis.orientation ?_)
      refine Basis.eq_of_apply_eq fun j => ?_
      refine ((coframeEquiv q₀).symm_apply_eq.2 ?_).trans
        ((parallelFrame q₀).reindex_apply (finCongr finrank_euclideanSpace_fin).symm j).symm
      refine (congrArg (coframeEquiv q) ((parallelFrame q).reindex_apply _ j)).trans ?_
      exact (coframe_parallelFrame q _).trans (coframe_parallelFrame q₀ _).symm

/-- A chart in which the forms `dx⁰, dx¹, dx², dt` are the differentials of the coordinates
(`σ = 1`), or of `-x⁰, x¹, x², 1 - y` (`σ = -1`). -/
structure IsFlatChart (σ : ℝ) (φ : OpenPartialHomeomorph Slab (EuclideanHalfSpace 4)) : Prop where
  mem : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Slab
  sign : σ = 1 ∨ σ = -1
  height_param : ∀ z ∈ domain φ, height (param φ z) = (1 - σ) / 2 + σ * z 3
  coframe_frame : ∀ z ∈ domain φ, ∀ μ, coframe (param φ z) (frame φ z μ) =
    (if μ = 0 ∨ μ = 3 then σ else 1 : ℝ) • Pi.single μ 1

/-- **Small flat charts surround every point.** -/
theorem exists_isFlatChart (p : Slab) {U : Set Slab} (hU : U ∈ 𝓝 p) :
    ∃ φ, p ∈ φ.source ∧ φ.source ⊆ U ∧ IsFlatChart (if height p < 1 then 1 else -1) φ := by
  set φ₀ := chartAt (EuclideanHalfSpace 4) p
  have hφ₀ : φ₀ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Slab := IsManifold.chart_mem_maximalAtlas p
  obtain ⟨O, hOU, hO, hpO⟩ := mem_nhds_iff.1 hU
  obtain ⟨ψ₀, S, hψ₀, hs, hc, hS⟩ : ∃ (ψ₀ : OpenPartialHomeomorph Slab (EuclideanHalfSpace 4))
      (S : Coord ≃L[ℝ] Coord), ψ₀ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Slab ∧
        ψ₀.source = φ₀.source ∧ (∀ x, coords ψ₀ x = S.symm (coords φ₀ x)) ∧
        ∀ z μ, S z μ = (if μ = 0 then (if height p < 1 then 1 else -1) else 1) * z μ := by
    by_cases h : height p < 1
    · exact ⟨φ₀, .refl ℝ Coord, hφ₀, rfl, fun x => rfl, fun z μ => by simp [h]⟩
    · refine ⟨_, reflectFirst, transHomeomorph_reflectModel_mem_maximalAtlas hφ₀, rfl,
        fun x => ?_, fun z μ => ?_⟩
      · rw [coords_transHomeomorph_reflectModel, ContinuousLinearEquiv.eq_symm_apply,
          reflectFirst_reflectFirst]
      · rw [reflectFirst_apply]
        by_cases hμ : μ = 0 <;> simp [h, hμ]
  have hψ : ψ₀.restr O ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ Slab := restr_mem_maximalAtlas _ hψ₀ hO
  have hsrc : (ψ₀.restr O).source = φ₀.source ∩ O := by
    rw [OpenPartialHomeomorph.restr_source' _ _ hO, hs]
  refine ⟨ψ₀.restr O, hsrc ▸ ⟨mem_chart_source _ p, hpO⟩,
    fun x hx => hOU (hsrc.subset hx).2, hψ, by split_ifs <;> simp, fun z hz => ?_, fun z hz μ => ?_⟩
  · have hq : param (ψ₀.restr O) z ∈ φ₀.source := (hsrc.subset (param_mem_source hz)).1
    have e : coords φ₀ (param (ψ₀.restr O) z) = S z :=
      S.symm_apply_eq.1 ((hc _).symm.trans (coords_param (φ := ψ₀.restr O) hz))
    have h := FurtherTheory.IntervalProduct.height_param p (coords_mem_domain hq)
    rw [param_coords hq, e, hS, if_neg (show (3 : Fin 4) ≠ 0 by decide), one_mul] at h
    rw [h]
    split_ifs <;> ring
  · have hq : param (ψ₀.restr O) z ∈ φ₀.source := (hsrc.subset (param_mem_source hz)).1
    have e : S (Pi.single μ 1) = (if μ = 0 then (if height p < 1 then 1 else -1) else 1 : ℝ) •
        (Pi.single μ 1 : Coord) := by
      funext ν
      rw [hS]
      rcases eq_or_ne ν μ with rfl | h
      · simp
      · simp [h]
    refine (coframe_tangentCoordChange hq _).symm.trans ((congrArg (coframe p)
      (tangentCoordChange_frame hψ (hsrc.trans_subset inter_subset_left) S (fun x _ => hc x) hz
        μ)).trans ?_)
    rw [e, map_smul, map_smul, coframe_reorder_single, smul_smul]
    congr 1
    by_cases h : height p < 1
    · simp [h]
    · rcases eq_or_ne μ 0 with rfl | h0
      · simp [h]
      · simp [h, h0]

variable {σ : ℝ} {φ : OpenPartialHomeomorph Slab (EuclideanHalfSpace 4)}

/-- Flat charts are oriented. -/
theorem IsFlatChart.isOrientedChart (h : IsFlatChart σ φ) : IsOrientedChart orientation φ := by
  refine ⟨h.mem, fun z hz => ?_⟩
  obtain ⟨u, hu, hu2⟩ : ∃ u : ℝˣ, (u : ℝ) = σ ∧ u * u = 1 := by
    rcases h.sign with rfl | rfl
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨-1, by simp, by simp⟩
  let w : Fin 4 → ℝˣ := fun μ => if μ = 0 ∨ μ = 3 then u else 1
  let b : Basis (Fin 4) ℝ E4 := (parallelFrame (param φ z)).unitsSMul w
  have hb : ∀ μ, b μ = frame φ z μ := fun μ => coframe_injective (param φ z) (by
    refine Eq.trans ?_ (h.coframe_frame z hz μ).symm
    rw [Basis.unitsSMul_apply, Units.smul_def, map_smul, coframe_parallelFrame]
    congr 1
    simp only [w]
    split_ifs <;> simp [hu])
  let e : Fin 4 ≃ Fin (finrank ℝ E4) := (finCongr finrank_euclideanSpace_fin).symm
  have ho : (b.reindex e).orientation = ((parallelFrame (param φ z)).reindex e).orientation := by
    rw [Basis.orientation_reindex, Basis.orientation_reindex, Basis.orientation_unitsSMul,
      Fin.prod_univ_four]
    simp [w, hu2]
  exact ⟨b.reindex e, fun μ => (b.reindex_apply _ _).trans (hb _), ho⟩

/-- The flat metric is the sum of the squares of the forms. -/
theorem flatMetric_inner (q : Slab) (v w : E4) :
    flatMetric.inner q v w = ∑ μ, coframe q v μ * coframe q w μ := by
  rw [Fin.sum_univ_castSucc]
  simp only [coframe_castSucc]
  refine (metric_inner _ q v w).trans (congrArg₂ (· + ·) ?_ ?_)
  · refine (Manifold.FlatTorus.metric_inner _ _ _).trans ?_
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  · exact congrArg₂ (· * ·) (coframe_last q v).symm (coframe_last q w).symm

/-- The Gram matrix of a flat chart. -/
theorem IsFlatChart.gram_eq_one (h : IsFlatChart σ φ) {z : Coord} (hz : z ∈ domain φ) :
    gram flatMetric φ z = 1 := by
  have hσ : σ * σ = 1 := by rcases h.sign with rfl | rfl <;> norm_num
  ext μ ν
  refine (flatMetric_inner (param φ z) (frame φ z μ) (frame φ z ν)).trans ?_
  rw [h.coframe_frame z hz, h.coframe_frame z hz]
  rcases eq_or_ne μ ν with rfl | hne
  · rw [Matrix.one_apply_eq, Finset.sum_eq_single μ]
    · split_ifs <;> simp [hσ]
    · intro κ _ hκ; simp [hκ]
    · simp
  · rw [Matrix.one_apply_ne hne]
    refine Finset.sum_eq_zero fun κ _ => ?_
    rcases eq_or_ne κ μ with rfl | hκ
    · simp [hne]
    · simp [hκ]

/-- Flat charts are product charts. -/
theorem IsFlatChart.isProductChart (h : IsFlatChart σ φ) : IsProductChart flatMetric φ := by
  refine ⟨h.mem, fun z hz => ⟨by simp [h.gram_eq_one hz], fun a => ?_⟩, fun z hz z' hz' _ => by
    rw [h.gram_eq_one hz, h.gram_eq_one hz']⟩
  rw [h.gram_eq_one hz]
  exact Matrix.one_apply_ne (Fin.castSucc_lt_last a).ne

end KapustinWitten.NahmSlab

end
