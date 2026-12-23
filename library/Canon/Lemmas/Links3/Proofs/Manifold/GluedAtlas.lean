import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Stokes
import Canon.Manifold.Orientation

/-!
# The manifold glued from a chart atlas

The proof of the Hodge-Riemann relations gives a compact complex manifold by finitely many charts
`ℂ^d` with their transition maps and a partition of unity (`HodgeRiemann.ChartAtlas`).  This file
glues the charts to a space and shows that it is a compact smooth manifold, which every orientation
of `ℂ^d` orients.

## Main definitions

* `Published3.Links.GluedAtlas.Space`: the manifold.
* `Published3.Links.GluedAtlas.param`: the inverse of a chart.
* `Published3.Links.GluedAtlas.orientation`: the orientation of the manifold by one of `ℂ^d`.
-/

open HodgeRiemann Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.GluedAtlas

variable {ι : Type} [Fintype ι] {d : ℕ} (X : ChartAtlas ι d)

/-- Points of two charts are glued if the transition map carries one to the other. -/
def gluing : Setoid ((_ : ι) × (Fin d → ℂ)) where
  r p q := p.2 ∈ X.dom p.1 q.1 ∧ X.trans p.1 q.1 p.2 = q.2
  iseqv :=
    { refl := fun p => ⟨by rw [X.dom_self]; trivial, X.trans_self _ _⟩
      symm := fun {p q} h => by
        rw [← h.2]
        exact ⟨X.mapsTo _ _ h.1, X.inverse _ _ _ h.1⟩
      trans := fun {p q r} h h' => by
        have h1 := X.cocycle q.1 p.1 r.1 q.2 (h.2 ▸ X.mapsTo _ _ h.1) h'.1
        rw [← h.2, X.inverse _ _ _ h.1, h.2] at h1
        exact ⟨h1.1, h1.2.trans h'.2⟩ }

/-- The space glued from the charts. -/
def Space : Type := Quotient (gluing X)

instance : TopologicalSpace (Space X) := inferInstanceAs (TopologicalSpace (Quotient (gluing X)))

/-- The inverse of the chart `σ`, a map from `ℂ^d` to the glued space. -/
def param (σ : ι) (z : Fin d → ℂ) : Space X := Quotient.mk (gluing X) ⟨σ, z⟩

variable {X} {σ τ : ι} {z w : Fin d → ℂ}

/-- Two points of charts are glued if and only if the transition map carries one to the other. -/
theorem param_eq_param : param X σ z = param X τ w ↔ z ∈ X.dom σ τ ∧ X.trans σ τ z = w :=
  Quotient.eq

/-- The transition map relates the inverses of two charts. -/
theorem param_trans (hz : z ∈ X.dom σ τ) : param X τ (X.trans σ τ z) = param X σ z :=
  (param_eq_param.2 ⟨hz, rfl⟩).symm

/-- Every point lies in a chart. -/
theorem exists_param (x : Space X) : ∃ σ z, param X σ z = x := by
  obtain ⟨⟨σ, z⟩, rfl⟩ := Quotient.exists_rep x
  exact ⟨σ, z, rfl⟩

/-- A set in one chart, read in another chart. -/
theorem preimage_param_image (U : Set (Fin d → ℂ)) :
    param X τ ⁻¹' (param X σ '' U) = X.dom τ σ ∩ X.trans τ σ ⁻¹' U := by
  ext w
  constructor
  · rintro ⟨z, hz, h⟩
    have h1 := param_eq_param.1 h.symm
    exact ⟨h1.1, by rwa [mem_preimage, h1.2]⟩
  · rintro ⟨hw, h⟩
    exact ⟨_, h, param_trans hw⟩

/-- The inverse of a chart is continuous. -/
theorem continuous_param : Continuous (param X σ) :=
  continuous_quotient_mk'.comp continuous_sigmaMk

/-- The inverse of a chart is an open embedding of `ℂ^d`. -/
theorem isOpenEmbedding_param : IsOpenEmbedding (param X σ) := by
  refine .of_continuous_injective_isOpenMap continuous_param (fun z w h => ?_) fun U hU => ?_
  · rw [← (param_eq_param.1 h).2, X.trans_self]
  · refine isOpen_coinduced.2 (isOpen_sigma_iff.2 fun τ => ?_)
    change IsOpen (param X τ ⁻¹' (param X σ '' U))
    rw [preimage_param_image]
    exact (X.holomorphic τ σ).continuousOn.isOpen_inter_preimage (X.isOpen_dom τ σ) hU

variable (X) in
/-- The chart `σ` of the glued space. -/
def chart (σ : ι) : OpenPartialHomeomorph (Space X) (Fin d → ℂ) :=
  (isOpenEmbedding_param.toOpenPartialHomeomorph (param X σ)).symm

/-- The coordinates of a point given by its coordinates. -/
@[simp]
theorem chart_param : chart X σ (param X σ z) = z :=
  isOpenEmbedding_param.toOpenPartialHomeomorph_left_inv _

instance : ChartedSpace (Fin d → ℂ) (Space X) where
  atlas := range (chart X)
  chartAt x := chart X (Quotient.out x).1
  mem_chart_source x := ⟨(Quotient.out x).2, trivial, Quotient.out_eq x⟩
  chart_mem_atlas _ := ⟨_, rfl⟩

/-- The charts belong to the atlas of the glued space. -/
theorem chart_mem_atlas : chart X σ ∈ atlas (Fin d → ℂ) (Space X) := ⟨σ, rfl⟩

/-- The change of coordinates between two charts is defined where the transition map is. -/
theorem chart_symm_trans_source :
    ((chart X σ).symm.trans (chart X τ)).source = X.dom σ τ := by
  ext z
  rw [OpenPartialHomeomorph.trans_source]
  constructor
  · rintro ⟨-, w, -, h⟩
    exact (param_eq_param.1 h.symm).1
  · exact fun hz => ⟨trivial, _, trivial, param_trans hz⟩

/-- The change of coordinates between two charts is the transition map. -/
theorem chart_param_of_mem (hz : z ∈ X.dom σ τ) : chart X τ (param X σ z) = X.trans σ τ z := by
  rw [← param_trans hz, chart_param]

instance : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (Space X) := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨σ, rfl⟩ ⟨τ, rfl⟩
  exact (((X.holomorphic σ τ).restrict_scalars ℝ).congr fun z hz => chart_param_of_mem hz).mono
    (inter_subset_left.trans chart_symm_trans_source.subset)

/-- The bump function of the chart `σ` on the glued space. -/
def bump (σ : ι) (x : Space X) : ℝ :=
  Quotient.lift (fun p : (_ : ι) × (Fin d → ℂ) => X.bump σ p.1 p.2)
    (fun _ _ h => by rw [← h.2, X.bump_trans _ _ _ _ h.1]) x

/-- The bump functions are continuous. -/
theorem continuous_bump : Continuous (bump (X := X) σ) :=
  continuous_quot_lift _ (continuous_sigma fun τ => (X.bump_smooth σ τ).continuous)

/-- The bump functions have the sum one. -/
theorem sum_bump (x : Space X) : ∑ σ, bump σ x = 1 := by
  obtain ⟨τ, z, rfl⟩ := exists_param x
  exact X.sum_bump τ z

/-- A bump function is zero outside of its chart. -/
theorem exists_param_of_bump_ne_zero {x : Space X} (h : bump σ x ≠ 0) : ∃ z, param X σ z = x := by
  obtain ⟨τ, z, rfl⟩ := exists_param x
  exact ⟨_, param_trans (X.tsupport_bump σ τ (subset_tsupport _ h))⟩

/-- At every point some bump function is not zero. -/
theorem exists_bump_ne_zero (x : Space X) : ∃ σ, bump σ x ≠ 0 := by
  by_contra! h
  simpa [h] using sum_bump x

instance : T2Space (Space X) := by
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨σ, hσ⟩ := exists_bump_ne_zero x
  by_cases h : bump σ x = bump σ y
  · obtain ⟨z, rfl⟩ := exists_param_of_bump_ne_zero hσ
    obtain ⟨w, rfl⟩ := exists_param_of_bump_ne_zero (h ▸ hσ)
    obtain ⟨u, v, hu, hv, hzu, hwv, huv⟩ := t2_separation fun h : z = w => hxy (h ▸ rfl)
    exact ⟨_, _, isOpenEmbedding_param.isOpenMap u hu, isOpenEmbedding_param.isOpenMap v hv,
      mem_image_of_mem _ hzu, mem_image_of_mem _ hwv,
      (disjoint_image_iff isOpenEmbedding_param.injective).2 huv⟩
  · exact separated_by_continuous continuous_bump h

instance : CompactSpace (Space X) := by
  refine ⟨?_⟩
  have h : (univ : Set (Space X)) = ⋃ σ, param X σ '' tsupport (X.bump σ σ) := by
    refine (eq_univ_of_forall fun x => ?_).symm
    obtain ⟨σ, hσ⟩ := exists_bump_ne_zero x
    obtain ⟨z, rfl⟩ := exists_param_of_bump_ne_zero hσ
    exact mem_iUnion.2 ⟨σ, z, subset_tsupport _ hσ, rfl⟩
  rw [h]
  exact isCompact_iUnion fun σ => (X.bump_compact σ).isCompact.image continuous_param

/-- The inverse of a chart is smooth. -/
theorem contMDiff_param : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (param X σ) :=
  contMDiffOn_univ.1 <| contMDiffOn_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (chart_mem_atlas (X := X) (σ := σ)))

/-- The index of the chart at a point. -/
def index (x : Space X) : ι := (Quotient.out x).1

/-- A point lies in the chart at this point. -/
theorem mem_dom_index : z ∈ X.dom σ (index (param X σ z)) :=
  (param_eq_param.1 (Quotient.out_eq (param X σ z)).symm).1

/-- The derivative of the inverse of a chart is that of a transition map. -/
theorem mfderiv_param : mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (param X σ) z =
    fderiv ℝ (X.trans σ (index (param X σ z))) z := by
  have h : chart X (index (param X σ z)) ∘ param X σ =ᶠ[𝓝 z] X.trans σ (index (param X σ z)) := by
    filter_upwards [(X.isOpen_dom _ _).mem_nhds mem_dom_index] with w hw
    exact chart_param_of_mem hw
  rw [(contMDiff_param.mdifferentiableAt (by simp)).mfderiv, ← h.fderiv_eq, ← fderivWithin_univ]
  simp only [modelWithCornersSelf_coe, range_id]
  rfl

/-- The derivatives of the two transition maps between two charts are inverse. -/
theorem fderiv_trans_comp (hz : z ∈ X.dom σ τ) :
    (fderiv ℝ (X.trans τ σ) (X.trans σ τ z)).comp (fderiv ℝ (X.trans σ τ) z) =
      ContinuousLinearMap.id ℝ _ := by
  have hd : ∀ {σ τ : ι} {z}, z ∈ X.dom σ τ → DifferentiableAt ℝ (X.trans σ τ) z := fun hz =>
    (X.contDiffAt_trans hz).differentiableAt (by simp)
  rw [← fderiv_comp z (hd (X.mapsTo _ _ hz)) (hd hz), ← fderiv_id (𝕜 := ℝ) (x := z)]
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [(X.isOpen_dom _ _).mem_nhds hz] with w hw
  exact X.inverse _ _ _ hw

/-- The transition maps preserve the orientation of `ℂ^d`. -/
theorem det_fderiv_trans_pos (hz : z ∈ X.dom σ τ) :
    0 < LinearMap.det (fderiv ℝ (X.trans σ τ) z).toLinearMap := by
  refine (X.det_fderiv_trans_nonneg hz).lt_of_ne fun h => ?_
  have h1 := congrArg (fun A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => LinearMap.det A.toLinearMap)
    (fderiv_trans_comp hz)
  simp [LinearMap.det_comp, ← h] at h1

/-- The coordinates of a point in the chart at this point. -/
theorem chart_symm_index {x : Space X} : param X (index x) (chart X (index x) x) = x :=
  (chart X (index x)).left_inv (mem_chart_source (Fin d → ℂ) x)

/-- A change of coordinates of tangent vectors is the derivative of a transition map. -/
theorem tangentCoordChange_eq {x y : Space X}
    (h : chart X (index x) x ∈ X.dom (index x) (index y)) :
    tangentCoordChange 𝓘(ℝ, Fin d → ℂ) x y x =
      fderiv ℝ (X.trans (index x) (index y)) (chart X (index x) x) := by
  have h1 : chart X (index y) ∘ param X (index x) =ᶠ[𝓝 (chart X (index x) x)]
      X.trans (index x) (index y) := by
    filter_upwards [(X.isOpen_dom _ _).mem_nhds h] with w hw
    exact chart_param_of_mem hw
  rw [tangentCoordChange_def, ← h1.fderiv_eq, ← fderivWithin_univ]
  simp only [modelWithCornersSelf_coe, range_id]
  rfl

variable (X) in
/-- The glued space with an orientation of `ℂ^d` in all charts. -/
def orientation (o : Orientation ℝ (Fin d → ℂ) (Fin (Module.finrank ℝ (Fin d → ℂ)))) :
    Manifold.Orientation 𝓘(ℝ, Fin d → ℂ) (Space X) where
  toFun _ := o
  locally_const x₀ := by
    filter_upwards [(chart X (index x₀)).open_source.mem_nhds (mem_chart_source _ x₀)] with x hx
    have h : chart X (index x) x ∈ X.dom (index x) (index x₀) := by
      obtain ⟨w, -, hw⟩ := hx
      exact (param_eq_param.1 (chart_symm_index.trans hw.symm)).1
    have hd := det_fderiv_trans_pos h
    rw [← tangentCoordChange_eq h] at hd
    let A : (Fin d → ℂ) ≃ₗ[ℝ] (Fin d → ℂ) := LinearMap.equivOfDetNeZero _ hd.ne'
    refine ⟨A, fun v => rfl, ?_⟩
    exact (Orientation.map_eq_iff_det_pos o A (by simp)).2 hd

end Published3.Links.GluedAtlas
