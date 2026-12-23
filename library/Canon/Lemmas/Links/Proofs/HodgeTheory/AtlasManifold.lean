import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Stokes
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The manifold of an atlas on `ℂ^d`

A `HodgeRiemann.ChartAtlas` describes a compact complex manifold by finitely many charts, all equal
to `ℂ^d`, their transitions and a partition of unity. This file glues the charts to a smooth
manifold of dimension `2 d`.

## Main definitions and results

* `Space X`: the manifold glued from the charts of the atlas `X`.
* `Realization X M`: the charts of `X` are charts of the manifold `M`, which they cover.
* `glued X`: the manifold `Space X` is such a manifold.
* `Realization.t2Space`, `Realization.compactSpace`: such a manifold is compact and Hausdorff.
-/

open HodgeRiemann Module MeasureTheory Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace Published.Links.SquareIntegrableForm

variable {ι : Type} [Fintype ι] {d : ℕ}

/-- The real coordinates of `ℂ^d`, in their order. -/
def coordIndex (d : ℕ) : Fin (d * 2) ≃ Coord d := finProdFinEquiv.symm.trans toLex

/-- The space `ℂ^d` in its real coordinates. -/
def real (d : ℕ) : (Fin d → ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin (d * 2)) :=
  (Form.coordEquiv d ≪≫ₗ LinearEquiv.funCongrLeft ℝ ℝ (coordIndex d) ≪≫ₗ
    (WithLp.linearEquiv 2 ℝ (Fin (d * 2) → ℝ)).symm).toContinuousLinearEquiv

theorem real_apply (z : Fin d → ℂ) (i : Fin (d * 2)) :
    real d z i = Form.coordFun (coordIndex d i) z :=
  rfl

theorem real_coordVec (i : Fin (d * 2)) :
    real d (Form.coordVec (coordIndex d i)) = EuclideanSpace.single i 1 := by
  ext j
  rw [real_apply, Form.coordFun_coordVec, PiLp.single_apply]
  exact if_congr (coordIndex d).injective.eq_iff rfl rfl

/-- The real coordinates keep the volume. -/
theorem measurePreserving_real : MeasurePreserving (real d) := by
  have h : MeasurePreserving (fun (z : Fin d → ℂ) (i : Fin (d * 2)) =>
      Form.coordFun (coordIndex d i) z) := by
    have hm : Measurable (fun (z : Fin d → ℂ) (i : Fin (d * 2)) =>
        Form.coordFun (coordIndex d i) z) := measurable_pi_lambda _ fun i =>
      (Form.coordFun (coordIndex d i)).continuous_of_finiteDimensional.measurable
    refine ⟨hm, ?_⟩
    · refine (Measure.pi_eq fun s hs => ?_).symm
      have hbox : (fun (z : Fin d → ℂ) (i : Fin (d * 2)) =>
          Form.coordFun (coordIndex d i) z) ⁻¹' univ.pi s = univ.pi fun j : Fin d =>
            Complex.measurableEquivRealProd ⁻¹'
              (s (finProdFinEquiv (j, 0)) ×ˢ s (finProdFinEquiv (j, 1))) := by
        ext z
        simp only [mem_preimage, mem_univ_pi]
        refine finProdFinEquiv.surjective.forall.trans (Prod.forall.trans
          (forall_congr' fun j => Fin.forall_fin_two.trans ?_))
        simp [coordIndex, Form.coordFun]
      rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hbox, volume_pi, Measure.pi_pi,
        ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Complex.volume_preserving_equiv_real_prod.measure_preimage
        ((hs _).prod (hs _)).nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod,
        Fin.prod_univ_two]
  exact (PiLp.volume_preserving_toLp _).comp h

/-- The points of two charts which are glued. -/
def gluing (X : ChartAtlas ι d) : Setoid (Σ _ : ι, Fin d → ℂ) where
  r p q := p.2 ∈ X.dom p.1 q.1 ∧ X.trans p.1 q.1 p.2 = q.2
  iseqv :=
    { refl := fun p => ⟨by rw [X.dom_self]; exact mem_univ _, X.trans_self _ _⟩
      symm := fun h => ⟨h.2 ▸ X.mapsTo _ _ h.1, h.2 ▸ X.inverse _ _ _ h.1⟩
      trans := fun {p q r} h h' => by
        have h1 := X.cocycle q.1 p.1 r.1 q.2 (h.2 ▸ X.mapsTo _ _ h.1) h'.1
        rw [show X.trans q.1 p.1 q.2 = p.2 from h.2 ▸ X.inverse _ _ _ h.1] at h1
        exact ⟨h1.1, h1.2.trans h'.2⟩ }

/-- The space glued from the charts of an atlas. -/
def Space (X : ChartAtlas ι d) : Type := Quotient (gluing X)

variable (X : ChartAtlas ι d)

instance : TopologicalSpace (Space X) := inferInstanceAs (TopologicalSpace (Quotient (gluing X)))

/-- The point with given coordinates in the chart `σ`. -/
def toSpace (σ : ι) (z : Fin d → ℂ) : Space X := Quotient.mk (gluing X) ⟨σ, z⟩

variable {X}

theorem toSpace_eq_toSpace_iff {σ τ : ι} {z w : Fin d → ℂ} :
    toSpace X σ z = toSpace X τ w ↔ z ∈ X.dom σ τ ∧ X.trans σ τ z = w :=
  Quotient.eq

theorem exists_toSpace_eq (x : Space X) : ∃ σ z, toSpace X σ z = x := by
  obtain ⟨⟨σ, z⟩, rfl⟩ := Quotient.exists_rep x
  exact ⟨σ, z, rfl⟩

theorem isOpenEmbedding_toSpace (σ : ι) : IsOpenEmbedding (toSpace X σ) := by
  refine .of_continuous_injective_isOpenMap (continuous_quotient_mk'.comp continuous_sigmaMk)
    (fun z w h => ?_) fun U hU => ?_
  · rw [← (toSpace_eq_toSpace_iff.1 h).2, X.trans_self]
  · refine isQuotientMap_quotient_mk'.isOpen_preimage.1 (isOpen_sigma_iff.2 fun τ => ?_)
    have h : Sigma.mk τ ⁻¹' (Quotient.mk (gluing X) ⁻¹' (toSpace X σ '' U)) =
        X.dom τ σ ∩ X.trans τ σ ⁻¹' U := by
      ext w
      constructor
      · rintro ⟨z, hz, h⟩
        obtain ⟨h1, h2⟩ := toSpace_eq_toSpace_iff.1 h.symm
        exact ⟨h1, mem_preimage.2 (h2.symm ▸ hz)⟩
      · exact fun h => ⟨_, h.2, (toSpace_eq_toSpace_iff.2 ⟨h.1, rfl⟩).symm⟩
    exact h ▸ (X.holomorphic τ σ).continuousOn.isOpen_inter_preimage (X.isOpen_dom τ σ) hU

variable (X) in
/-- The chart `σ` of the glued space, in real coordinates. -/
def spaceChart (σ : ι) : OpenPartialHomeomorph (Space X) (EuclideanSpace ℝ (Fin (d * 2))) :=
  ((isOpenEmbedding_toSpace (X := X) σ).toOpenPartialHomeomorph).symm.trans
    (real d).toHomeomorph.toOpenPartialHomeomorph

theorem spaceChart_target (σ : ι) : (spaceChart X σ).target = univ := by
  simp [spaceChart]

theorem spaceChart_source (σ : ι) : (spaceChart X σ).source = range (toSpace X σ) := by
  simp [spaceChart]

theorem spaceChart_symm (σ : ι) (z : Fin d → ℂ) :
    (spaceChart X σ).symm (real d z) = toSpace X σ z := by
  simp [spaceChart]

theorem spaceChart_toSpace (σ : ι) (z : Fin d → ℂ) :
    spaceChart X σ (toSpace X σ z) = real d z := by
  rw [← spaceChart_symm, (spaceChart X σ).right_inv (spaceChart_target σ ▸ mem_univ _)]

instance : ChartedSpace (EuclideanSpace ℝ (Fin (d * 2))) (Space X) where
  atlas := range (spaceChart X)
  chartAt x := spaceChart X (Quotient.out x).1
  mem_chart_source x := by
    rw [spaceChart_source]
    exact ⟨(Quotient.out x).2, Quotient.out_eq x⟩
  chart_mem_atlas x := mem_range_self _

instance : IsManifold (𝓡 (d * 2)) ∞ (Space X) := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨σ, rfl⟩ ⟨τ, rfl⟩
  have h : ContDiffOn ℝ ∞ (fun y => real d (X.trans σ τ ((real d).symm y)))
      ((real d).symm ⁻¹' X.dom σ τ) := (real d).contDiff.comp_contDiffOn
    (((X.holomorphic σ τ).restrict_scalars ℝ).comp (real d).symm.contDiff.contDiffOn
      (mapsTo_preimage _ _))
  have hy : ∀ y ∈ ((spaceChart X σ).symm.trans (spaceChart X τ)).source,
      (real d).symm y ∈ X.dom σ τ ∧ (spaceChart X σ).symm y =
        toSpace X τ (X.trans σ τ ((real d).symm y)) := fun y hy => by
    obtain ⟨z, rfl⟩ := (real d).surjective y
    rw [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage, spaceChart_source,
      spaceChart_symm] at hy
    obtain ⟨w, hw⟩ := hy.2
    obtain ⟨h1, h2⟩ := toSpace_eq_toSpace_iff.1 hw.symm
    rw [(real d).symm_apply_apply, spaceChart_symm, h2, hw]
    exact ⟨h1, rfl⟩
  refine (h.mono fun y h' => (hy y h'.1).1).congr fun y h' => ?_
  change spaceChart X τ ((spaceChart X σ).symm y) = _
  rw [(hy y h'.1).2, spaceChart_toSpace]

/-- A manifold covered by the charts of an atlas on `ℂ^d`, which its own atlas contains. -/
structure Realization (X : ChartAtlas ι d) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (d * 2))) M] where
  /-- The charts, with values in the real coordinates of `ℂ^d`. -/
  chart : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (d * 2)))
  chart_mem : ∀ σ, chart σ ∈ atlas (EuclideanSpace ℝ (Fin (d * 2))) M
  target_eq : ∀ σ, (chart σ).target = univ
  exists_mem_source : ∀ x, ∃ σ, x ∈ (chart σ).source
  symm_eq_symm_iff : ∀ σ τ z w, (chart σ).symm (real d z) = (chart τ).symm (real d w) ↔
    z ∈ X.dom σ τ ∧ X.trans σ τ z = w

variable (X) in
/-- The glued space realises the atlas. -/
def glued : Realization X (Space X) where
  chart := spaceChart X
  chart_mem := mem_range_self
  target_eq := spaceChart_target
  exists_mem_source x := by
    obtain ⟨σ, z, rfl⟩ := exists_toSpace_eq x
    exact ⟨σ, by rw [spaceChart_source]; exact mem_range_self z⟩
  symm_eq_symm_iff σ τ z w := by
    rw [spaceChart_symm, spaceChart_symm]
    exact toSpace_eq_toSpace_iff

namespace Realization

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (d * 2))) M]
  (R : Realization X M)

/-- The point with given coordinates in a chart. -/
def point (σ : ι) (z : Fin d → ℂ) : M := (R.chart σ).symm (real d z)

theorem point_eq_point_iff {σ τ : ι} {z w : Fin d → ℂ} :
    R.point σ z = R.point τ w ↔ z ∈ X.dom σ τ ∧ X.trans σ τ z = w :=
  R.symm_eq_symm_iff σ τ z w

theorem chart_point (σ : ι) (z : Fin d → ℂ) : R.chart σ (R.point σ z) = real d z :=
  (R.chart σ).right_inv (R.target_eq σ ▸ mem_univ _)

theorem point_mem_source (σ : ι) (z : Fin d → ℂ) : R.point σ z ∈ (R.chart σ).source :=
  (R.chart σ).map_target (R.target_eq σ ▸ mem_univ _)

theorem point_symm_chart {σ : ι} {x : M} (hx : x ∈ (R.chart σ).source) :
    R.point σ ((real d).symm (R.chart σ x)) = x := by
  rw [point, (real d).apply_symm_apply, (R.chart σ).left_inv hx]

theorem exists_point_eq (x : M) : ∃ σ z, R.point σ z = x := by
  obtain ⟨σ, hσ⟩ := R.exists_mem_source x
  exact ⟨σ, _, R.point_symm_chart hσ⟩

theorem isOpenEmbedding_point (σ : ι) : IsOpenEmbedding (R.point σ) :=
  ((R.chart σ).symm.isOpenEmbedding (R.target_eq σ)).comp
    (real d).toHomeomorph.isOpenEmbedding

/-- The bump function of a chart on the manifold. -/
def bump (σ : ι) (x : M) : ℝ :=
  X.bump σ (R.exists_point_eq x).choose (R.exists_point_eq x).choose_spec.choose

theorem bump_point (σ τ : ι) (z : Fin d → ℂ) : R.bump σ (R.point τ z) = X.bump σ τ z := by
  obtain ⟨h1, h2⟩ :=
    R.point_eq_point_iff.1 (R.exists_point_eq (R.point τ z)).choose_spec.choose_spec
  rw [bump, ← X.bump_trans _ _ _ _ h1, h2]

theorem continuous_bump (σ : ι) : Continuous (R.bump σ) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨τ, z, rfl⟩ := R.exists_point_eq x
  refine (R.isOpenEmbedding_point τ).continuousAt_iff.1 ?_
  rw [show R.bump σ ∘ R.point τ = X.bump σ τ from funext (R.bump_point σ τ)]
  exact (X.bump_smooth σ τ).continuous.continuousAt

theorem sum_bump (x : M) : ∑ σ, R.bump σ x = 1 := by
  obtain ⟨τ, z, rfl⟩ := R.exists_point_eq x
  simp only [bump_point, X.sum_bump]

theorem mem_source_of_bump_ne_zero {σ : ι} {x : M} (h : R.bump σ x ≠ 0) :
    x ∈ (R.chart σ).source := by
  obtain ⟨τ, z, rfl⟩ := R.exists_point_eq x
  rw [bump_point] at h
  have h1 := X.tsupport_bump σ τ (subset_tsupport _ h)
  rw [R.point_eq_point_iff.2 ⟨h1, rfl⟩]
  exact R.point_mem_source σ _

theorem exists_bump_ne_zero (x : M) : ∃ σ, R.bump σ x ≠ 0 := by
  by_contra! h
  simpa [h] using R.sum_bump x

include R in
/-- The bump functions separate the points of different charts. -/
theorem t2Space : T2Space M := by
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨σ, hσ⟩ := R.exists_bump_ne_zero x
  by_cases hy : R.bump σ y = 0
  · exact separated_by_continuous (R.continuous_bump σ) fun h => hσ (h.trans hy)
  · have hx := R.point_symm_chart (R.mem_source_of_bump_ne_zero hσ)
    have hy := R.point_symm_chart (R.mem_source_of_bump_ne_zero hy)
    rw [← hx, ← hy] at hxy ⊢
    exact separated_by_isOpenEmbedding (R.isOpenEmbedding_point σ) fun h => hxy (by rw [h])

include R in
/-- The supports of the bump functions cover the manifold. -/
theorem compactSpace : CompactSpace M := by
  refine ⟨?_⟩
  have h : (univ : Set M) = ⋃ σ, R.point σ '' tsupport (X.bump σ σ) := by
    refine (eq_univ_of_forall fun x => ?_).symm
    obtain ⟨σ, hσ⟩ := R.exists_bump_ne_zero x
    have hx := R.point_symm_chart (R.mem_source_of_bump_ne_zero hσ)
    rw [← hx, bump_point] at hσ
    exact mem_iUnion.2 ⟨σ, _, subset_tsupport _ hσ, hx⟩
  rw [h]
  exact isCompact_iUnion fun σ =>
    (X.bump_compact σ).isCompact.image (R.isOpenEmbedding_point σ).continuous

end Realization

instance : T2Space (Space X) := (glued X).t2Space

instance : CompactSpace (Space X) := (glued X).compactSpace

instance : MeasurableSpace (Space X) := borel (Space X)

instance : BorelSpace (Space X) := ⟨rfl⟩

end Published.Links.SquareIntegrableForm
