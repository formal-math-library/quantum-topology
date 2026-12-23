/-
The depth function of the model of a Dehn filling.
-/
import Canon.Lemmas.Hyperbolic.PinchedFilling.DepthHoro
import Canon.Lemmas.Hyperbolic.PinchedFilling.ModelAtlas

/-!
# The depth function of the model of a Dehn filling

Let `D` be filling data for a complete hyperbolic structure `S` on `X`, and let `C k`, `k ∈ s`, be
finitely many cusp charts of `S` disjoint from the cusps to be filled: the cusps that stay open.

* `Hyperbolic.CompleteStructure.FillingData.modelDepth`: the function on the model `D.Model` which
  is the sum of the depths of the cusps `C k` on the core and `0` on the solid tori.
* `Hyperbolic.CompleteStructure.FillingData.continuous_modelDepth`: it is continuous.
* `Hyperbolic.CompleteStructure.FillingData.isCompact_setOf_modelDepth_le`: its sublevel sets are
  compact when those of the sum of the depths are compact in the core.

* `Hyperbolic.CompleteStructure.FillingData.contDiffOn_modelDepth_paramThick`,
  `Hyperbolic.CompleteStructure.FillingData.abs_fderiv_modelDepth_paramThick_le`: in the
  parametrisation of the thick part of the model it is of class `C¹` with differential of norm at
  most `1` for the hyperbolic metric.
* `Hyperbolic.CompleteStructure.FillingData.modelDepth_paramTube`,
  `Hyperbolic.CompleteStructure.FillingData.modelDepth_paramCore`: it vanishes in the
  parametrisations of the tubes and of the cores of the solid tori.
* `Hyperbolic.CompleteStructure.FillingData.contDiffOn_modelDepth_atlasParam`,
  `Hyperbolic.CompleteStructure.FillingData.abs_fderiv_modelDepth_atlasParam_le`: hence in every
  parametrisation of the family `FillingData.atlasParam` it is of class `C¹` on the domain, with
  differential of norm at most `1` for the metric of the parametrisation.

This is the function `β` of `Riemannian.ParamAtlas.admits` for the model: a proper function with
differential of norm at most `1`, whose existence makes the metric of the model complete.
-/

open Metric Set Topology Riemannian

noncomputable section

namespace Hyperbolic

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- The depth of a cusp vanishes outside the cusp. -/
theorem CuspChart.depth_of_notMem_range (C : S.CuspChart) {x : X} (hx : x ∉ range C.E) :
    C.depth x = 0 :=
  C.depth_of_notMem fun ⟨q, _, hq⟩ => hx ⟨q, hq⟩

namespace FillingData

variable {ι : Type} (D : S.FillingData ι) {κ : Type*} (s : Finset κ) (C : κ → S.CuspChart)

/-- The depths of cusps disjoint from the cusps to be filled vanish on these. -/
theorem sum_depth_apply (h : ∀ k ∈ s, ∀ i, Disjoint (range (C k).E) (range (D.chart i).E))
    (i : ι) (q : Circle × Circle × Ici (1 : ℝ)) :
    ∑ k ∈ s, (C k).depth ((D.chart i).E q) = 0 :=
  Finset.sum_eq_zero fun k hk => (C k).depth_of_notMem_range fun hx =>
    Set.disjoint_left.1 (h k hk i) hx ⟨q, rfl⟩

/-- **The depth function of the model** of a filling: on the core at height `2` it is the sum of
the depths of the cusps `C k`, `k ∈ s`, which are disjoint from the filled cusps (the cusps that
stay open), and it vanishes on the solid tori. -/
def modelDepth (h : ∀ k ∈ s, ∀ i, Disjoint (range (C k).E) (range (D.chart i).E)) :
    D.Model → ℝ :=
  GluedSpace.desc (fun x : D.core 2 => ∑ k ∈ s, (C k).depth (x : X)) (fun _ => 0)
    fun p => D.sum_depth_apply s C h p.1 (p.2.1, p.2.2, rayTwo)

variable {D s C}
variable (h : ∀ k ∈ s, ∀ i, Disjoint (range (C k).E) (range (D.chart i).E))

/-- The depth function of the model on the core. -/
theorem modelDepth_inl (x : D.core 2) :
    D.modelDepth s C h (GluedSpace.inl D.seamCore seamTorus x) = ∑ k ∈ s, (C k).depth (x : X) :=
  rfl

/-- The depth function of the model vanishes on the solid tori. -/
theorem modelDepth_inr (z : ι × (closedBall (0 : ℂ) 1 × Circle)) :
    D.modelDepth s C h (GluedSpace.inr D.seamCore seamTorus z) = 0 :=
  rfl

/-- The depth function of the model vanishes on the parts of the filled cusps that lie in the
core. -/
theorem modelDepth_inl_of_mem_range {x : D.core 2} {i : ι} (hx : (x : X) ∈ range (D.chart i).E) :
    D.modelDepth s C h (GluedSpace.inl D.seamCore seamTorus x) = 0 := by
  obtain ⟨q, hq⟩ := hx
  rw [modelDepth_inl, ← hq]
  exact D.sum_depth_apply s C h i q

/-- The depth function of the model is non-negative. -/
theorem modelDepth_nonneg (z : D.Model) : 0 ≤ D.modelDepth s C h z := by
  rcases GluedSpace.exists_inl_or_inr z with ⟨x, rfl⟩ | ⟨w, rfl⟩
  · rw [modelDepth_inl]
    exact Finset.sum_nonneg fun k _ => (C k).depth_nonneg _
  · rw [modelDepth_inr]

/-- The depth function of the model is continuous. -/
theorem continuous_modelDepth [TopologicalSpace ι] : Continuous (D.modelDepth s C h) :=
  GluedSpace.continuous_desc _
    (continuous_finsetSum s fun k _ => (C k).continuous_depth.comp continuous_subtype_val)
    continuous_const

/-- **Properness of the depth function of the model**: its sublevel sets are compact as soon as
the sublevel sets of the sum of the depths are compact in the core at height `2`. -/
theorem isCompact_setOf_modelDepth_le [TopologicalSpace ι] [DiscreteTopology ι] [Finite ι]
    (hcpt : ∀ c : ℝ, IsCompact {x : X | x ∈ D.core 2 ∧ ∑ k ∈ s, (C k).depth x ≤ c}) (c : ℝ) :
    IsCompact {z : D.Model | D.modelDepth s C h z ≤ c} := by
  have hB : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have h1 : IsCompact (GluedSpace.inl D.seamCore seamTorus ''
      {x : D.core 2 | ∑ k ∈ s, (C k).depth (x : X) ≤ c}) := by
    refine IsCompact.image ?_ GluedSpace.continuous_inl
    rw [Subtype.isCompact_iff]
    have : (Subtype.val '' {x : D.core 2 | ∑ k ∈ s, (C k).depth (x : X) ≤ c}) =
        {x : X | x ∈ D.core 2 ∧ ∑ k ∈ s, (C k).depth x ≤ c} := by
      ext x
      constructor
      · rintro ⟨x', hx', rfl⟩
        exact ⟨x'.2, hx'⟩
      · rintro ⟨hx1, hx2⟩
        exact ⟨⟨x, hx1⟩, hx2, rfl⟩
    rw [this]
    exact hcpt c
  have h2 : IsCompact (range (GluedSpace.inr D.seamCore (seamTorus (ι := ι)))) :=
    isCompact_range GluedSpace.continuous_inr
  refine (h1.union h2).of_isClosed_subset
    (isClosed_le (continuous_modelDepth h) continuous_const) ?_
  intro z hz
  rcases GluedSpace.exists_inl_or_inr z with ⟨x, rfl⟩ | ⟨w, rfl⟩
  · exact Or.inl ⟨x, hz, rfl⟩
  · exact Or.inr ⟨w, rfl⟩

/-- The sublevel sets of the sum of the depths of the cusps that stay open are compact in the core
at height `2`, as soon as the complement of the parts above a height of all the cusps, filled or
open, is compact. -/
theorem isCompact_setOf_mem_core_sum_depth_le (hs : ∀ j, j ∈ s)
    (hcpt : ∀ a : ℝ, 1 ≤ a → IsCompact {x : X | (∀ i, x ∉ (D.chart i).E '' {q | a < (q.2.2 : ℝ)}) ∧
      ∀ j, x ∉ (C j).E '' {q | a < (q.2.2 : ℝ)}}) (c : ℝ) :
    IsCompact {x : X | x ∈ D.core 2 ∧ ∑ k ∈ s, (C k).depth x ≤ c} := by
  refine (hcpt (max 2 (Real.exp (c + 3 / 2))) (le_max_of_le_left one_le_two)).of_isClosed_subset
    ((D.isClosed_core one_le_two).inter
      (isClosed_le (continuous_finsetSum s fun k _ => (C k).continuous_depth) continuous_const)) ?_
  rintro x ⟨hx1, hx2⟩
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rintro ⟨q, hq, rfl⟩
    have hq' : max 2 (Real.exp (c + 3 / 2)) < (q.2.2 : ℝ) := hq
    exact hx1 i ⟨q, show (2 : ℝ) < (q.2.2 : ℝ) from lt_of_le_of_lt (le_max_left _ _) hq', rfl⟩
  · rintro ⟨q, hq, rfl⟩
    have hq' : max 2 (Real.exp (c + 3 / 2)) < (q.2.2 : ℝ) := hq
    have hle : (C j).depth ((C j).E q) ≤ c :=
      (Finset.single_le_sum (f := fun k => (C k).depth ((C j).E q))
        (fun k _ => (C k).depth_nonneg _) (hs j)).trans hx2
    exact (C j).notMem_of_depth_le hle
      ⟨q, show Real.exp (c + 3 / 2) < (q.2.2 : ℝ) from lt_of_le_of_lt (le_max_right _ _) hq', rfl⟩

/-- **Properness of the depth function of the model**: its sublevel sets are compact as soon as
the complement of the parts above a height of all the cusps, filled or open, is compact. -/
theorem isCompact_setOf_modelDepth_le_of_isCompact [TopologicalSpace ι] [DiscreteTopology ι]
    [Finite ι] (hs : ∀ j, j ∈ s)
    (hcpt : ∀ a : ℝ, 1 ≤ a → IsCompact {x : X | (∀ i, x ∉ (D.chart i).E '' {q | a < (q.2.2 : ℝ)}) ∧
      ∀ j, x ∉ (C j).E '' {q | a < (q.2.2 : ℝ)}}) (c : ℝ) :
    IsCompact {z : D.Model | D.modelDepth s C h z ≤ c} :=
  isCompact_setOf_modelDepth_le h (isCompact_setOf_mem_core_sum_depth_le hs hcpt) c

/-! ### The depth function in the parametrisations of the model -/

/-- In the parametrisation of the thick part, the depth function of the model is the sum of the
depths read in horospherical coordinates. -/
theorem modelDepth_paramThick {y : E3} (hy : y ∈ D.domThick) :
    D.modelDepth s C h (D.paramThick y) =
      ∑ k ∈ s, (C k).depth (S.proj (UpperHalfSpace.horo.symm y)) := by
  rw [D.paramThick_of_mem (D.thick_subset_core hy), modelDepth_inl]

/-- In the parametrisation of the thick part, the depth function of the model is of class
`C¹`. -/
theorem contDiffOn_modelDepth_paramThick :
    ContDiffOn ℝ 1 (D.modelDepth s C h ∘ D.paramThick) D.domThick :=
  (contDiff_sum_depth_proj_horo s C).contDiffOn.congr fun _ hy => modelDepth_paramThick h hy

/-- In the parametrisation of the thick part, the differential of the depth function of the model
has norm at most `1` for the hyperbolic metric `dr² + e^{2r} (dx² + dy²)`. -/
theorem abs_fderiv_modelDepth_paramThick_le [Finite ι]
    (hpair : (s : Set κ).PairwiseDisjoint fun k => range (C k).E) {y : E3}
    (hy : y ∈ D.domThick) (v : E3) :
    |fderiv ℝ (D.modelDepth s C h ∘ D.paramThick) y v| ≤
      √(warpedMetric Real.exp Real.exp y v v) := by
  have he : (D.modelDepth s C h ∘ D.paramThick) =ᶠ[𝓝 y]
      fun y : E3 => ∑ k ∈ s, (C k).depth (S.proj (UpperHalfSpace.horo.symm y)) :=
    Filter.eventually_of_mem (D.isOpen_domThick.mem_nhds hy) fun _ hz => modelDepth_paramThick h hz
  rw [he.fderiv_eq]
  exact abs_fderiv_sum_depth_proj_horo_le s C hpair y v

/-- The depth function of the model vanishes on the image of the parametrisation of the tube of
a filled cusp. -/
theorem modelDepth_paramTube (i : ι) (y : E3) : D.modelDepth s C h (D.paramTube i y) = 0 := by
  rcases le_or_gt (y 0) (D.chart i).seamRadius with hle | hgt
  · rw [D.paramTube_of_le hle]
    exact modelDepth_inr h _
  · rw [D.paramTube_of_gt hgt]
    exact modelDepth_inl_of_mem_range h (i := i) ⟨_, rfl⟩

/-- The depth function of the model vanishes on the image of the parametrisation of the core of
the solid torus of a filled cusp. -/
theorem modelDepth_paramCore (i : ι) (y : E3) : D.modelDepth s C h (D.paramCore i y) = 0 :=
  modelDepth_inr h _

/-- In the parametrisation of a tube, the depth function of the model is the zero function. -/
theorem modelDepth_comp_paramTube (i : ι) :
    D.modelDepth s C h ∘ D.paramTube i = fun _ => 0 :=
  funext fun y => modelDepth_paramTube h i y

/-- In the parametrisation of the core of a solid torus, the depth function of the model is the
zero function. -/
theorem modelDepth_comp_paramCore (i : ι) :
    D.modelDepth s C h ∘ D.paramCore i = fun _ => 0 :=
  funext fun y => modelDepth_paramCore h i y

/-- In the parametrisation of a tube, the depth function of the model is of class `C¹`. -/
theorem contDiff_modelDepth_paramTube (i : ι) :
    ContDiff ℝ 1 (D.modelDepth s C h ∘ D.paramTube i) := by
  rw [modelDepth_comp_paramTube]
  exact contDiff_const

/-- In the parametrisation of a tube, the differential of the depth function of the model is
zero. -/
theorem fderiv_modelDepth_paramTube (i : ι) (y : E3) :
    fderiv ℝ (D.modelDepth s C h ∘ D.paramTube i) y = 0 := by
  rw [modelDepth_comp_paramTube]
  exact fderiv_const_apply 0

/-- In the parametrisation of the core of a solid torus, the depth function of the model is of
class `C¹`. -/
theorem contDiff_modelDepth_paramCore (i : ι) :
    ContDiff ℝ 1 (D.modelDepth s C h ∘ D.paramCore i) := by
  rw [modelDepth_comp_paramCore]
  exact contDiff_const

/-- In the parametrisation of the core of a solid torus, the differential of the depth function
of the model is zero. -/
theorem fderiv_modelDepth_paramCore (i : ι) (y : E3) :
    fderiv ℝ (D.modelDepth s C h ∘ D.paramCore i) y = 0 := by
  rw [modelDepth_comp_paramCore]
  exact fderiv_const_apply 0

/-! ### The depth function in the family of parametrisations -/

/-- In each parametrisation of the model, of the thick part, of a tube or of the core of a solid
torus, the depth function of the model is of class `C¹` on the domain. -/
theorem contDiffOn_modelDepth_atlasParam (ρ : ℝ) (a : Unit ⊕ (ι ⊕ ι)) :
    ContDiffOn ℝ 1 (D.modelDepth s C h ∘ D.atlasParam a) (D.atlasDom ρ a) := by
  rcases a with _ | i | i
  · exact contDiffOn_modelDepth_paramThick h
  · exact (contDiff_modelDepth_paramTube h i).contDiffOn
  · exact (contDiff_modelDepth_paramCore h i).contDiffOn

/-- In each parametrisation of the model, the differential of the depth function of the model has
norm at most `1` for the metric of the parametrisation: the hyperbolic metric on the thick part,
where the depth function is a sum of depths of disjoint cusps, and any metric at all on the tubes
and the cores of the solid tori, where it vanishes. -/
theorem abs_fderiv_modelDepth_atlasParam_le [Finite ι]
    (hpair : (s : Set κ).PairwiseDisjoint fun k => range (C k).E) (ρ : ℝ) (a : Unit ⊕ (ι ⊕ ι))
    {y : E3} (hy : y ∈ D.atlasDom ρ a) (v : E3) :
    |fderiv ℝ (D.modelDepth s C h ∘ D.atlasParam a) y v| ≤ √(D.atlasMetric ρ a y v v) := by
  rcases a with _ | i | i
  · exact abs_fderiv_modelDepth_paramThick_le h hpair hy v
  · have h0 : fderiv ℝ (D.modelDepth s C h ∘ D.atlasParam (.inr (.inl i))) y v = 0 := by
      rw [show D.atlasParam (.inr (.inl i)) = D.paramTube i from rfl,
        fderiv_modelDepth_paramTube h i y]
      rfl
    rw [h0, abs_zero]
    exact Real.sqrt_nonneg _
  · have h0 : fderiv ℝ (D.modelDepth s C h ∘ D.atlasParam (.inr (.inr i))) y v = 0 := by
      rw [show D.atlasParam (.inr (.inr i)) = D.paramCore i from rfl,
        fderiv_modelDepth_paramCore h i y]
      rfl
    rw [h0, abs_zero]
    exact Real.sqrt_nonneg _

end FillingData

end CompleteStructure

end Hyperbolic
