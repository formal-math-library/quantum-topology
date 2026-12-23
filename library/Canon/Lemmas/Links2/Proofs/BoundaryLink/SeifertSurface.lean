/-
Seifert surfaces as subsets and as embedded surfaces.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Knot.Complement
import Canon.Knot.Seifert
import Canon.Lemmas.FloerApplications.Contact.BandedDisc.Type
import Canon.Lemmas.Links2.Proofs.BoundaryLink.FlatChart
import Canon.Lemmas.Links2.Proofs.BoundaryLink.FlatSubset
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Surface.TypeOrientable

/-!
# Seifert surfaces as subsets and as embedded surfaces

A Seifert surface of a knot in a 3-manifold is given in two ways: as a subset which charts of the
manifold flatten, with the topological type of a surface with one boundary circle, and as the
image of a compact connected oriented smooth surface under a smooth embedding which carries the
boundary to the knot.  Each description gives the other.

## Main results

* `Published2.Links.BoundaryLink.exists_structure_of_isSeifertSurface`: the smooth structure of a
  subset.
* `Published2.Links.BoundaryLink.isSeifertSurface_range`: the image of an embedded surface.
-/

open Function Manifold Set Topology
open scoped ContDiff

noncomputable section

namespace Published2.Links.BoundaryLink

/-- The inclusion `(a, t) ↦ (0, t, a)` of the model of surfaces with boundary in space. -/
def edgeIncl : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
    EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => !₂[0, q.2 0, q.1 0]
      map_add' := fun q q' => by ext i; fin_cases i <;> simp
      map_smul' := fun c q => by ext i; fin_cases i <;> simp }

/-- The retraction `(y₀, y₁, y₂) ↦ (y₂, y₁)` of space onto the plane of the model. -/
def edgeRetr : EuclideanSpace ℝ (Fin 3) →L[ℝ]
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => (!₂[y 2], !₂[y 1])
      map_add' := fun q q' => by refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> simp
      map_smul' := fun c q => by refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> simp }

theorem edgeRetr_edgeIncl (q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    edgeRetr (edgeIncl q) = q := by
  refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> rfl

theorem mem_image_edgeIncl (y : EuclideanSpace ℝ (Fin 3)) :
    y ∈ edgeIncl '' range ((𝓡 1).prod (𝓡∂ 1)) ↔ y 0 = 0 ∧ 0 ≤ y 1 := by
  rw [ModelWithCorners.range_prod, range_modelWithCornersEuclideanHalfSpace]
  constructor
  · rintro ⟨q, ⟨-, hq⟩, rfl⟩
    exact ⟨rfl, hq⟩
  · rintro ⟨h0, h1⟩
    refine ⟨edgeRetr y, ⟨by simp, h1⟩, ?_⟩
    ext i
    fin_cases i
    exacts [h0.symm, rfl, rfl]

theorem mem_frontier_model (q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    q ∈ frontier (range ((𝓡 1).prod (𝓡∂ 1))) ↔ q.2 0 = 0 := by
  rw [ModelWithCorners.range_prod, (𝓡 1).range_eq_univ, frontier_univ_prod_eq,
    frontier_range_modelWithCornersEuclideanHalfSpace]
  exact ⟨fun h => h.2.symm, fun h => ⟨mem_univ _, h.symm⟩⟩

/-- The image of a set under a chart is a given part of its range exactly when the chart detects
the set. -/
theorem image_source_inter_eq_iff {M W : Type*} [TopologicalSpace M] [TopologicalSpace W]
    {φ : OpenPartialHomeomorph M W} {S : Set M} {P : Set W} :
    φ '' (φ.source ∩ S) = φ.target ∩ P ↔ ∀ y ∈ φ.source, y ∈ S ↔ φ y ∈ P := by
  constructor
  · refine fun h y hy => ⟨fun hyS => (h.subset ⟨y, ⟨hy, hyS⟩, rfl⟩).2, fun hyP => ?_⟩
    obtain ⟨z, ⟨hz, hzS⟩, hzy⟩ := h.superset ⟨φ.map_source hy, hyP⟩
    rwa [← φ.injOn hz hy hzy]
  · refine fun h => Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨y, ⟨hy, hyS⟩, rfl⟩
      exact ⟨φ.map_source hy, (h y hy).1 hyS⟩
    · refine ⟨φ.symm w, ⟨φ.map_target hw.1, (h _ (φ.map_target hw.1)).2 ?_⟩, φ.right_inv hw.1⟩
      rw [φ.right_inv hw.1]
      exact hw.2

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- Near a point off the boundary a surface in a 3-manifold is flattened onto a half-plane, with
the point off its edge. -/
theorem exists_edge_chart_of_isSurfaceAt {S : Set M} {p : M} (h : Knot.IsSurfaceAt S p) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, p ∈ φ.source ∧
      (∀ y ∈ φ.source, y ∈ S ↔ φ y 0 = 0 ∧ 0 ≤ φ y 1) ∧ φ p 1 ≠ 0 := by
  obtain ⟨c, hc, hpc, hcS⟩ := h
  rw [image_source_inter_eq_iff] at hcS
  set v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 (1 - c p 1)
  obtain ⟨φ, hφ, hpφ, hφV⟩ := exists_mem_maximalAtlas_comp hc
    (V := c.target ∩ {w | c p 1 - 1 < w 1})
    (c.open_target.inter (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)))
    inter_subset_left ⟨c.map_source hpc, by simp⟩ (G := fun w => w + v)
    (A := ContinuousLinearEquiv.refl ℝ _) (contDiff_id.add contDiff_const).contDiffOn
    ((hasFDerivAt_id (𝕜 := ℝ) (c p)).add_const v)
  rw [c.left_inv hpc] at hpφ
  have h0 : ∀ y ∈ φ.source, φ y 0 = c y 0 := fun y hy => by
    rw [(hφV y hy).2.2]
    simp [v]
  have h1 : ∀ y ∈ φ.source, φ y 1 = c y 1 + (1 - c p 1) := fun y hy => by
    rw [(hφV y hy).2.2]
    simp [v]
  refine ⟨φ, hφ, hpφ, fun y hy => ?_, by rw [h1 p hpφ]; simp⟩
  have h2 : c p 1 - 1 < c y 1 := (hφV y hy).2.1.2
  rw [hcS y (hφV y hy).1, h0 y hy, h1 y hy]
  exact ⟨fun h => ⟨h, by linarith⟩, fun h => h.1⟩

/-- The two coordinates of the model of surfaces with boundary, the half line first. -/
def modelCoords : Fin 1 ⊕ Fin 1 ≃ Fin 2 :=
  (Equiv.sumComm (Fin 1) (Fin 1)).trans finSumFinEquiv

/-- A Seifert surface, given as a subset of the 3-manifold, has a smooth structure with an
orientation for which its inclusion is smooth with injective differentials and its boundary is
the knot. -/
theorem exists_structure_of_isSeifertSurface {K : Knot.Link (𝓡 3) M 1} {S : Set M}
    (h : Knot.IsSeifertSurface K S) :
    ∃ (_ : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)) S)
      (_ : IsManifold ((𝓡 1).prod (𝓡∂ 1)) ∞ S)
      (_ : Canon.ManifoldOrientation ((𝓡 1).prod (𝓡∂ 1)) S),
      ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡 3) ∞ (Subtype.val : S → M) ∧
      (∀ x : S, Injective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡 3) (Subtype.val : S → M) x)) ∧
      ((𝓡 1).prod (𝓡∂ 1)).boundary S = Subtype.val ⁻¹' K.carrier := by
  obtain ⟨⟨g, hg⟩, hint, hedge⟩ := h
  have hch : ∀ x : S, ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, (x : M) ∈ φ.source ∧
      (∀ y ∈ φ.source, y ∈ S ↔ φ y ∈ edgeIncl '' range ((𝓡 1).prod (𝓡∂ 1))) ∧
      (edgeRetr (φ x) ∈ frontier (range ((𝓡 1).prod (𝓡∂ 1))) ↔ (x : M) ∈ K.carrier) := by
    intro x
    by_cases hx : (x : M) ∈ K.carrier
    · obtain ⟨φ, hφ, hxφ, hφS, hφK⟩ := hedge x hx
      rw [image_source_inter_eq_iff] at hφS hφK
      refine ⟨φ, hφ, hxφ, fun y hy => ?_, ?_⟩
      · rw [mem_image_edgeIncl]
        exact hφS y hy
      · rw [mem_frontier_model]
        exact iff_of_true ((hφK x hxφ).1 hx).2 hx
    · obtain ⟨φ, hφ, hxφ, hφS, hφx⟩ := exists_edge_chart_of_isSurfaceAt (hint x ⟨x.2, hx⟩)
      refine ⟨φ, hφ, hxφ, fun y hy => ?_, ?_⟩
      · rw [mem_image_edgeIncl]
        exact hφS y hy
      · rw [mem_frontier_model]
        exact iff_of_false hφx hx
  obtain ⟨cs, hm, h1, h2, h3⟩ := exists_chartedSpace edgeRetr_edgeIncl hch
  have hm1 : IsManifold ((𝓡 1).prod (𝓡∂ 1)) 1 S := IsManifold.of_le (n := ∞) (by simp)
  have hm2 : IsManifold (𝓡∂ 2) 1 (EuclideanProdOverHalfSpace modelCoords rfl S) :=
    EuclideanProdOverHalfSpace.instIsManifold modelCoords rfl S
  have ho : IsOrientableB (𝓡∂ 2) (EuclideanProdOverHalfSpace modelCoords rfl S) :=
    (hg.of_homeomorph (ModelChange.homeomorph _ S _)).isOrientable
  obtain ⟨o⟩ := (EuclideanProdOverHalfSpace.isOrientable_iff modelCoords rfl S).1 ho
  exact ⟨cs, hm, o.toOther, h1, h2, h3⟩

/-- The image of a compact connected oriented surface which is smoothly embedded in a 3-manifold,
with a knot as the image of its boundary, is a Seifert surface of the knot: the case of surfaces
over the half-plane. -/
theorem isSeifertSurface_range_of_halfPlane {K : Knot.Link (𝓡 3) M 1} {X : Type}
    [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [IsManifold (𝓡∂ 2) ∞ X]
    [T2Space X] [CompactSpace X] [ConnectedSpace X] (o : Manifold.Orientation (𝓡∂ 2) X)
    {f : X → M} (hf : IsEmbedding f) (hs : ContMDiff (𝓡∂ 2) (𝓡 3) ∞ f)
    (hd : ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡 3) f x))
    (hb : f '' (𝓡∂ 2).boundary X = K.carrier) : Knot.IsSeifertSurface K (range f) := by
  have hmem : ∀ z, z ∈ (𝓡∂ 2).boundary X ↔ f z ∈ K.carrier := fun z => by
    rw [← hb, hf.injective.mem_set_image]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨g, hg⟩ := FarFloer.Contact.exists_isOfType_of_orientation o
    have hK : IsConnected K.carrier := by
      rw [Knot.Link.carrier, iUnion, iSup_unique]
      exact isConnected_range (K.contMDiff _).continuous
    have hc : ConnectedSpace ((𝓡∂ 2).boundary X) := by
      rw [← isConnected_iff_connectedSpace]
      refine ⟨?_, hf.isInducing.isPreconnected_image.1 (hb ▸ hK.isPreconnected)⟩
      rw [← hb] at hK
      exact hK.nonempty.of_image
    have h1 : Nat.card (ConnectedComponents ((𝓡∂ 2).boundary X)) = 1 := Nat.card_unique
    exact ⟨g, (h1 ▸ hg).of_homeomorph hf.toHomeomorph⟩
  · rintro _ ⟨⟨x, rfl⟩, hx⟩
    obtain ⟨c, hc, hxc, hcS, hcK⟩ := exists_flat_chart hf hs hd x
    have hpos : 0 < c (f x) 1 := lt_of_le_of_ne ((hcS _ hxc).1 ⟨x, rfl⟩).2 fun h =>
      hx ((hmem x).1 ((hcK x hxc).2 h.symm))
    obtain ⟨φ, hφ, hxφ, hφc⟩ := exists_mem_maximalAtlas_comp hc (V := c.target ∩ {w | 0 < w 1})
      (c.open_target.inter (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)))
      inter_subset_left ⟨c.map_source hxc, hpos⟩ (G := id) (A := ContinuousLinearEquiv.refl ℝ _)
      contDiff_id.contDiffOn (hasFDerivAt_id (𝕜 := ℝ) (c (f x)))
    rw [c.left_inv hxc] at hxφ
    refine ⟨φ, hφ, hxφ, image_source_inter_eq_iff.2 fun y hy => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hφc y hy
    have h4 : 0 < c y 1 := h2.2
    rw [hcS y h1, h3]
    exact ⟨fun h => h.1, fun h => ⟨h, h4.le⟩⟩
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := hb.symm.subset hp
    obtain ⟨φ, hφ, hxφ, hφS, hφK⟩ := exists_flat_chart hf hs hd x
    refine ⟨φ, hφ, hxφ, image_source_inter_eq_iff.2 hφS, image_source_inter_eq_iff.2 fun y hy => ?_⟩
    constructor
    · intro hyK
      obtain ⟨z, hz, rfl⟩ := hb.symm.subset hyK
      exact ⟨((hφS _ hy).1 ⟨z, rfl⟩).1, (hφK z hy).1 hz⟩
    · rintro ⟨h0, h1⟩
      obtain ⟨z, rfl⟩ := (hφS y hy).2 ⟨h0, h1.ge⟩
      exact (hmem z).1 ((hφK z hy).2 h1)

/-- The image of a compact connected oriented surface which is smoothly embedded in a 3-manifold,
with a knot as the image of its boundary, is a Seifert surface of the knot. -/
theorem isSeifertSurface_range {K : Knot.Link (𝓡 3) M 1} {F : Type} [TopologicalSpace F]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)) F]
    [IsManifold ((𝓡 1).prod (𝓡∂ 1)) ∞ F] [T2Space F] [CompactSpace F] [ConnectedSpace F]
    (o : Canon.ManifoldOrientation ((𝓡 1).prod (𝓡∂ 1)) F) {f : F → M} (hf : IsEmbedding f)
    (hs : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡 3) ∞ f)
    (hd : ∀ x, Injective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡 3) f x))
    (hb : f '' ((𝓡 1).prod (𝓡∂ 1)).boundary F = K.carrier) :
    Knot.IsSeifertSurface K (range f) := by
  have hm : IsManifold (𝓡∂ 2) ∞ (EuclideanProdOverHalfSpace modelCoords rfl F) :=
    EuclideanProdOverHalfSpace.instIsManifold modelCoords rfl F
  let Φ := EuclideanProdOverHalfSpace.diffeomorph modelCoords rfl F ∞
  have hr : range (f ∘ Φ.symm) = range f := Φ.symm.surjective.range_comp f
  rw [← hr]
  refine isSeifertSurface_range_of_halfPlane
    (EuclideanProdOverHalfSpace.orientation modelCoords rfl (Orientation.ofOther o))
    (hf.comp Φ.symm.toHomeomorph.isEmbedding) (hs.comp Φ.symm.contMDiff) (fun x => ?_) ?_
  · rw [mfderiv_comp x (hs.mdifferentiableAt (by simp))
      (Φ.symm.contMDiff.mdifferentiableAt (by simp))]
    rw [← Φ.symm.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (hd _).comp (Φ.symm.mfderivToContinuousLinearEquiv (by simp) x).injective
  · rw [← hb, image_comp, Φ.symm.image_boundary (by simp)]

end Published2.Links.BoundaryLink

end
