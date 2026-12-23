import Canon.Bridge.Proofs.Bordism.Unoriented.CollarModel
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Knot.SpanningSurface
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Seifert
import Canon.Lemmas.FloerApplications.Contact.BandedDisc.Type
import Canon.Lemmas.TopologicalTheories.Rank.Base.GraphTorusDual
import Canon.Lemmas.Manifold.HalfSpaceImmersion
import Canon.Lemmas.Manifold.InteriorFlatChart
import Canon.Lemmas.Manifold.RegularCut
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Surface.TypeOrientable
import Canon.Manifold3.FiniteType
import Canon.Other.Proofs.FiniteType.HomologySphere.Filtration
import Canon.Other.Proofs.Lemmas.Manifold.GradientLikeExistence

/-!
# Seifert surfaces as embedded surfaces with boundary

A Seifert surface of a knot is a subset of the ambient manifold for `Knot.IsSeifertSurface`: it
is of the type of a compact connected orientable surface with one boundary circle, and charts of
the manifold flatten it onto a plane off the knot and onto a half-plane along the knot.  For
`Canon.IsBoundaryLink` it is the image of a smooth embedding of a compact connected oriented
surface with boundary, whose boundary goes onto the knot.  The two descriptions give the same
subsets: the flattening charts make the subset a surface with boundary, and the immersion theorem
for surfaces with boundary gives flattening charts for the image of an embedding.

## Main results

* `Published.Links.SeifertSurface.isSeifertSurface_iff`: the Seifert surfaces of a knot are the
  images of the embedded compact connected oriented surfaces bounded by it.
* `Published.Links.SeifertSurface.isBoundaryLink_iff`: the two notions of boundary link agree.
* `Published.Links.SeifertSurface.isSpanningSurface_iff`: the spanning surfaces of a link are the
  images of the embedded compact surfaces bounded by it.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published.Links.SeifertSurface

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The plane as the coordinate plane `y₀ = 0` of space. -/
def planeIn : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 ![0, z 0, z 1]
      map_add' := fun a b => by ext i; fin_cases i <;> simp
      map_smul' := fun a b => by ext i; fin_cases i <;> simp }

/-- The last two coordinates of a point of space. -/
def planeOut : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => WithLp.toLp 2 ![y 1, y 2]
      map_add' := fun a b => by ext i; fin_cases i <;> simp
      map_smul' := fun a b => by ext i; fin_cases i <;> simp }

/-- The last two coordinates of a point of the plane `y₀ = 0` are those of the point of the
plane. -/
theorem planeOut_planeIn (z : EuclideanSpace ℝ (Fin 2)) : planeOut (planeIn z) = z := by
  ext i; fin_cases i <;> simp [planeIn, planeOut]

/-- A point of the plane `y₀ = 0` is determined by its last two coordinates. -/
theorem planeIn_planeOut {y : EuclideanSpace ℝ (Fin 3)} (hy : y 0 = 0) :
    planeIn (planeOut y) = y := by
  ext i; fin_cases i <;> simp [planeIn, planeOut, hy]

/-- A chart of the manifold that flattens a surface onto a half-plane parametrises the surface by
the half-plane. -/
def pieceChart {S : Set M} {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (hiff : ∀ y ∈ e.source, y ∈ S ↔ e y 0 = 0 ∧ 0 ≤ e y 1) :
    Manifold.PieceChart (𝓡∂ 2) (𝓡 3) S where
  source := e.source
  domain := planeIn ⁻¹' e.target
  coord := planeOut ∘ e
  param := e.symm ∘ planeIn
  isOpen_source := e.open_source
  isOpen_domain := e.open_target.preimage planeIn.continuous
  contMDiffOn_coord :=
    planeOut.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas he)
  contMDiffOn_param := (contMDiffOn_symm_of_mem_maximalAtlas he).comp
    planeIn.contMDiff.contMDiffOn fun _ h => h.1
  coord_mem := by
    rintro y ⟨hy, hye⟩
    obtain ⟨h0, h1⟩ := (hiff y hye).1 hy
    refine ⟨?_, ?_⟩
    · show planeIn (planeOut (e y)) ∈ e.target
      rw [planeIn_planeOut h0]
      exact e.map_source hye
    · rw [range_modelWithCornersEuclideanHalfSpace]
      exact h1
  param_mem := by
    rintro z ⟨hz, hzr⟩
    rw [range_modelWithCornersEuclideanHalfSpace] at hzr
    refine ⟨(hiff _ (e.map_target hz)).2 ?_, e.map_target hz⟩
    show e (e.symm (planeIn z)) 0 = 0 ∧ 0 ≤ e (e.symm (planeIn z)) 1
    rw [e.right_inv hz]
    exact ⟨rfl, hzr⟩
  param_coord := by
    rintro y ⟨hy, hye⟩
    show e.symm (planeIn (planeOut (e y))) = y
    rw [planeIn_planeOut ((hiff y hye).1 hy).1, e.left_inv hye]
  coord_param := by
    rintro z ⟨hz, -⟩
    show planeOut (e (e.symm (planeIn z))) = z
    rw [e.right_inv hz, planeOut_planeIn]

/-- Near a point where a set is a surface without boundary, some chart flattens it onto the inside
of a half-plane. -/
theorem exists_chart_of_isSurfaceAt {S : Set M} {p : M} (h : Knot.IsSurfaceAt S p) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, p ∈ e.source ∧
      ∀ y ∈ e.source, (y ∈ S ↔ e y 0 = 0 ∧ 0 ≤ e y 1) ∧ 0 < e y 1 := by
  obtain ⟨φ, hφ, hp, hS⟩ := h
  set T : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    Homeomorph.addRight (EuclideanSpace.single 1 (1 - φ p 1))
  have hT0 : ∀ z, T z 0 = z 0 := fun z => by simp [T]
  have hT1 : ∀ z, T z 1 = z 1 + (1 - φ p 1) := fun z => by simp [T]
  set e := φ.transHomeomorph T
  have he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M :=
    Canon.transHomeomorph_mem_maximalAtlas_of_contDiff hφ T (contDiff_id.add contDiff_const)
      (contDiff_id.add contDiff_const)
  have hU : IsOpen (e.source ∩ e ⁻¹' {z | 0 < z 1}) :=
    e.isOpen_inter_preimage (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1))
  refine ⟨e.restr _, Canon.restr_mem_maximalAtlas' he hU, ?_, fun y hy => ?_⟩
  · rw [OpenPartialHomeomorph.restr_source, hU.interior_eq]
    refine ⟨hp, hp, ?_⟩
    show 0 < T (φ p) 1
    rw [hT1]
    linarith
  · rw [OpenPartialHomeomorph.restr_source, hU.interior_eq] at hy
    have h1 : 0 < e y 1 := hy.2.2
    refine ⟨⟨fun hyS => ⟨?_, h1.le⟩, fun hy0 => ?_⟩, h1⟩
    · have := (hS.subset ⟨y, ⟨hy.1, hyS⟩, rfl⟩).2
      exact (hT0 _).trans this
    · obtain ⟨z, ⟨hz, hzS⟩, hzy⟩ := hS.superset
        ⟨φ.map_source hy.1, (hT0 (φ y)).symm.trans hy0.1⟩
      rwa [← φ.injOn hz hy.1 hzy]

omit [IsManifold (𝓡 3) ∞ M] in
/-- Near a point of its boundary curve, some chart flattens a surface onto a half-plane. -/
theorem exists_chart_of_isSurfaceWithEdgeAt {S C : Set M} {p : M} (hp : p ∈ C)
    (h : Knot.IsSurfaceWithEdgeAt S C p) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, p ∈ e.source ∧ e p 1 = 0 ∧
      ∀ y ∈ e.source, y ∈ S ↔ e y 0 = 0 ∧ 0 ≤ e y 1 := by
  obtain ⟨φ, hφ, hpφ, hS, hC⟩ := h
  refine ⟨φ, hφ, hpφ, (hC.subset ⟨p, ⟨hpφ, hp⟩, rfl⟩).2.2, fun y hy => ⟨fun hyS =>
    (hS.subset ⟨y, ⟨hy, hyS⟩, rfl⟩).2, fun h => ?_⟩⟩
  obtain ⟨z, ⟨hz, hzS⟩, hzy⟩ := hS.superset ⟨φ.map_source hy, h⟩
  rwa [← φ.injOn hz hy hzy]

/-- **Surfaces with boundary curve as manifolds.**  A subset of a 3-manifold that is a surface off
a curve and a surface with edge along the curve is a surface with boundary, the inclusion is an
immersion and the boundary is the curve. -/
theorem exists_smoothStructure {S C : Set M} (hS : ∀ p ∈ S \ C, Knot.IsSurfaceAt S p)
    (hC : ∀ p ∈ C, Knot.IsSurfaceWithEdgeAt S C p) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 2) S) (_ : IsManifold (𝓡∂ 2) ∞ S),
      ContMDiff (𝓡∂ 2) (𝓡 3) ∞ (Subtype.val : S → M) ∧
      (∀ x : S, Function.Injective (mfderiv (𝓡∂ 2) (𝓡 3) (Subtype.val : S → M) x)) ∧
      ∀ x : S, x ∈ (𝓡∂ 2).boundary S ↔ (x : M) ∈ C := by
  have hc : ∀ x : S, ∃ c : Manifold.PieceChart (𝓡∂ 2) (𝓡 3) S, (x : M) ∈ c.source ∧
      ((x : M) ∈ C ↔ c.coord x 0 = 0) ∧ 0 ≤ c.coord x 0 := fun x => by
    by_cases hx : (x : M) ∈ C
    · obtain ⟨e, he, hxe, h1, hiff⟩ := exists_chart_of_isSurfaceWithEdgeAt hx (hC _ hx)
      exact ⟨pieceChart he hiff, hxe, iff_of_true hx h1, h1.ge⟩
    · obtain ⟨e, he, hxe, hiff⟩ := exists_chart_of_isSurfaceAt (hS _ ⟨x.2, hx⟩)
      exact ⟨pieceChart he fun y hy => (hiff y hy).1, hxe,
        iff_of_false hx (hiff _ hxe).2.ne', (hiff _ hxe).2.le⟩
  have hc' : ∀ x : S, ∃ c : Manifold.PieceChart (𝓡∂ 2) (𝓡 3) S, (x : M) ∈ c.source :=
    fun x => (hc x).imp fun c h => h.1
  refine ⟨Manifold.PieceChart.chartedSpace hc', Manifold.PieceChart.isManifold hc',
    Manifold.PieceChart.contMDiff_val hc', Manifold.PieceChart.injective_mfderiv_val hc',
    fun x => ?_⟩
  let _ := Manifold.PieceChart.chartedSpace hc'
  obtain ⟨c, hxc, hiff, h0⟩ := hc x
  show (𝓡∂ 2).IsBoundaryPoint x ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
    Manifold.PieceChart.isInteriorPoint_iff hc' c x hxc,
    interior_range_modelWithCornersEuclideanHalfSpace, hiff]
  exact not_lt.trans ⟨fun h => le_antisymm h h0, le_of_eq⟩

/-- The product of a plane and a line as space, the coordinate of the line first. -/
def planeLine : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => WithLp.toLp 2 ![p.2, p.1 0, p.1 1]
      invFun := fun y => (planeOut y, y 0)
      map_add' := fun a b => by ext i; fin_cases i <;> simp
      map_smul' := fun a b => by ext i; fin_cases i <;> simp
      left_inv := fun p => by
        refine Prod.ext ?_ (by simp)
        ext i; fin_cases i <;> simp [planeOut]
      right_inv := fun y => by ext i; fin_cases i <;> simp [planeOut] }

/-- The plane lies in space as the coordinate plane `y₀ = 0`. -/
theorem planeLine_zero (z : EuclideanSpace ℝ (Fin 2)) : planeLine (z, 0) = planeIn z := by
  rfl

/-- The point of the half-plane nearest to the last two coordinates of a point of space. -/
def halfPlaneOut (y : EuclideanSpace ℝ (Fin 3)) : EuclideanHalfSpace 2 :=
  ⟨WithLp.toLp 2 ![max (y 1) 0, y 2], by simp⟩

/-- The nearest point of the half-plane depends continuously on the point of space. -/
theorem continuous_halfPlaneOut : Continuous halfPlaneOut := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i
  · exact (PiLp.continuous_apply 2 _ 1).max continuous_const
  · exact PiLp.continuous_apply 2 _ 2

/-- On the half-plane `y₀ = 0`, `0 ≤ y₁` of space the nearest point is the point itself. -/
theorem planeIn_halfPlaneOut {y : EuclideanSpace ℝ (Fin 3)} (h0 : y 0 = 0) (h1 : 0 ≤ y 1) :
    planeIn (halfPlaneOut y).1 = y := by
  ext i; fin_cases i <;> simp [planeIn, halfPlaneOut, h0, h1]

/-- **Flattening charts.**  Near every point of the image of an embedded surface with boundary,
some chart of the ambient manifold carries the image onto a half-plane and the image of the
boundary onto its edge. -/
theorem exists_flat_chart {G : Type*} [TopologicalSpace G] [ChartedSpace (EuclideanHalfSpace 2) G]
    [IsManifold (𝓡∂ 2) ∞ G] {f : G → M} (hf : IsEmbedding f) (hfs : ContMDiff (𝓡∂ 2) (𝓡 3) ∞ f)
    {x : G} (hx : Function.Injective (mfderiv (𝓡∂ 2) (𝓡 3) f x)) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, f x ∈ e.source ∧
      ∀ y ∈ e.source, (y ∈ range f ↔ e y 0 = 0 ∧ 0 ≤ e y 1) ∧
        (y ∈ f '' (𝓡∂ 2).boundary G ↔ e y 0 = 0 ∧ e y 1 = 0) := by
  have h := Manifold.HalfSpace.isImmersionAtOfComplement_of_injective_mfderiv ℝ (by simp) hfs hx
  obtain ⟨V, hV, hVd⟩ := hf.isInducing.isOpen_iff.1 h.domChart.open_source
  let T : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := h.equiv.symm.trans planeLine
  let e₁ := h.codChart.transHomeomorph T.toHomeomorph
  have he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M :=
    Canon.transHomeomorph_mem_maximalAtlas_of_contDiff h.codChart_mem_maximalAtlas _
      T.contDiff T.symm.contDiff
  have hmem : ∀ z ∈ h.domChart.source, f z ∈ e₁.source := fun z hz =>
    h.source_subset_preimage_source hz
  have hval : ∀ z ∈ h.domChart.source, e₁ (f z) = planeIn (h.domChart z).1 := fun z hz => by
    have h1 := h.writtenInCharts ((h.domChart.extend (𝓡∂ 2)).map_source
      (by rwa [OpenPartialHomeomorph.extend_source]))
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend_left_inv _ hz] at h1
    show planeLine (h.equiv.symm (h.codChart (f z))) = _
    rw [← planeLine_zero]
    refine congrArg planeLine ?_
    rw [ContinuousLinearEquiv.symm_apply_eq]
    exact h1
  let U : Set M := e₁.source ∩ e₁ ⁻¹' (halfPlaneOut ⁻¹' h.domChart.target) ∩ V
  have hU : IsOpen U := (e₁.isOpen_inter_preimage
    (h.domChart.open_target.preimage continuous_halfPlaneOut)).inter hV
  have hout : ∀ z ∈ h.domChart.source, halfPlaneOut (e₁ (f z)) = h.domChart z := fun z hz => by
    rw [hval z hz]
    refine Subtype.ext ?_
    have h0 : 0 ≤ (h.domChart z).1 0 := (h.domChart z).2
    ext i; fin_cases i <;> simp [planeIn, halfPlaneOut, h0]
  have hrange : ∀ y ∈ e₁.source, halfPlaneOut (e₁ y) ∈ h.domChart.target → e₁ y 0 = 0 →
      0 ≤ e₁ y 1 → ∃ z ∈ h.domChart.source, h.domChart z = halfPlaneOut (e₁ y) ∧ f z = y :=
    fun y hy hyt h0 h1 => by
      have hz := h.domChart.map_target hyt
      refine ⟨_, hz, h.domChart.right_inv hyt, e₁.injOn (hmem _ hz) hy ?_⟩
      rw [hval _ hz, h.domChart.right_inv hyt, planeIn_halfPlaneOut h0 h1]
  refine ⟨e₁.restr U, Canon.restr_mem_maximalAtlas' he₁ hU, ?_, fun y hy => ?_⟩
  · rw [OpenPartialHomeomorph.restr_source, hU.interior_eq]
    have hxd := h.mem_domChart_source
    refine ⟨hmem x hxd, ⟨hmem x hxd, ?_⟩, hVd.ge hxd⟩
    show halfPlaneOut (e₁ (f x)) ∈ h.domChart.target
    rw [hout x hxd]
    exact h.domChart.map_source hxd
  · rw [OpenPartialHomeomorph.restr_source, hU.interior_eq] at hy
    obtain ⟨hye, ⟨-, hyt⟩, hyV⟩ := hy
    show (y ∈ range f ↔ e₁ y 0 = 0 ∧ 0 ≤ e₁ y 1) ∧
      (y ∈ f '' (𝓡∂ 2).boundary G ↔ e₁ y 0 = 0 ∧ e₁ y 1 = 0)
    have hb : ∀ z ∈ h.domChart.source, z ∈ (𝓡∂ 2).boundary G ↔ (h.domChart z).1 0 = 0 :=
      fun z hz => by
        show (𝓡∂ 2).IsBoundaryPoint z ↔ _
        rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
          Manifold.isInteriorPoint_iff_pos _ hz]
        exact not_lt.trans ⟨fun h' => le_antisymm h' (h.domChart z).2, le_of_eq⟩
    refine ⟨⟨?_, fun h' => ?_⟩, ⟨?_, fun h' => ?_⟩⟩
    · rintro ⟨z, rfl⟩
      rw [hval z (hVd.le hyV)]
      exact ⟨rfl, (h.domChart z).2⟩
    · obtain ⟨z, -, -, rfl⟩ := hrange y hye hyt h'.1 h'.2
      exact mem_range_self z
    · rintro ⟨z, hz, rfl⟩
      rw [hval z (hVd.le hyV)]
      exact ⟨rfl, (hb z (hVd.le hyV)).1 hz⟩
    · obtain ⟨z, hz, hzy, rfl⟩ := hrange y hye hyt h'.1 h'.2.ge
      refine ⟨z, (hb z hz).2 ?_, rfl⟩
      rw [hzy]
      show max (e₁ (f z) 1) 0 = 0
      rw [h'.2, max_self]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The image of a knot is connected. -/
theorem isConnected_carrier (K : Knot.Link (𝓡 3) M 1) : IsConnected K.carrier := by
  rw [show K.carrier = range (K 0) by ext x; simp [Knot.Link.carrier]]
  exact isConnected_range (K.contMDiff 0).continuous

/-- Off its boundary an embedded surface is a surface without boundary. -/
theorem isSurfaceAt_range {G : Type*} [TopologicalSpace G] [ChartedSpace (EuclideanHalfSpace 2) G]
    [IsManifold (𝓡∂ 2) ∞ G] {f : G → M} (hf : IsEmbedding f) (hfs : ContMDiff (𝓡∂ 2) (𝓡 3) ∞ f)
    {x : G} (hinj : Function.Injective (mfderiv (𝓡∂ 2) (𝓡 3) f x))
    (hx : f x ∉ f '' (𝓡∂ 2).boundary G) : Knot.IsSurfaceAt (range f) (f x) := by
  obtain ⟨e, he, hxe, h⟩ := exists_flat_chart hf hfs hinj
  have hU : IsOpen (e.source ∩ e ⁻¹' {z | 0 < z 1}) :=
    e.isOpen_inter_preimage (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1))
  have hx0 := (h _ hxe).1.1 (mem_range_self x)
  refine ⟨e.restr _, Canon.restr_mem_maximalAtlas' he hU, ?_,
    FarTopology.Rank.Base.image_source_inter _ fun y hy => ?_⟩
  · rw [OpenPartialHomeomorph.restr_source, hU.interior_eq]
    exact ⟨hxe, hxe, lt_of_le_of_ne hx0.2 fun h1 => hx ((h _ hxe).2.2 ⟨hx0.1, h1.symm⟩)⟩
  · rw [OpenPartialHomeomorph.restr_source, hU.interior_eq] at hy
    exact (h y hy.1).1.trans (and_iff_left (le_of_lt hy.2.2))

/-- Near its boundary an embedded surface is a surface with this edge. -/
theorem isSurfaceWithEdgeAt_range {G : Type*} [TopologicalSpace G]
    [ChartedSpace (EuclideanHalfSpace 2) G] [IsManifold (𝓡∂ 2) ∞ G] {f : G → M}
    (hf : IsEmbedding f) (hfs : ContMDiff (𝓡∂ 2) (𝓡 3) ∞ f) {x : G}
    (hinj : Function.Injective (mfderiv (𝓡∂ 2) (𝓡 3) f x)) :
    Knot.IsSurfaceWithEdgeAt (range f) (f '' (𝓡∂ 2).boundary G) (f x) :=
  let ⟨e, he, hxe, h⟩ := exists_flat_chart hf hfs hinj
  ⟨e, he, hxe, FarTopology.Rank.Base.image_source_inter _ fun y hy => (h y hy).1,
    FarTopology.Rank.Base.image_source_inter _ fun y hy => (h y hy).2⟩

/-- The image of an embedded compact connected oriented surface whose boundary goes onto a knot is
a Seifert surface of the knot. -/
theorem isSeifertSurface_range {K : Knot.Link (𝓡 3) M 1} {G : Type} [TopologicalSpace G]
    [ChartedSpace (EuclideanHalfSpace 2) G] [IsManifold (𝓡∂ 2) ∞ G] [T2Space G] [CompactSpace G]
    [ConnectedSpace G] (o : Manifold.Orientation (𝓡∂ 2) G) {f : G → M} (hf : IsEmbedding f)
    (hfs : ContMDiff (𝓡∂ 2) (𝓡 3) ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡∂ 2) (𝓡 3) f x))
    (hb : f '' (𝓡∂ 2).boundary G = K.carrier) : Knot.IsSeifertSurface K (range f) := by
  refine ⟨?_, ?_, ?_⟩
  · have : ConnectedSpace ((𝓡∂ 2).boundary G) := by
      have : ConnectedSpace (f '' (𝓡∂ 2).boundary G) :=
        isConnected_iff_connectedSpace.1 (hb ▸ isConnected_carrier K)
      exact (hf.homeomorphImage ((𝓡∂ 2).boundary G)).symm.surjective.connectedSpace
        (Homeomorph.continuous _)
    obtain ⟨g, hg⟩ := FarFloer.Contact.exists_isOfType_of_orientation o
    rw [Nat.card_unique] at hg
    exact ⟨g, hg.of_homeomorph hf.toHomeomorph⟩
  · rintro _ ⟨⟨x, rfl⟩, hx⟩
    exact isSurfaceAt_range hf hfs (hinj x) (hb ▸ hx)
  · rintro p hp
    obtain ⟨x, -, rfl⟩ := hb.ge hp
    exact hb ▸ isSurfaceWithEdgeAt_range hf hfs (hinj x)

open Unoriented.BordismB in
/-- A Seifert surface of a knot is the image of an embedded compact connected oriented surface
whose boundary goes onto the knot. -/
theorem exists_embedding_of_isSeifertSurface {K : Knot.Link (𝓡 3) M 1} {S : Set M}
    (h : Knot.IsSeifertSurface K S) :
    ∃ (F : Type) (_ : TopologicalSpace F)
      (_ : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)) F)
      (_ : IsManifold ((𝓡 1).prod (𝓡∂ 1)) ∞ F) (_ : T2Space F) (_ : CompactSpace F)
      (_ : ConnectedSpace F) (_ : Canon.ManifoldOrientation ((𝓡 1).prod (𝓡∂ 1)) F) (f : F → M),
      IsEmbedding f ∧ ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡 3) ∞ f ∧
        (∀ x, Function.Injective (Canon.differential ((𝓡 1).prod (𝓡∂ 1)) (𝓡 3) f x)) ∧
        range f = S ∧ f '' ((𝓡 1).prod (𝓡∂ 1)).boundary F = K.carrier := by
  obtain ⟨⟨g, hg⟩, hS, hC⟩ := id h
  obtain ⟨_, _, hval, hinj, hbd⟩ := exists_smoothStructure hS hC
  have := hg.compactSpace
  have := hg.t2Space
  have := hg.connectedSpace
  have : IsManifold (𝓡∂ 2) 1 S := .of_le (n := ∞) (by simp)
  obtain ⟨o⟩ := hg.isOrientable
  let φ := (OverCollarModel.diffeomorph (m := 1) S)
  refine ⟨OverCollarModel (m := 1) S, inferInstance, inferInstance,
    OverCollarModel.instIsManifold (m := 1) S, inferInstance, inferInstance, inferInstance,
    (Manifold.ModelChange.orientation (contMDiffOn_collarHomeomorph_symm 1 1)
      (contMDiffOn_collarHomeomorph_symm_symm 1 1) o).toOther, Subtype.val ∘ φ.symm,
    IsEmbedding.subtypeVal.comp φ.symm.toHomeomorph.isEmbedding, hval.comp φ.symm.contMDiff,
    fun x => ?_, ?_, ?_⟩
  · show Function.Injective (mfderiv (Canon.collarModel 1) (𝓡 3) (Subtype.val ∘ φ.symm) x)
    rw [mfderiv_comp x ((hval.mdifferentiable (by simp)) _)
      ((φ.symm.contMDiff.mdifferentiable (by simp)) x)]
    exact (hinj _).comp (φ.symm.mfderivToContinuousLinearEquiv (by simp) x).injective
  · exact (φ.symm.surjective.range_comp _).trans Subtype.range_coe
  · show (Subtype.val ∘ φ.symm) '' (Canon.collarModel 1).boundary (OverCollarModel (m := 1) S) = _
    rw [Manifold.ModelChange.boundary_eq (contMDiffOn_collarHomeomorph_symm 1 1)
      (contMDiffOn_collarHomeomorph_symm_symm 1 1) one_ne_zero S _, image_image]
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact (hbd x).1 hx
    · exact ⟨⟨y, h.carrier_subset hy⟩, (hbd _).2 hy, rfl⟩


open Unoriented.BordismB in
/-- **The two notions of Seifert surface agree**: the sets with `Knot.IsSeifertSurface` are the
images of the embedded surfaces used by `Canon.IsBoundaryLink`. -/
theorem isSeifertSurface_iff {K : Knot.Link (𝓡 3) M 1} {S : Set M} :
    Knot.IsSeifertSurface K S ↔
      ∃ (F : Type) (_ : TopologicalSpace F)
        (_ : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)) F)
        (_ : IsManifold ((𝓡 1).prod (𝓡∂ 1)) ∞ F) (_ : T2Space F) (_ : CompactSpace F)
        (_ : ConnectedSpace F) (_ : Canon.ManifoldOrientation ((𝓡 1).prod (𝓡∂ 1)) F) (f : F → M),
        IsEmbedding f ∧ ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡 3) ∞ f ∧
          (∀ x, Function.Injective (Canon.differential ((𝓡 1).prod (𝓡∂ 1)) (𝓡 3) f x)) ∧
          range f = S ∧ f '' ((𝓡 1).prod (𝓡∂ 1)).boundary F = K.carrier := by
  refine ⟨exists_embedding_of_isSeifertSurface, ?_⟩
  rintro ⟨F, _, _, _, _, _, _, o, f, hf, hfs, hinj, rfl, hb⟩
  let ψ := Manifold.EuclideanProdOverHalfSpace.diffeomorph (collarCoords 1)
    (collarCoords_inr_zero 1) F ∞
  have hr : range (f ∘ ψ.symm) = range f := ψ.symm.surjective.range_comp f
  rw [← hr]
  refine isSeifertSurface_range (Manifold.ModelChange.orientation
    (Manifold.contMDiffOn_euclideanProdHalfSpace _ (collarCoords_inr_zero 1) 1 _)
    (Manifold.contMDiffOn_euclideanProdHalfSpace_symm _ (collarCoords_inr_zero 1) 1 _)
    (Manifold.Orientation.ofOther o)) (hf.comp ψ.symm.toHomeomorph.isEmbedding)
    (hfs.comp ψ.symm.contMDiff) (fun x => ?_) ?_
  · rw [mfderiv_comp x ((hfs.mdifferentiable (by simp)) _)
      ((ψ.symm.contMDiff.mdifferentiable (by simp)) x)]
    exact (hinj _).comp (ψ.symm.mfderivToContinuousLinearEquiv (by simp) x).injective
  · rw [Manifold.EuclideanProdOverHalfSpace.boundary_eq, image_image]
    exact hb

/-- **The two notions of boundary link agree**: for a link `L` and maps `τ` of solid tori whose
cores are the components of `L`, the link satisfies `Knot.Link.IsBoundaryLink` exactly when `τ`
satisfies `Canon.IsBoundaryLink`. -/
theorem isBoundaryLink_iff {n : ℕ} (L : Knot.Link (𝓡 3) M n) {τ : Fin n → Circle × ℂ → M}
    (hτ : ∀ i, Canon.coreCircle (τ i) = range (L i)) :
    L.IsBoundaryLink ↔ Canon.IsBoundaryLink τ := by
  refine exists_congr fun S => and_comm.trans (and_congr_right fun _ => forall_congr' fun i => ?_)
  rw [isSeifertSurface_iff, hτ, Knot.Link.carrier_component]

/-- **Spanning surfaces are embedded surfaces.**  The spanning surfaces of a link are the images of
the smoothly embedded compact surfaces with boundary, orientable or not, whose boundary goes onto
the link and each of whose components has non-empty boundary. -/
theorem isSpanningSurface_iff {n : ℕ} {L : Knot.Link (𝓡 3) M n} {S : Set M} :
    L.IsSpanningSurface S ↔
      ∃ (F : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanHalfSpace 2) F)
        (_ : IsManifold (𝓡∂ 2) ∞ F) (_ : CompactSpace F) (f : F → M),
        IsEmbedding f ∧ ContMDiff (𝓡∂ 2) (𝓡 3) ∞ f ∧
          (∀ x, Function.Injective (mfderiv (𝓡∂ 2) (𝓡 3) f x)) ∧
          range f = S ∧ f '' (𝓡∂ 2).boundary F = L.carrier ∧
          ∀ x : F, (connectedComponent x ∩ (𝓡∂ 2).boundary F).Nonempty := by
  constructor
  · rintro ⟨hc, hcomp, hS, hC⟩
    obtain ⟨_, _, hval, hinj, hbd⟩ := exists_smoothStructure hS hC
    refine ⟨S, inferInstance, inferInstance, inferInstance, isCompact_iff_compactSpace.1 hc,
      Subtype.val, IsEmbedding.subtypeVal, hval, hinj, Subtype.range_coe, ?_, fun x => ?_⟩
    · refine Subset.antisymm ?_ fun y hy => ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact (hbd x).1 hx
      · exact ⟨⟨y, (hC y hy).mem hy⟩, (hbd _).2 hy, rfl⟩
    · obtain ⟨y, hy, hyL⟩ := hcomp x x.2
      rw [connectedComponentIn_eq_image x.2] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      exact ⟨z, hz, (hbd z).2 hyL⟩
  · rintro ⟨F, _, _, _, _, f, hf, hfs, hinj, rfl, hb, hcomp⟩
    refine ⟨isCompact_range hf.continuous, ?_, ?_, fun p hp => ?_⟩
    · rintro _ ⟨x, rfl⟩
      obtain ⟨y, hy, hyb⟩ := hcomp x
      refine ⟨f y, ?_, hb ▸ mem_image_of_mem f hyb⟩
      exact (isPreconnected_connectedComponent.image f hf.continuous.continuousOn)
        |>.subset_connectedComponentIn (mem_image_of_mem f mem_connectedComponent)
          (image_subset_range _ _) (mem_image_of_mem f hy)
    · rintro _ ⟨⟨x, rfl⟩, hx⟩
      exact isSurfaceAt_range hf hfs (hinj x) (hb ▸ hx)
    · obtain ⟨x, -, rfl⟩ := hb.ge hp
      exact hb ▸ isSurfaceWithEdgeAt_range hf hfs (hinj x)

end Published.Links.SeifertSurface
