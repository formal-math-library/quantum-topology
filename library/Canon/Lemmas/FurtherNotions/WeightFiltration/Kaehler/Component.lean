/-
The connected components of a smooth projective variety as closed manifolds.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Kaehler.HolomorphicMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The components of a smooth projective variety

The connected components of a smooth projective variety are open and closed, finite in number, and
each is a closed manifold with holomorphic changes of charts, charted on a real Euclidean space.

## Main definitions

* `FurtherNotions.WeightFiltration.Component X c`: the component `c` of `X`, a smooth manifold.
* `FurtherNotions.WeightFiltration.componentDim X c`: its complex dimension.
* `FurtherNotions.WeightFiltration.realCoordinates d`: real coordinates of `ℂ^d`.
-/

open Module Module.Grassmannian Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

/-- The real coordinates `(Re z₁, Im z₁, Re z₂, …)` of `ℂ^d`. -/
def realCoordinates (d : ℕ) : (Fin d → ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * d)) :=
  ((Pi.basis fun _ : Fin d => Complex.basisOneI).reindex
    ((Equiv.sigmaEquivProd (Fin d) (Fin 2)).trans
      (finProdFinEquiv.trans (finCongr (mul_comm d 2))))).equivFunL.trans
    (EuclideanSpace.equiv (Fin (2 * d)) ℝ).symm

variable {n a b : ℕ} {S : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)}

/-- A nonsingular set of pairs of subspaces is locally connected. -/
theorem locallyConnectedSpace_of_isNonsingularPair (hS : IsNonsingularPair S) :
    LocallyConnectedSpace S := by
  refine locallyConnectedSpace_iff_connected_subsets.2 fun s U hU => ?_
  obtain ⟨d, e, hs, -⟩ := exists_isHolomorphicChart hS s
  have hc : ContinuousAt e.symm (e s) := e.continuousAt_symm (e.map_source hs)
  obtain ⟨ε, hε, hB⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
    (e.open_target.mem_nhds (e.map_source hs)) (hc.preimage_mem_nhds (by rwa [e.left_inv hs])))
  refine ⟨e.symm '' Metric.ball (e s) ε, ?_, ?_, ?_⟩
  · have := e.symm.image_mem_nhds (e.map_source hs) (Metric.ball_mem_nhds (e s) hε)
    rwa [e.left_inv hs] at this
  · exact (convex_ball (e s) ε).isPreconnected.image _
      (e.continuousOn_symm.mono fun z hz => (hB hz).1)
  · rintro _ ⟨z, hz, rfl⟩
    exact (hB hz).2

variable (X : SmoothProjectiveVariety)

instance : CompactSpace X.points := X.isZariskiClosed.compactSpace

instance : T2Space X.points := t2Space_pairs _

instance : LocallyConnectedSpace X.points :=
  locallyConnectedSpace_of_isNonsingularPair X.isNonsingular

/-- The connected component `c` of `X`. -/
def Component (c : ConnectedComponents X.points) : Type :=
  {x : X.points // ConnectedComponents.mk x = c}

variable {X} {c : ConnectedComponents X.points}

instance : TopologicalSpace (Component X c) :=
  inferInstanceAs (TopologicalSpace {x : X.points // ConnectedComponents.mk x = c})

instance : T2Space (Component X c) :=
  inferInstanceAs (T2Space {x : X.points // ConnectedComponents.mk x = c})

/-- The components are open and closed. -/
theorem isClopen_component (c : ConnectedComponents X.points) :
    IsClopen {x : X.points | ConnectedComponents.mk x = c} :=
  (isClopen_discrete {c}).preimage ConnectedComponents.continuous_coe

/-- The inclusion of a component. -/
def Component.toPoint (x : Component X c) : X.points := x.1

/-- The inclusion of a component is an open embedding. -/
theorem Component.isOpenEmbedding_toPoint :
    IsOpenEmbedding (Component.toPoint : Component X c → X.points) :=
  (isClopen_component c).isOpen.isOpenEmbedding_subtypeVal

instance : CompactSpace (Component X c) :=
  isCompact_iff_compactSpace.1 (isClopen_component c).isClosed.isCompact

instance : ConnectedSpace (Component X c) := by
  suffices h : IsConnected {x : X.points | ConnectedComponents.mk x = c} from
    isConnected_iff_connectedSpace.1 h
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [show {y : X.points | ConnectedComponents.mk y = ConnectedComponents.mk x} =
    connectedComponent x from connectedComponents_preimage_singleton]
  exact isConnected_connectedComponent

/-- The holomorphic charts of a component all have the same dimension. -/
theorem exists_dim (c : ConnectedComponents X.points) : ∃ d : ℕ, ∀ x : Component X c,
    ∃ e : OpenPartialHomeomorph X.points (Fin d → ℂ), x.1 ∈ e.source ∧ IsHolomorphicChart e := by
  choose d e hs he using exists_isHolomorphicChart X.isNonsingular
  have hd : IsLocallyConstant d := (IsLocallyConstant.iff_eventually_eq d).2 fun x => by
    filter_upwards [(e x).open_source.mem_nhds (hs x)] with y hy
    exact (he y).dim_eq (he x) (hs y) hy
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  refine ⟨d x, fun y => ?_⟩
  have hxy : d y.1 = d x := hd.apply_eq_of_isPreconnected
    (isPreconnected_connectedComponent (x := x)) (ConnectedComponents.coe_eq_coe'.1 y.2)
    mem_connectedComponent
  rw [← hxy]
  exact ⟨e y.1, hs y.1, he y.1⟩

/-- The complex dimension of the component `c` of `X`. -/
def componentDim (X : SmoothProjectiveVariety) (c : ConnectedComponents X.points) : ℕ :=
  (exists_dim c).choose

/-- A holomorphic chart around the point `x` of a component. -/
def complexChart (x : Component X c) :
    OpenPartialHomeomorph X.points (Fin (componentDim X c) → ℂ) :=
  ((exists_dim c).choose_spec x).choose

/-- The holomorphic chart around a point is defined at this point. -/
theorem mem_complexChart_source (x : Component X c) : x.1 ∈ (complexChart x).source :=
  ((exists_dim c).choose_spec x).choose_spec.1

/-- The chosen charts of a component are holomorphic. -/
theorem isHolomorphicChart_complexChart (x : Component X c) : IsHolomorphicChart (complexChart x) :=
  ((exists_dim c).choose_spec x).choose_spec.2

/-- The chart of the component around its point `x`. -/
def realChart (x : Component X c) :
    OpenPartialHomeomorph (Component X c) (EuclideanSpace ℝ (Fin (2 * componentDim X c))) :=
  haveI : Nonempty (Component X c) := ⟨x⟩
  (Component.isOpenEmbedding_toPoint.toOpenPartialHomeomorph
    (Component.toPoint : Component X c → X.points)).trans
      ((complexChart x).transHomeomorph (realCoordinates (componentDim X c)).toHomeomorph)

instance : ChartedSpace (EuclideanSpace ℝ (Fin (2 * componentDim X c))) (Component X c) where
  atlas := range realChart
  chartAt := realChart
  mem_chart_source x := ⟨mem_univ x, mem_complexChart_source x⟩
  chart_mem_atlas := mem_range_self

/-- The real chart around a point is defined where the holomorphic chart is. -/
theorem mem_realChart_source {x y : Component X c} :
    y ∈ (realChart x).source ↔ y.toPoint ∈ (complexChart x).source :=
  and_iff_right (mem_univ y)

/-- The inverse of the real chart is that of the holomorphic chart after the change to complex
coordinates. -/
theorem toPoint_realChart_symm (x : Component X c)
    {z : EuclideanSpace ℝ (Fin (2 * componentDim X c))} (hz : z ∈ (realChart x).target) :
    ((realChart x).symm z).toPoint =
      (complexChart x).symm ((realCoordinates (componentDim X c)).symm z) := by
  have h : realCoordinates _ (complexChart x ((realChart x).symm z).toPoint) = z :=
    (realChart x).right_inv hz
  conv_rhs => rw [← h, ContinuousLinearEquiv.symm_apply_apply, (complexChart x).left_inv
    (mem_realChart_source.1 ((realChart x).map_target hz))]

/-- Multiplication by `i`, in real coordinates of `ℂ^d`. -/
def complexStructure (d : ℕ) :
    EuclideanSpace ℝ (Fin (2 * d)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * d)) :=
  ((realCoordinates d : (Fin d → ℂ) →L[ℝ] _).comp
    (Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ))).comp
      ((realCoordinates d).symm : _ →L[ℝ] (Fin d → ℂ))

/-- The complex structure multiplies the complex coordinates by `i`. -/
theorem complexStructure_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin (2 * d))) :
    complexStructure d v = realCoordinates d (Complex.I • (realCoordinates d).symm v) := rfl

/-- The square of the complex structure is `-1`. -/
theorem complexStructure_complexStructure {d : ℕ} (v : EuclideanSpace ℝ (Fin (2 * d))) :
    complexStructure d (complexStructure d v) = -v := by
  rw [complexStructure_apply, complexStructure_apply, ContinuousLinearEquiv.symm_apply_apply,
    smul_smul, Complex.I_mul_I, neg_smul, one_smul, map_neg, ContinuousLinearEquiv.apply_symm_apply]

variable {Y : SmoothProjectiveVariety} {c' : ConnectedComponents Y.points}

/-- In the real charts a holomorphic map is smooth and its derivative is complex linear. -/
theorem contDiffAt_realChart {F : X.points → Y.points} (hF : HasHolomorphicRows F)
    (hFc : Continuous F) {f : Component X c → Component Y c'}
    (hf : ∀ x, (f x).toPoint = F x.toPoint) (x : Component X c) (y : Component Y c')
    {z : EuclideanSpace ℝ (Fin (2 * componentDim X c))} (hz : z ∈ (realChart x).target)
    (hzy : f ((realChart x).symm z) ∈ (realChart y).source) :
    ContDiffAt ℝ ∞ (realChart y ∘ f ∘ (realChart x).symm) z ∧
      ∀ v, fderiv ℝ (realChart y ∘ f ∘ (realChart x).symm) z (complexStructure _ v) =
        complexStructure _ (fderiv ℝ (realChart y ∘ f ∘ (realChart x).symm) z v) := by
  set r := realCoordinates (componentDim X c)
  set r' := realCoordinates (componentDim Y c')
  set φ := complexChart y ∘ F ∘ (complexChart x).symm with hφ
  set O := (complexChart x).target ∩ (complexChart x).symm ⁻¹' (F ⁻¹' (complexChart y).source)
  have hO : IsOpen O :=
    (complexChart x).isOpen_inter_preimage_symm ((complexChart y).open_source.preimage hFc)
  have hd : DifferentiableOn ℂ φ O := hF.differentiableOn hFc
    (isHolomorphicChart_complexChart x) (isHolomorphicChart_complexChart y)
  have hfc : Continuous f := by
    rw [Component.isOpenEmbedding_toPoint.continuous_iff]
    exact (hFc.comp Component.isOpenEmbedding_toPoint.continuous).congr fun x => (hf x).symm
  have hmem : ∀ z ∈ (realChart x).target, f ((realChart x).symm z) ∈ (realChart y).source →
      r.symm z ∈ O := fun z hz hzy => by
    have h1 := (complexChart x).map_source
      (mem_realChart_source.1 ((realChart x).map_target hz))
    have h2 : realCoordinates _ (complexChart x ((realChart x).symm z).toPoint) = z :=
      (realChart x).right_inv hz
    refine ⟨?_, ?_⟩
    · rwa [← h2, ContinuousLinearEquiv.symm_apply_apply]
    · rw [mem_preimage, ← toPoint_realChart_symm x hz, mem_preimage, ← hf]
      exact mem_realChart_source.1 hzy
  have hev : realChart y ∘ f ∘ (realChart x).symm =ᶠ[𝓝 z] r' ∘ φ ∘ r.symm := by
    filter_upwards [((realChart x).isOpen_inter_preimage_symm
      ((realChart y).open_source.preimage hfc)).mem_nhds ⟨hz, hzy⟩] with w hw
    show r' (complexChart y (f ((realChart x).symm w)).toPoint) = _
    rw [hf, toPoint_realChart_symm x hw.1]
    rfl
  have hφz := hd.differentiableAt (hO.mem_nhds (hmem z hz hzy))
  have hφR : HasFDerivAt φ ((fderiv ℂ φ (r.symm z)).restrictScalars ℝ) (r.symm z) :=
    hφz.hasFDerivAt.restrictScalars ℝ
  have hD := (r'.hasFDerivAt.comp (r.symm z) hφR).comp z r.symm.hasFDerivAt
  refine ⟨?_, fun v => ?_⟩
  · refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have h1 : ContDiffAt ℂ ∞ φ (r.symm z) :=
      (StableMappingClass.Moduli.contDiffOn_of_differentiableOn hO hd).contDiffAt
        (hO.mem_nhds (hmem z hz hzy))
    exact r'.contDiff.contDiffAt.comp z
      ((h1.restrict_scalars ℝ).comp z r.symm.contDiff.contDiffAt)
  · have hD' : fderiv ℝ (realChart y ∘ f ∘ (realChart x).symm) z = _ :=
      hev.fderiv_eq.trans hD.fderiv
    rw [hD']
    show r' (fderiv ℂ φ (r.symm z) (r.symm (complexStructure _ v))) =
      complexStructure _ (r' (fderiv ℂ φ (r.symm z) (r.symm v)))
    rw [complexStructure_apply, complexStructure_apply, ContinuousLinearEquiv.symm_apply_apply,
      ContinuousLinearEquiv.symm_apply_apply, map_smul]

instance : IsManifold (𝓡 (2 * componentDim X c)) ∞ (Component X c) := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩ z ⟨hz, -⟩
  exact (contDiffAt_realChart hasHolomorphicRows_id continuous_id (f := id) (fun _ => rfl) x y
    hz.1 hz.2).1.contDiffWithinAt

end FurtherNotions.WeightFiltration
