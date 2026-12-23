import Canon.Bridge.Proofs.Heegaard.Smoothing
import Canon.Bridge.Proofs.Sutured.Nice.Polygonal.ComplexCharts
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.SurfaceComplexStructure
import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local

/-!
# Closed oriented surfaces as Riemann surfaces

A closed Riemann surface is an oriented smooth surface, by its charts read in the plane, and every
closed oriented smooth surface is one of these, up to an orientation-preserving diffeomorphism. Such
diffeomorphisms carry transverse systems of curves to transverse systems.

## Main results

* `Published3.Links.Heegaard.wholeFrame`: the Riemann surface with its charts in the plane.
* `Published3.Links.Heegaard.exists_riemannSurface`: the holomorphic atlas of a smooth surface.
* `Published3.Links.Heegaard.isTransverse_map`: transverse systems under diffeomorphisms.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.Heegaard

open Canon Canon.Floer.Heegaard Sutured.Nice

/-- A closed connected Riemann surface with its charts read in the plane: the frame of the whole
surface, without edges and without a region. -/
def wholeFrame (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [CompactSpace S] [PreconnectedSpace S] : Frame S where
  Closed := S
  surface := univ
  isOpen_surface := isOpen_univ
  embedding := id
  num := 0
  added _ i := i.elim0
  contMDiff_added _ i := i.elim0
  pad i := i.elim0
  pad_mem _ i := i.elim0
  pad_notMem i := i.elim0
  crossing_notMem i := i.elim0
  region := ∅
  isClosed_region := isClosed_empty
  subset_closure_interior := empty_subset _
  frontier_region := by simp
  disjoint_interior _ i := i.elim0

/-- The holomorphic charts of a frame, read in the plane, are positive. -/
theorem isPositiveChart_chartAt {M : Type*} (F : Frame M) (x : F.Closed) :
    IsPositiveChart F.orientation (chartAt (EuclideanSpace ℝ (Fin 2)) x) := by
  refine ⟨IsManifold.chart_mem_maximalAtlas x, fun z hz => ?_⟩
  rw [differential, mfderiv_chartAt_eq_tangentCoordChange hz]
  exact (preservesOrientation_self_iff_det_pos _ _).2 (F.det_tangentCoordChange_pos hz)

/-- An oriented smooth surface has a positive chart at every point. -/
theorem exists_isPositiveChart {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
    (o : ManifoldOrientation (𝓡 2) X) (p : X) : ∃ c, IsPositiveChart o c ∧ p ∈ c.source := by
  have hp := mem_chart_source (EuclideanSpace ℝ (Fin 2)) p
  have hid : ∀ v, tangentCoordChange (𝓡 2) p p p v = v := fun v =>
    tangentCoordChange_self (mem_extChartAt_source p)
  have hb : Bijective
      (mfderiv (𝓡 2) (𝓡 2) (chartAt (EuclideanSpace ℝ (Fin 2)) p) p) := by
    rw [mfderiv_chartAt_eq_tangentCoordChange hp]
    exact ⟨fun v w hvw => (hid v).symm.trans (hvw.trans (hid w)), fun v => ⟨v, hid v⟩⟩
  obtain ⟨c, hc, hpc, -⟩ := Bridge.exists_isPositiveChart_axes o
    (eventually_of_mem ((chartAt _ p).open_source.mem_nhds hp) fun y hy =>
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hy) hb
  exact ⟨c, hc, hpc⟩

/-- **A closed oriented smooth surface is a Riemann surface**: it has a holomorphic atlas whose
charts, read in the plane, are smooth and positively oriented. -/
theorem exists_riemannSurface {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [PreconnectedSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
    (o : ManifoldOrientation (𝓡 2) X) :
    ∃ (_ : ChartedSpace ℂ X) (_ : RiemannSurface X)
      (Φ : X ≃ₘ⟮𝓡 2, 𝓡 2⟯ (wholeFrame X).Closed), (∀ x, Φ x = x) ∧
        IsOrientationPreserving o (wholeFrame X).orientation Φ := by
  choose c hc hmem using exists_isPositiveChart o
  let L := Frame.toPlane
  let d : X → OpenPartialHomeomorph X ℂ := fun x => (c x).transHomeomorph L.symm.toHomeomorph
  have hsrc : ∀ x y z, z ∈ ((d x).symm.trans (d y)).source ↔
      L z ∈ ((c x).symm.trans (c y)).source := fun x y z => by
    simp [d, OpenPartialHomeomorph.transHomeomorph]
  have hsm : ∀ x y, ContDiffOn ℝ ∞ (c y ∘ (c x).symm) ((c x).symm.trans (c y)).source :=
    fun x y => contMDiffOn_iff_contDiffOn.1 <| (contMDiffOn_of_mem_maximalAtlas (hc y).1).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas (hc x).1).mono fun z hz => hz.1) fun z hz => hz.2
  obtain ⟨cs, hR, hcs⟩ := Manifold.exists_riemannSurface_of_positiveCharts d hmem
    (fun x y => L.symm.contDiff.comp_contDiffOn
      ((hsm x y).comp L.contDiff.contDiffOn fun z hz => (hsrc x y z).1 hz)) fun x y z hz => by
    have hz' := (hsrc x y z).1 hz
    obtain ⟨hd, hpos⟩ := (hc x).det_pos (hc y) ⟨(c x).map_target hz'.1, hz'.2⟩
    rw [(c x).right_inv hz'.1] at hd hpos
    have h : HasFDerivAt (d y ∘ (d x).symm) ((L.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).comp
        ((fderiv ℝ (c y ∘ (c x).symm) (L z)).comp (L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)))) z :=
      L.symm.hasFDerivAt.comp _ (hd.hasFDerivAt.comp _ L.hasFDerivAt)
    rw [h.fderiv]
    exact hpos.trans_eq (LinearMap.det_conj _ L.symm.toLinearEquiv).symm
  let F := wholeFrame X
  let e : X → OpenPartialHomeomorph F.Closed (EuclideanSpace ℝ (Fin 2)) := fun x => chartAt _ x
  have he : ∀ x, x ∈ (e x).source := fun x => mem_chart_source ℂ x
  have hzd : ∀ x, d x x ∈ ((d x).symm.trans (chartAt ℂ x)).source := fun x =>
    ⟨(d x).map_source (hmem x), by
      show (d x).symm (d x x) ∈ (chartAt ℂ x).source
      rw [(d x).left_inv (hmem x)]
      exact mem_chart_source ℂ x⟩
  have hread : ∀ x, e x ∘ (c x).symm = L ∘ (chartAt ℂ x ∘ (d x).symm) ∘ L.symm := fun x =>
    funext fun v => congrArg (fun w => L (chartAt ℂ x ((c x).symm w))) (L.apply_symm_apply v).symm
  have hT : ∀ x, ContDiffAt ℝ ∞ (e x ∘ (c x).symm) (c x x) ∧
      0 < (fderiv ℝ (e x ∘ (c x).symm) (c x x)).det := fun x => by
    obtain ⟨h1, -, h2⟩ := hcs x x
    have h3 := h1.contDiffAt ((OpenPartialHomeomorph.open_source _).mem_nhds (hzd x))
    rw [hread]
    refine ⟨L.contDiff.contDiffAt.comp _ (ContDiffAt.comp (c x x) h3 L.symm.contDiff.contDiffAt),
      ?_⟩
    rw [(L.hasFDerivAt.comp _ ((h3.differentiableAt (by simp)).hasFDerivAt.comp (c x x)
        L.symm.hasFDerivAt)).fderiv]
    exact (h2 _ (hzd x)).trans_eq (LinearMap.det_conj _ L.toLinearEquiv).symm
  have hT' : ∀ x, ContDiffAt ℝ ∞ (c x ∘ (e x).symm) (e x x) := fun x => by
    have h := (hcs x x).2.1.contDiffAt ((OpenPartialHomeomorph.open_source _).mem_nhds
      (show chartAt ℂ x x ∈ _ from ⟨(chartAt ℂ x).map_source (mem_chart_source ℂ x), by
        show (chartAt ℂ x).symm (chartAt ℂ x x) ∈ (c x).source
        rw [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
        exact hmem x⟩))
    rw [show c x ∘ (e x).symm = L ∘ (d x ∘ (chartAt ℂ x).symm) ∘ L.symm from
      funext fun v => (L.apply_symm_apply _).symm]
    refine L.contDiff.contDiffAt.comp _ (ContDiffAt.comp (e x x) ?_ L.symm.contDiff.contDiffAt)
    rwa [show L.symm (e x x) = chartAt ℂ x x from L.symm_apply_apply _]
  let i : X → F.Closed := fun x => x
  let j : F.Closed → X := fun x => x
  have hea : ∀ x, IsPositiveChart F.orientation (e x) := isPositiveChart_chartAt F
  have hce : ∀ x : F.Closed, ContMDiffAt (𝓡 2) (𝓡 2) ∞ (e x) x := fun x =>
    contMDiffAt_of_mem_maximalAtlas (hea x).1 (he x)
  have hcc : ∀ x, ContMDiffAt (𝓡 2) (𝓡 2) ∞ (c x) x := fun x =>
    contMDiffAt_of_mem_maximalAtlas (hc x).1 (hmem x)
  have hmap : ∀ x, i =ᶠ[𝓝 x] (e x).symm ∘ (e x ∘ (c x).symm) ∘ c x := fun x => by
    filter_upwards [(c x).open_source.mem_nhds (hmem x), (e x).open_source.mem_nhds (he x)]
      with z hz hz'
    exact ((e x).left_inv hz').symm.trans
      (congrArg (fun y => (e x).symm (e x y)) ((c x).left_inv hz).symm)
  have hi : ContMDiff (𝓡 2) (𝓡 2) ∞ i := fun x =>
    (ContMDiffAt.comp_of_eq (contMDiffAt_symm_of_mem_maximalAtlas (hea x).1
      ((e x).map_source (he x))) ((hT x).1.contMDiffAt.comp x (hcc x))
        (congrArg (e x) ((c x).left_inv (hmem x)))).congr_of_eventuallyEq (hmap x)
  have hj : ContMDiff (𝓡 2) (𝓡 2) ∞ j := fun x => by
    refine (ContMDiffAt.comp_of_eq (contMDiffAt_symm_of_mem_maximalAtlas (hc x).1
      ((c x).map_source (hmem x))) ((hT' x).contMDiffAt.comp x (hce x))
        (congrArg (c x) ((e x).left_inv (he x)))).congr_of_eventuallyEq ?_
    filter_upwards [(c x).open_source.mem_nhds (hmem x), (e x).open_source.mem_nhds (he x)]
      with z hz hz'
    exact ((c x).left_inv hz).symm.trans
      (congrArg (fun y => (c x).symm (c x y)) ((e x).left_inv hz').symm)
  refine ⟨cs, hR, ⟨⟨i, j, fun _ => rfl, fun _ => rfl⟩, hi, hj⟩, fun _ => rfl, fun x => ?_⟩
  have hdet : PreservesOrientationAt (standardOrientation 2) (standardOrientation 2)
      (e x ∘ (c x).symm) (c x x) := by
    refine (preservesOrientation_self_iff_det_pos _ (euclideanOrientation 2)).2 ?_
    show 0 < LinearMap.det (mfderiv (𝓡 2) (𝓡 2) (e x ∘ (c x).symm) (c x x)).toLinearMap
    rw [mfderiv_eq_fderiv]
    exact (hT x).2
  refine PreservesOrientationAt.of_comp_left (o'' := standardOrientation 2) ((hea x).2 x (he x))
    ((hdet.comp ((hc x).2 x (hmem x)) ((hT x).1.contMDiffAt.mdifferentiableAt (by simp))
      ((hcc x).mdifferentiableAt (by simp))).congr ?_) ((hce x).mdifferentiableAt (by simp))
    ((hi x).mdifferentiableAt (by simp))
  filter_upwards [(c x).open_source.mem_nhds (hmem x)] with z hz
  exact congrArg (e x) ((c x).left_inv hz).symm

/-- The identity of a Riemann surface, from the complex charts to those in the plane. -/
def toPlane (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
    [PreconnectedSpace S] : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ (wholeFrame S).Closed where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := (wholeFrame S).contMDiff_id_complex_plane
  contMDiff_invFun := (wholeFrame S).contMDiff_id_plane_complex

/-- A diffeomorphism carries smoothly embedded circles to smoothly embedded circles. -/
theorem isSmoothEmbedding_comp {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {S T : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace E S] [IsManifold 𝓘(ℝ, E) ∞ S]
    [TopologicalSpace T] [T2Space T] [ChartedSpace E' T] [IsManifold 𝓘(ℝ, E') ∞ T]
    (e : S ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E')⟯ T) {c : Circle → S}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E) ∞ c) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, E') ∞ (e ∘ c) := by
  obtain ⟨h1, h2, h3⟩ := (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 hc
  refine (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
    ⟨e.contMDiff.comp h1, e.injective.comp h2, fun x => ?_⟩
  rw [mfderiv_comp x (e.contMDiff.mdifferentiable (by simp) _) (h1.mdifferentiable (by simp) _)]
  refine Injective.comp (g := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') e (c x)) ?_ (h3 x)
  rw [← e.mfderivToContinuousLinearEquiv_coe (by simp)]
  exact (e.mfderivToContinuousLinearEquiv (by simp) (c x)).injective

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsManifold (𝓡 2) ∞ Y] {o : ManifoldOrientation (𝓡 2) X} {o' : ManifoldOrientation (𝓡 2) Y}

/-- An orientation-preserving diffeomorphism carries positive charts to positive charts. -/
theorem isPositiveChart_map {Ψ : X ≃ₘ⟮𝓡 2, 𝓡 2⟯ Y} (hΨ : IsOrientationPreserving o o' Ψ)
    {c : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2))} (hc : IsPositiveChart o c) :
    IsPositiveChart o' (Ψ.symm.toHomeomorph.toOpenPartialHomeomorph.trans c) := by
  refine ⟨OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_, fun z hz => ?_⟩
  · exact (contMDiffOn_of_mem_maximalAtlas hc.1).comp Ψ.symm.contMDiff.contMDiffOn fun z hz => hz.2
  · exact Ψ.contMDiff.comp_contMDiffOn ((contMDiffOn_symm_of_mem_maximalAtlas hc.1).mono
      fun z hz => hz.1)
  · exact PreservesOrientationAt.comp (o'' := standardOrientation 2) (f := Ψ.symm) (g := c)
      (hc.2 _ hz.2) (hΨ.symm_diffeomorph z)
      ((contMDiffAt_of_mem_maximalAtlas hc.1 hz.2).mdifferentiableAt (by simp))
      (Ψ.symm.contMDiff.mdifferentiable (by simp) z)

/-- An orientation-preserving diffeomorphism carries transverse systems to transverse systems. -/
theorem isTransverse_map {m k m' k' : ℕ} {H : CurveSystem X m k} {H' : CurveSystem Y m' k'}
    (ht : H.IsTransverse o) {Ψ : X ≃ₘ⟮𝓡 2, 𝓡 2⟯ Y} (hΨ : IsOrientationPreserving o o' Ψ)
    (hα : Ψ '' H.alphaUnion = H'.alphaUnion) (hβ : Ψ '' H.betaUnion = H'.betaUnion) :
    H'.IsTransverse o' := by
  have hmem : ∀ {A : Set X} {B : Set Y}, Ψ '' A = B → ∀ z, z ∈ B ↔ Ψ.symm z ∈ A := fun h z => by
    rw [← h]
    exact ⟨fun ⟨x, hx, e⟩ => by rwa [← e, Ψ.symm_apply_apply],
      fun h => ⟨_, h, Ψ.apply_symm_apply z⟩⟩
  rintro q ⟨hq, hq'⟩
  obtain ⟨c⟩ := ht (Ψ.symm q) ⟨(hmem hα q).1 hq, (hmem hβ q).1 hq'⟩
  refine ⟨⟨Ψ.symm.toHomeomorph.toOpenPartialHomeomorph.trans c.chart,
    isPositiveChart_map hΨ c.isPositive, ⟨trivial, c.mem_source⟩, c.apply_eq_zero, ?_,
    fun z hz => ?_, fun z hz => ?_⟩⟩
  · rw [OpenPartialHomeomorph.trans_target, c.target_eq]
    simp
  · exact (hmem hα z).trans (c.alpha_iff _ hz.2)
  · exact (hmem hβ z).trans (c.beta_iff _ hz.2)

end Published3.Links.Heegaard
