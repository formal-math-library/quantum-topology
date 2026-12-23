/-
Ribbon graphs of a manifold given by loose data in a chart of space.
-/
import Canon.Bridge.Proofs.CGP.Exists.Loose
import Canon.Lemmas.LatticeConjectures.Skein.ShapeFigure
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.RibbonGraph.InManifold
import Canon.Lemmas.RibbonGraph.SpaceFrame

/-!
# Loose data in a chart

Loose data are the curves, framings and squares of a closed ribbon diagram without the two
conditions that refer to the cube. An orientation-preserving embedding of an open set of space
that contains their points carries them to a ribbon graph of the manifold: space is straightened
by an injective map so that the data become a diagram, which the embedding followed by the
inverse map draws.

## Main definitions

* `LatticeConjectures.Skein.IsSpaceChart`: an orientation-preserving embedding of an open set of
  space.

## Main results

* `LatticeConjectures.Skein.exists_straightening`: loose data can be straightened.
* `LatticeConjectures.Skein.exists_looseGraph`: loose data in a chart give a ribbon graph.
-/

open CategoryTheory MonoidalCategory Set Function RibbonGraphB RibbonGraphB.Exists
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace LatticeConjectures.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- An orientation-preserving embedding of an open set of space into an oriented manifold. -/
structure IsSpaceChart (o : Manifold.Orientation I M) (ψ : ℝ × ℝ × ℝ → M)
    (N : Set (ℝ × ℝ × ℝ)) : Prop where
  isOpen : IsOpen N
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ ψ N
  injOn : InjOn ψ N
  preservesAt : ∀ p ∈ N,
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o ψ p

variable {o : Manifold.Orientation I M} {ψ : ℝ × ℝ × ℝ → M} {N : Set (ℝ × ℝ × ℝ)}

/-- The embedding of a chart is differentiable at the points of its domain. -/
theorem IsSpaceChart.mdifferentiableAt (hψ : IsSpaceChart o ψ N) {p : ℝ × ℝ × ℝ} (hp : p ∈ N) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ p :=
  (hψ.contMDiffOn.contMDiffAt (hψ.isOpen.mem_nhds hp)).mdifferentiableAt (by simp)

/-- A chart restricted to a smaller open set is a chart. -/
theorem IsSpaceChart.mono (hψ : IsSpaceChart o ψ N) {N' : Set (ℝ × ℝ × ℝ)} (hN' : IsOpen N')
    (hsub : N' ⊆ N) : IsSpaceChart o ψ N' :=
  ⟨hN', hψ.contMDiffOn.mono hsub, hψ.injOn.mono hsub, fun p hp => hψ.preservesAt p (hsub hp)⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The embedding of a drawing is a chart. -/
theorem isSpaceChart_drawing (P : InManifold.Drawing C o) : IsSpaceChart o P.chart P.nhd :=
  ⟨P.isOpen_nhd, P.contMDiffOn_chart, P.injOn_chart, P.preservesAt_chart⟩

/-- The figure of the data of a diagram is the figure of the diagram. -/
theorem shapeFigure_shape {A B : Boundary C} (D : Diagram A B) : shapeFigure D.shape = D.figure :=
  rfl

/-- The points of the data of a diagram are the points of the diagram. -/
theorem shapePoints_shape {A B : Boundary C} (D : Diagram A B) : shapePoints D.shape = D.support :=
  rfl

/-- The base point of a coloured point of the figure is a point of the data. -/
theorem fst_mem_shapePoints {S : Shape C}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ (shapeFigure S).1) :
    z.1 ∈ shapePoints S := by
  obtain ⟨r, s, hs, a, -, b, -, c, rfl⟩ := hz
  exact strand_mem_shapePoints r hs

/-- The points of the figure of data are the points of the data. -/
theorem shapePoints_eq_figure (S : Shape C) :
    shapePoints S = Prod.fst '' (shapeFigure S).1 ∪ ⋃ w ∈ (shapeFigure S).2, range w.1 := by
  ext p
  simp only [shapePoints, shapeFigure, mem_union, mem_iUnion, mem_image, mem_ofPred_eq, mem_range,
    exists_prop]
  constructor
  · rintro (⟨r, s, hs, rfl⟩ | ⟨c, q, hq, rfl⟩)
    · exact Or.inl ⟨_, ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩
    · exact Or.inr ⟨_, ⟨c, rfl⟩, ⟨q, hq⟩, rfl⟩
  · rintro (⟨z, ⟨r, s, hs, a, -, b, -, c, rfl⟩, rfl⟩ | ⟨w, ⟨c, rfl⟩, ⟨q, hq⟩, rfl⟩)
    · exact Or.inl ⟨r, s, hs, rfl⟩
    · exact Or.inr ⟨c, q, hq, rfl⟩

/-- The points of loose data form a compact set. -/
theorem isCompact_shapePoints {S : Shape C} (h : S.IsLoose) : IsCompact (shapePoints S) :=
  (isCompact_iUnion fun r => isCompact_Icc.image (h.strand_contDiff r).continuous).union
    (isCompact_iUnion fun c =>
      (isCompact_Icc.prod isCompact_Icc).image (h.plaque_contDiff c).continuous)

/-- Moved data have the moved points. -/
theorem shapePoints_move (S : Shape C) (Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) :
    shapePoints (S.move Θ) = Θ '' shapePoints S := by
  simp only [shapePoints, image_union, image_iUnion, image_image]

/-- Moved data have the moved figure, for a map that is differentiable at the points of the
curves. -/
theorem shapeFigure_move {S : Shape C} (Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (hs : ∀ r, Differentiable ℝ (S.strand r))
    (hΘ : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ Θ (S.strand r s)) :
    shapeFigure (S.move Θ) = (shapeFigure S).map Θ := by
  refine Prod.ext ?_ ?_
  · ext z
    simp only [shapeFigure, Figure.map, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨r, s, hs', a, ha, b, hb, c, rfl⟩
      refine ⟨_, ⟨r, s, hs', a, ha, b, hb, c, rfl⟩, ?_⟩
      simp only [map_add, map_smul]
      rw [← deriv_comp_space (hΘ r s hs') (hs r s)]
    · rintro ⟨_, ⟨r, s, hs', a, ha, b, hb, c, rfl⟩, rfl⟩
      refine ⟨r, s, hs', a, ha, b, hb, c, ?_⟩
      simp only [map_add, map_smul]
      rw [← deriv_comp_space (hΘ r s hs') (hs r s)]
  · simp only [shapeFigure, Figure.map]
    rw [← range_comp]
    rfl

/-- Space squashed into the unit cube is mapped injectively. -/
theorem injective_squashSpace_one : Function.Injective (squashSpace 1) := fun x y hxy => by
  have h := (strictMono_squashCoord (right_mem_Icc.2 (zero_le_one' ℝ))).injective
  simp only [squashSpace, Prod.mk.injEq] at hxy
  exact Prod.ext (h hxy.1) (Prod.ext (h hxy.2.1) (h hxy.2.2))

/-- **Straightening.** An injective map of space with positive Jacobian carries loose data to
data that point upwards and lie in the open cube. -/
theorem exists_straightening {S : Shape C} (h : S.IsLoose) :
    ∃ Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ Θ ∧ Function.Injective Θ ∧
      (∀ x, 0 < det3 (fderiv ℝ Θ x (1, 0, 0)) (fderiv ℝ Θ x (0, 1, 0))
        (fderiv ℝ Θ x (0, 0, 1))) ∧
      (∀ c, IsUpright fun q => Θ (S.plaque c q)) ∧ range Θ ⊆ openCube := by
  obtain ⟨G, hG, hup, -⟩ := exists_uprightMove (κ := fun c p => S.plaque c p.2)
    (fun c => (h.plaque_contDiff c).comp contDiff_snd) (fun c _ _ => h.plaque_immersion c)
    fun _ _ c c' q hq q' hq' => h.plaque_injective c c' q hq q' hq'
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hd : ∀ x v, fderiv ℝ (fun x => squashSpace 1 (G 1 0 x)) x v =
      fderiv ℝ (squashSpace 1) (G 1 0 x) (fderiv ℝ (G 1 0) x v) := fun x v => by
    rw [fderiv_fun_comp x ((contDiff_squash 1).differentiable (by simp) _)
      (hG.differentiableAt 1 0 x)]
    rfl
  refine ⟨fun x => squashSpace 1 (G 1 0 x), (contDiff_squash 1).comp (hG.contDiff_apply 1 0),
    injective_squashSpace_one.comp (hG.injective 1 0), fun x => ?_, fun c q hq => ?_, ?_⟩
  · rw [hd, hd, hd, det3_map]
    exact mul_pos (fderiv_squashSpace one _).1 (hG.det3_pos 1 0 x)
  · rw [fderiv_fun_comp (f := fun q => G 1 0 (S.plaque c q)) q
      ((contDiff_squash 1).differentiable (by simp) _)
      ((hG.differentiableAt 1 0 _).comp q ((h.plaque_contDiff c).differentiable (by simp) q))]
    exact (fderiv_squashSpace one _).2 _ (hup c 0 hz q hq)
  · rintro _ ⟨x, rfl⟩
    exact squashSpace_mem_openCube one (.inr rfl)

/-- A map of space with positive Jacobian has invertible differentials. -/
theorem bijective_fderiv_of_det3_pos {Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {x : ℝ × ℝ × ℝ}
    (h : 0 < det3 (fderiv ℝ Θ x (1, 0, 0)) (fderiv ℝ Θ x (0, 1, 0)) (fderiv ℝ Θ x (0, 0, 1))) :
    Bijective (fderiv ℝ Θ x) :=
  ⟨injective_of_det3_pos _ h, (LinearMap.injective_iff_surjective
    (f := ((fderiv ℝ Θ x : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) :
      (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ))).1 (injective_of_det3_pos _ h)⟩

/-- An injective map of space with positive Jacobian on an open subset `N` of the domain of a
chart carries the chart to one on the image of `N`. -/
theorem IsSpaceChart.comp_invFunOn (hψ : IsSpaceChart o ψ N) {Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΘ : ContDiffOn ℝ ∞ Θ N) (hinj : InjOn Θ N)
    (hdet : ∀ x ∈ N, 0 < det3 (fderiv ℝ Θ x (1, 0, 0)) (fderiv ℝ Θ x (0, 1, 0))
      (fderiv ℝ Θ x (0, 0, 1))) :
    IsSpaceChart o (fun y => ψ (invFunOn Θ N y)) (Θ '' N) := by
  obtain ⟨hopen, hinv⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv hψ.isOpen hΘ hinj
    fun x hx => bijective_fderiv_of_det3_pos (hdet x hx)
  have hmaps : MapsTo (invFunOn Θ N) (Θ '' N) N := fun y hy => invFunOn_mem hy
  have hsm := hψ.contMDiffOn.comp hinv.contMDiffOn hmaps
  refine ⟨hopen, hsm, fun y hy y' hy' h => ?_, ?_⟩
  · rw [← invFunOn_eq hy, ← invFunOn_eq hy', hψ.injOn (hmaps hy) (hmaps hy') h]
  rintro _ ⟨x, hx, rfl⟩
  have hev : (fun y => ψ (invFunOn Θ N y)) ∘ Θ =ᶠ[𝓝 x] ψ := by
    filter_upwards [hψ.isOpen.mem_nhds hx] with z hz
    simp only [Function.comp_apply, hinj.leftInvOn_invFunOn hz]
  have hΘx : ContDiffAt ℝ ∞ Θ x := hΘ.contDiffAt (hψ.isOpen.mem_nhds hx)
  exact Manifold.Orientation.PreservesAt.of_comp_right
    (preservesAt_space_of_det3_pos (hdet x hx))
    ((hψ.preservesAt x hx).congr_of_eventuallyEq hev.symm)
    ((hsm.contMDiffAt (hopen.mem_nhds (mem_image_of_mem _ hx))).mdifferentiableAt (by simp))
    (hΘx.differentiableAt (by simp)).mdifferentiableAt

omit [IsManifold I ∞ M] [MonoidalCategory C] [RightRigidCategory C] in
/-- The image of a moved figure is the image under the composite, when the maps are
differentiable at its points. -/
theorem image_map_of_mdifferentiableAt {σ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (F : Figure C)
    (hψ : ∀ z ∈ F.1, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ (σ z.1))
    (hσ : ∀ z ∈ F.1, DifferentiableAt ℝ σ z.1) :
    Figure.image I ψ (F.map σ) = Figure.image I (ψ ∘ σ) F := by
  refine Prod.ext ?_ ?_
  · change _ '' (_ '' F.1) = _ '' F.1
    rw [image_image]
    refine image_congr fun z hz => sigma_tangent_ext rfl ?_
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · exact (mfderiv_comp_apply_of_eq rfl (hψ z hz) (hσ z hz) _).symm
    · exact (mfderiv_comp_apply_of_eq rfl (hψ z hz) (hσ z hz) _).symm
  · ext w
    constructor
    · rintro ⟨_, ⟨w₀, hw₀, rfl⟩, h⟩
      exact ⟨w₀, hw₀, h⟩
    · rintro ⟨w₀, hw₀, h⟩
      exact ⟨_, ⟨w₀, hw₀, rfl⟩, h⟩

omit [MonoidalCategory C] [RightRigidCategory C] [IsManifold I ∞ M] in
/-- The image of a figure of space depends only on the germs of the map at its points. -/
theorem image_eq_of_eventuallyEq {ψ ψ' : ℝ × ℝ × ℝ → M} {F : Figure C}
    (h : ∀ p ∈ Prod.fst '' F.1 ∪ ⋃ w ∈ F.2, range w.1, ψ =ᶠ[𝓝 p] ψ') :
    Figure.image I ψ F = Figure.image I ψ' F := by
  refine Prod.ext (image_congr fun z hz => ?_) ?_
  · have hp := h z.1 (.inl (mem_image_of_mem _ hz))
    exact sigma_tangent_ext hp.self_of_nhds
      (Prod.ext (by rw [hp.mfderiv_eq]; rfl) (Prod.ext (by rw [hp.mfderiv_eq]; rfl) rfl))
  · have hw : ∀ w ∈ F.2, ψ ∘ w.1 = ψ' ∘ w.1 := fun w hw => funext fun q =>
      (h _ (.inr (mem_biUnion hw (mem_range_self q)))).self_of_nhds
    ext w
    constructor
    · rintro ⟨w₀, hw₀, hcol, hs⟩
      exact ⟨w₀, hw₀, hcol, hw w₀ hw₀ ▸ hs⟩
    · rintro ⟨w₀, hw₀, hcol, hs⟩
      exact ⟨w₀, hw₀, hcol, (hw w₀ hw₀).symm ▸ hs⟩

omit [IsManifold I ∞ M] in
/-- The image of moved data is the image of the data under a map that agrees with the composite
near their points. -/
theorem image_shapeFigure_move_eq {ψ' : ℝ × ℝ × ℝ → M} {S : Shape C} (hS : S.IsLoose)
    {Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hψ : ∀ p ∈ shapePoints S, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ (Θ p))
    (hΘ : ∀ p ∈ shapePoints S, DifferentiableAt ℝ Θ p)
    (heq : ∀ p ∈ shapePoints S, ψ ∘ Θ =ᶠ[𝓝 p] ψ') :
    Figure.image I ψ (shapeFigure (S.move Θ)) = Figure.image I ψ' (shapeFigure S) := by
  rw [shapeFigure_move Θ (fun r => (hS.strand_contDiff r).differentiable (by simp))
      fun r s hs => hΘ _ (strand_mem_shapePoints r hs),
    image_map_of_mdifferentiableAt _ (fun z hz => hψ _ (fst_mem_shapePoints hz))
      fun z hz => hΘ _ (fst_mem_shapePoints hz)]
  exact image_eq_of_eventuallyEq fun p hp => heq p ((shapePoints_eq_figure S).symm ▸ hp)

/-- The image of moved data under a chart followed by the inverse map is the image of the data
under the chart. -/
theorem image_shapeFigure_move (hψ : IsSpaceChart o ψ N) {S : Shape C} (hS : S.IsLoose)
    (hN : shapePoints S ⊆ N) {Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΘ : ContDiffOn ℝ ∞ Θ N)
    (hinj : InjOn Θ N)
    (hdet : ∀ x ∈ N, 0 < det3 (fderiv ℝ Θ x (1, 0, 0)) (fderiv ℝ Θ x (0, 1, 0))
      (fderiv ℝ Θ x (0, 0, 1))) :
    Figure.image I (fun y => ψ (invFunOn Θ N y)) (shapeFigure (S.move Θ)) =
      Figure.image I ψ (shapeFigure S) :=
  image_shapeFigure_move_eq hS
    (fun _ hp => (hψ.comp_invFunOn hΘ hinj hdet).mdifferentiableAt (mem_image_of_mem _ (hN hp)))
    (fun _ hp => (hΘ.contDiffAt (hψ.isOpen.mem_nhds (hN hp))).differentiableAt (by simp))
    fun p hp => Filter.eventually_of_mem (hψ.isOpen.mem_nhds (hN hp)) fun x hx => by
      simp only [Function.comp_apply, hinj.leftInvOn_invFunOn hx]

/-- **Loose data in a chart give a ribbon graph**, with the image of their figure. -/
theorem exists_looseGraph (hψ : IsSpaceChart o ψ N) {S : Shape C} (hS : S.IsLoose)
    (hN : shapePoints S ⊆ N) :
    ∃ T : InManifold C o, T.figure = Figure.image I ψ (shapeFigure S) := by
  obtain ⟨Θ, hΘ, hinj, hdet, hup, hcube⟩ := exists_straightening hS
  set D := (hS.move hΘ hinj hdet).toDiagram hup (fun r s _ => hcube (mem_range_self _))
    (fun c q _ => hcube (mem_range_self _)) with hD
  have hχ := hψ.comp_invFunOn hΘ.contDiffOn hinj.injOn fun x _ => hdet x
  have hDN : D.support ⊆ Θ '' N := by
    rw [← shapePoints_shape]
    exact (shapePoints_move S Θ).trans_subset (image_mono hN)
  exact ⟨(InManifold.Drawing.mk D (Θ '' N) _ hχ.isOpen hDN hχ.contMDiffOn hχ.injOn
    hχ.preservesAt).graph,
    image_shapeFigure_move hψ hS hN hΘ.contDiffOn hinj.injOn fun x _ => hdet x⟩

/-- The ribbon graph that loose data in a chart draw. -/
def looseGraph (hψ : IsSpaceChart o ψ N) {S : Shape C} (hS : S.IsLoose) (hN : shapePoints S ⊆ N) :
    InManifold C o :=
  (exists_looseGraph hψ hS hN).choose

/-- The figure of the graph of loose data is the image of their figure. -/
theorem figure_looseGraph (hψ : IsSpaceChart o ψ N) {S : Shape C} (hS : S.IsLoose)
    (hN : shapePoints S ⊆ N) :
    (looseGraph hψ hS hN).figure = Figure.image I ψ (shapeFigure S) :=
  (exists_looseGraph hψ hS hN).choose_spec

/-- The points of a ribbon graph whose figure is the image of the figure of data are the images
of their points. -/
theorem support_of_figure_eq {T : InManifold C o} {S : Shape C}
    (h : T.figure = Figure.image I ψ (shapeFigure S)) : T.support = ψ '' shapePoints S := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  rw [InManifold.support_eq_figure, h1, h2, shapePoints_eq_figure,
    ← Figure.image_fst_union_iUnion_range (I := I)]
  rfl

/-- The graph of a drawing has the image of the figure of the data of its diagram. -/
theorem figure_graph_drawing (P : InManifold.Drawing C o) :
    P.graph.figure = Figure.image I P.chart (shapeFigure P.diagram.shape) :=
  rfl

end LatticeConjectures.Skein
