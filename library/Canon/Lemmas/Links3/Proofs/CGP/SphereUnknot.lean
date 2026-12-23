/-
The coloured circles in space and in the sphere are the official unknots.
-/
import Canon.Lemmas.Links3.Proofs.CGP.SpaceValue
import Canon.Lemmas.RibbonDiagram.UnknotLoop.Isotopy
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Diffeomorph
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.LoopLink
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereUnknot
import Canon.Published3.RibbonGraph.Unknot

/-!
# The coloured circle in space and in the sphere

The proofs draw the coloured unknot by a minimum below a maximum, as a circle in space framed
parallel to the plane of the drawing, and push it into the three-sphere.  Officially the unknot is a
round annulus in the cube, and a ribbon graph of space is one of the sphere through the inverse
stereographic projection.  The two unknots agree up to isotopy, and the two ways into the sphere
agree for all ribbon graphs.

## Main definition

* `Published3.Links.SpaceGraph.IsReadingIn`: a graph in a 3-manifold reads an official ribbon graph.

## Main results

* `Published3.Links.SpaceGraph.isIsotopic_planeGraph`: the coloured circle in space.
* `Published3.Links.SpaceGraph.IsReading.isReadingIn_inSphere`: graphs of space in the sphere.
* `Published3.Links.SpaceGraph.exists_diffeomorph_sphereGraph`: the coloured circle in the sphere.
-/

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff
open QuantumGroup UnrolledSl2
open RibbonGraphB (isEmbeddingOn_ofCoords3)
open RibbonDiagramB.OtherBridge Canon.SlicedTangle Canon.SlicedTangle.DiagramCategory
open Canon (ClosedRibbonGraphDiagram EmbeddedRibbonGraph SpaceRibbonGraph)
open Canon.RibbonGraphExamples

noncomputable section

namespace Published3.Links.SpaceGraph

attribute [local instance] CGP.Bridge.weightRibbon

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]
  {Λ : RibbonGraphB.Diagram
    (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
    RibbonGraphB.Boundary.empty}
  {G G' : SpaceRibbonGraph r}

/-- **Graphs drawn by one word.**  A graph in space that reads the diagram `Λ` of the cube is
isotopic to every graph drawn by a word with the class of an expression that presents `Λ`. -/
theorem IsReading.isIsotopic_of_isDrawing (h : IsReading G (drawing Λ).graph)
    {E : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hE : Λ.IsPresentedBy E) {d : ClosedRibbonGraphDiagram (WeightModuleB r)}
    (hd : rowsReading.value E = homMk (X := 𝟙_ _) (Y := 𝟙_ _) (bracketWord d))
    (hG' : Canon.Skein.IsDrawing (Canon.Skein.RibbonPicture.ofGraph G'.1)
      ((CGP.Bridge.transfer r).mapDiagram d)) : G.IsIsotopic G' := by
  obtain ⟨R⟩ := Λ.exists_realisation
  obtain ⟨D, hD, hdef⟩ := hE
  obtain ⟨RD⟩ := D.exists_realisation
  obtain ⟨D', hD'⟩ := RibbonDiagramB.isDrawn
    (rowsExpression (bracketWord d).slices (bracketWord d).isPath)
  obtain ⟨RD'⟩ := RibbonGraphB.Diagram.exists_realisation D'
  obtain ⟨G'', hiso, hdraw⟩ := CGP.wordsAreDrawn r _ D' RD' hD'
  rw [show forgetWord (bracketWord d) = d from
    Canon.SlicedTangle.ext (slices_forget_bracketWord d)] at hdraw
  have hdef' : D.IsDeformableTo D' :=
    (isomorphic_of_rowsValue_eq (hd.trans ((rowsValue_rowsExpression (bracketWord d)).trans
      ((Category.id_comp _).trans (Category.comp_id _))).symm) hD hD').isDeformableTo
      RibbonGraphB.Boundary.isCentred_empty RibbonGraphB.Boundary.isCentred_empty
  have key : ∀ {Λ₁ Λ₂ : RibbonGraphB.Diagram
      (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
      RibbonGraphB.Boundary.empty}, Λ₁.IsDeformableTo Λ₂ →
      ∀ (R₁ : Λ₁.Realisation) (R₂ : Λ₂.Realisation),
      Canon.ClosedEmbeddedRibbonGraph.IsIsotopic
        (R₁.embedded (CGP.weightLabelling Λ₁.colouring) isEmbeddingOn_ofCoords3 (subset_univ _)
          Λ₁.not_isFree_empty)
        (R₂.embedded (CGP.weightLabelling Λ₂.colouring) isEmbeddingOn_ofCoords3 (subset_univ _)
          Λ₂.not_isFree_empty) := fun hdef R₁ R₂ =>
    hdef.isIsotopic (Lab := fun K => CGP.weightLabelling K) (F := CGP.Bridge.toOtherObj)
      isEmbeddingOn_ofCoords3 (fun p => RibbonGraphB.preserves_ofCoords3 p) (fun _ _ => rfl)
      (fun K K' _ _ he ha => (CGP.Bridge.transfer r).labelling_lab_eq K K' he ha) R₁ R₂
  exact .trans _ _ _ (h.isIsotopic (isReading_embedded R)) (.trans _ _ _
    (.symm _ _ (key hdef RD R)) (.trans _ _ _ (key hdef' RD RD') (.trans _ _ _ hiso
      (Canon.Skein.OneWord.isIsotopic_of_isDrawing hdraw hG'))))

/-- The closure of one strand has the class of a minimum below a maximum. -/
theorem value_closure_id (X : WeightModuleB r) :
    rowsReading.value (RibbonDiagramB.id (FreeMonoidalCategory.of (X, true)) :
        RibbonDiagramB (WeightModuleB r) _ _).closure =
      homMk (X := 𝟙_ _) (Y := 𝟙_ _)
        (bracketWord (Canon.SlicedTangle.id [(X, true)]).closeUp) := by
  let T : Canon.SlicedTangle (WeightModuleB r) (BracketedColour (WeightModuleB r))
    [(X, true)] [(X, true)] := Canon.SlicedTangle.id _
  have h1 : rowsReading.value (endExpression T) =
      rowsReading.value (RibbonDiagramB.id (FreeMonoidalCategory.of (X, true))) := by
    refine (value_conj (fun {_ _} box => box) _ _ _ (homMk T) rfl rfl (lineRow_eq (ends_nest _))
      (lineRow_eq (ends_nest _)) (rowsValue_rowsExpression T)).trans ?_
    exact (Category.id_comp _).trans (Category.comp_id _)
  let P : DiagramCategory (WeightModuleB r) (BracketedColour (WeightModuleB r)) := ⟨[(X, true)]⟩
  let Q : DiagramCategory (WeightModuleB r) (BracketedColour (WeightModuleB r)) := ⟨[(X, false)]⟩
  refine Eq.trans (congrArg (fun g : P ⟶ P => (generatorHom (.cup (X, true)) : 𝟙_ _ ⟶ P ⊗ Q) ≫
    ((g ≫ (Canon.RibbonCategory.twist P).hom) ⊗ₘ 𝟙 Q) ≫ (β_ P Q).hom ≫
      (generatorHom (.cap (X, false)) : Q ⊗ P ⟶ 𝟙_ _)) h1.symm)
    ((rowsValue_closure T).trans (homMk_eq_of_slices ?_))
  rfl

omit [NeZero r] in
/-- The coloured circle in space is isotopic to a graph drawn by a minimum below a maximum. -/
theorem exists_isDrawing_planeGraph (X : WeightModuleB r) :
    ∃ G' : SpaceRibbonGraph r,
      Canon.ClosedEmbeddedRibbonGraph.IsIsotopic ⟨planeGraph (CGP.Bridge.toOtherObj X), rfl⟩ G' ∧
      Canon.Skein.IsDrawing (Canon.Skein.RibbonPicture.ofGraph G'.1)
        ((CGP.Bridge.transfer r).mapDiagram (Canon.SlicedTangle.id [(X, true)]).closeUp) := by
  set U := CGP.Bridge.toOtherObj X
  let D := Canon.RibbonGraphExamples.circleDiagram U
  have hd : (CGP.Bridge.transfer r).mapDiagram (Canon.SlicedTangle.id [(X, true)]).closeUp =
      D.colour Fin.elim0 := Canon.SlicedTangle.ext rfl
  have hs : (planeGraph U).drawnStrands = (D.colour Fin.elim0).drawnStrands := by
    refine Eq.trans ?_ (Canon.SlicedTangle.drawnStrands_mapColours _ _).symm
    rw [drawnStrands_circleDiagram, image_image]
    exact (image_id _).symm
  have hc : (planeGraph U).drawnCoupons = (D.colour Fin.elim0).drawnCoupons := by
    refine Set.ext fun q => ⟨fun ⟨c, _⟩ => c.elim0, ?_⟩
    rintro ⟨k, x, hx, hg, -⟩
    rcases k with _ | _ | k
    · cases hx; cases hg
    · cases hx; cases hg
    · cases hx
  have hf : (planeGraph U).IsPlaneFramed := by
    rintro (e | e) t -
    · exact (congrArg Canon.planeFraming (velocity_planeGraph U e t)).symm
    · exact e.elim0
  obtain ⟨W, N, hF⟩ := Canon.SlicedTangle.exists_flattens hf hs hc
  obtain ⟨G', hiso, hpic⟩ := Canon.SlicedTangle.exists_isIsotopic_flatPicture
    ⟨planeGraph U, rfl⟩ hF.width_pos hF.height_pos
  exact ⟨G', hiso, by rw [hd, hpic]; exact hF.isDrawing⟩

/-- **The coloured circle in space is the official unknot.**  A graph in space that reads the
unknot coloured by `X` is isotopic to the circle with the colour translated. -/
theorem isIsotopic_planeGraph {X : WeightModuleB r}
    (h : IsReading G (drawing (RibbonGraph.unknot X)).graph) :
    G.IsIsotopic ⟨planeGraph (CGP.Bridge.toOtherObj X), rfl⟩ := by
  obtain ⟨D, hD, hiso⟩ := RibbonDiagramB.UnknotLoop.exists_isomorphic_roundAnnulus X
  obtain ⟨G', hG', hdraw⟩ := exists_isDrawing_planeGraph X
  exact .trans _ _ _ (h.isIsotopic_of_isDrawing ⟨D, hD, hiso.isDeformableTo
    RibbonGraphB.Boundary.isCentred_empty RibbonGraphB.Boundary.isCentred_empty⟩
    (value_closure_id X) hdraw) (.symm _ _ hG')

omit [NeZero r] in
/-- Isotopic graphs in space that consist of circles are carried onto one another, in the sphere,
by an orientation-preserving diffeomorphism. -/
theorem exists_diffeomorph_of_isIsotopic (h : G.IsIsotopic G') (hE : G.1.numEdges = 0)
    (hC : G.1.numCoupons = 0) (hC' : G'.1.numCoupons = 0) :
    ∃ Φ : Canon.SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Canon.SphereThree,
      Canon.IsOrientationPreserving (Canon.ManifoldOrientation.sphere 3)
        (Canon.ManifoldOrientation.sphere 3) Φ ∧
      EmbeddedRibbonGraph.IsCarriedBy Φ G.inSphere G'.inSphere := by
  obtain ⟨hEE, σ, hσ, ψ, p, hp, hf⟩ := Canon.Skein.exists_isIsotopicVia_loopLink h
  -- the end of the isotopy carries the circles onto one another
  have hcar : EmbeddedRibbonGraph.IsCarriedBy (ψ.toFun 1) G.1 G'.1 := by
    obtain ⟨e, -, -, he, -, -, -, hl, -⟩ := (Canon.Skein.loopLink G.1).isCarriedBy_toRibbonGraph
      (Canon.Skein.loopLink G'.1) σ (ψ.toFun 1)
      (Coupon := Canon.CouponColour (Canon.UnrolledWeightModule r))
      (fun i => ⟨p i, hp i, hf i⟩) G.1.loopColour
    exact ⟨e, finCongr hEE, finCongr (hC.trans hC'.symm),
      fun i => (congrArg G'.1.loopColour (σ.apply_symm_apply (e i))).symm.trans
        ((hσ _).trans (he i)), fun i => (Fin.cast hE i).elim0, fun c => (Fin.cast hC c).elim0,
      fun c => (Fin.cast hC c).elim0, hl, fun i => (Fin.cast hE i).elim0⟩
  -- the isotopy as a diffeomorphism of the sphere
  obtain ⟨R, hR⟩ := G.1.isCompact_image.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin 3))
  obtain ⟨Φ, hΦo, hΦ⟩ := ψ.exists_preserving_sphereDiffeomorph
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)
  refine ⟨Φ, hΦo, EmbeddedRibbonGraph.IsCarriedBy.map_source Canon.contMDiff_toSphereThree
    Canon.toSphereThree_injective Canon.mfderiv_toSphereThree_injective
    (fun x _ => Φ.mdifferentiable (by simp) _)
    ((EmbeddedRibbonGraph.IsCarriedBy.comp_map Canon.contMDiff_toSphereThree
      Canon.toSphereThree_injective Canon.mfderiv_toSphereThree_injective
      (fun x _ => ((ψ.smooth_at 1).differentiable (by simp) x).mdifferentiableAt) hcar).congr
        fun x hx => ?_)⟩
  filter_upwards [Metric.isOpen_ball.mem_nhds (hR hx)] with y hy
  exact hΦ y (Metric.ball_subset_closedBall hy)

section Manifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {H H' : EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
    (Canon.CouponColour (Canon.UnrolledWeightModule r)) (𝓡 3) M}
  {T : RibbonGraphB.InManifold (WeightModuleB r) o}

/-- The graph `H` in a 3-manifold reads the official ribbon graph `T` of it: the graph of some
drawing of `T`, with its colours translated, has the same strands and coupons as `H`.  In space this
is `IsReading`. -/
def IsReadingIn (H : EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
      (Canon.CouponColour (Canon.UnrolledWeightModule r)) (𝓡 3) M)
    (T : RibbonGraphB.InManifold (WeightModuleB r) o) : Prop :=
  ∃ (P : RibbonGraphB.InManifold.Drawing (WeightModuleB r) o) (R : P.diagram.Realisation),
    P.graph = T ∧ EmbeddedRibbonGraph.IsCarriedBy id H
      (R.embedded (CGP.weightLabelling P.diagram.colouring) P.isEmbeddingOn P.support_subset_nhd
        P.diagram.not_isFree_empty).1

/-- Graphs that read one ribbon graph have the same strands and coupons. -/
theorem IsReadingIn.isCarriedBy [T2Space M] (h : IsReadingIn H T) (h' : IsReadingIn H' T) :
    EmbeddedRibbonGraph.IsCarriedBy id H H' := by
  obtain ⟨P, R, hP, hc⟩ := h
  obtain ⟨P', R', hP', hc'⟩ := h'
  have hE := RibbonGraphB.Diagram.Realisation.isCarriedBy_of_image_eq
    (D' := P.diagram) (D := P'.diagram) (Λ' := CGP.weightLabelling P.diagram.colouring)
    (Λ := CGP.weightLabelling P'.diagram.colouring) CGP.Bridge.toOtherObj (fun _ => rfl)
    (fun _ => rfl) (fun c c' he ha => (CGP.Bridge.transfer r).labelling_lab_eq _ _ he ha) R R'
    P.isEmbeddingOn P.support_subset_nhd P.diagram.not_isFree_empty P.preservesAt_chart
    P'.isEmbeddingOn P'.support_subset_nhd P'.diagram.not_isFree_empty P'.preservesAt_chart
    (by rw [← P.figure_graph, ← P'.figure_graph, hP, hP'])
  have hinj : ∀ y : M, Function.Injective (Canon.differential (𝓡 3) (𝓡 3) id y) := fun y => by
    rw [Canon.differential, mfderiv_id]
    exact fun _ _ h => h
  exact (hc.trans contMDiff_id contMDiff_id hinj hE).trans contMDiff_id contMDiff_id hinj
    (EmbeddedRibbonGraph.IsCarriedBy.symm (φ := Diffeomorph.refl (𝓡 3) M ∞) hc')

end Manifold

/-- The inverse stereographic projection carries the graph in space of a diagram of the cube to its
graph in the sphere. -/
theorem isCarriedBy_toSphereThree (R : Λ.Realisation) :
    EmbeddedRibbonGraph.IsCarriedBy Canon.toSphereThree
      (R.embedded (CGP.weightLabelling Λ.colouring) isEmbeddingOn_ofCoords3 (subset_univ _)
        Λ.not_isFree_empty).1
      (R.embedded (CGP.weightLabelling Λ.colouring) (RibbonGraphB.sphereDrawing Λ).isEmbeddingOn
        (RibbonGraphB.sphereDrawing Λ).support_subset_nhd Λ.not_isFree_empty).1 := by
  have hch : (RibbonGraphB.sphereDrawing Λ).chart = Canon.toSphereThree ∘ Skein.ofCoords3 := by
    funext p
    rw [comp_apply, Knot.toSphereThree_eq_stereoInv, Skein.ofCoords3_apply]
    rfl
  have hband : ∀ ρ t, tangentMap (𝓡 3) (𝓡 3) Canon.toSphereThree
      (R.band (𝓡 3) Skein.ofCoords3 ρ t) =
        R.band (𝓡 3) (RibbonGraphB.sphereDrawing Λ).chart ρ t := fun ρ t => by
    rw [hch]
    exact Bundle.TotalSpace.ext rfl (heq_of_eq (DFunLike.congr_fun (mfderiv_comp (I'' := 𝓡 3) _
      (Canon.contMDiff_toSphereThree.mdifferentiableAt (by simp))
      (isEmbeddingOn_ofCoords3.smooth.contMDiffAt Filter.univ_mem |>.mdifferentiableAt
        (by simp))) _).symm)
  refine .of_tangentMap_eq (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun i t => hband _ t) (fun i t ht => hband _ t) fun c p hp => ?_
  have hp' : p ∈ RibbonGraphB.unitSquare := (Icc_prod_eq (0 : ℝ × ℝ) 1).subset hp
  refine (congrArg _ (R.coupon_eq isEmbeddingOn_ofCoords3 (subset_univ _) c hp')).trans ?_
  refine Eq.trans ?_ (R.coupon_eq (RibbonGraphB.sphereDrawing Λ).isEmbeddingOn
    (RibbonGraphB.sphereDrawing Λ).support_subset_nhd c hp').symm
  exact (congrFun hch _).symm

/-- **Graphs of space in the sphere.**  Let a graph in space read the diagram `Λ` of the cube.  Its
image in the sphere reads the official ribbon graph `toSphere Λ` of the sphere. -/
theorem IsReading.isReadingIn_inSphere (h : IsReading G (drawing Λ).graph) :
    IsReadingIn G.inSphere (RibbonGraph.toSphere Λ) := by
  obtain ⟨R⟩ := Λ.exists_realisation
  have h0 := IsReadingIn.isCarriedBy (H := G.1) (T := (drawing Λ).graph) h (isReading_embedded R)
  exact ⟨RibbonGraphB.sphereDrawing Λ, R, rfl, (h0.trans contMDiff_id Canon.contMDiff_toSphereThree
    Canon.mfderiv_toSphereThree_injective (isCarriedBy_toSphereThree R)).map_id _ _ _⟩

/-- **The coloured circle in the sphere is the official unknot.**  Every graph of the sphere that
reads the unknot coloured by `X` is the image of the circle, with the colour translated, under an
orientation-preserving diffeomorphism of the sphere. -/
theorem exists_diffeomorph_sphereGraph {X : WeightModuleB r}
    {H : EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
      (Canon.CouponColour (Canon.UnrolledWeightModule r)) (𝓡 3) Canon.SphereThree}
    (h : IsReadingIn H (RibbonGraph.toSphere (RibbonGraph.unknot X))) :
    ∃ Φ : Canon.SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Canon.SphereThree,
      Canon.IsOrientationPreserving (Canon.ManifoldOrientation.sphere 3)
        (Canon.ManifoldOrientation.sphere 3) Φ ∧
      EmbeddedRibbonGraph.IsCarriedBy Φ (sphereGraph (CGP.Bridge.toOtherObj X)) H := by
  obtain ⟨R⟩ := (RibbonGraph.unknot X).exists_realisation
  have hG := isReading_embedded R
  obtain ⟨Φ, hΦ, hc⟩ := exists_diffeomorph_of_isIsotopic (.symm _ _ (isIsotopic_planeGraph hG))
    rfl rfl rfl
  have h0 : EmbeddedRibbonGraph.IsCarriedBy id (sphereGraph (CGP.Bridge.toOtherObj X))
      (SpaceRibbonGraph.inSphere ⟨planeGraph (CGP.Bridge.toOtherObj X), rfl⟩) :=
    .of_tangentMap_eq (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ _ => congrFun tangentMap_id _) (fun i => i.elim0) fun c => c.elim0
  have h1 := h0.trans contMDiff_id Φ.contMDiff (fun y =>
    (Φ.mfderivToContinuousLinearEquiv (by simp) y).injective) hc
  refine ⟨Φ, hΦ, h1.trans (g := id) Φ.contMDiff contMDiff_id (fun y => ?_)
    (hG.isReadingIn_inSphere.isCarriedBy h)⟩
  rw [Canon.differential, mfderiv_id]
  exact fun _ _ h => h

end Published3.Links.SpaceGraph

end
