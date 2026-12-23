import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationLeft
import Canon.Lemmas.DerivedGeometry.MappingPrestack.TriplesEnd
import Canon.Lemmas.InfinityCat.DiagramPointsUnion
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.Pushforward

/-!
# Maps out of a left fibration as diagrams on it of points of a pushforward

Let `n : N ⟶ Q` and let `z : N ⟶ N ⊗ Q` be its graph.  The pushforward `ℓ` along `z` of a left
fibration pulled back to `N` has over `(a, q)` the maps out of the arrows `(a, q) ⟶ (a', n a')`.
Restriction to the arrows with constant first component reads the points of the mapping object of
`N` as diagrams on `N` of points of `ℓ`, and is split by forgetting the first components.

## Main definitions and results

* `LanglandsSpectral.graphMap n`: the graph; `LanglandsSpectral.graphPush n W`: the pushforward.
* `LanglandsSpectral.exists_retract_diagramPoints`: the mapping object is a retract of the points
  over the diagrams.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
open Limits SSet SSet.ArrowRetraction InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {Q N T T' S : SSet.{u}}

/-- The graph of a map. -/
abbrev graphMap (n : N ⟶ Q) : N ⟶ N ⊗ Q :=
  lift (𝟙 N) n

/-- A family of arrows followed by a map, as a homotopy. -/
theorem toHomotopy_comp_map (g : S ⟶ (ihom (Δ[1] : SSet.{u})).obj N) (f : N ⟶ Q) :
    toHomotopy (g ≫ (ihom Δ[1]).map f) = toHomotopy g ≫ f := by
  rw [toHomotopy, toHomotopy, uncurry_natural_right, Category.assoc]

/-- The source of a family of arrows followed by a map. -/
theorem comp_map_source (g : S ⟶ (ihom (Δ[1] : SSet.{u})).obj N) (f : N ⟶ Q) :
    (g ≫ (ihom Δ[1]).map f) ≫ source Q = g ≫ source N ≫ f := by
  rw [comp_source, toHomotopy_comp_map, ← Category.assoc g, comp_source, Category.assoc]

/-- The target of a family of arrows followed by a map. -/
theorem comp_map_target (g : S ⟶ (ihom (Δ[1] : SSet.{u})).obj N) (f : N ⟶ Q) :
    (g ≫ (ihom Δ[1]).map f) ≫ target Q = g ≫ target N ≫ f := by
  rw [comp_target, toHomotopy_comp_map, ← Category.assoc g, comp_target, Category.assoc]

/-- Two families of arrows as one in the product. -/
def pairArrows (g₁ : S ⟶ (ihom (Δ[1] : SSet.{u})).obj N) (g₂ : S ⟶ (ihom Δ[1]).obj Q) :
    S ⟶ (ihom Δ[1]).obj (N ⊗ Q) :=
  toArrows (lift (toHomotopy g₁) (toHomotopy g₂))

variable (g₁ : S ⟶ (ihom (Δ[1] : SSet.{u})).obj N) (g₂ : S ⟶ (ihom Δ[1]).obj Q)

/-- The source of paired arrows. -/
theorem pairArrows_source :
    pairArrows g₁ g₂ ≫ source (N ⊗ Q) = lift (g₁ ≫ source N) (g₂ ≫ source Q) := by
  rw [pairArrows, comp_source, toHomotopy_toArrows, comp_lift, comp_source, comp_source]

/-- The target of paired arrows. -/
theorem pairArrows_target :
    pairArrows g₁ g₂ ≫ target (N ⊗ Q) = lift (g₁ ≫ target N) (g₂ ≫ target Q) := by
  rw [pairArrows, comp_target, toHomotopy_toArrows, comp_lift, comp_target, comp_target]

/-- The first component of paired arrows. -/
theorem pairArrows_fst : pairArrows g₁ g₂ ≫ (ihom Δ[1]).map (fst N Q) = g₁ := by
  refine toHomotopy_injective ?_
  rw [toHomotopy_comp_map, pairArrows, toHomotopy_toArrows, lift_fst]

/-- The second component of paired arrows. -/
theorem pairArrows_snd : pairArrows g₁ g₂ ≫ (ihom Δ[1]).map (snd N Q) = g₂ := by
  refine toHomotopy_injective ?_
  rw [toHomotopy_comp_map, pairArrows, toHomotopy_toArrows, lift_snd]

/-- A family of arrows in a product is the pair of its components. -/
theorem pairArrows_eta (g : S ⟶ (ihom (Δ[1] : SSet.{u})).obj (N ⊗ Q)) :
    pairArrows (g ≫ (ihom Δ[1]).map (fst N Q)) (g ≫ (ihom Δ[1]).map (snd N Q)) = g := by
  refine toHomotopy_injective ?_
  rw [pairArrows, toHomotopy_toArrows, toHomotopy_comp_map, toHomotopy_comp_map]
  exact CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _) (lift_snd _ _)

/-- Pairing is natural in the parameters. -/
theorem comp_pairArrows {S' : SSet.{u}} (k : S' ⟶ S) :
    k ≫ pairArrows g₁ g₂ = pairArrows (k ≫ g₁) (k ≫ g₂) := by
  refine toHomotopy_injective ?_
  rw [toHomotopy_comp, pairArrows, pairArrows, toHomotopy_toArrows, toHomotopy_toArrows,
    comp_lift, toHomotopy_comp, toHomotopy_comp]

section

variable (q : T ⟶ Q) (n : N ⟶ Q)

/-- A triple of a point, an arrow and its end, with the constant arrow at the end in front. -/
def graphSection : arrowTriples q n ⟶ arrowTriples (N ◁ q) (graphMap n) :=
  triplesLift _ _ (lift (tripleEnd q n) (triplePoint q n))
    (pairArrows (tripleEnd q n ≫ SSet.ArrowRetraction.constArrow N) (tripleArrow q n))
      (tripleEnd q n)
    (by
      rw [lift_whiskerLeft, pairArrows_source, Category.assoc (tripleEnd q n), constArrow_source,
        Category.comp_id, triplePoint_comp])
    (by
      rw [pairArrows_target, Category.assoc (tripleEnd q n), constArrow_target, Category.comp_id,
        tripleArrow_comp, comp_lift, Category.comp_id])

/-- A triple over the graph without the first component of its arrow. -/
def graphForget : arrowTriples (N ◁ q) (graphMap n) ⟶ arrowTriples q n :=
  triplesLift _ _ (triplePoint _ _ ≫ snd _ _)
    (tripleArrow _ _ ≫ (ihom Δ[1]).map (snd N Q)) (tripleEnd _ _)
    (by
      rw [comp_map_source, Category.assoc (triplePoint _ _), ← whiskerLeft_snd N q,
        ← Category.assoc (triplePoint _ _) (N ◁ q), triplePoint_comp, Category.assoc])
    (by
      rw [comp_map_target, ← Category.assoc (tripleArrow _ _), tripleArrow_comp, Category.assoc,
        lift_snd])

/-- The end of a triple without first component. -/
theorem graphForget_end :
    graphForget q n ≫ tripleEnd q n = tripleEnd (N ◁ q) (graphMap n) :=
  triplesLift_end _ _ _ _ _ _ _

/-- Forgetting the constant arrow put in front changes nothing. -/
theorem graphSection_graphForget : graphSection q n ≫ graphForget q n = 𝟙 _ := by
  refine triples_ext ?_ ?_ ?_
  · simp only [graphSection, graphForget, Category.assoc, triplesLift_point,
      triplesLift_point_assoc, lift_snd, Category.id_comp]
  · simp only [graphSection, graphForget, Category.assoc, triplesLift_arrow,
      triplesLift_arrow_assoc, pairArrows_snd, Category.id_comp]
  · rw [Category.assoc, graphForget_end, graphSection, triplesLift_end, Category.id_comp]

/-- The constant arrow in front is natural in the point. -/
theorem arrowTriplesMap_graphSection {q' : T' ⟶ Q} (k : T' ⟶ T) (hk : k ≫ q = q') :
    arrowTriplesMap k hk n ≫ graphSection q n = graphSection q' n ≫
      arrowTriplesMap (N ◁ k) (by rw [← whiskerLeft_comp, hk]) (graphMap n) := by
  refine triples_ext ?_ ?_ ?_
  · simp only [graphSection, arrowTriplesMap, Category.assoc, triplesLift_point,
      triplesLift_point_assoc, comp_lift, triplesLift_end, lift_whiskerLeft]
  · simp only [graphSection, arrowTriplesMap, Category.assoc, triplesLift_arrow, comp_pairArrows,
      triplesLift_end_assoc]
  · simp only [graphSection, arrowTriplesMap, Category.assoc, triplesLift_end]

end

section Retract

variable {N₀ W : Over Q}

/-- The pushforward along the graph of `W` pulled back to `N`. -/
abbrev graphPush (N₀ W : Over Q) : Over (N₀.left ⊗ Q) :=
  endsPushforward (graphMap N₀.hom) (pullback.snd W.hom N₀.hom)

variable (T₀ T₁ : Over Q)

/-- The point of the pushforward over `N ⊗ T` given by a map out of the triples over `T`. -/
def graphPushLift (g : (arrowsOut N₀).obj T₀ ⟶ W) :
    Over.mk (N₀.left ◁ T₀.hom) ⟶ graphPush N₀ W :=
  endsPushforward.lift _
    (pullback.lift (graphForget T₀.hom N₀.hom ≫ g.left)
      (tripleEnd (N₀.left ◁ T₀.hom) (graphMap N₀.hom)) (by
        rw [Category.assoc, Over.w g, ← graphForget_end T₀.hom N₀.hom]
        exact (Category.assoc _ _ _).symm))
    (pullback.lift_snd _ _ _)

/-- The map out of triples over `T` of a point of the pushforward over `N ⊗ T`. -/
def graphPushAdjunct (e : Over.mk (N₀.left ◁ T₀.hom) ⟶ graphPush N₀ W) :
    (arrowsOut N₀).obj T₀ ⟶ W :=
  Over.homMk
    (graphSection T₀.hom N₀.hom ≫ endsPushforward.adjunctMap e ≫ pullback.fst W.hom N₀.hom) (by
      rw [Category.assoc, Category.assoc, pullback.condition,
        ← Category.assoc (endsPushforward.adjunctMap e), endsPushforward.adjunctMap_comp,
        ← Category.assoc (graphSection T₀.hom N₀.hom)]
      exact congrArg (· ≫ N₀.hom) (triplesLift_end _ _ _ _ _ _ _))

/-- Reading the point given by a map out of triples gives back that map. -/
theorem graphPushAdjunct_lift {T₀ : Over Q} (g : (arrowsOut N₀).obj T₀ ⟶ W) :
    graphPushAdjunct T₀ (graphPushLift T₀ g) = g := by
  refine Over.OverMorphism.ext ?_
  change graphSection T₀.hom N₀.hom ≫ endsPushforward.adjunctMap (graphPushLift T₀ g) ≫
    pullback.fst W.hom N₀.hom = _
  rw [graphPushLift, endsPushforward.adjunctMap_lift, pullback.lift_fst, ← Category.assoc,
    graphSection_graphForget, Category.id_comp]

/-- A map of parameters acts on the product with `N`. -/
abbrev graphWhisker {T₀ T₁ : Over Q} (k : T₁ ⟶ T₀) :
    (Over.mk (N₀.left ◁ T₁.hom) : Over (N₀.left ⊗ Q)) ⟶ Over.mk (N₀.left ◁ T₀.hom) :=
  Over.homMk (N₀.left ◁ k.left)
    ((whiskerLeft_comp _ _ _).symm.trans (congrArg (N₀.left ◁ ·) (Over.w k)))

/-- Reading points is natural in the parameters. -/
theorem graphPushAdjunct_comp {T₀ T₁ : Over Q} (k : T₁ ⟶ T₀)
    (e : Over.mk (N₀.left ◁ T₀.hom) ⟶ graphPush N₀ W) :
    graphPushAdjunct T₁ (graphWhisker k ≫ e) = (arrowsOut N₀).map k ≫ graphPushAdjunct T₀ e := by
  refine Over.OverMorphism.ext ?_
  rw [Over.comp_left, mappingFibration.arrowsOut_map_left_eq]
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ endsPushforward.adjunctMap e ≫ pullback.fst W.hom N₀.hom)
    (arrowTriplesMap_graphSection T₀.hom N₀.hom k.left (Over.w k))).symm
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  change graphSection T₁.hom N₀.hom ≫ endsPushforward.adjunctMap (graphWhisker k ≫ e) ≫
    pullback.fst W.hom N₀.hom = _
  rw [endsPushforward.adjunctMap_naturality, Category.assoc]
  rfl

/-- **The mapping object is a retract of the diagrams of points of the pushforward.** -/
theorem exists_retract_diagramPoints :
    ∃ (Φ : mappingFibration N₀ W ⟶ diagramPoints (𝟙 (N₀.left ⊗ Q)) (graphPush N₀ W))
      (Ψ : diagramPoints (𝟙 (N₀.left ⊗ Q)) (graphPush N₀ W) ⟶ mappingFibration N₀ W),
      Φ ≫ Ψ = 𝟙 _ := by
  let U := graphPushLift (mappingFibration N₀ W) (mappingFibration.adjunct (𝟙 _))
  let D := diagramPoints (𝟙 (N₀.left ⊗ Q)) (graphPush N₀ W)
  let Φ : mappingFibration N₀ W ⟶ D :=
    Over.homMk (diagramPointsLift U.left (mappingFibration N₀ W).hom
      ((Over.w U).trans (Category.comp_id _).symm)) (diagramPointsLift_hom _ _ _)
  let e : Over.mk (N₀.left ◁ D.hom) ⟶ graphPush N₀ W :=
    Over.homMk (diagramPointsEval (𝟙 _))
      ((diagramPointsEval_comp _).trans (by rw [Category.id_comp, Category.comp_id]; rfl))
  have he : graphWhisker Φ ≫ e = U := by
    refine Over.OverMorphism.ext ?_
    change (N₀.left ◁ Φ.left) ≫ diagramPointsEval (𝟙 _) = U.left
    rw [diagramPointsEval_naturality, Category.comp_id]
    exact diagramPointsEval_lift U.left _ ((Over.w U).trans (Category.comp_id _).symm)
  refine ⟨Φ, mappingFibration.ofAdjunct (graphPushAdjunct D e),
    mappingFibration.homEquiv.injective ?_⟩
  change mappingFibration.adjunct _ = mappingFibration.adjunct _
  rw [mappingFibration.adjunct_comp, mappingFibration.adjunct_ofAdjunct, ← graphPushAdjunct_comp,
    he, graphPushAdjunct_lift]

end Retract

end LanglandsSpectral
