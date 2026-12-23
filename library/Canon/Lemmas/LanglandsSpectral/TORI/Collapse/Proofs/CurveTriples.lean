import Canon.Models.LanglandsSpectral.SpectralColourCollapse

/-!
# Two points of representations with one image, for a curve with a point

For a space over a field with a rational point, two points of the spaces of representations over a
kept operation, with values in two isomorphic points over every algebra, differ at the triple of
the merging of two labels and have one image among the spectral points.

## Main results

* `LanglandsSpectral.CurveCollapse.keptPoint_representationPointsToLocalSystemPoints`, with
  `LanglandsSpectral.CurveCollapse.point_injective`.
-/

universe u

open CategoryTheory Limits Opposite Simplicial AlgebraicGeometry DerivedGeometry InfinityCat
open MonoidalCategory CartesianMonoidalCategory LanglandsStatement
open LanglandsStatement.RepresentationFamilyFixtures LanglandsStatement.CentralTwistFixtures
open LanglandsSpectral.ColourCollapse (pairSet ofVertices hom_ext ofVertices_app isomorphicPoints
  eq_mk₀ app_σ reducedPiZero_constant mk₁_prod reducedChains_app map_σ const_comp_symm asArrow
  asArrow_evalAt const_obj₀Equiv not_exists_edge asEdge asEdge_map asEdge_asArrow const_asEdge)

noncomputable section

namespace LanglandsSpectral.CurveCollapse

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  (pt : spectrum k ⟶ X)

/-- The tuple of the rational point over the operation with the second colour as output. -/
def keptTuple : OperationTuple X
    ((KeptOperation.toKept _).obj ColourLifts.operation.{u + 1}, groundReduced k) :=
  ⟨fun _ => Over.homMk (testScheme (groundReduced k)).hom (Category.comp_id _) ≫ pt,
    fun _ _ h => absurd trivial h⟩

/-- The same over the part with the labels merged. -/
def partTuple : OperationTuple X (ColourLifts.merged.{u + 1}, groundReduced k) :=
  ⟨fun _ => Over.homMk (testScheme (groundReduced k)).hom (Category.comp_id _) ≫ pt,
    fun _ _ h => absurd trivial h⟩

/-- The tuple at the operation as an element. -/
def keptElement : (operationTupleFunctor X).Elements :=
  ⟨((KeptOperation.toKept _).obj ColourLifts.operation.{u + 1}, groundReduced k), ⟨keptTuple pt⟩⟩

/-- The tuple at the part as an element. -/
def partElement : (operationTupleFunctor X).Elements :=
  ⟨(ColourLifts.merged.{u + 1}, groundReduced k), ⟨partTuple pt⟩⟩

/-- The map of the tuples over the merging. -/
def tupleArrow : keptElement pt ⟶ partElement pt :=
  ⟨(ColourLifts.mergedPart, 𝟙 _), congrArg ULift.up (Subtype.ext (funext fun _ =>
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ pt) (Over.OverMorphism.ext
      ((Category.comp_id _).symm.trans
        ((Over.w _).trans ((Over.w _).symm.trans (Category.comp_id _))))))))⟩

/-- The vertex of tuples. -/
def base : SSet.stdSimplex.obj ⦋0⦌ ⟶ (operationTuples X).left :=
  pullback.lift
    (SSet.yonedaEquiv.symm
      (ComposableArrows.mk₀ ((KeptOperation.toKept _).obj ColourLifts.operation.{u + 1}),
        groundAnimated k))
    (SSet.yonedaEquiv.symm (ComposableArrows.mk₀ (keptElement pt)))
    (by
      refine (SSet.yonedaEquiv_symm_comp _ _).trans
        (Eq.trans ?_ (SSet.yonedaEquiv_symm_comp _ _).symm)
      exact congrArg SSet.yonedaEquiv.symm (ComposableArrows.ext₀ rfl))

/-- The edge of tuples over the merging. -/
def edge : SSet.stdSimplex.obj ⦋1⦌ ⟶ (operationTuples X).left :=
  pullback.lift
    (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ ColourLifts.mergedPart.{u + 1},
      (animatedAlgebras k).σ 0 (groundAnimated k)))
    (SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (tupleArrow pt)))
    (by
      refine (SSet.yonedaEquiv_symm_comp _ _).trans
        (Eq.trans (congrArg SSet.yonedaEquiv.symm ?_) (SSet.yonedaEquiv_symm_comp _ _).symm)
      refine (reducedChains_app k _ _).trans (Eq.trans ?_
        (nerveMap_app_mk₁ (CategoryOfElements.π (operationTupleFunctor X))
          (tupleArrow pt)).symm)
      refine Eq.trans ?_ (mk₁_prod ((CategoryOfElements.π (operationTupleFunctor X)).map
        (tupleArrow pt)))
      exact congrArg (fun c => ((ComposableArrows.mk₁ ColourLifts.mergedPart.{u + 1}).prod' c :
        ComposableArrows (OperationWithAlgebra k) 1)) (reducedPiZero_constant k))

/-- A vertex of the edge, as operation and algebra. -/
theorem vertex_edge_fst (θ : ⦋0⦌ ⟶ ⦋1⦌) :
    (SSet.stdSimplex.map θ ≫ edge pt) ≫ pullback.fst _ _ =
      SSet.yonedaEquiv.symm ((nerve FactorisationOperation.{u + 1}).map θ.op
        (ComposableArrows.mk₁ ColourLifts.mergedPart.{u + 1}), groundAnimated k) := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
    ((const_comp_symm _ θ).trans (congrArg SSet.yonedaEquiv.symm ?_)))
  exact Prod.ext rfl (map_σ (K := animatedAlgebras k) (groundAnimated k) θ)

/-- A vertex of the edge, as tuple. -/
theorem vertex_edge_snd (θ : ⦋0⦌ ⟶ ⦋1⦌) :
    (SSet.stdSimplex.map θ ≫ edge pt) ≫ pullback.snd _ _ =
      SSet.yonedaEquiv.symm ((nerve (operationTupleFunctor X).Elements).map θ.op
        (ComposableArrows.mk₁ (tupleArrow pt))) :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
    (const_comp_symm _ θ))

/-- The end of the edge. -/
def endVertex : SSet.stdSimplex.obj ⦋0⦌ ⟶ (operationTuples X).left :=
  SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ edge pt

/-- The edge starts at the vertex. -/
theorem edge_source : SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ edge pt = base pt := by
  refine pullback.hom_ext ?_ ?_
  · refine (vertex_edge_fst pt _).trans (Eq.trans ?_ (pullback.lift_fst _ _ _).symm)
    exact congrArg SSet.yonedaEquiv.symm (Prod.ext (ComposableArrows.ext₀ rfl) rfl)
  · refine (vertex_edge_snd pt _).trans (Eq.trans ?_ (pullback.lift_snd _ _ _).symm)
    exact congrArg SSet.yonedaEquiv.symm (ComposableArrows.ext₀ rfl)

/-- The point of the output, as an incidence over the part. -/
def pairElement : (operationIncidenceProperty X).FullSubcategory :=
  ⟨⟨(ColourLifts.merged.{u + 1}, groundReduced k),
      ⟨(partTuple pt, (partTuple pt).1 ⟨0, Nat.succ_pos _⟩)⟩⟩,
    rfl, fun _ => ⟨⟨0, Nat.succ_pos _⟩, congrArg (_ ≫ ·) (Category.id_comp _).symm⟩⟩

/-- The incidence over the end. -/
def incidence : SSet.stdSimplex.obj ⦋0⦌ ⟶ (operationIncidence X).left :=
  pullback.lift
    (SSet.yonedaEquiv.symm (ComposableArrows.mk₀ ColourLifts.merged.{u + 1}, groundAnimated k))
    (SSet.yonedaEquiv.symm (ComposableArrows.mk₀ (pairElement pt)))
    (by
      refine (SSet.yonedaEquiv_symm_comp _ _).trans
        (Eq.trans ?_ (SSet.yonedaEquiv_symm_comp _ _).symm)
      exact congrArg SSet.yonedaEquiv.symm (ComposableArrows.ext₀ rfl))

/-- It lies over the end. -/
theorem incidence_hom : incidence pt ≫ (operationIncidence X).hom = endVertex pt := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans
      ((congrArg (incidence pt ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((pullback.lift_fst _ _ _).trans (Eq.symm ?_)))
    exact (vertex_edge_fst pt _).trans
      (congrArg SSet.yonedaEquiv.symm (Prod.ext (ComposableArrows.ext₀ rfl) rfl))
  · refine (Category.assoc _ _ _).trans
      ((congrArg (incidence pt ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((pullback.lift_snd_assoc _ _ _ _).trans (Eq.symm ?_)))
    refine (vertex_edge_snd pt _).trans
      ((congrArg SSet.yonedaEquiv.symm ?_).trans (SSet.yonedaEquiv_symm_comp _ _).symm)
    exact ComposableArrows.ext₀ rfl

/-- The triples over the vertex. -/
abbrev Triples : SSet.{u + 1} :=
  pullback (pullback.snd (base pt) (arrowSource _) ≫ arrowTarget _)
    (operationIncidence X).hom

/-- The triple of the merging and the point of the output. -/
def triple : SSet.stdSimplex.obj ⦋0⦌ ⟶ Triples pt :=
  pullback.lift
    (pullback.lift (𝟙 _) (asArrow (edge pt)) (by
      rw [Category.id_comp, arrowSource_eq, asArrow_evalAt, const_obj₀Equiv]
      exact (edge_source pt).symm))
    (incidence pt)
    (by
      rw [pullback.lift_snd_assoc, arrowTarget_eq, asArrow_evalAt, const_obj₀Equiv, incidence_hom]
      rfl)

/-- The triple comes from no triple over a tuple at colours over the vertex that starts at the
operation. -/
theorem triple_not_mem_range (σ : SSet.stdSimplex.obj ⦋0⦌ ⟶ (colourTuples X).left)
    (hσ : σ ≫ colourTuples.toOperationTuples X = base pt)
    (hκ : σ ≫ (colourTuples X).hom ≫ fst _ _ =
      SSet.yonedaEquiv.symm (ComposableArrows.mk₀ ColourLifts.operation.{u + 1})) :
    SSet.yonedaEquiv (triple pt) ∉
      Set.range ((mappingFibration.triplesAlong (colourTuples.toOperationTuples X)
        (colourSupportToOperationIncidence X) σ (base pt) hσ).app (op ⦋0⦌)) := by
  rintro ⟨z, hz⟩
  let ζ := SSet.yonedaEquiv.symm z
  have hz' : ζ ≫ mappingFibration.triplesAlong (colourTuples.toOperationTuples X)
        (colourSupportToOperationIncidence X) σ (base pt) hσ = triple pt :=
    SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
      ((congrArg _ (Equiv.apply_symm_apply _ _)).trans hz))
  let a := ζ ≫ pullback.fst _ _ ≫ pullback.snd σ (arrowSource _)
  have ha : a ≫ (ihom (Δ[1] : SSet.{u + 1})).map (colourTuples.toOperationTuples X) =
      asArrow (edge pt) := by
    refine Eq.trans ?_ (((congrArg (· ≫ pullback.fst _ _ ≫ pullback.snd (base pt) (arrowSource _))
      hz').trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ pullback.snd (base pt) (arrowSource _)) (pullback.lift_fst _ _ _)).trans
          (pullback.lift_snd _ _ _)))))
    simp only [a, mappingFibration.triplesAlong, Category.assoc, pullback.lift_fst_assoc,
      pullback.lift_snd]
  have hs : a ≫ arrowSource _ = σ := by
    refine (Category.assoc _ _ _).trans ((congrArg (ζ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (pullback.fst _ _ ≫ ·) pullback.condition.symm))).trans ?_)
    refine (congrArg (ζ ≫ ·) (Category.assoc _ _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans ?_)
    exact (congrArg (· ≫ σ) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans
      (Category.id_comp σ)
  let p := (colourTuples X).hom ≫ fst _ _
  refine not_exists_edge ⟨SSet.yonedaEquiv (asEdge a ≫ p), ?_, ?_⟩
  · have h : SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ asEdge a ≫ p =
        SSet.yonedaEquiv.symm (ComposableArrows.mk₀ ColourLifts.operation.{u + 1}) := by
      refine Eq.trans ?_ ((congrArg (· ≫ p) hs).trans hκ)
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) ?_)
      refine (congrArg (· ≫ asEdge a) (const_obj₀Equiv (0 : Fin 2)).symm).trans ?_
      exact (const_asEdge a _).trans (congrArg (a ≫ ·) (arrowSource_eq _).symm)
    have h' := (SSet.yonedaEquiv_naturality _ _).trans
      ((congrArg SSet.yonedaEquiv h).trans (Equiv.apply_symm_apply _ _))
    exact congrArg (fun c : ComposableArrows ColourOperation.{u + 1} 0 => c.obj 0) h'
  · have hp : p ≫ nerveMap (KeptOperation.toKept _) =
        colourTuples.toOperationTuples X ≫ (operationTuples X).hom ≫
          fst _ _ := by
      refine (Category.assoc _ _ _).trans (Eq.symm ?_)
      refine (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)
      exact congrArg ((colourTuples X).hom ≫ ·) (lift_fst _ _)
    have h : (asEdge a ≫ p) ≫ nerveMap (KeptOperation.toKept
          HeckeActionOperad.algebraEmbedding.{u + 1}) =
        SSet.yonedaEquiv.symm (ComposableArrows.mk₁ ColourLifts.mergedPart.{u + 1}) := by
      refine (Category.assoc _ _ _).trans ((congrArg (asEdge a ≫ ·) hp).trans
        ((Category.assoc _ _ _).symm.trans ?_))
      refine (congrArg (· ≫ (operationTuples X).hom ≫ fst _ _)
        ((asEdge_map a _).symm.trans ((congrArg asEdge ha).trans (asEdge_asArrow _)))).trans ?_
      exact (pullback.lift_fst_assoc _ _ _ _).trans (SSet.yonedaEquiv_symm_comp _ _)
    exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv h).trans (Equiv.apply_symm_apply _ _))

/-- The map to two points with algebras that `f` gives. -/
def valuesMap (f : (Triples pt) _⦋0⦌ → Bool) :
    (arrowsOut (operationIncidence X)).obj (Over.mk (base pt)) ⟶
      (Over.pullback (operationTuples.toAlgebras X)).obj (isomorphicPoints k).obj :=
  Over.homMk
    (pullback.lift
      (lift ((pullback.snd _ _ ≫ (operationIncidence X).hom) ≫
        operationTuples.toAlgebras X) (ofVertices f))
      (pullback.snd _ _ ≫ (operationIncidence X).hom) (lift_fst _ _))
    (pullback.lift_snd _ _ _)

/-- The point with values `f`. -/
def point (f : (Triples pt) _⦋0⦌ → Bool) :
    (representationPoints X (isomorphicPoints k)).left.obj (op ⦋0⦌) :=
  MappingSimplex.mk (base pt) (valuesMap pt f)

/-- Points with different values differ. -/
theorem point_injective : Function.Injective (point pt) := fun f g h => by
  have e : valuesMap pt f = valuesMap pt g := eq_of_heq (Sigma.mk.inj h).2
  funext z
  have hq : ∀ f : (Triples pt) _⦋0⦌ → Bool,
      (valuesMap pt f).left ≫ pullback.fst _ _ ≫ snd _ _ = ofVertices f := fun f =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd _ _) (pullback.lift_fst _ _ _)).trans
      (lift_snd _ _))
  have h' : ofVertices f = ofVertices g :=
    (hq f).symm.trans ((congrArg (fun q => q.left ≫ pullback.fst _ _ ≫ snd _ _) e).trans (hq g))
  have e' := congrArg (fun c : ComposableArrows (Codiscrete (ULift.{u + 1} Bool)) 0 => c.obj 0)
    (ConcreteCategory.congr_hom (NatTrans.congr_app h' (op ⦋0⦌)) z)
  simp only [ofVertices_app] at e'
  exact congrArg (fun c : Codiscrete (ULift.{u + 1} Bool) => c.as.down) e'

/-- The point under the operation. -/
def keptPoint (f : (Triples pt) _⦋0⦌ → Bool) :
    SSet.stdSimplex.obj ⦋0⦌ ⟶
      pullback (nerveMap (KeptOperation.toKept HeckeActionOperad.algebraEmbedding.{u + 1}))
        (representationPoints.toOperation X (isomorphicPoints k)) :=
  pullback.lift (SSet.yonedaEquiv.symm (ComposableArrows.mk₀ ColourLifts.operation.{u + 1}))
    (SSet.yonedaEquiv.symm (point pt f))
    (by
      have hb : SSet.yonedaEquiv.symm (point pt f) ≫
          (representationPoints X (isomorphicPoints k)).hom = base pt :=
        SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
          (congrArg _ (Equiv.apply_symm_apply _ _)))
      refine (SSet.yonedaEquiv_symm_comp _ _).trans (Eq.symm ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hb).trans ?_)
      refine (pullback.lift_fst_assoc _ _ _ _).trans ((SSet.yonedaEquiv_symm_comp _ _).trans ?_)
      exact congrArg SSet.yonedaEquiv.symm (ComposableArrows.ext₀ rfl))

/-- The point over the vertex. -/
theorem keptPoint_hom (f : (Triples pt) _⦋0⦌ → Bool) :
    keptPoint pt f ≫ pullback.snd _ _ ≫
      (representationPoints X (isomorphicPoints k)).hom = base pt := by
  rw [keptPoint, pullback.lift_snd_assoc]
  exact SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
    (congrArg _ (Equiv.apply_symm_apply _ _)))

/-- The tuple at colours of the points does not depend on the values. -/
theorem keptPoint_tuple (f g : (Triples pt) _⦋0⦌ → Bool) :
    keptPoint pt f ≫ keptPointTuple X (isomorphicPoints k) =
      keptPoint pt g ≫ keptPointTuple X (isomorphicPoints k) := by
  have hb : keptPoint pt f ≫ lift
        (pullback.fst (nerveMap (KeptOperation.toKept HeckeActionOperad.algebraEmbedding.{u + 1}))
          (representationPoints.toOperation X (isomorphicPoints k)))
        (pullback.snd _ _ ≫ representationPoints.toAlgebras X (isomorphicPoints k)) =
      keptPoint pt g ≫ lift (pullback.fst _ _)
        (pullback.snd _ _ ≫ representationPoints.toAlgebras X (isomorphicPoints k)) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst, keptPoint, pullback.lift_fst]
    · simp only [Category.assoc, lift_snd, representationPoints.toAlgebras]
      rw [reassoc_of% keptPoint_hom pt f, reassoc_of% keptPoint_hom pt g]
  refine pullback.hom_ext ?_ ?_
  · simpa only [keptPointTuple, Category.assoc, pullback.lift_fst] using hb
  · refine (isPullback_nerveMap_elements_of_iso colourToFactorisation
      (operationTupleFunctor X) (colourTupleIso X)).hom_ext ?_ ?_
    · simp only [keptPointTuple, Category.assoc, pullback.lift_snd, IsPullback.lift_fst]
      refine ((congrArg (keptPoint pt f ≫ ·) (Category.assoc _ _ _)).trans ?_).trans
        (congrArg (keptPoint pt g ≫ ·) (Category.assoc _ _ _)).symm
      have hfg := congrArg (· ≫ pullback.snd _ _)
        ((keptPoint_hom pt f).trans (keptPoint_hom pt g).symm)
      exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
        ((Category.assoc _ _ _).symm.trans (hfg.trans ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (Category.assoc _ _ _)))))
    · simp only [keptPointTuple, Category.assoc, pullback.lift_snd, IsPullback.lift_snd]
      simpa only [Category.assoc] using congrArg (· ≫ reducedColourChains) hb

/-- Restriction to the tuples at colours sees only the values at triples over them. -/
theorem comap_point (f g : (Triples pt) _⦋0⦌ → Bool)
    (σ : SSet.stdSimplex.obj ⦋0⦌ ⟶ (colourTuples X).left)
    (hσ : σ ≫ colourTuples.toOperationTuples X = base pt)
    (hfg : ∀ z, f ((mappingFibration.triplesAlong (colourTuples.toOperationTuples X)
        (colourSupportToOperationIncidence X) σ (base pt) hσ).app (op ⦋0⦌) z) =
      g ((mappingFibration.triplesAlong (colourTuples.toOperationTuples X)
        (colourSupportToOperationIncidence X) σ (base pt) hσ).app (op ⦋0⦌) z)) :
    mappingFibration.comapSimplex (colourTuples.toOperationTuples X)
        (colourSupportToOperationIncidence X) (n := op ⦋0⦌) σ (point pt f) hσ =
      mappingFibration.comapSimplex (colourTuples.toOperationTuples X)
        (colourSupportToOperationIncidence X) (n := op ⦋0⦌) σ (point pt g) hσ := by
  let t := mappingFibration.triplesAlong (colourTuples.toOperationTuples X)
    (colourSupportToOperationIncidence X) σ (base pt) hσ
  refine congrArg (MappingSimplex.mk σ) (Over.OverMorphism.ext (pullback.hom_ext ?_ ?_))
  · refine (pullback.lift_fst _ _ _).trans (Eq.trans ?_ (pullback.lift_fst _ _ _).symm)
    change t ≫ (valuesMap pt f).left = t ≫ (valuesMap pt g).left
    refine pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (t ≫ ·) (pullback.lift_fst _ _ _)).trans
        (Eq.trans ?_ ((Category.assoc _ _ _).trans
          (congrArg (t ≫ ·) (pullback.lift_fst _ _ _))).symm))
      refine (comp_lift _ _ _).trans (Eq.trans (congrArg (lift _) (hom_ext fun z => ?_))
        (comp_lift _ _ _).symm)
      refine ComposableArrows.ext₀ ?_
      refine (ofVertices_app f _).trans (Eq.trans ?_ (ofVertices_app g _).symm)
      exact congrArg (fun b => Codiscrete.mk (ULift.up b)) (hfg z)
    · exact (Category.assoc _ _ _).trans ((congrArg (t ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((congrArg (t ≫ ·) (pullback.lift_snd _ _ _).symm).trans (Category.assoc _ _ _).symm))
  · exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm

/-- Changing the value at the triple of the merging does not change the image. -/
theorem keptPoint_representationPointsToLocalSystemPoints [DecidableEq ((Triples pt) _⦋0⦌)] :
    keptPoint pt (fun _ => false) ≫ representationPointsToLocalSystemPoints _ _ =
      keptPoint pt (fun z => decide (z = SSet.yonedaEquiv (triple pt))) ≫
        representationPointsToLocalSystemPoints _ _ := by
  let f : (Triples pt) _⦋0⦌ → Bool := fun _ => false
  let g : (Triples pt) _⦋0⦌ → Bool := fun z => decide (z = SSet.yonedaEquiv (triple pt))
  let L : ((Triples pt) _⦋0⦌ → Bool) → (SSet.stdSimplex.obj ⦋0⦌ ⟶
      pullback (representationPoints X (isomorphicPoints k)).hom
        (colourTuples.toOperationTuples X)) := fun φ =>
    keptPoint pt φ ≫ pullback.lift (pullback.snd _ _)
      (keptPointTuple X (isomorphicPoints k))
      (keptPointTuple_toOperationTuples X (isomorphicPoints k)).symm
  let σ := keptPoint pt f ≫ keptPointTuple X (isomorphicPoints k)
  have hσ : σ ≫ colourTuples.toOperationTuples X = base pt :=
    (Category.assoc _ _ _).trans ((congrArg (keptPoint pt f ≫ ·)
      (keptPointTuple_toOperationTuples _ _)).trans (keptPoint_hom pt f))
  have hκ : σ ≫ (colourTuples X).hom ≫ fst _ _ =
      SSet.yonedaEquiv.symm (ComposableArrows.mk₀ ColourLifts.operation.{u + 1}) :=
    (Category.assoc _ _ _).trans ((congrArg (keptPoint pt f ≫ ·)
      ((pullback.lift_fst_assoc _ _ _ _).trans (lift_fst _ _))).trans (pullback.lift_fst _ _ _))
  have hL : L f ≫ (mappingFibration.comap (colourTuples.toOperationTuples X)
        (colourSupportToOperationIncidence X)
        ((Over.pullback (operationTuples.toAlgebras X)).obj (isomorphicPoints k).obj)).left =
      L g ≫ (mappingFibration.comap (colourTuples.toOperationTuples X)
        (colourSupportToOperationIncidence X)
        ((Over.pullback (operationTuples.toAlgebras X)).obj (isomorphicPoints k).obj)).left := by
    apply SSet.yonedaEquiv.injective
    refine (SSet.yonedaEquiv_comp _ _).trans (Eq.trans ?_ (SSet.yonedaEquiv_comp _ _).symm)
    have hfst : ∀ φ, (pullback.fst _ _ : pullback (representationPoints X
        (isomorphicPoints k)).hom (colourTuples.toOperationTuples X) ⟶ _).app
          (op ⦋0⦌) (SSet.yonedaEquiv (L φ)) = point pt φ := fun φ =>
      (SSet.yonedaEquiv_comp _ _).symm.trans
          ((congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans
        ((congrArg (keptPoint pt φ ≫ ·) (pullback.lift_fst _ _ _)).trans
          (pullback.lift_snd _ _ _)))).trans (Equiv.apply_symm_apply _ _))
    have hsnd : ∀ φ, SSet.yonedaEquiv.symm ((pullback.snd _ _ : pullback
        (representationPoints X (isomorphicPoints k)).hom
          (colourTuples.toOperationTuples X) ⟶ _).app
          (op ⦋0⦌) (SSet.yonedaEquiv (L φ))) = σ := fun φ =>
      (congrArg SSet.yonedaEquiv.symm ((SSet.yonedaEquiv_comp _ _).symm.trans
        (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans
          ((congrArg (keptPoint pt φ ≫ ·) (pullback.lift_snd _ _ _)).trans
            (keptPoint_tuple pt φ f)))))).trans (Equiv.symm_apply_apply _ _)
    refine (mappingFibration.comapSimplex_congr _ _ (hsnd f) (hfst f) (h' := hσ)).trans
      ((comap_point pt f g σ hσ fun z => ?_).trans
        (mappingFibration.comapSimplex_congr _ _ (hsnd g) (hfst g) (h' := hσ)).symm)
    refine Eq.symm (decide_eq_false fun hz => triple_not_mem_range pt σ hσ hκ ⟨z, hz⟩)
  rw [representationPointsToLocalSystemPoints_eq]
  refine ((Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm).trans ?_
  refine (congrArg (· ≫ _) hL).trans ?_
  exact (Category.assoc _ _ _).trans (Category.assoc _ _ _)

end LanglandsSpectral.CurveCollapse

end
