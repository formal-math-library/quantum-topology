import Canon.Lemmas.InfinityCat.CatColimits.ElementsRestriction
import Canon.Lemmas.InfinityCat.CatElements.HornLifts
import Canon.Lemmas.InfinityCat.CatLimits.ConeElements
import Canon.Lemmas.InfinityCat.CatLimits.ConeLimFunctor
import Canon.Lemmas.InfinityCat.CatTransfer.SectionsMap

/-!
# Cones as coCartesian sections of the elements

The elements that cones over a diagram of infinity-categories give at the simplices of the shape
form, for every simplex of cones, a family of sections of the projection from the elements, and
these send edges to coCartesian edges.  So the simplicial set of cones maps to the coCartesian
sections, compatibly with evaluation and with maps of shapes.

## Main definitions and results

* `InfinityCat.coneSections p`: the map, with `InfinityCat.coneSections_eval`.
* `InfinityCat.coneSectionsOver p r`: the same for the pullback along `r : L ⟶ K`, with values in
  the sections over `r`, and `InfinityCat.coneSectionsOver_coneLimMap`: it is natural in `L`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet CoherentNerve

namespace InfinityCat

variable {K L L' D B X : SSet.{u}}

/-- A family of maps over `g` that send edges to coCartesian edges lies in the coCartesian
sections over `g`. -/
theorem range_curry_le_coCartesianSections {q : X ⟶ B} {g : L ⊗ (Δ[0] : SSet.{u}) ⟶ B}
    (E : L ⊗ D ⟶ X) (hE : E ≫ q = L ◁ stdSimplex.isTerminalObj₀.from D ≫ g)
    (hv : ∀ (y : D _⦋0⦌) (e : L _⦋1⦌), IsCoCartesianEdge q (E.app _ (e, D.σ 0 y))) :
    Subcomplex.range (lift (MonoidalClosed.curry E) (stdSimplex.isTerminalObj₀.from D)) ≤
      coCartesianSections q g := by
  rintro Δ _ ⟨y, rfl⟩
  refine ⟨?_, range_le_fullSubcomplex (P := {s | ∀ e : L _⦋1⦌,
    IsCoCartesianEdge q (((homVertexEquiv L X).symm s).app _ e)}) (MonoidalClosed.curry E)
      (fun y e => ?_) Δ ⟨y, rfl⟩⟩
  · have h : MonoidalClosed.curry E ≫ (ihom L).map q =
        stdSimplex.isTerminalObj₀.from D ≫ MonoidalClosed.curry g := by
      rw [← MonoidalClosed.curry_natural_right, hE, MonoidalClosed.curry_natural_left]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h Δ) y
  · rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry]
    refine (congrArg (fun z => IsCoCartesianEdge q (E.app _ (e, z))) ?_).mpr (hv y e)
    exact congrArg (fun r => D.map (Quiver.Hom.op r) y)
      (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _)

variable (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u})

/-- The elements of a vertex of the cones at the edges of the shape are coCartesian. -/
theorem isCoCartesianEdge_coneElements (w : (coneLim p) _⦋0⦌) (e : K _⦋1⦌) :
    IsCoCartesianEdge (catElements.proj p)
      ((coneElements p).app _ (e, (coneLim p).σ 0 w)) :=
  isCoCartesianEdge_of_isTransportEdge p (isTransportEdge_coneElements e w)

/-- The map from the cones to the coCartesian sections of the elements. -/
noncomputable def coneSections : coneLim p ⟶ CatTransfer.Sections (catElements.proj p) :=
  Subcomplex.lift _ (range_curry_le_coCartesianSections (coneElements p)
    ((coneElements_proj (p := p)).trans (whiskerLeft_fst _ _).symm)
    (isCoCartesianEdge_coneElements p))

/-- The family of the map to the sections is the map to the elements. -/
theorem coneSections_ι :
    coneSections p ≫ (coCartesianSections (catElements.proj p) (fst K (Δ[0] : SSet.{u}))).ι ≫
      fst _ _ = MonoidalClosed.curry (coneElements p) := by
  rw [coneSections, Subcomplex.lift_ι_assoc, lift_fst]

/-- At a vertex the section of a cone is its value there. -/
theorem coneSections_eval (k : K _⦋0⦌) :
    coneSections p ≫ coCartesianSectionsEval (catElements.proj p) (fst K (Δ[0] : SSet.{u})) k =
      coneEval p k ≫ catElements.inclusion p k := by
  rw [coCartesianSectionsEval, comp_lift_const_assoc, ← MonoidalClosed.uncurry_natural_left,
    coneSections_ι, MonoidalClosed.uncurry_curry, coneElements_const]

variable (r : L ⟶ K)

/-- The elements given by the cones over a pullback, in the elements of the diagram. -/
noncomputable def elementsOfCones : L ⊗ coneLim (pullDiagram p r) ⟶ catElements p :=
  coneElements (pullDiagram p r) ≫ elementsPull CatObj.forget r p

/-- The elements given by the cones over a pullback lie over the map of shapes. -/
theorem elementsOfCones_proj :
    elementsOfCones p r ≫ catElements.proj p = fst L (coneLim (pullDiagram p r)) ≫ r :=
  rfl

/-- The map from the cones over a pullback to the coCartesian sections over the map of shapes. -/
noncomputable def coneSectionsOver : coneLim (pullDiagram p r) ⟶
    (coCartesianSections (catElements.proj p) (fst L (Δ[0] : SSet.{u}) ≫ r) : SSet.{u}) :=
  Subcomplex.lift _ (range_curry_le_coCartesianSections (elementsOfCones p r)
    ((elementsOfCones_proj p r).trans
      ((congrArg (· ≫ r) (whiskerLeft_fst L _).symm).trans (Category.assoc _ _ _)))
    fun w e => isCoCartesianEdge_of_isTransportEdge p
      ((isTransportEdge_elementsPull CatObj.forget r p _).2 (isTransportEdge_coneElements e w)))

/-- The family of the map to the sections over a map of shapes. -/
theorem coneSectionsOver_ι :
    coneSectionsOver p r ≫
      (coCartesianSections (catElements.proj p) (fst L (Δ[0] : SSet.{u}) ≫ r)).ι ≫ fst _ _ =
      MonoidalClosed.curry (elementsOfCones p r) := by
  rw [coneSectionsOver, Subcomplex.lift_ι_assoc, lift_fst]

/-- At a vertex the section over a map of shapes of a cone is its value there. -/
theorem coneSectionsOver_eval (l : L _⦋0⦌) :
    coneSectionsOver p r ≫
        coCartesianSectionsEval (catElements.proj p) (fst L (Δ[0] : SSet.{u}) ≫ r) l =
      coneEval (pullDiagram p r) l ≫ catElements.inclusion (pullDiagram p r) l ≫
        elementsPull CatObj.forget r p := by
  rw [coCartesianSectionsEval, comp_lift_const_assoc, ← MonoidalClosed.uncurry_natural_left,
    coneSectionsOver_ι, MonoidalClosed.uncurry_curry, elementsOfCones]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ elementsPull CatObj.forget r p) (coneElements_const l)).trans
      (Category.assoc _ _ _))

variable {p} {P : SSet.uliftFunctor.{u + 1, u}.obj L ⟶ CatInfty.{u}}
  {P' : SSet.uliftFunctor.{u + 1, u}.obj L' ⟶ CatInfty.{u}}

/-- The universal cones commute with restriction of cones. -/
theorem coneUniv_leg_coneLimMap (g : L' ⟶ L)
    (h : SSet.uliftFunctor.{u + 1, u}.map g ≫ P = P') {e : SimplexCategoryᵒᵖ} (σ : L'.obj e)
    (j : Idx.{u} e) {d : SimplexCategoryᵒᵖ} (v : (BotStages e j).obj d)
    (s : (coneLim P).obj d) :
    (⟨_, (coneUniv P').leg σ j v ((coneLimMap g h).app d s)⟩ :
        Σ Y : CatObj.{u}, Y.carrier.obj d) =
      ⟨_, (coneUniv P).leg (g.app e σ) j v s⟩ :=
  coneLimMap_leg g h s σ j v (topSimplex d)

/-- The map from cones to sections is natural in the shape. -/
theorem whiskerRight_elementsOfCones {r' : L' ⟶ K} (g : L' ⟶ L)
    (hg : g ≫ r = r')
    (h : SSet.uliftFunctor.{u + 1, u}.map g ≫ pullDiagram p r = pullDiagram p r') :
    g ▷ coneLim (pullDiagram p r) ≫ elementsOfCones p r =
      L' ◁ coneLimMap g h ≫ elementsOfCones p r' := by
  ext m ⟨σ, t⟩
  have hσ : r.app m (g.app m σ) = r'.app m σ :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hg m) σ
  refine elements.Simplex.ext CatObj.forget p hσ ?_
  refine ElementCone.hext (congrArg (fun z => p.app m ⟨z⟩) hσ) fun j => ?_
  refine CatObj.heq_of_sigma_eq (congrArg (fun z => (simplexValue p z).obj j) hσ) fun d v => ?_
  change (⟨_, (coneUniv (pullDiagram p r)).leg (g.app m σ) j.as (stageIncl v)
      ((ElementCone.simplexDiagram t).app d (startChain v))⟩ :
      Σ Y : CatObj.{u}, Y.carrier.obj d) =
    ⟨_, (coneUniv (pullDiagram p r')).leg σ j.as (stageIncl v)
      ((coneLim (pullDiagram p r')).map (ElementCone.indexMap (startChain v)).op
        ((coneLimMap g h).app m t))⟩
  rw [← NatTrans.naturality_apply (coneLimMap g h)]
  exact (coneUniv_leg_coneLimMap g h σ j.as (stageIncl v) _).symm

/-- The map from cones to sections commutes with restriction. -/
theorem coneSectionsOver_coneLimMap {r' : L' ⟶ K} (g : L' ⟶ L) (hg : g ≫ r = r')
    (h : SSet.uliftFunctor.{u + 1, u}.map g ≫ pullDiagram p r = pullDiagram p r') :
    coneLimMap g h ≫ coneSectionsOver p r' ≫
        (coCartesianSections (catElements.proj p) (fst L' (Δ[0] : SSet.{u}) ≫ r')).ι ≫ fst _ _ =
      coneSectionsOver p r ≫
        (coCartesianSections (catElements.proj p) (fst L (Δ[0] : SSet.{u}) ≫ r)).ι ≫ fst _ _ ≫
          (MonoidalClosed.pre g).app (catElements p) := by
  rw [coneSectionsOver_ι, ← MonoidalClosed.curry_natural_left,
    ← whiskerRight_elementsOfCones r g hg h, reassoc_of% (coneSectionsOver_ι p r),
    MonoidalClosed.curry_pre_app]

end InfinityCat
