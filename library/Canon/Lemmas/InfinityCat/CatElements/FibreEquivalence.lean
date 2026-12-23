import Canon.Lemmas.InfinityCat.CatElements.ElementValues
import Canon.Lemmas.InfinityCat.CatElements.StageCylinderLifts

/-!
# The fibres of the elements of a diagram of infinity-categories

The fibre over a vertex is the simplicial set of diagrams on stages in the value there, so the
inclusion of the value is an equivalence.

## Main results

* `InfinityCat.catElementsFibreIso`: the fibre as diagrams on stages.
* `InfinityCat.isEquivalence_fibreInclusion`.
-/

universe u

open CategoryTheory SimplicialCategory Simplicial Opposite SSet CoherentNerve

namespace InfinityCat

variable {K : SSet.{u}} (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}) (k : K _⦋0⦌)
  {e e' d d' : SimplexCategoryᵒᵖ}

/-- The infinity-category at a vertex. -/
noncomputable abbrev vertexValue : CatObj.{u} :=
  (simplexValue p k).obj ⟨⟨(0 : Fin 1)⟩⟩

variable {p k}

/-- The base of an element of the fibre over a vertex is a degeneracy of it. -/
theorem fibre_base (x : (fibre (catElements.proj p) k : SSet.{u}).obj e) :
    x.1.1 = K.map (SimplexCategory.const e.unop ⦋0⦌ 0).op k := by
  obtain ⟨g, hg⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 x.2
  exact hg.symm.trans (congrArg (fun h : e.unop ⟶ ⦋0⦌ => K.map h.op k) (Subsingleton.elim _ _))

/-- The values over a degeneracy of a vertex are the value at it. -/
theorem simplexValue_obj_of_eq {x : K.obj e}
    (hx : x = K.map (SimplexCategory.const e.unop ⦋0⦌ 0).op k) (j : Idx.{u} e) :
    (simplexValue p x).obj ⟨j⟩ = vertexValue p k := by
  rw [hx, simplexValue_map]
  rfl

/-- The values of an element of the fibre, as a diagram on stages. -/
noncomputable def fibreDiagram (x : (fibre (catElements.proj p) k : SSet.{u}).obj e) :
    StageDiagram (vertexValue p k).carrier e :=
  ⟨fun j =>
    { app := fun d => ↾fun v => CatObj.castPt (simplexValue_obj_of_eq (fibre_base x) j)
        (catValue x.1 j v)
      naturality := fun d d' θ => by
        ext v
        exact CatObj.eq_of_sigma_eq (((CatObj.mk_castPt _ _).trans
          (congrArg (Sigma.mk ((simplexValue p x.1.1).obj ⟨j⟩)) (catValue_map x.1 j θ v))).trans
            (CatObj.map_congr θ (CatObj.mk_castPt _ _).symm)) },
    fun i j d v w => CatObj.eq_of_sigma_eq (((CatObj.mk_castPt _ _).trans
      ((congrArg (Sigma.mk ((simplexValue p x.1.1).obj ⟨j⟩)) (catValue_comp x.1 v w)).trans
        (sigma_act_of_degenerate (fibre_base x) w _))).trans (CatObj.mk_castPt _ _).symm)⟩

theorem sigma_fibreDiagram (x : (fibre (catElements.proj p) k : SSet.{u}).obj e) (j : Idx.{u} e)
    (v : (StageChains j).obj d) :
    (⟨vertexValue p k, ((fibreDiagram x).1 j).app d v⟩ : Σ X : CatObj.{u}, X.carrier.obj d) =
      ⟨_, catValue x.1 j v⟩ :=
  CatObj.mk_castPt (simplexValue_obj_of_eq (fibre_base x) j) (catValue x.1 j v)

/-- The element of the fibre that a diagram on stages gives. -/
noncomputable def diagramElement (D : StageDiagram (vertexValue p k).carrier e) :
    (fibre (catElements.proj p) k : SSet.{u}).obj e :=
  ⟨catElement p (K.map (SimplexCategory.const e.unop ⦋0⦌ 0).op k)
    (fun j _ v => CatObj.castPt (simplexValue_obj_of_eq rfl j).symm ((D.1 j).app _ v))
    (fun j _ _ θ v => CatObj.eq_of_sigma_eq (((CatObj.mk_castPt _ _).trans
      (congrArg (Sigma.mk _) (NatTrans.naturality_apply (D.1 j) θ v))).trans
        (CatObj.map_congr θ (CatObj.mk_castPt _ _).symm)))
    fun i j d v w => CatObj.eq_of_sigma_eq ((((CatObj.mk_castPt _ _).trans
      (congrArg (Sigma.mk _) (D.2 i j d v w))).trans (CatObj.mk_castPt _ _).symm).trans
        (sigma_act_of_degenerate rfl w _).symm),
    (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨_, rfl⟩⟩

variable (p k)

/-- The fibre over a vertex is the simplicial set of diagrams on stages in the value at it. -/
noncomputable def catElementsFibreIso :
    (fibre (catElements.proj p) k : SSet.{u}) ≅ stageDiagrams (vertexValue p k).carrier :=
  NatIso.ofComponents
    (fun e =>
      { hom := ↾fibreDiagram
        inv := ↾diagramElement
        hom_inv_id := by
          ext x
          refine Subtype.ext (catElements_ext (fibre_base x).symm fun d j v => ?_)
          exact (CatObj.mk_castPt _ _).trans (sigma_fibreDiagram x j v)
        inv_hom_id := by
          ext D
          exact StageDiagram.ext' fun d j v => CatObj.eq_of_sigma_eq
            ((sigma_fibreDiagram _ j v).trans (CatObj.mk_castPt _ _)) })
    fun {e e'} φ => by
      ext x
      exact StageDiagram.ext' fun d j v => CatObj.eq_of_sigma_eq
        (((sigma_fibreDiagram _ j v).trans (catValue_push φ x.1 j v)).trans
          (sigma_fibreDiagram x _ _).symm)

/-- The values of the element that a simplex of the value at a vertex is. -/
theorem sigma_catValue_fibreInclusion (x : (vertexValue p k).carrier.obj e) (j : Idx.{u} e)
    (v : (StageChains j).obj d) :
    (⟨_, catValue ((elements.fibreInclusion CatObj.forget p k).app e x).1 j v⟩ :
      Σ X : CatObj.{u}, X.carrier.obj d) =
      ⟨vertexValue p k, (vertexValue p k).carrier.map (startOperator v) x⟩ :=
  (sigma_diagram_congr (c' := ElementCone.ofValue _ x)
    (simplexValue_map p (e.unop.const ⦋0⦌ 0 ≫ 𝟙 _).op k) (eqRec_heq _ _) j v).trans rfl

theorem fibreInclusion_comp_catElementsFibreIso :
    elements.fibreInclusion CatObj.forget p k ≫ (catElementsFibreIso p k).hom =
      toStageDiagrams (vertexValue p k).carrier := by
  ext e x
  exact StageDiagram.ext' fun d j v => CatObj.eq_of_sigma_eq
    ((sigma_fibreDiagram _ j v).trans (sigma_catValue_fibreInclusion p k x j v))

/-- The inclusion of the value at a vertex in the fibre over it is an equivalence. -/
theorem isEquivalence_fibreInclusion :
    IsEquivalence (elements.fibreInclusion CatObj.forget p k) := by
  have h := isEquivalence_toStageDiagrams (vertexValue p k).carrier
  obtain ⟨_, _, -⟩ := id h
  rw [(Iso.eq_comp_inv _).2 (fibreInclusion_comp_catElementsFibreIso p k)]
  have : IsIso (catElementsFibreIso p k).inv := (catElementsFibreIso p k).symm.isIso_hom
  exact h.comp (isEquivalence_of_isIso (catElementsFibreIso p k).inv)

end InfinityCat
