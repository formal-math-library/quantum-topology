import Canon.Lemmas.InfinityCat.CatElements.InvertibleValues
import Canon.Lemmas.InfinityCat.CatElements.Proofs.CoreSpace

/-!
# The elements of the spaces of objects

A diagram of infinity-categories gives one of spaces, those of the objects of its values.  The
elements of the latter are the elements of the first whose edges are coCartesian.

## Main definition and results

* `InfinityCat.coreElementsHom`: the map from the one to the other.
* `InfinityCat.isIso_coreElementsHom`: it is an isomorphism.
-/

universe u

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite SSet CoherentNerve

noncomputable section

namespace InfinityCat

namespace ElementCone

variable {J : Type u} [LinearOrder J]
  {σ σ' : EnrichedFunctor SSet.{u} (SimplicialThickening J) CatObj.{u}}

/-- An element with values in the cores as an element. -/
def ofCore (c : ElementCone kanForget (σ.comp SSet CatObj.coreSpace)) :
    ElementCone CatObj.forget σ :=
  ⟨fun j => c.diagram j ≫ (core (σ.obj j).carrier).ι, fun i j => by
    ext d x
    exact congrArg Subtype.val
      (ConcreteCategory.congr_hom (NatTrans.congr_app (c.diagram_act i j) d) x)⟩

/-- Equal elements with values in the cores are equal elements. -/
theorem ofCore_heq (h : σ = σ') {c : ElementCone kanForget (σ.comp SSet CatObj.coreSpace)}
    {c' : ElementCone kanForget (σ'.comp SSet CatObj.coreSpace)} (hc : HEq c c') :
    HEq (ofCore c) (ofCore c') := by
  subst h
  rw [eq_of_heq hc]

/-- An element is one with values in the cores in at most one way. -/
theorem ofCore_injective : Function.Injective (ofCore (σ := σ)) := fun _ _ h =>
  Subtype.ext (funext fun j => (cancel_mono (core (σ.obj j).carrier).ι).1
    (congrFun (congrArg Subtype.val h) j))

/-- An element whose values lie in the cores is one with values in the cores. -/
theorem exists_ofCore_eq (c : ElementCone CatObj.forget σ)
    (h : ∀ j, Subcomplex.range (c.diagram j) ≤ core (σ.obj j).carrier) :
    ∃ c', ofCore c' = c :=
  ⟨⟨fun j => Subcomplex.lift (c.diagram j) (h j), fun i j => by
    refine (cancel_mono (core (σ.obj j).carrier).ι).1 ?_
    ext d x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (c.diagram_act i j) d) x⟩, rfl⟩

end ElementCone

variable {K : SSet.{u}} (p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u})

/-- An element of the diagram of the spaces of objects as an element. -/
def coreElement {d : SimplexCategoryᵒᵖ} (x : (spaceElements (p ≫ CatInfty.coreSpace)).obj d) :
    (catElements p).obj d :=
  ⟨x.1, ElementCone.ofCore (σ := simplexValue p x.1) x.2⟩

/-- The faces and degeneracies of an element of the spaces of objects are those of the element. -/
theorem map_coreElement {d d' : SimplexCategoryᵒᵖ} (g : d ⟶ d')
    (x : (spaceElements (p ≫ CatInfty.coreSpace)).obj d) :
    coreElement p ((spaceElements (p ≫ CatInfty.coreSpace)).map g x) =
      (catElements p).map g (coreElement p x) := by
  let f := g.unop.toOrderHom.uliftMap
  have h₁ : HEq ((spaceElements (p ≫ CatInfty.coreSpace)).map g x).2
      (ElementCone.map (F := kanForget) f x.2) := by
    unfold spaceElements elements
    exact eqRec_heq _ _
  have h₂ : HEq ((catElements p).map g (coreElement p x)).2
      (ElementCone.map (F := CatObj.forget) f (coreElement p x).2) := by
    unfold catElements elements
    exact eqRec_heq _ _
  have hσ : simplexValue p (K.map g x.1) =
      (SimplicialThickening.functor f).comp SSet (simplexValue p x.1) :=
    NatTrans.naturality_apply p g ⟨x.1⟩
  have h₃ := ElementCone.ofCore_heq hσ h₁
  have h₄ : ElementCone.ofCore (σ := (SimplicialThickening.functor f).comp SSet
      (simplexValue p x.1)) (ElementCone.map (F := kanForget) f x.2) =
      ElementCone.map (F := CatObj.forget) f (coreElement p x).2 := by
    rfl
  exact elements.Simplex.ext CatObj.forget p rfl (h₃.trans ((heq_of_eq h₄).trans h₂.symm))

/-- The edges of an element of the spaces of objects are coCartesian. -/
theorem coreElement_mem_leftPart {d : SimplexCategoryᵒᵖ}
    (x : (spaceElements (p ≫ CatInfty.coreSpace)).obj d) :
    coreElement p x ∈ (Straightening.leftPart (catElements.proj p)).obj d := by
  refine (mem_leftPart_catElements_iff _).2 fun j v => ?_
  have h := (isInvertibleEdge_iff_edge _).1 (((x.2.diagram ⟨j⟩).app _ v).2 (𝟙 ⦋1⦌))
  rwa [Edge.mk'_edge, op_id, Functor.map_id_apply] at h

/-- The map from the elements of the spaces of objects to the elements with coCartesian edges. -/
def coreElementsHom : spaceElements (p ≫ CatInfty.coreSpace) ⟶
    (Straightening.leftPart (catElements.proj p) : SSet.{u}) where
  app _ := ↾fun x => ⟨coreElement p x, coreElement_mem_leftPart p x⟩
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (map_coreElement p g x)

/-- **The elements with coCartesian edges are the elements of the spaces of objects.** -/
theorem isIso_coreElementsHom : IsIso (coreElementsHom p) :=
  (NatTrans.isIso_iff_isIso_app _).2 fun d => (isIso_iff_bijective _).2 ⟨fun x y h => by
    obtain ⟨σ, c⟩ := x
    obtain ⟨τ, c'⟩ := y
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 (congrArg Subtype.val h)
    exact congrArg (Sigma.mk σ) (ElementCone.ofCore_injective (σ := simplexValue p σ)
      (eq_of_heq h)), fun ⟨x, hx⟩ => by
    have h (j) : Subcomplex.range (x.2.diagram j) ≤ core ((simplexValue p x.1).obj j).carrier := by
      rintro m _ ⟨v, rfl⟩ f
      refine (isInvertibleEdge_iff_edge _).2 ?_
      have := (mem_leftPart_catElements_iff x).1 hx j.as ((StageChains j.as).map f.op v)
      rwa [IsInvertibleAt, catValue_map] at this
    obtain ⟨c, hc⟩ := ElementCone.exists_ofCore_eq (σ := simplexValue p x.1) x.2 h
    exact ⟨⟨x.1, c⟩, Subtype.ext (congrArg (Sigma.mk x.1) hc)⟩⟩

end InfinityCat

end
