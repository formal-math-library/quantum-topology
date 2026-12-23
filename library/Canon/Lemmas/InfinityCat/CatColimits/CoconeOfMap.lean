import Canon.InfinityCat.ClassifyingFibration
import Canon.Lemmas.InfinityCat.CatColimits.ElementsCocone
import Canon.Lemmas.InfinityCat.CatLimits.MappingAction
import Canon.Lemmas.InfinityCat.PointwiseInvertible

/-!
# Strict cocones from maps out of the simplices of elements

An edge of elements has a comparison arrow in the value at its end, from the transport of its
start to its end; the transport edges are those whose comparison arrow is invertible.  For a
diagram `p` of infinity-categories a map from its elements to an infinity-category `T` that
inverts the transport edges gives a strict cocone under `p` with apex `T`: a chain of paths from
`j` to the new greatest element gives the functor that reads the map at the elements of the
cocone into the simplices of elements.

## Main definitions and results

* `InfinityCat.IsTransportEdge`, `InfinityCat.isTransportEdge_coconeElement`: the edges of
  elements with invertible comparison arrow; the cocone into elements takes degenerate simplices
  there.
* `InfinityCat.coconeOfMap`: the strict cocone of a map out of the elements, with the lemmas
  `InfinityCat.coconeOfMap_act`.
-/

universe v u

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite SSet
  CartesianMonoidalCategory MonoidalClosed CoherentNerve

namespace InfinityCat

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  (F : EnrichedFunctor SSet.{v} C SSet.{v}) {K : SSet.{v}}
  (p : SSet.uliftFunctor.{u, v}.obj K ⟶ SimplicialNerve C)

/-- The last vertex of the thickening of an edge. -/
abbrev edgeEnd : SimplicialThickening (ULift.{v} (Fin ((op ⦋1⦌ : SimplexCategoryᵒᵖ).unop.len + 1))) :=
  ⟨⟨(1 : Fin 2)⟩⟩

/-- The stage at the end of an edge from its start. -/
def transportStart : Stage edgeEnd.{v} :=
  ⟨⟨⟨(0 : Fin 2)⟩⟩, edgePath _ _ (Fin.zero_le (1 : Fin 2))⟩

/-- The stage at the end of an edge from its end. -/
def transportEnd : Stage edgeEnd.{v} :=
  ⟨edgeEnd, 𝟙 edgeEnd⟩

theorem transportStart_le : transportStart.{v} ≤ transportEnd :=
  ⟨Fin.zero_le (1 : Fin 2), fun t _ h => by
    have ht : t = (⟨(1 : Fin 2)⟩ : ULift.{v} (Fin 2)) :=
      ULift.ext _ _ (le_antisymm (Fin.le_last _) h)
    exact ht ▸ SimplicialThickening.Path.left _⟩

/-- The stages at the end of an edge in their order: from the start, then from the end. -/
def transportStep : (nerve (Stage edgeEnd.{v})).obj (op ⦋1⦌) :=
  ComposableArrows.mk₁ (homOfLE transportStart_le)

/-- An edge of elements whose comparison arrow, from the transport of its start to its end, is
invertible in the value at the end. -/
def IsTransportEdge (c : (elements F p) _⦋1⦌) : Prop :=
  (F.obj ((p.app (op ⦋1⦌) ⟨c.1⟩).obj edgeEnd)).IsInvertibleEdge
    ((c.2.diagram edgeEnd).app _ transportStep)

/-- Elements with equal diagrams over equal functors have the same transport edges. -/
theorem isTransportEdge_iff_of_heq {c : (elements F p) _⦋1⦌}
    {σ : EnrichedFunctor SSet.{v}
      (SimplicialThickening (ULift.{v} (Fin ((op ⦋1⦌ : SimplexCategoryᵒᵖ).unop.len + 1)))) C}
    (c' : ElementCone F σ) (hσ : p.app (op ⦋1⦌) ⟨c.1⟩ = σ) (h : HEq c.2 c') :
    IsTransportEdge F p c ↔
      (F.obj (σ.obj edgeEnd)).IsInvertibleEdge ((c'.diagram edgeEnd).app _ transportStep) := by
  subst hσ
  obtain rfl := eq_of_heq h
  rfl

end InfinityCat

namespace InfinityCat

universe w

variable {K : SSet.{w}} (p : SSet.uliftFunctor.{w + 1, w}.obj K ⟶ CatInfty.{w})

/-- The value of a simplex of a mapping space of infinity-categories at a simplex of the source
is the action on values. -/
theorem elementsAction_forget {X Y : CatObj.{w}} {d : SimplexCategoryᵒᵖ} (s : (sHom X Y).obj d)
    (x : X.carrier.obj d) :
    elementsAction CatObj.forget s x = s.1.app d (𝟙 d) x :=
  rfl

/-- The values of a simplex of a mapping space of infinity-categories at degenerate simplices
are invertible edges. -/
theorem isInvertibleEdge_elementsAction {X Y : CatObj.{w}} (s : (sHom X Y) _⦋1⦌)
    (z : X.carrier _⦋1⦌) (x : X.carrier _⦋0⦌) (hz : z = X.carrier.σ 0 x) :
    Y.carrier.IsInvertibleEdge (elementsAction CatObj.forget s z) := by
  subst hz
  obtain ⟨I⟩ := (s.2 (𝟙 _)).nonempty_invStruct
  have hs : (sHom X.carrier Y.carrier).IsInvertibleEdge s.1 :=
    ⟨I.ofEq (Functor.map_id_apply _ _ _)⟩
  refine cast (congrArg _ ?_)
    (LocalizationExistence.isInvertibleEdge_app (evalAt (K := X.carrier) Y.carrier x) hs)
  exact congrArg (fun z => ((ihom.ev X.carrier).app Y.carrier).app _ (z, s.1))
    (congrArg (fun φ => X.carrier.map φ x) (Quiver.Hom.unop_inj (Subsingleton.elim _ _)))

/-- The cocone into elements takes degenerate simplices to transport edges. -/
theorem isTransportEdge_coconeElement {e : SimplexCategoryᵒᵖ} (σ : K.obj e)
    (j : ULift.{w} (Fin (e.unop.len + 1)))
    (v : (Chains (↑j : WithTop (ULift.{w} (Fin (e.unop.len + 1)))) ⊤).obj (op ⦋1⦌))
    (x : (CatObj.forget.obj ((coconeValue p σ).obj ⟨j⟩)) _⦋0⦌) :
    IsTransportEdge CatObj.forget p
      (coconeElement CatObj.forget p σ j v ((CatObj.forget.obj _).σ 0 x)) := by
  refine (isTransportEdge_iff_of_heq CatObj.forget p _
    (NatTrans.naturality_apply p (lastOperator v) ⟨σ⟩)
    (elements.mkSimplex_heq CatObj.forget p σ (lastOperator v) _)).2 ?_
  refine (congrArg _ (coconeDiagram_app CatObj.forget _ v _ _ _ edgeEnd transportStep)).mpr ?_
  refine isInvertibleEdge_elementsAction _ _ x ?_
  exact (Functor.map_comp_apply _ _ _ _).symm.trans (congrArg (fun φ => (CatObj.forget.obj _).map φ x)
    (Quiver.Hom.unop_inj (Subsingleton.elim _ _)))

/-- A map out of the elements inverts the transport edges. -/
def InvertsTransport {T : SSet.{w}} (g : catElements p ⟶ T) : Prop :=
  ∀ c : (catElements p) _⦋1⦌, IsTransportEdge CatObj.forget p c → T.IsInvertibleEdge (g.app _ c)

variable {T : CatObj.{w}} (g : catElements p ⟶ T.carrier)

/-- The simplex of functors into `T` that a chain of paths gives through a map out of the
elements. -/
noncomputable def coconeFunctors {e : SimplexCategoryᵒᵖ} (σ : K.obj e)
    (j : ULift.{w} (Fin (e.unop.len + 1))) {d : SimplexCategoryᵒᵖ}
    (v : (Chains (↑j : WithTop (ULift.{w} (Fin (e.unop.len + 1)))) ⊤).obj d) :
    (sHom ((coconeValue p σ).obj ⟨j⟩).carrier T.carrier).obj d where
  app d' θ := ↾fun x => g.app d' (coconeElement CatObj.forget p σ j ((Chains _ _).map θ v) x)
  naturality {d' d''} f θ := by
    ext x
    change g.app d'' (coconeElement CatObj.forget p σ j ((Chains _ _).map (θ ≫ f) v)
      ((CatObj.forget.obj _).map f x)) =
        T.carrier.map f (g.app d' (coconeElement CatObj.forget p σ j ((Chains _ _).map θ v) x))
    rw [Functor.map_comp_apply]
    exact (congrArg (g.app d'') (coconeElement_map CatObj.forget p σ j f _ x)).trans
      (NatTrans.naturality_apply g f _)

/-- Through a map that inverts the transport edges the edges of functors are invertible. -/
theorem coconeFunctors_mem_core (hg : InvertsTransport p g) {e : SimplexCategoryᵒᵖ} (σ : K.obj e)
    (j : ULift.{w} (Fin (e.unop.len + 1))) {d : SimplexCategoryᵒᵖ}
    (v : (Chains (↑j : WithTop (ULift.{w} (Fin (e.unop.len + 1)))) ⊤).obj d) :
    coconeFunctors p g σ j v ∈ (CatObj.mappingSpace ((coconeValue p σ).obj ⟨j⟩) T).obj d := by
  intro a
  obtain ⟨I⟩ := isInvertibleEdge_of_components
    (Edge.mk' ((sHom ((coconeValue p σ).obj ⟨j⟩).carrier T.carrier).map a.op
      (coconeFunctors p g σ j v))) fun x => by
    refine cast (congrArg _ ?_) (hg _ (isTransportEdge_coconeElement p σ j
      ((Chains _ _).map a.op v) x))
    change g.app _ (coconeElement CatObj.forget p σ j ((Chains _ _).map a.op v) _) =
      g.app _ (coconeElement CatObj.forget p σ j ((Chains _ _).map (a.op ≫ 𝟙 _) v) _)
    rw [Category.comp_id]
    exact congrArg (fun z => g.app _ (coconeElement CatObj.forget p σ j _ z))
      (congrArg (fun φ => (CatObj.forget.obj _).map φ x)
        (Quiver.Hom.unop_inj (Subsingleton.elim _ _)))
  exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- Simplices of functors into `T` are determined by their values. -/
theorem coconeFunctors_sigma_congr {d : SimplexCategoryᵒᵖ} {A A' : CatObj.{w}}
    {s : (sHom A T).obj d} {s' : (sHom A' T).obj d} (h : A = A')
    (hs : ∀ (d' : SimplexCategoryᵒᵖ) (θ : d ⟶ d') (x : A.carrier.obj d') (x' : A'.carrier.obj d'),
      (⟨A, x⟩ : Σ A : CatObj.{w}, A.carrier.obj d') = ⟨A', x'⟩ →
        s.1.app d' θ x = s'.1.app d' θ x') :
    (⟨A, s⟩ : Σ A : CatObj.{w}, (sHom A T).obj d) = ⟨A', s'⟩ := by
  subst h
  refine congrArg (Sigma.mk A) (Subtype.ext (Functor.functorHom_ext fun d' θ => ?_))
  ext x
  exact hs d' θ x x rfl

/-- The strict cocone of a map out of the elements that inverts the transport edges. -/
noncomputable def coconeOfMap (hg : InvertsTransport p g) : StrictCocone p T where
  app {e} σ j {d} v := ⟨coconeFunctors p g σ j v, coconeFunctors_mem_core p g hg σ j v⟩
  app_map {e} σ j {d d'} θ v := Subtype.ext (Functor.functorHom_ext fun d'' θ' => by
    ext x
    change g.app d'' (coconeElement CatObj.forget p σ j
      ((Chains _ _).map θ' ((Chains _ _).map θ v)) x) =
        g.app d'' (coconeElement CatObj.forget p σ j ((Chains _ _).map (θ ≫ θ') v) x)
    rw [Functor.map_comp_apply])
  app_comp {e} σ i j {d} w v := Subtype.ext (Functor.functorHom_ext fun d' θ => by
    ext x
    change g.app d' (coconeElement CatObj.forget p σ i ((Chains _ _).map θ
      (Chains.comp (Chains.push WithTop.coeOrderHom.toOrderHom w) v)) x) =
        g.app d' (coconeElement CatObj.forget p σ j ((Chains _ _).map θ v) _)
    refine congrArg (g.app d') ?_
    refine (coconeElement_comp CatObj.forget p σ i j ((Chains i j).map θ w)
      ((Chains _ _).map θ v) x).trans ?_
    refine congrArg (coconeElement CatObj.forget p σ j _) ?_
    rw [elementsAction_forget, NatTrans.naturality_apply]
    exact congrArg (fun φ => (((coconeValue p σ).map ⟨i⟩ ⟨j⟩).app d w).1.app d' φ x)
      (Category.comp_id θ))
  app_push {e e'} φ σ j {d} v := coconeFunctors_sigma_congr
    (congrArg (fun H : EnrichedFunctor SSet.{w} _ CatObj.{w} => H.obj ⟨j⟩)
      (NatTrans.naturality_apply p φ ⟨σ⟩))
    fun d' θ x x' hx => congrArg (g.app d')
      (coconeElement_push CatObj.forget p φ σ j ((Chains _ _).map θ v) x x' hx)

/-- The values of the cocone of a map: the map at the elements of the cocone into elements. -/
theorem coconeOfMap_act (hg : InvertsTransport p g) {e : SimplexCategoryᵒᵖ} (σ : K.obj e)
    (j : ULift.{w} (Fin (e.unop.len + 1))) {d : SimplexCategoryᵒᵖ}
    (v : (Chains (↑j : WithTop (ULift.{w} (Fin (e.unop.len + 1)))) ⊤).obj d)
    (x : ((coconeValue p σ).obj ⟨j⟩).carrier.obj d) :
    CatObj.act ((coconeOfMap p g hg).app σ j v) x =
      g.app d (coconeElement CatObj.forget p σ j v x) := by
  change g.app d (coconeElement CatObj.forget p σ j ((Chains _ _).map (𝟙 d) v) x) = _
  rw [Functor.map_id_apply]

end InfinityCat
