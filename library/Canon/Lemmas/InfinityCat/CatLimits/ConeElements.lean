import Canon.InfinityCat.ClassifyingFibration
import Canon.Lemmas.InfinityCat.CatColimits.CoconeOfMap
import Canon.Lemmas.InfinityCat.CatLimits.UniversalCone

/-!
# Cones as families of elements

A cone over a diagram `p` of infinity-categories gives at a simplex of the shape, for each of
its vertices, values on the stages that start at a vertex of the simplex.  With the start of a
stage as the point of the apex this is a simplex of elements, so the shape times the simplicial
set of cones maps to the elements of `p` over the shape.

## Main definitions and results

* `InfinityCat.stageIncl`: stages as stages with a new least element.
* `InfinityCat.coneElements p`: the map, with `InfinityCat.coneElements_proj`.
* `InfinityCat.isTransportEdge_coneElements`: it carries edges of the shape to transport edges.
* `InfinityCat.coneElements_const`: over a vertex it is evaluation followed by the inclusion.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet CoherentNerve

namespace InfinityCat

variable {K : SSet.{u}} {p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}}
  {e e' : SimplexCategoryᵒᵖ} {d : SimplexCategoryᵒᵖ}

/-- A chain of stages, as one of stages with a new least element. -/
def stageIncl {j : Idx.{u} e} (v : (nerve (Stage (SimplicialThickening.mk j))).obj d) :
    (BotStages e j).obj d :=
  (nerveMap (Stage.functor WithBot.coeOrderHom.toOrderHom (SimplicialThickening.mk j))).app d v

/-- The inclusion of stages commutes with extension by paths. -/
theorem stageIncl_act {i j : Idx.{u} e} (v : (nerve (Stage (SimplicialThickening.mk i))).obj d)
    (w : (Chains i j).obj d) :
    stageIncl ((Stage.act (SimplicialThickening.mk i) (SimplicialThickening.mk j)).app d (v, w)) =
      BotStages.comp (stageIncl v) w :=
  BotStages.ext (fun _ => rfl) fun _ => Set.image_union _ _ _

/-- The inclusion of stages commutes with operators. -/
theorem push_stageIncl (φ : e ⟶ e') {j : Idx.{u} e'}
    (v : (nerve (Stage (SimplicialThickening.mk j))).obj d) :
    BotStages.push φ (stageIncl v) =
      stageIncl ((nerveMap (Stage.functor (idxMap φ) (SimplicialThickening.mk j))).app d v) :=
  BotStages.ext (fun _ => rfl) fun _ =>
    (Set.image_image _ _ _).trans (Set.image_image (fun x => WithBot.some x) (idxMap φ) _).symm

/-- The starts of the stages of a chain. -/
def startChain {j : Idx.{u} e} (v : (nerve (Stage (SimplicialThickening.mk j))).obj d) :
    (nerve (Idx.{u} e)).obj d :=
  (nerveMap Stage.startMap).app d v

variable (p) in
/-- The values of the universal cone at a simplex of the shape and one of its vertices. -/
noncomputable def coneLegMap {m : SimplexCategoryᵒᵖ} (σ : K.obj m) (j : Idx.{u} m) :
    BotStages m j ⊗ coneLim p ⟶ ((simplexValue p σ).obj ⟨j⟩).carrier where
  app _ := ↾fun x => (coneUniv p).leg σ j x.1 x.2
  naturality _ _ θ := by
    ext ⟨v, t⟩
    exact (coneUniv p).leg_map σ j θ v t

variable (p) in
/-- The values of a simplex of cones on the stages at a vertex of a simplex of the shape. -/
noncomputable def coneDiagram {m : SimplexCategoryᵒᵖ} (σ : K.obj m) (t : (coneLim p).obj m)
    (j : SimplicialThickening (Idx.{u} m)) :
    nerve (Stage j) ⟶ ((simplexValue p σ).obj j).carrier :=
  lift (nerveMap (Stage.functor WithBot.coeOrderHom.toOrderHom (SimplicialThickening.mk j.as)))
    (nerveMap Stage.startMap ≫ ElementCone.simplexDiagram t) ≫ coneLegMap p σ j.as

/-- The value of a simplex of cones on a chain of stages. -/
theorem coneDiagram_app {m : SimplexCategoryᵒᵖ} (σ : K.obj m) (t : (coneLim p).obj m)
    (j : SimplicialThickening (Idx.{u} m)) (v : (nerve (Stage j)).obj d) :
    (coneDiagram p σ t j).app d v = (coneUniv p).leg σ j.as (stageIncl v)
      ((ElementCone.simplexDiagram t).app d (startChain v)) :=
  rfl

/-- The values of a simplex of cones commute with the operators of the shape. -/
theorem coneDiagram_map {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') (σ : K.obj m)
    (t : (coneLim p).obj m) (j : SimplicialThickening (Idx.{u} m'))
    (v : (nerve (Stage j)).obj d) :
    (⟨_, (coneDiagram p (K.map θ σ) ((coneLim p).map θ t) j).app d v⟩ :
        Σ Z : CatObj.{u}, Z.carrier.obj d) =
      ⟨_, (coneDiagram p σ t ⟨idxMap θ j.as⟩).app d
        ((nerveMap (Stage.functor (idxMap θ) j)).app d v)⟩ := by
  have hs : (ElementCone.simplexDiagram ((coneLim p).map θ t)).app d (startChain v) =
      (ElementCone.simplexDiagram t).app d
        (startChain ((nerveMap (Stage.functor (idxMap θ) j)).app d v)) :=
    (Functor.map_comp_apply (coneLim p) θ _ t).symm
  rw [coneDiagram_app, coneDiagram_app, hs, (coneUniv p).leg_push θ σ j.as (stageIncl v),
    push_stageIncl]

variable (p) in
/-- A simplex of cones as an element over a simplex of the shape of the same dimension. -/
noncomputable def coneElementCone {m : SimplexCategoryᵒᵖ} (σ : K.obj m)
    (t : (coneLim p).obj m) :
    ElementCone CatObj.forget
      (show EnrichedFunctor SSet.{u} (SimplicialThickening (Idx.{u} m)) CatObj.{u} from
        p.app m ⟨σ⟩) :=
  ⟨coneDiagram p σ t, fun i j => by
    ext d ⟨v, w⟩
    let s : (coneLim p).obj d := (ElementCone.simplexDiagram t).app d (startChain v)
    refine Eq.trans (congrArg (fun a => (coneUniv p).leg σ j.as a s) (stageIncl_act v w)) ?_
    exact (coneUniv p).leg_comp σ i.as j.as (stageIncl v) w _⟩

/-- Maps into equal infinity-categories with the same values are the same map. -/
theorem CatObj.heq_of_sigma_eq {A : SSet.{u}} {X Y : CatObj.{u}} (h : X = Y)
    {F : A ⟶ X.carrier} {G : A ⟶ Y.carrier}
    (hFG : ∀ (d : SimplexCategoryᵒᵖ) (a : A.obj d),
      (⟨X, F.app d a⟩ : Σ Z : CatObj.{u}, Z.carrier.obj d) = ⟨Y, G.app d a⟩) : HEq F G := by
  subst h
  refine heq_of_eq ?_
  ext d a
  exact CatObj.eq_of_sigma_eq (hFG d a)

variable (p) in
/-- The map from the shape times the simplicial set of cones to the elements. -/
noncomputable def coneElements : K ⊗ coneLim p ⟶ catElements p where
  app m := ↾fun x => (⟨x.1, coneElementCone p x.1 x.2⟩ : elements.Simplex CatObj.forget p m)
  naturality m m' θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    obtain ⟨σ, t⟩ := x
    refine elements.Simplex.ext CatObj.forget p rfl (HEq.trans ?_ (eqRec_heq _ _).symm)
    refine ElementCone.hext (NatTrans.naturality_apply p θ ⟨σ⟩) fun j => ?_
    refine CatObj.heq_of_sigma_eq (congrArg (fun F => F.obj j) (simplexValue_map p θ σ))
      fun d v => ?_
    exact coneDiagram_map θ σ t j v

/-- The map to the elements is over the shape. -/
theorem coneElements_proj : coneElements p ≫ catElements.proj p = fst K (coneLim p) :=
  rfl

/-- An edge of the shape and a vertex of the cones give a transport edge. -/
theorem isTransportEdge_coneElements (c : K _⦋1⦌) (w : (coneLim p) _⦋0⦌) :
    IsTransportEdge CatObj.forget p
      ((coneElements p).app (op ⦋1⦌) (c, (coneLim p).σ 0 w)) := by
  change ((simplexValue p c).obj edgeEnd).carrier.IsInvertibleEdge
    ((coneUniv p).leg c (edgeEnd : SimplicialThickening (Idx.{u} (op ⦋1⦌))).as
      (stageIncl transportStep)
      ((ElementCone.simplexDiagram ((coneLim p).σ 0 w)).app (op ⦋1⦌) (startChain transportStep)))
  refine cast (congrArg (SSet.IsInvertibleEdge _) ?_) ((isInvertibleEdge_iff_edge _).1
    ((coneUniv p).leg_mem_core c (edgeEnd : SimplicialThickening (Idx.{u} (op ⦋1⦌))).as
      (stageIncl transportStep) w (𝟙 _)))
  refine (Functor.map_id_apply _ _ _).trans ?_
  refine congrArg ((coneUniv p).leg c _ _) ?_
  refine Eq.trans ?_ (Functor.map_comp_apply (coneLim p)
    (SimplexCategory.σ (0 : Fin 1)).op (ElementCone.indexMap (startChain transportStep)).op w)
  exact congrArg (fun φ => (coneLim p).map φ w) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

/-- Over a vertex of the shape the map to the elements is evaluation followed by the inclusion of
the value. -/
theorem coneElements_const (k : K _⦋0⦌) :
    lift (SSet.const k) (𝟙 (coneLim p)) ≫ coneElements p =
      coneEval p k ≫ catElements.inclusion p k := by
  ext m t
  let φ : op ⦋0⦌ ⟶ m := (m.unop.const ⦋0⦌ 0 ≫ 𝟙 _).op
  have hk : (SSet.const k : coneLim p ⟶ K).app m t = K.map φ k :=
    congrArg (fun ψ => K.map ψ k) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
  refine elements.Simplex.ext CatObj.forget p hk (HEq.trans ?_ (eqRec_heq _ _).symm)
  refine ElementCone.hext
    ((congrArg (fun z => p.app m ⟨z⟩) hk).trans (NatTrans.naturality_apply p φ ⟨k⟩)) fun j => ?_
  refine CatObj.heq_of_sigma_eq (congrArg (fun F => F.obj j)
    ((congrArg (simplexValue p) hk).trans (simplexValue_map p φ k))) fun d v => ?_
  have hstage : (⟨idxMap φ j.as, BotStages.push φ (stageIncl v)⟩ :
      Σ i : Idx.{u} (op ⦋0⦌), (BotStages (op ⦋0⦌) i).obj d) =
      ⟨⟨0⟩, BotStages.vertexStage (⟨0⟩ : Idx.{u} (op ⦋0⦌)) d⟩ := by
    refine BotStages.sigma_ext (ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _))
      (fun i => congrArg WithBot.some (ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)))
      fun i => Set.ext fun x => ⟨?_, ?_⟩
    · rintro ⟨_, ⟨y, -, rfl⟩, rfl⟩
      exact congrArg WithBot.some (ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _))
    · rintro rfl
      exact ⟨_, ⟨j.as, (v.obj i).path.right, rfl⟩,
        congrArg WithBot.some (ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _))⟩
  let s : (coneLim p).obj d := (ElementCone.simplexDiagram t).app d (startChain v)
  change (⟨_, (coneDiagram p ((SSet.const k : coneLim p ⟶ K).app m t) t j).app d v⟩ :
      Σ Z : CatObj.{u}, Z.carrier.obj d) =
    ⟨_, ((simplexValue p k).obj ⟨⟨0⟩⟩).carrier.map (ElementCone.indexMap (startChain v)).op
      ((coneEval p k).app m t)⟩
  rw [coneDiagram_app]
  refine (((coneUniv p).leg_congr hk rfl s).trans ((coneUniv p).leg_push φ k j.as _ s)).trans
    (((coneUniv p).leg_congr rfl hstage s).trans ?_)
  exact congrArg (Sigma.mk ((simplexValue p k).obj ⟨⟨0⟩⟩))
    (NatTrans.naturality_apply (coneEval p k) (ElementCone.indexMap (startChain v)).op t)

end InfinityCat
