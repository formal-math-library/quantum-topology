import Canon.InfinityCat.Elements
import Canon.Lemmas.InfinityCat.CatColimits.StrictCocone
import Canon.Lemmas.InfinityCat.CoherentApexNerve

/-!
# The strict cocone into the simplicial set of elements

Let `p` be a diagram in the coherent nerve of a simplicial category and `F` a simplicial functor
to simplicial sets.  A path from a vertex `j` of a simplex of the shape to a new greatest element
carries a point of the value of `F` at `j` to an element of `p` over the last vertex of the path
before the new one: the image of the point under the maps of the path.  In higher dimensions a
chain of paths carries a simplex of the value at `j` to a simplex of elements.  This is the
universal strict cocone under the values of `F` on `p`.

## Main definitions and results

* `InfinityCat.coconeElement F p σ j v x`: the simplex of elements.
* `InfinityCat.coconeElement_map`, `InfinityCat.coconeElement_comp`,
  `InfinityCat.coconeElement_push`: it is compatible with the simplicial operators, with the
  values of `p` on paths and with the operators of the shape.
-/

universe v u

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite
  CartesianMonoidalCategory CoherentNerve

namespace InfinityCat

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  (F : EnrichedFunctor SSet.{v} C SSet.{v})

/-- The value at a simplex of the image under `F` of a simplex of maps. -/
noncomputable def elementsAction {X Y : C} {d : SimplexCategoryᵒᵖ} (w : (sHom X Y).obj d)
    (x : (F.obj X).obj d) : (F.obj Y).obj d :=
  (evalMap (F.obj X) (F.obj Y)).app d (x, (F.map X Y).app d w)

theorem elementsAction_map {X Y : C} {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (w : (sHom X Y).obj d) (x : (F.obj X).obj d) :
    elementsAction F ((sHom X Y).map θ w) ((F.obj X).map θ x) =
      (F.obj Y).map θ (elementsAction F w x) := by
  refine Eq.trans (congrArg (fun z => (evalMap (F.obj X) (F.obj Y)).app d'
    ((F.obj X).map θ x, z)) (NatTrans.naturality_apply (F.map X Y) θ w)) ?_
  exact NatTrans.naturality_apply (evalMap (F.obj X) (F.obj Y)) θ
    (show (F.obj X ⊗ sHom (F.obj X) (F.obj Y) : SSet.{v}).obj d from (x, (F.map X Y).app d w))

theorem elementsAction_sComp {X Y Z : C} {d : SimplexCategoryᵒᵖ} (w : (sHom X Y).obj d)
    (w' : (sHom Y Z).obj d) (x : (F.obj X).obj d) :
    elementsAction F (sComp w w') x = elementsAction F w' (elementsAction F w x) := by
  have h : (F.map X Z).app d (sComp w w') =
      sComp ((F.map X Y).app d w) ((F.map Y Z).app d w') :=
    congrArg (fun φ => φ.app d (show (sHom X Y ⊗ sHom Y Z : SSet.{v}).obj d from (w, w')))
      (F.map_comp X Y Z)
  refine Eq.trans (congrArg (fun z => (evalMap (F.obj X) (F.obj Z)).app d (x, z)) h) ?_
  rfl

variable {J : Type v} [LinearOrder J] {d : SimplexCategoryᵒᵖ} {j : J}

/-- The elements `M r` are the last ones before the new greatest element in the sets of a
chain. -/
def IsLastIndex (v : (Chains (↑j : WithTop J) ⊤).obj d)
    (M : ULift.{v} (Fin (d.unop.len + 1)) →o J) : Prop :=
  ∀ r, IsGreatest {x : J | (↑x : WithTop J) ∈ (v.obj r.down).I} (M r)

/-- The path that a stage gives: the path of the chain at its start, then its image. -/
def stagePath (v : (Chains (↑j : WithTop J) ⊤).obj d)
    (M : ULift.{v} (Fin (d.unop.len + 1)) →o J) (hM : IsLastIndex v M)
    (t : SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1)))) :
    Stage t ⥤ (SimplicialThickening.mk j ⟶ SimplicialThickening.mk (M t.as)) where
  obj c :=
    { I := {x : J | (↑x : WithTop J) ∈ (v.obj c.start.as.down).I} ∪ M '' c.path.I
      left := Or.inl (v.obj c.start.as.down).left
      right := Or.inr ⟨t.as, c.path.right, rfl⟩
      left_le := fun x hx => by
        rcases hx with hx | ⟨s, -, rfl⟩
        · exact WithTop.coe_le_coe.1 ((v.obj c.start.as.down).left_le _ hx)
        · exact (hM s).2 (v.obj s.down).left
      le_right := fun x hx => by
        rcases hx with hx | ⟨s, hs, rfl⟩
        · exact ((hM c.start.as).2 hx).trans (M.monotone (SimplicialThickening.Path.le c.path))
        · exact M.monotone (c.path.le_right s hs) }
  map {c c'} h := ⟨⟨⟨by
    rintro x (hx | ⟨s, hs, rfl⟩)
    · exact Or.inl ((v.map (homOfLE (ULift.down_le.2 (leOfHom h).1))).1.1.1 hx)
    · rcases le_total c'.start.as s with hle | hle
      · exact Or.inr ⟨s, (leOfHom h).2 s hs hle, rfl⟩
      · exact Or.inl ((v.map (homOfLE (ULift.down_le.2 hle))).1.1.1 (hM s).1)⟩⟩⟩

/-- The starting vertices of a chain of stages, as a simplicial operator. -/
def startHom {t : SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1)))}
    {l : SimplexCategoryᵒᵖ} (c : (nerve (Stage t)).obj l) : l.unop ⟶ d.unop :=
  ElementCone.indexMap (c ⋙ Stage.startMap)

variable (G : EnrichedFunctor SSet.{v} (SimplicialThickening J) C)
  (v : (Chains (↑j : WithTop J) ⊤).obj d) (M : ULift.{v} (Fin (d.unop.len + 1)) →o J)
  (hM : IsLastIndex v M) (x : (F.obj (G.obj ⟨j⟩)).obj d)

/-- The diagram of an element on the stages at a vertex. -/
noncomputable def coconeDiagram (t : SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1)))) :
    nerve (Stage t) ⟶ F.obj (G.obj ⟨M t.as⟩) where
  app l := ↾fun c => elementsAction F ((G.map ⟨j⟩ ⟨M t.as⟩).app l (c ⋙ stagePath v M hM t))
    ((F.obj (G.obj ⟨j⟩)).map (startHom c).op x)
  naturality l l' θ := by
    ext c
    refine Eq.trans ?_ (elementsAction_map F θ _ _)
    refine congrArg₂ (elementsAction F) ?_ ?_
    · exact NatTrans.naturality_apply (G.map ⟨j⟩ ⟨M t.as⟩) θ (c ⋙ stagePath v M hM t)
    · rw [← Functor.map_comp_apply]
      rfl

theorem coconeDiagram_app (t : SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1))))
    {l : SimplexCategoryᵒᵖ} (c : (nerve (Stage t)).obj l) :
    (coconeDiagram F G v M hM x t).app l c =
      elementsAction F ((G.map ⟨j⟩ ⟨M t.as⟩).app l (c ⋙ stagePath v M hM t))
        ((F.obj (G.obj ⟨j⟩)).map (startHom c).op x) :=
  rfl

/-- The element that a chain of paths and a simplex of the value at its source give. -/
noncomputable def coconeCone : ElementCone F ((SimplicialThickening.functor M).comp SSet G) :=
  ⟨coconeDiagram F G v M hM x, fun i t => by
    refine NatTrans.ext (funext fun l => ConcreteCategory.hom_ext _ _ fun z => ?_)
    obtain ⟨c, w⟩ := z
    change (coconeDiagram F G v M hM x t).app l (c.prod' w ⋙ Stage.extend i t) =
      elementsAction F ((G.map ⟨M i.as⟩ ⟨M t.as⟩).app l (Chains.push M w))
        ((coconeDiagram F G v M hM x i).app l c)
    refine Eq.trans ?_ (elementsAction_sComp F _ _ _)
    refine congrArg₂ (elementsAction F) ?_ rfl
    refine Eq.trans (congrArg ((G.map ⟨j⟩ ⟨M t.as⟩).app l) ?_)
      (map_app_comp G (c ⋙ stagePath v M hM i) (Chains.push M w))
    refine Chains.ext fun k => ?_
    change _ ∪ M '' ((c.obj k).path.I ∪ (w.obj k).I) = (_ ∪ M '' (c.obj k).path.I) ∪ M '' (w.obj k).I
    rw [Set.image_union, Set.union_assoc]
    rfl⟩

variable {K : SSet.{v}} (p : SSet.uliftFunctor.{u, v}.obj K ⟶ SimplicialNerve C)

/-- The simplicial functor that is the value of the diagram at a simplex. -/
noncomputable abbrev coconeValue {e : SimplexCategoryᵒᵖ} (σ : K.obj e) :
    EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (e.unop.len + 1)))) C :=
  p.app e ⟨σ⟩

/-- An element over the restriction of the value at a simplex, as a simplex of elements. -/
noncomputable def elements.mkSimplex {e d : SimplexCategoryᵒᵖ} (σ : K.obj e) (m : e ⟶ d)
    (c : ElementCone F ((SimplicialThickening.functor m.unop.toOrderHom.uliftMap).comp SSet
      (coconeValue p σ))) : (elements F p).obj d :=
  ⟨K.map m σ,
    have h : p.app d ⟨K.map m σ⟩ = (SimplicialNerve C).map m (p.app e ⟨σ⟩) :=
      NatTrans.naturality_apply p m ⟨σ⟩
    h ▸ c⟩

/-- The base of the simplex made from an element. -/
theorem elements.mkSimplex_heq {e d : SimplexCategoryᵒᵖ} (σ : K.obj e) (m : e ⟶ d)
    (c : ElementCone F ((SimplicialThickening.functor m.unop.toOrderHom.uliftMap).comp SSet
      (coconeValue p σ))) : HEq (elements.mkSimplex F p σ m c).2 c :=
  eqRec_heq _ _

/-- The operator of the last elements before the new one. -/
noncomputable def lastOperator {e d : SimplexCategoryᵒᵖ}
    {j : ULift.{v} (Fin (e.unop.len + 1))}
    (v : (Chains (↑j : WithTop (ULift.{v} (Fin (e.unop.len + 1)))) ⊤).obj d) : e ⟶ d :=
  Quiver.Hom.op (SimplexCategory.Hom.mk (OrderHom.comp ⟨ULift.down, fun _ _ h => h⟩
    (Chains.lastIndex v)) : d.unop ⟶ e.unop)

theorem isLastIndex_lastOperator {e d : SimplexCategoryᵒᵖ}
    {j : ULift.{v} (Fin (e.unop.len + 1))}
    (v : (Chains (↑j : WithTop (ULift.{v} (Fin (e.unop.len + 1)))) ⊤).obj d) :
    IsLastIndex v (lastOperator v).unop.toOrderHom.uliftMap :=
  fun r => Chains.isGreatest_lastIndex v r.down

/-- The simplex of elements that a chain of paths from `j` to the new greatest element and a
simplex of the value at `j` give. -/
noncomputable def coconeElement {e d : SimplexCategoryᵒᵖ} (σ : K.obj e)
    (j : ULift.{v} (Fin (e.unop.len + 1)))
    (v : (Chains (↑j : WithTop (ULift.{v} (Fin (e.unop.len + 1)))) ⊤).obj d)
    (x : (F.obj ((coconeValue p σ).obj ⟨j⟩)).obj d) : (elements F p).obj d :=
  elements.mkSimplex F p σ (lastOperator v)
    (coconeCone F (coconeValue p σ) v _ (isLastIndex_lastOperator v) x)

/-- Two diagrams with equal targets and equal values are equal. -/
theorem heq_of_sigma {A : SSet.{v}} {X Y : C} (h : X = Y) {a : A ⟶ F.obj X} {b : A ⟶ F.obj Y}
    (hab : ∀ (l : SimplexCategoryᵒᵖ) (c : A.obj l),
      (⟨X, a.app l c⟩ : Σ X : C, (F.obj X).obj l) = ⟨Y, b.app l c⟩) : HEq a b := by
  subst h
  refine heq_of_eq (SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun c => ?_)
  exact eq_of_heq (Sigma.mk.inj_iff.1 (hab l c)).2

/-- The diagrams of two elements of cocones with the same last elements and the same values. -/
theorem coconeCone_ext {J' : Type v} [LinearOrder J'] {j' : J'}
    {G' : EnrichedFunctor SSet.{v} (SimplicialThickening J') C}
    {v' : (Chains (↑j' : WithTop J') ⊤).obj d}
    {M' : ULift.{v} (Fin (d.unop.len + 1)) →o J'} {hM' : IsLastIndex v' M'}
    {x' : (F.obj (G'.obj ⟨j'⟩)).obj d}
    (h : (SimplicialThickening.functor M).comp SSet G =
      (SimplicialThickening.functor M').comp SSet G')
    (hv : ∀ (t : SimplicialThickening (ULift.{v} (Fin (d.unop.len + 1)))) (l : SimplexCategoryᵒᵖ)
      (c : (nerve (Stage t)).obj l),
      (⟨_, (coconeDiagram F G v M hM x t).app l c⟩ : Σ X : C, (F.obj X).obj l) =
        ⟨_, (coconeDiagram F G' v' M' hM' x' t).app l c⟩) :
    HEq (coconeCone F G v M hM x) (coconeCone F G' v' M' hM' x') := by
  refine ElementCone.hext h fun t => ?_
  exact heq_of_sigma F (congrArg (fun H : EnrichedFunctor SSet.{v} _ C => H.obj t) h) (hv t)

/-- The values of the action on equal simplices of maps and of values. -/
theorem elementsAction_sigma {X Y X' Y' : C} {l : SimplexCategoryᵒᵖ} {w : (sHom X Y).obj l}
    {w' : (sHom X' Y').obj l} {a : (F.obj X).obj l} {a' : (F.obj X').obj l}
    (h : (⟨X, Y, w⟩ : Σ A B : C, (sHom A B).obj l) = ⟨X', Y', w'⟩)
    (ha : (⟨X, a⟩ : Σ A : C, (F.obj A).obj l) = ⟨X', a'⟩) :
    (⟨Y, elementsAction F w a⟩ : Σ A : C, (F.obj A).obj l) = ⟨Y', elementsAction F w' a'⟩ := by
  cases h
  obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 ha).2
  rfl

/-- The element of a restricted chain is the restricted element. -/
theorem coconeCone_map {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (M' : ULift.{v} (Fin (d'.unop.len + 1)) →o J) (hM' : IsLastIndex ((Chains _ _).map θ v) M')
    (h : M' = M.comp θ.unop.toOrderHom.uliftMap) :
    HEq (coconeCone F G ((Chains _ _).map θ v) M' hM' ((F.obj (G.obj ⟨j⟩)).map θ x))
      ((coconeCone F G v M hM x).map θ.unop.toOrderHom.uliftMap) := by
  subst h
  refine ElementCone.hext (by rw [SimplicialThickening.functor_comp]; rfl) fun t => ?_
  refine heq_of_sigma F rfl fun l c => ?_
  refine congrArg (Sigma.mk _) ?_
  change elementsAction F ((G.map _ _).app l _) _ = elementsAction F ((G.map _ _).app l _) _
  refine congrArg₂ (fun w a => elementsAction F ((G.map _ _).app l w) a) (Chains.ext fun k => ?_) ?_
  · change _ ∪ (fun r => M (θ.unop.toOrderHom.uliftMap r)) '' (c.obj k).path.I =
      _ ∪ M '' (θ.unop.toOrderHom.uliftMap '' (c.obj k).path.I)
    rw [Set.image_image]
    rfl
  · rw [← Functor.map_comp_apply]
    rfl

/-- The simplices of elements commute with the simplicial operators. -/
theorem coconeElement_map {e d d' : SimplexCategoryᵒᵖ} (σ : K.obj e)
    (j : ULift.{v} (Fin (e.unop.len + 1))) (θ : d ⟶ d')
    (v : (Chains (↑j : WithTop (ULift.{v} (Fin (e.unop.len + 1)))) ⊤).obj d)
    (x : (F.obj ((coconeValue p σ).obj ⟨j⟩)).obj d) :
    coconeElement F p σ j ((Chains _ _).map θ v) ((F.obj _).map θ x) =
      (elements F p).map θ (coconeElement F p σ j v x) := by
  have hm : lastOperator ((Chains _ _).map θ v) = lastOperator v ≫ θ := by
    apply Quiver.Hom.unop_inj
    ext k
    exact congrArg (fun f : Fin (d'.unop.len + 1) →o ULift.{v} (Fin (e.unop.len + 1)) =>
      (f k).down.val) (Chains.lastIndex_map θ v)
  refine elements.Simplex.ext F p ?_ ?_
  · change K.map (lastOperator _) σ = K.map θ (K.map (lastOperator v) σ)
    rw [hm, Functor.map_comp_apply]
  · have h₁ := coconeCone_map F (coconeValue p σ) v _ (isLastIndex_lastOperator v) x θ _
      (isLastIndex_lastOperator ((Chains _ _).map θ v)) (by rw [hm]; rfl)
    have h₂ : HEq (coconeElement F p σ j v x).2
        (coconeCone F (coconeValue p σ) v _ (isLastIndex_lastOperator v) x) :=
      elements.mkSimplex_heq F p σ (lastOperator v) _
    refine (elements.mkSimplex_heq F p _ _ _).trans (h₁.trans ?_)
    refine HEq.trans ?_ (eqRec_heq _ _).symm
    exact ElementCone.map_heq θ.unop.toOrderHom.uliftMap
      (σ' := coconeValue p (coconeElement F p σ j v x).1)
      (NatTrans.naturality_apply p (lastOperator v) ⟨σ⟩).symm h₂.symm

/-- A path before a chain acts on the simplex of the value. -/
theorem coconeElement_comp {e d : SimplexCategoryᵒᵖ} (σ : K.obj e)
    (i j : ULift.{v} (Fin (e.unop.len + 1))) (w : (Chains i j).obj d)
    (v : (Chains (↑j : WithTop (ULift.{v} (Fin (e.unop.len + 1)))) ⊤).obj d)
    (x : (F.obj ((coconeValue p σ).obj ⟨i⟩)).obj d) :
    coconeElement F p σ i (Chains.comp (Chains.push WithTop.coeOrderHom.toOrderHom w) v) x =
      coconeElement F p σ j v
        (elementsAction F (((coconeValue p σ).map ⟨i⟩ ⟨j⟩).app d w) x) := by
  have hm : lastOperator (Chains.comp (Chains.push WithTop.coeOrderHom.toOrderHom w) v) =
      lastOperator v := by
    apply Quiver.Hom.unop_inj
    ext k
    exact congrArg (fun f : Fin (d.unop.len + 1) →o ULift.{v} (Fin (e.unop.len + 1)) =>
      (f k).down.val) (Chains.lastIndex_comp w v)
  refine elements.Simplex.ext F p (congrArg (fun m => K.map m σ) hm) ?_
  refine (elements.mkSimplex_heq F p _ _ _).trans
    (HEq.trans ?_ (elements.mkSimplex_heq F p _ _ _).symm)
  refine coconeCone_ext F _ _ _ _ _ (by rw [hm]) fun t l c => ?_
  rw [coconeDiagram_app, coconeDiagram_app, ← elementsAction_map, ← elementsAction_sComp]
  refine elementsAction_sigma F ?_ rfl
  refine Eq.trans (map_app_sigma_congr (coconeValue p σ)
    (Chains.comp ((Chains i j).map (startHom c).op w) (c ⋙ stagePath v _
      (isLastIndex_lastOperator v) t)) _ rfl (by rw [hm]) fun k => ?_) ?_
  · refine Set.ext fun y => ⟨?_, ?_⟩
    · rintro (hy | ⟨s, hs, hsy⟩)
      · rcases hy with ⟨z, hz, hzy⟩ | hy
        · exact Or.inl ((WithTop.coe_injective hzy) ▸ hz)
        · exact Or.inr (Or.inl hy)
      · exact Or.inr (Or.inr ⟨s, hs, hm ▸ hsy⟩)
    · rintro (hy | hy | ⟨s, hs, hsy⟩)
      · exact Or.inl (Or.inl ⟨y, hy, rfl⟩)
      · exact Or.inl (Or.inr hy)
      · exact Or.inr ⟨s, hs, hm.symm ▸ hsy⟩
  · refine (congrArg (fun z => (⟨_, _, z⟩ : Σ A B : C, (sHom A B).obj l))
      (map_app_comp (coconeValue p σ) _ _)).trans ?_
    refine congrArg (fun z => (⟨_, _, sComp z _⟩ : Σ A B : C, (sHom A B).obj l)) ?_
    exact NatTrans.naturality_apply ((coconeValue p σ).map ⟨i⟩ ⟨j⟩) (startHom c).op w

/-- The simplices of elements are compatible with the operators of the shape. -/
theorem coconeElement_push {e e' d : SimplexCategoryᵒᵖ} (φ : e ⟶ e') (σ : K.obj e)
    (j : ULift.{v} (Fin (e'.unop.len + 1)))
    (v : (Chains (↑j : WithTop (ULift.{v} (Fin (e'.unop.len + 1)))) ⊤).obj d)
    (x : (F.obj ((coconeValue p (K.map φ σ)).obj ⟨j⟩)).obj d)
    (x' : (F.obj ((coconeValue p σ).obj ⟨φ.unop.toOrderHom.uliftMap j⟩)).obj d)
    (hx : (⟨_, x⟩ : Σ X : C, (F.obj X).obj d) = ⟨_, x'⟩) :
    coconeElement F p (K.map φ σ) j v x =
      coconeElement F p σ (φ.unop.toOrderHom.uliftMap j)
        (Chains.push φ.unop.toOrderHom.uliftMap.withTopMap v) x' := by
  have hm : lastOperator (j := φ.unop.toOrderHom.uliftMap j)
      (Chains.push φ.unop.toOrderHom.uliftMap.withTopMap v) = φ ≫ lastOperator v := by
    apply Quiver.Hom.unop_inj
    ext k
    exact congrArg (fun f : Fin (d.unop.len + 1) →o ULift.{v} (Fin (e.unop.len + 1)) =>
      (f k).down.val) (Chains.lastIndex_push φ.unop.toOrderHom.uliftMap v)
  have hp : coconeValue p (K.map φ σ) =
      (SimplicialThickening.functor φ.unop.toOrderHom.uliftMap).comp SSet (coconeValue p σ) :=
    NatTrans.naturality_apply p φ ⟨σ⟩
  refine elements.Simplex.ext F p ?_ ?_
  · change K.map (lastOperator v) (K.map φ σ) = K.map _ σ
    rw [← Functor.map_comp_apply]
    exact (congrArg (fun m => K.map m σ) hm).symm
  refine (elements.mkSimplex_heq F p _ _ _).trans
    (HEq.trans ?_ (elements.mkSimplex_heq F p _ _ _).symm)
  refine coconeCone_ext F _ _ _ _ _ (by
    rw [hm, hp]
    change _ = (SimplicialThickening.functor (φ.unop.toOrderHom.uliftMap.comp
      (lastOperator v).unop.toOrderHom.uliftMap)).comp SSet (coconeValue p σ)
    rw [SimplicialThickening.functor_comp]
    rfl) fun t l c => ?_
  refine elementsAction_sigma F ?_ ?_
  · refine Eq.trans (congrArg (fun H : EnrichedFunctor SSet.{v} _ C =>
      (⟨_, _, (H.map ⟨j⟩ ⟨(lastOperator v).unop.toOrderHom.uliftMap t.as⟩).app l
        (c ⋙ stagePath v _ (isLastIndex_lastOperator v) t)⟩ : Σ A B : C, (sHom A B).obj l)) hp) ?_
    refine (map_app_sigma_congr (coconeValue p σ) _ (Chains.push φ.unop.toOrderHom.uliftMap _)
      rfl (by rw [hm]; rfl) fun k => ?_).trans rfl
    refine Set.ext fun y => ⟨?_, ?_⟩
    · rintro ⟨z, hz | ⟨s, hs, rfl⟩, rfl⟩
      · exact Or.inl ⟨↑z, hz, rfl⟩
      · refine Or.inr ⟨s, hs, ?_⟩
        rw [hm]
        rfl
    · rintro (hy | ⟨s, hs, hsy⟩)
      · obtain ⟨z, hz, hzy⟩ := hy
        induction z using WithTop.recTopCoe with
        | top => exact absurd hzy WithTop.top_ne_coe
        | coe z => exact ⟨z, Or.inl hz, WithTop.coe_injective hzy⟩
      · rw [hm] at hsy
        exact ⟨_, Or.inr ⟨s, hs, rfl⟩, hsy⟩
  · exact congrArg (fun z : Σ X : C, (F.obj X).obj d =>
      (⟨z.1, (F.obj z.1).map (startHom c).op z.2⟩ : Σ X : C, (F.obj X).obj l)) hx

end InfinityCat
