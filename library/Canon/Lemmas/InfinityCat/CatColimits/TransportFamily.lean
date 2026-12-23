import Canon.Lemmas.InfinityCat.CatColimits.ElementsRebase
import Canon.Lemmas.InfinityCat.CatColimits.InvertingMaps
import Canon.Lemmas.InfinityCat.CatColimits.LevelwiseSheaf

/-!
# Maps out of elements that invert transport, as a family over the shapes

For a diagram of infinity-categories the spaces of maps out of the elements of its restrictions
that invert the transport edges form a contravariant functor of the shapes over its shape, glued
on simplices: such a map is the compatible family of its restrictions to simplices.

## Main definitions and results

* `InfinityCat.transportFamily p T`: the functor.
* `InfinityCat.isSheafOnSimplicesOver_transportFamily`: it is glued on simplices.
-/

universe w

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite SSet
  CartesianMonoidalCategory MonoidalClosed CoherentNerve

namespace InfinityCat

variable {K : SSet.{w}} (p : SSet.uliftFunctor.{w + 1, w}.obj K ⟶ CatInfty.{w}) (T : CatObj.{w})

/-- The elements of a diagram restricted to a shape over its shape. -/
noncomputable abbrev overElements (C : Over K) : SSet.{w} :=
  elements CatObj.forget (SSet.uliftFunctor.{w + 1, w}.map C.hom ≫ p)

/-- The maps out of the elements of a restricted diagram that invert the transport edges. -/
noncomputable abbrev transportMaps (C : Over K) : ((ihom (overElements p C)).obj T.carrier).Subcomplex :=
  invertingMaps (IsTransportEdge CatObj.forget (SSet.uliftFunctor.{w + 1, w}.map C.hom ≫ p))
    T.carrier

/-- Restriction of maps out of elements along a map over the shape. -/
noncomputable def transportRestrict {C D : Over K} (g : C ⟶ D) :
    (transportMaps p T D : SSet.{w}) ⟶ (transportMaps p T C : SSet.{w}) :=
  invertingRestrict (elementsRebase CatObj.forget p g.left (Over.w g))
    fun c hc => (isTransportEdge_elementsRebase CatObj.forget p g.left (Over.w g) c).2 hc

variable {p T} in
/-- The value of a simplex of maps out of elements at a simplex of elements. -/
noncomputable def transportValue {C : Over K} {d d' : SimplexCategoryᵒᵖ}
    (f : (transportMaps p T C : SSet.{w}).obj d) (θ : d ⟶ d') (c : (overElements p C).obj d') :
    T.carrier.obj d' :=
  (Subtype.val f).app d' θ c

/-- The values are natural. -/
theorem transportValue_map {C : Over K} {d d' d'' : SimplexCategoryᵒᵖ}
    (f : (transportMaps p T C : SSet.{w}).obj d) (θ : d ⟶ d') (φ : d' ⟶ d'')
    (c : (overElements p C).obj d') :
    transportValue f (θ ≫ φ) ((overElements p C).map φ c) =
      T.carrier.map φ (transportValue f θ c) :=
  ConcreteCategory.congr_hom ((Subtype.val f).naturality φ θ) c

/-- The values of a restricted map. -/
theorem transportValue_restrict {C D : Over K} (g : C ⟶ D) {d d' : SimplexCategoryᵒᵖ}
    (f : (transportMaps p T D : SSet.{w}).obj d) (θ : d ⟶ d') (c : (overElements p C).obj d') :
    transportValue ((transportRestrict p T g).app d f) θ c =
      transportValue f θ ((elementsRebase CatObj.forget p g.left (Over.w g)).app d' c) :=
  invertingRestrict_app _ _ f θ c

/-- Simplices of maps out of elements with equal values are equal. -/
theorem transportMaps_ext {C : Over K} {d : SimplexCategoryᵒᵖ}
    {f f' : (transportMaps p T C : SSet.{w}).obj d}
    (h : ∀ (d' : SimplexCategoryᵒᵖ) (θ : d ⟶ d') (c : (overElements p C).obj d'),
      transportValue f θ c = transportValue f' θ c) : f = f' :=
  Subtype.ext (Functor.functorHom_ext fun d' θ => ConcreteCategory.hom_ext _ _ (h d' θ))

theorem transportRestrict_id (C : Over K) : transportRestrict p T (𝟙 C) = 𝟙 _ := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun f =>
    transportMaps_ext p T fun d' θ c => (transportValue_restrict p T _ f θ c).trans ?_)
  exact congrArg (transportValue f θ) (ConcreteCategory.congr_hom (NatTrans.congr_app
    (elementsRebase_id CatObj.forget p (r := C.hom)) d') c)

theorem transportRestrict_comp {C D E : Over K} (g : C ⟶ D) (g' : D ⟶ E) :
    transportRestrict p T (g ≫ g') = transportRestrict p T g' ≫ transportRestrict p T g := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun f =>
    transportMaps_ext p T fun d' θ c => (transportValue_restrict p T _ f θ c).trans ?_)
  refine Eq.trans ?_ ((transportValue_restrict p T g ((transportRestrict p T g').app d f) θ c).trans
    (transportValue_restrict p T g' f θ _)).symm
  exact congrArg (transportValue f θ) (ConcreteCategory.congr_hom (NatTrans.congr_app
    (elementsRebase_comp CatObj.forget p g.left (Over.w g) g'.left (Over.w g')) d') c)

/-- The maps out of elements that invert transport, as a functor of the shapes over the base. -/
noncomputable def transportFamily : (Over K)ᵒᵖ ⥤ SSet.{w} where
  obj C := transportMaps p T C.unop
  map g := transportRestrict p T g.unop
  map_id C := transportRestrict_id p T C.unop
  map_comp g g' := transportRestrict_comp p T g'.unop g.unop

section Glue

variable {C : Over K}

/-- The simplex of the shape below an element. -/
noncomputable def simplexBelow {d' : SimplexCategoryᵒᵖ} (c : (overElements p C).obj d') :
    (Δ[d'.unop.len] : SSet.{w}) ⟶ C.left :=
  SSet.yonedaEquiv.symm c.1

theorem simplexBelow_top {d' : SimplexCategoryᵒᵖ} (c : (overElements p C).obj d') :
    (simplexBelow p c).app d' (SSet.yonedaEquiv (𝟙 (Δ[d'.unop.len] : SSet.{w}))) = c.1 :=
  (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (Category.id_comp _)).trans (Equiv.apply_symm_apply _ c.1))

/-- The element over the simplex below an element. -/
noncomputable def simplexElement {d' : SimplexCategoryᵒᵖ} (c : (overElements p C).obj d') :
    (overElements p (Over.mk (simplexBelow p c ≫ C.hom))).obj d' :=
  liftElement CatObj.forget p _ (SSet.yonedaEquiv (𝟙 (Δ[d'.unop.len] : SSet.{w})))
    ((elementsPull CatObj.forget C.hom p).app d' c)
    (congrArg (C.hom.app d') (simplexBelow_top p c))

/-- Every element is the image of the element over the simplex below it. -/
theorem elementsRebase_simplexElement {d' : SimplexCategoryᵒᵖ} (c : (overElements p C).obj d') :
    (elementsRebase CatObj.forget p (simplexBelow p c) rfl).app d' (simplexElement p c) = c :=
  elementsPull_ext CatObj.forget p _ (simplexBelow_top p c)
    ((elementsPull_elementsRebase CatObj.forget p _ rfl _).trans
      (elementsPull_liftElement CatObj.forget p _ _ _ (congrArg (C.hom.app d') (simplexBelow_top p c))))

variable {d : SimplexCategoryᵒᵖ}
  (x : ∀ (n : ℕ) (t : Δ[n] ⟶ C.left),
    (transportMaps p T (Over.mk (t ≫ C.hom)) : SSet.{w}).obj d)

/-- The value at an element of a family of maps out of the elements over simplices. -/
noncomputable def glueValue {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (c : (overElements p C).obj d') : T.carrier.obj d' :=
  transportValue (x d'.unop.len (simplexBelow p c)) θ (simplexElement p c)

variable (hx : ∀ (m n : ℕ) (θ : (Δ[m] : SSet.{w}) ⟶ Δ[n]) (t : Δ[n] ⟶ C.left),
  (transportRestrict p T
    (Over.homMk θ : Over.mk ((θ ≫ t) ≫ C.hom) ⟶ Over.mk (t ≫ C.hom))).app d (x n t) =
      x m (θ ≫ t))

include hx in
/-- The value is that of every member of the family through which the element passes. -/
theorem glueValue_elementsRebase {n : ℕ} (t : Δ[n] ⟶ C.left) {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (c : (overElements p (Over.mk (t ≫ C.hom))).obj d') :
    glueValue p T x θ ((elementsRebase CatObj.forget p t rfl).app d' c) =
      transportValue (x n t) θ c := by
  let e := (elementsRebase CatObj.forget p t (rfl : t ≫ C.hom = t ≫ C.hom)).app d' c
  let u : (Δ[d'.unop.len] : SSet.{w}) ⟶ Δ[n] := SSet.yonedaEquiv.symm c.1
  have hu : u ≫ t = simplexBelow p e :=
    SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp u t).trans
      ((congrArg (t.app d') (Equiv.apply_symm_apply _ c.1)).trans
        (Equiv.apply_symm_apply _ e.1).symm))
  have key : ∀ (t' : (Δ[d'.unop.len] : SSet.{w}) ⟶ C.left), u ≫ t = t' →
      ∀ l : (overElements p (Over.mk (t' ≫ C.hom))).obj d',
        l.1 = SSet.yonedaEquiv (𝟙 _) →
        (elementsPull CatObj.forget (t' ≫ C.hom) p).app d' l =
          (elementsPull CatObj.forget (t ≫ C.hom) p).app d' c →
        transportValue (x _ t') θ l = transportValue (x n t) θ c := by
    rintro _ rfl l hl hlc
    rw [← hx _ n u t]
    refine (transportValue_restrict p T _ _ θ l).trans (congrArg (transportValue (x n t) θ) ?_)
    refine elementsPull_ext CatObj.forget p _ ?_
      ((elementsPull_elementsRebase CatObj.forget p _ (Over.w _) l).trans hlc)
    refine (congrArg (u.app d') hl).trans ((SSet.yonedaEquiv_comp _ _).symm.trans ?_)
    exact (congrArg SSet.yonedaEquiv (Category.id_comp u)).trans (Equiv.apply_symm_apply _ c.1)
  exact key _ hu (simplexElement p e) rfl ((elementsPull_liftElement CatObj.forget p _ _ _
    (congrArg (C.hom.app d') (simplexBelow_top p e))).trans
      (elementsPull_elementsRebase CatObj.forget p t rfl c))

include hx in
theorem glueValue_map {d' d'' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (φ : d' ⟶ d'')
    (c : (overElements p C).obj d') :
    glueValue p T x (θ ≫ φ) ((overElements p C).map φ c) =
      T.carrier.map φ (glueValue p T x θ c) := by
  have h : (elementsRebase CatObj.forget p (simplexBelow p c) rfl).app d''
      ((overElements p (Over.mk (simplexBelow p c ≫ C.hom))).map φ (simplexElement p c)) =
        (overElements p C).map φ c :=
    (NatTrans.naturality_apply _ φ _).trans
      (congrArg ((overElements p C).map φ) (elementsRebase_simplexElement p c))
  rw [← h, glueValue_elementsRebase p T x hx]
  exact transportValue_map p T _ θ φ _

/-- The simplex of maps out of the elements that a compatible family gives. -/
noncomputable def glueMaps : ((ihom (overElements p C)).obj T.carrier).obj d where
  app _ θ := ↾glueValue p T x θ
  naturality {_ _} φ θ := ConcreteCategory.hom_ext _ _ fun c => glueValue_map p T x hx θ φ c

include hx in
theorem glueMaps_mem_core :
    glueMaps p T x hx ∈ (core ((ihom (overElements p C)).obj T.carrier)).obj d := by
  intro e
  obtain ⟨I⟩ := isInvertibleEdge_of_components
    (Edge.mk' (((ihom (overElements p C)).obj T.carrier).map e.op (glueMaps p T x hx))) fun a => by
    have hy := ((transportMaps p T _).map e.op (x 0 (simplexBelow p a)).2).1
    refine cast (congrArg _ ?_) (isInvertibleEdge_app_degenerate hy (simplexElement p a))
    have h : (elementsRebase CatObj.forget p (simplexBelow p a) rfl).app _
        ((overElements p (Over.mk (simplexBelow p a ≫ C.hom))).σ 0 (simplexElement p a)) =
          (overElements p C).σ 0 a :=
      (σ_naturality_apply _ 0 _).trans
        (congrArg ((overElements p C).σ 0) (elementsRebase_simplexElement p a))
    refine (glueValue_elementsRebase p T x hx _ _ _).symm.trans ((congrArg (glueValue p T x _) h).trans ?_)
    change glueValue p T x (e.op ≫ 𝟙 _) ((overElements p C).σ 0 a) = glueValue p T x _ _
    exact congrArg (glueValue p T x _) (congrArg (fun φ => (overElements p C).map φ a)
      (Quiver.Hom.unop_inj (Subsingleton.elim _ _)))
  exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

include hx in
theorem glueMaps_mem_invertingVertices (v : ⦋0⦌ ⟶ d.unop) :
    ((ihom (overElements p C)).obj T.carrier).map v.op (glueMaps p T x hx) ∈
      invertingVertices (IsTransportEdge CatObj.forget
        (SSet.uliftFunctor.{w + 1, w}.map C.hom ≫ p)) T.carrier := by
  intro c hc
  have hl : IsTransportEdge CatObj.forget
      (SSet.uliftFunctor.{w + 1, w}.map (simplexBelow p c ≫ C.hom) ≫ p) (simplexElement p c) :=
    (isTransportEdge_elementsRebase CatObj.forget p (simplexBelow p c) rfl _).1
      ((elementsRebase_simplexElement p c).symm ▸ hc)
  exact (x 1 (simplexBelow p c)).2.2 v _ hl

end Glue

/-- The maps out of elements that invert transport are glued on simplices, in every degree. -/
theorem isSheafOnSimplicesOver_transportFamily (d : SimplexCategoryᵒᵖ) :
    IsSheafOnSimplicesOver (transportFamily p T ⋙ (CategoryTheory.evaluation _ _).obj d) := by
  intro C x hx
  refine ⟨⟨glueMaps p T x hx, glueMaps_mem_core p T x hx,
    fun v => glueMaps_mem_invertingVertices p T x hx v⟩, fun n t => ?_, fun f hf => ?_⟩
  · refine transportMaps_ext p T fun d' θ c =>
      (transportValue_restrict p T (Over.homMk t : Over.mk (t ≫ C.hom) ⟶ C) _ θ c).trans ?_
    exact glueValue_elementsRebase p T x hx t θ c
  · refine transportMaps_ext p T fun d' θ c => ?_
    refine (congrArg (transportValue f θ) (elementsRebase_simplexElement p c).symm).trans ?_
    refine (transportValue_restrict p T
      (Over.homMk (simplexBelow p c) : Over.mk (simplexBelow p c ≫ C.hom) ⟶ C) f θ _).symm.trans ?_
    exact congrArg (fun z => transportValue z θ (simplexElement p c))
      (hf _ (simplexBelow p c))

end InfinityCat
