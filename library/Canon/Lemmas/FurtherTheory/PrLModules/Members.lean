import Canon.Lemmas.FurtherTheory.PrLModules.Classes
import Canon.Lemmas.FurtherTheory.PrLModules.Projections
import Canon.Lemmas.InfinityCat.CoherentQuasicategory
import Canon.Lemmas.InfinityCat.CoherentVertices
import Canon.Lemmas.InfinityCat.PrLTensor.ConjunctionAlgebra
import Canon.Lemmas.InfinityCat.SegalConservative

/-!
# The classes of a family are the families of classes of its members

An edge of the operad of presentable infinity-categories given by a morphism of families acts on
classes through the functor of products.  So a coCartesian edge over the map that keeps one point
is, up to a bijection, the projection to that member, and two such edges out of a family of two
members give a bijection to the pairs.

## Main results

* `FurtherTheory.opMap_eq_productHom`
* `FurtherTheory.bijective_opMap_pair`, `FurtherTheory.nonempty_unique_opCls`
-/

universe w u

open CategoryTheory SSet Simplicial Opposite SimplicialCategory InfinityCat

noncomputable section

namespace FurtherTheory

/-- The map of an edge of infinity-categories is that of the functor that the edge is. -/
theorem catMap_eq_mapOf {v v' : CatInfty.{u} _⦋0⦌} (e : Edge v v') (a : CatCls v) :
    HEq (catMap e a) (Cls.map (CatInfty.mapOf e.edge).hom
      (cast (congrArg CatCls e.src_eq.symm) a)) := by
  obtain ⟨s, rfl, rfl⟩ := e
  refine heq_of_eq (congrArg (fun φ => Cls.map φ a) ?_)
  exact congrArg InducedCategory.Hom.hom ((Category.id_comp _).trans (Category.comp_id _))

/-- The inclusion of the presentable families is the identity on morphisms. -/
theorem underlying_inclusion_map {X Y : PresentableFamily.subcategory.{w, u}.Obj} (f : X ⟶ Y) :
    (CoherentNerve.underlying PresentableFamily.subcategory.{w, u}.inclusion).map f = f.1 := by
  rw [CoherentNerve.underlying_map]
  refine (homEquiv' _ _).symm_apply_eq.2 ?_
  exact congrArg Subtype.val ((SSet.unitHomEquiv
    (PresentableFamily.subcategory.{w, u}.hom X Y : SSet.{u})).apply_symm_apply
      ⟨homEquiv' _ _ f.1, f.2⟩)

/-- The morphism of families under the edge of a morphism. -/
theorem underlying_inclusion {X Y : PresentableFamily.subcategory.{w, u}.Obj} (f : X ⟶ Y) :
    (CoherentNerve.underlying (PrLTensor.inclusion.app (op ⦋1⦌)
      ((CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ f)))).map
      (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))) = f.1 := by
  refine (CoherentNerve.underlying_comp_map _ _ _).trans
    ((congrArg (CoherentNerve.underlying PresentableFamily.subcategory.{w, u}.inclusion).map
      (CoherentNerve.underlying_ofOrderFunctor_map_edgePath _ _ _ _)).trans ?_)
  exact underlying_inclusion_map f

/-- An edge given by a morphism of families acts by the functor of products. -/
theorem opMap_eq_productHom {X Y : PresentableFamily.subcategory.{w, u}.Obj} (f : X ⟶ Y)
    (e : Edge (CoherentNerve.vertexOf X : PrLTensor.{w, u} _⦋0⦌) (CoherentNerve.vertexOf Y))
    (he : e.edge = (CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app (op ⦋1⦌)
      (ComposableArrows.mk₁ f)) (a : OpCls (CoherentNerve.vertexOf X)) :
    opMap e a = Cls.map (CatFamily.productHom f.1) a := by
  obtain ⟨s, hs₁, hs₀⟩ := e
  change s = _ at he
  subst he
  refine eq_of_heq ((catMap_eq_mapOf _ a).trans (heq_of_eq ?_))
  exact congrArg (fun φ => Cls.map φ a) ((CatInftyTimes.mapOf_product _).trans
    (congrArg CatFamily.productHom (underlying_inclusion f)))

/-- The operad of presentable infinity-categories is a quasicategory. -/
theorem quasicategory_prLTensor : Quasicategory PrLTensor.{w, u} :=
  inferInstanceAs (Quasicategory (SimplicialNerve PresentableFamily.subcategory.{w, u}.Obj))

/-- The map that keeps the point `i`. -/
def keepIndex {n : ℕ} (i k : Fin n) : Option (Fin 1) :=
  if k = i then some 0 else none

/-- The map that keeps `i` is inert, with `i` alone over the point. -/
theorem eq_of_keepIndex {n : ℕ} {i k : Fin n} {j : Fin 1} (h : keepIndex i k = some j) :
    k = i := by
  by_contra hk
  simp [keepIndex, hk] at h

/-- The morphism of families that keeps one member. -/
def keepHom {n : ℕ} (C : Fin n → PresentableObj.{w, u}) (i : Fin n) :
    (show PresentableFamily.subcategory.{w, u}.Obj from ⟨n, C⟩) ⟶
      (show PresentableFamily.subcategory.{w, u}.Obj from ⟨1, fun _ => C i⟩) :=
  PrLTensor.familyHom C (fun _ => C i) (keepIndex i)
    (fun j => piSSetProj (X := fun k : {k // keepIndex i k = some j} => (C k.1).carrier)
      ⟨i, by simp [keepIndex, Subsingleton.elim j 0]⟩)
    fun j k x => by
      obtain rfl : k = ⟨i, by simp [keepIndex, Subsingleton.elim j 0]⟩ :=
        Subtype.ext (eq_of_keepIndex k.2)
      exact (congrArg SSet.PreservesSmallColimits.{w} (piSSetInsert_proj_self _ x)).mpr
        (PresentableObj.preservesSmallColimits_id _)

/-- Its functor of products is the projection. -/
theorem productHom_keepHom {n : ℕ} (C : Fin n → PresentableObj.{w, u}) (i : Fin n) :
    CatFamily.productHom (keepHom C i).1 ≫
        piSSetProj (X := fun _ : Fin 1 => (C i).carrier) 0 =
      piSSetProj (X := fun k : Fin n => (C k).carrier) i := by
  have h : CatFamily.operation (keepHom C i).1 (0 : Fin 1) =
      piSSetProj (X := fun k : {k // keepIndex i k = some (0 : Fin 1)} => (C k.1).carrier)
        ⟨i, by simp [keepIndex]⟩ :=
    CatFamily.operation_homMk
      (X := PresentableFamily.toCatFamily (⟨n, C⟩ : PresentableFamily.{w, u}))
      (Y := PresentableFamily.toCatFamily (⟨1, fun _ => C i⟩ : PresentableFamily.{w, u}))
      (keepIndex i) _ (0 : Fin 1)
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
  exact congrArg (fun φ : piSSet (fun k : {k // keepIndex i k = some (0 : Fin 1)} =>
    (C k.1).carrier) ⟶ (C i).carrier => φ.app d fun k => z k.1) h

/-- The edge that keeps one member. -/
def keepEdge {n : ℕ} (C : Fin n → PresentableObj.{w, u}) (i : Fin n) :
    Edge (CoherentNerve.vertexOf (show PresentableFamily.subcategory.{w, u}.Obj from ⟨n, C⟩) :
        PrLTensor.{w, u} _⦋0⦌)
      (CoherentNerve.vertexOf (show PresentableFamily.subcategory.{w, u}.Obj from
        ⟨1, fun _ => C i⟩)) :=
  Edge.mk ((CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (keepHom C i)))
    ((δ_naturality_apply (CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj) 1
      _).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl)))
    ((δ_naturality_apply (CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj) 0
      _).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl)))

/-- It lies over the map that keeps the point. -/
theorem proj_keepEdge {n : ℕ} (C : Fin n → PresentableObj.{w, u}) (i : Fin n) :
    PrLTensor.proj.{w, u}.app _ (keepEdge C i).edge =
      ComposableArrows.mk₁ (show FinPtd.of.{u + 1} n ⟶ FinPtd.of 1 from keepIndex i) := by
  refine (Conjunction.proj_app (op ⦋1⦌) _).trans ?_
  refine (CoherentNerve.toNerveApp_ofOrderFunctor Conjunction.isConstantOnEdges_index _ _).trans ?_
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- It is coCartesian. -/
theorem isCoCartesianEdge_keepEdge {n : ℕ} (C : Fin n → PresentableObj.{w, u}) (i : Fin n) :
    IsCoCartesianEdge PrLTensor.proj.{w, u} (keepEdge C i).edge :=
  isCoCartesianEdge_of_projections (keepHom C i)
    (fun (j : Fin 1) => ⟨i,
      show keepIndex i i = some j by simp [keepIndex, Subsingleton.elim j 0],
      fun _ h => eq_of_keepIndex h⟩)
    (fun _ _ h => eqToIso (congrArg (fun k => (C k).carrier) (eq_of_keepIndex h)))
    fun j k => by
      obtain ⟨k, hk⟩ := k
      obtain rfl : k = i := eq_of_keepIndex hk
      exact (CatFamily.operation_homMk
        (X := PresentableFamily.toCatFamily (⟨n, C⟩ : PresentableFamily.{w, u}))
        (Y := PresentableFamily.toCatFamily (⟨1, fun _ => C k⟩ : PresentableFamily.{w, u}))
        (keepIndex k) _ j).trans (Category.comp_id _).symm

/-- A coCartesian edge that keeps a member is the projection to it followed by a bijection. -/
theorem exists_bijective_opMap_keep {n : ℕ} (C : Fin n → PresentableObj.{w, u}) (i : Fin n)
    {y : PrLTensor.{w, u} _⦋0⦌}
    (e : Edge (CoherentNerve.vertexOf (show PresentableFamily.subcategory.{w, u}.Obj from
      ⟨n, C⟩) : PrLTensor.{w, u} _⦋0⦌) y)
    (he : IsCoCartesianEdge PrLTensor.proj.{w, u} e.edge)
    (hp : PrLTensor.proj.{w, u}.app _ e.edge =
      ComposableArrows.mk₁ (show FinPtd.of.{u + 1} n ⟶ FinPtd.of 1 from keepIndex i)) :
    ∃ β : Cls (C i).carrier → OpCls y, Function.Bijective β ∧
      ∀ a, opMap e a = β (Cls.map (piSSetProj (X := fun k : Fin n => (C k).carrier) i) a) := by
  have := quasicategory_prLTensor.{w, u}
  obtain ⟨-, s, -, hs, hiso⟩ := (isCoCartesianEdge_keepEdge C i).exists_comparison he
    ((proj_keepEdge C i).trans hp.symm)
  obtain ⟨c⟩ := (TwoCells.nonempty_compStruct_iff (keepEdge C i) s e).2 hs
  have hb : Function.Bijective (opMap s) := bijective_catMap
    (((isInvertibleEdge_iff_edge s).2
      ((SSet.isInvertibleEdge_iff_isIso_homMk s).2 hiso)).map opValue)
  have : ∀ _ : Fin 1, Quasicategory (C i).carrier := fun _ => inferInstance
  have : Quasicategory (piSSet fun _ : Fin 1 => (C i).carrier) :=
    (CatFamily.productObj (PresentableFamily.toCatFamily
      (⟨1, fun _ => C i⟩ : PresentableFamily.{w, u}))).toQCat.property
  have h1 : Function.Bijective
      (Cls.map (piSSetProj (X := fun _ : Fin 1 => (C i).carrier) 0)) := by
    refine ⟨fun a b hab => bijective_cls_proj.1 (funext fun j => ?_), fun z => ?_⟩
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      exact hab
    · obtain ⟨a, ha⟩ := (bijective_cls_proj (X := fun _ : Fin 1 => (C i).carrier)).2 fun _ => z
      exact ⟨a, congrFun ha 0⟩
  let π := Equiv.ofBijective _ h1
  refine ⟨fun z => opMap s (π.symm z), hb.comp π.symm.bijective, fun a => ?_⟩
  refine (opMap_comp c a).trans (congrArg (opMap s) ?_)
  refine (opMap_eq_productHom (keepHom C i) (keepEdge C i) rfl a).trans (π.eq_symm_apply.2 ?_)
  exact (Cls.map_comp _ _ a).symm.trans (congrArg (fun φ => Cls.map φ a) (productHom_keepHom C i))

/-- The number of members of a vertex of the operad. -/
theorem card_eq_of_proj {X : PresentableFamily.subcategory.{w, u}.Obj} {n : ℕ}
    (h : PrLTensor.proj.{w, u}.app (op ⦋0⦌) (CoherentNerve.vertexOf X) = NFin.pt n) : X.1 = n :=
  congrArg (fun v : NFin.{u + 1} _⦋0⦌ => ((v : ComposableArrows FinPtd.{u + 1} 0).obj 0).card) h

/-- **Two coCartesian edges that keep the two members of a pair give a bijection to the pairs of
classes.** -/
theorem bijective_opMap_pair {x y z : PrLTensor.{w, u} _⦋0⦌} (e : Edge x y) (f : Edge x z)
    (he : IsCoCartesianEdge PrLTensor.proj.{w, u} e.edge)
    (hf : IsCoCartesianEdge PrLTensor.proj.{w, u} f.edge)
    (hx : PrLTensor.proj.{w, u}.app _ x = NFin.pt 2)
    (hpe : PrLTensor.proj.{w, u}.app _ e.edge =
      ComposableArrows.mk₁ (show FinPtd.of.{u + 1} 2 ⟶ FinPtd.of 1 from keepIndex 0))
    (hpf : PrLTensor.proj.{w, u}.app _ f.edge =
      ComposableArrows.mk₁ (show FinPtd.of.{u + 1} 2 ⟶ FinPtd.of 1 from keepIndex 1)) :
    Function.Bijective fun a => (opMap e a, opMap f a) := by
  obtain ⟨⟨n, C⟩, rfl⟩ := CoherentNerve.exists_eq_vertexOf
    (C := PresentableFamily.subcategory.{w, u}.Obj) x
  obtain rfl : n = 2 := card_eq_of_proj hx
  obtain ⟨β, hβ, h₀⟩ := exists_bijective_opMap_keep C 0 e he hpe
  obtain ⟨γ, hγ, h₁⟩ := exists_bijective_opMap_keep C 1 f hf hpf
  have : ∀ k : Fin 2, Quasicategory (C k).carrier := fun _ => inferInstance
  have : Quasicategory (piSSet fun k : Fin 2 => (C k).carrier) :=
    (CatFamily.productObj (PresentableFamily.toCatFamily
      (⟨2, C⟩ : PresentableFamily.{w, u}))).toQCat.property
  simp only [h₀, h₁]
  refine (hβ.prodMap hγ).comp (f := fun a =>
    (Cls.map (piSSetProj (X := fun k : Fin 2 => (C k).carrier) 0) a,
      Cls.map (piSSetProj (X := fun k : Fin 2 => (C k).carrier) 1) a))
    ⟨fun a b hab => (bijective_cls_proj (X := fun k : Fin 2 => (C k).carrier)).1
      (funext fun k => ?_),
    fun c => ?_⟩
  · fin_cases k
    exacts [(Prod.mk.inj hab).1, (Prod.mk.inj hab).2]
  · obtain ⟨a, ha⟩ := (bijective_cls_proj (X := fun k : Fin 2 => (C k).carrier)).2
      (Fin.cons c.1 (Fin.cons c.2 finZeroElim))
    exact ⟨a, Prod.ext (congrFun ha 0) (congrFun ha 1)⟩

/-- A family of no members has one class. -/
theorem nonempty_unique_opCls {x : PrLTensor.{w, u} _⦋0⦌}
    (hx : PrLTensor.proj.{w, u}.app _ x = NFin.pt 0) : Nonempty (Unique (OpCls x)) := by
  obtain ⟨⟨n, C⟩, rfl⟩ := CoherentNerve.exists_eq_vertexOf
    (C := PresentableFamily.subcategory.{w, u}.Obj) x
  obtain rfl : n = 0 := card_eq_of_proj hx
  have : ∀ k : Fin 0, Quasicategory (C k).carrier := fun _ => inferInstance
  have : Quasicategory (piSSet fun k : Fin 0 => (C k).carrier) :=
    (CatFamily.productObj (PresentableFamily.toCatFamily
      (⟨0, C⟩ : PresentableFamily.{w, u}))).toQCat.property
  exact ⟨(Equiv.ofBijective _
    (bijective_cls_proj (X := fun k : Fin 0 => (C k).carrier))).unique⟩

end FurtherTheory
