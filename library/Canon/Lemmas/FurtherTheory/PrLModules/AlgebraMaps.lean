import Canon.InfinityCat.AlgebraObjects
import Canon.Lemmas.FurtherTheory.PrLModules.Action
import Canon.Lemmas.InfinityCat.CoCartesianHomotopy

/-!
# Maps of algebras among presentable infinity-categories on classes of objects

A map of algebras is a transformation over pointed finite sets, and its functor is the component
at one point.  So on classes of objects it keeps the unit and the product.

## Main definitions and results

* `FurtherTheory.algebraCylinder h`, `FurtherTheory.evalEdge h`
* `FurtherTheory.map_algebraFunctor_act`, `FurtherTheory.map_algebraFunctor_unitCls`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.PrLTensor

noncomputable section

namespace FurtherTheory

variable {A A' : (InfinityCat.operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌}

/-- The transformation that a map of algebras is. -/
def algebraCylinder (h : Edge A A') :
    NFin.{u + 1} ⊗ (Δ[1] : SSet.{u + 1}) ⟶ PrLTensor.{w, u} :=
  MonoidalClosed.uncurry (SSet.yonedaEquiv.symm h.edge.1)

/-- Its ends are the two algebras. -/
theorem endMap_algebraCylinder (h : Edge A A') :
    endMap (algebraCylinder h) 0 = algebraSection proj.{w, u} A ∧
      endMap (algebraCylinder h) 1 = algebraSection proj.{w, u} A' := by
  have key : ∀ (i j : Fin 2), i ≠ j →
      homVertexEquiv NFin.{u + 1} PrLTensor.{w, u} (endMap (algebraCylinder h) j) =
        ((ihom NFin.{u + 1}).obj PrLTensor.{w, u}).δ i h.edge.1 := fun i j hij => by
    refine (homVertexEquiv_eq_yonedaEquiv _).trans ?_
    refine Eq.trans ?_ ((δ_yonedaEquiv_curry i (algebraCylinder h)).symm.trans
      (congrArg (((ihom NFin.{u + 1}).obj PrLTensor.{w, u}).δ i)
        ((congrArg SSet.yonedaEquiv (MonoidalClosed.curry_uncurry _)).trans
          (SSet.yonedaEquiv.apply_symm_apply h.edge.1))))
    refine congrArg (fun t => SSet.yonedaEquiv (MonoidalClosed.curry t)) ?_
    rw [whiskerLeft_δ_eq_fst_ι i j hij, Category.assoc]
    rfl
  obtain ⟨s, rfl, rfl⟩ := h
  refine ⟨(homVertexEquiv _ _).injective ?_, (homVertexEquiv _ _).injective ?_⟩
  · exact (key 1 0 (by decide)).trans (Equiv.apply_symm_apply _ _).symm
  · exact (key 0 1 (by decide)).trans (Equiv.apply_symm_apply _ _).symm

/-- Its component at one point is the edge of categories under the map. -/
theorem componentEdge_algebraCylinder (h : Edge A A') :
    (componentEdge (algebraCylinder h) (NFin.pt.{u + 1} 1)).edge =
      ((evalVertex PrLTensor.{w, u} (NFin.pt.{u + 1} 1)).app (op ⦋1⦌) h.edge.1) := by
  have e : SSet.yonedaEquiv.symm h.edge.1 ≫ evalVertex PrLTensor.{w, u} (NFin.pt.{u + 1} 1) =
      lift (SSet.const (NFin.pt.{u + 1} 1)) (𝟙 _) ≫ algebraCylinder h := by
    rw [evalVertex, comp_lift_assoc, comp_const, Category.comp_id, algebraCylinder,
      MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp]
  have e' := congrArg SSet.yonedaEquiv e
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at e'
  refine Eq.trans ?_ e'.symm
  refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ (algebraCylinder h)).symm
  exact congrArg ((algebraCylinder h).app (op ⦋1⦌)) (Prod.ext
    (congrArg (fun g => NFin.{u + 1}.map (Quiver.Hom.op g) (NFin.pt.{u + 1} 1))
      (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _)) CatTransfer.intervalEdge_zero_one)

/-- The edge of categories under a map of algebras. -/
def evalEdge (h : Edge A A') :
    Edge ((evalVertex PrLTensor.{w, u} (NFin.pt.{u + 1} 1)).app _ A.1)
      ((evalVertex PrLTensor.{w, u} (NFin.pt.{u + 1} 1)).app _ A'.1) :=
  h.map ((InfinityCat.operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u}).ι ≫
    evalVertex PrLTensor.{w, u} (NFin.pt.{u + 1} 1))

variable (A) in
/-- The object of an algebra at one point is that of the algebra as a module over itself. -/
theorem evalVertex_eq_moduleForget :
    (evalVertex PrLTensor.{w, u} (NFin.pt.{u + 1} 1)).app (op ⦋0⦌) A.1 =
      ((moduleForget proj.{w, u} A).app _ (regularModule proj.{w, u} A)).1 :=
  ((congrArg _ (Equiv.apply_symm_apply _ A.1).symm).trans (evalVertex_homVertexEquiv _ _)).trans
    ((congrArg ((algebraSection proj.{w, u} A).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)).trans
      (markedMap_app_base (regularModule proj.{w, u} A)))

/-- The functor of a map of algebras on classes is the map of its edge of categories. -/
theorem map_algebraFunctor (h : Edge A A') (a : AlgCls A) :
    HEq (Cls.map (algebraFunctor h) a)
      (opMap (evalEdge h) ((opCast (evalVertex_eq_moduleForget A)).symm a)) := by
  have hA : forgetAlgebra.app (op ⦋0⦌) A =
      (forgetModule A).app (op ⦋0⦌) (regularModule proj.{w, u} A) :=
    congrArg (opValue.app (op ⦋0⦌)) (evalVertex_eq_moduleForget A)
  have hA' : forgetAlgebra.app (op ⦋0⦌) A' =
      (forgetModule A').app (op ⦋0⦌) (regularModule proj.{w, u} A') :=
    congrArg (opValue.app (op ⦋0⦌)) (evalVertex_eq_moduleForget A')
  rw [algebraFunctor, Cls.map_comp, Cls.map_comp]
  refine (heq_of_eq (map_eqToHom hA' _)).trans ((cast_heq _ _).trans (heq_of_eq ?_))
  refine congrArg (Cls.map (CatInfty.functor (h.map forgetAlgebra)).hom) ?_
  exact (map_eqToHom hA.symm a).trans (eq_of_heq ((cast_heq _ _).trans (cast_heq _ _).symm))

/-- The transformation of a map of algebras on the marked pointed sets. -/
def markedCylinder (h : Edge A A') :
    nerve MarkedPointed.{u + 1} ⊗ (Δ[1] : SSet.{u + 1}) ⟶ PrLTensor.{w, u} :=
  (MarkedPointed.target ▷ (Δ[1] : SSet.{u + 1})) ≫ algebraCylinder h

/-- Its ends are the regular modules. -/
theorem endMap_markedCylinder (h : Edge A A') :
    endMap (markedCylinder h) 0 = markedMap (regularModule proj.{w, u} A) ∧
      endMap (markedCylinder h) 1 = markedMap (regularModule proj.{w, u} A') := by
  obtain ⟨h₀, h₁⟩ := endMap_algebraCylinder h
  exact ⟨(show endMap (markedCylinder h) 0 = MarkedPointed.target ≫
      endMap (algebraCylinder h) 0 from rfl).trans (congrArg (MarkedPointed.target ≫ ·) h₀),
    (show endMap (markedCylinder h) 1 = MarkedPointed.target ≫
      endMap (algebraCylinder h) 1 from rfl).trans (congrArg (MarkedPointed.target ≫ ·) h₁)⟩

/-- At a set of one point its map is the functor of the map of algebras. -/
theorem transMap_markedCylinder (h : Edge A A') {x : MarkedPointed.{u + 1}}
    (hx : MarkedPointed.target.app (op ⦋0⦌) (nerveEquiv.symm x) = NFin.pt 1)
    (p : ((moduleForget proj.{w, u} A).app _ (regularModule proj.{w, u} A)).1 =
      (markedMap (regularModule proj.{w, u} A)).app (op ⦋0⦌) (nerveEquiv.symm x))
    (p' : ((moduleForget proj.{w, u} A').app _ (regularModule proj.{w, u} A')).1 =
      (markedMap (regularModule proj.{w, u} A')).app (op ⦋0⦌) (nerveEquiv.symm x))
    (a : AlgCls A) :
    transMap (markedCylinder h) (endMap_markedCylinder h).1 (endMap_markedCylinder h).2
        (nerveEquiv.symm x) (opCast p a) = opCast p' (Cls.map (algebraFunctor h) a) := by
  have hf : (componentEdge (markedCylinder h) (nerveEquiv.symm x)).edge = (evalEdge h).edge := by
    refine Eq.trans ?_ (componentEdge_algebraCylinder h)
    exact congrArg (fun v => (algebraCylinder h).app (op ⦋1⦌)
        (v, CatTransfer.intervalEdge 0 1 zero_le_one))
      ((σ_naturality_apply MarkedPointed.target 0 (nerveEquiv.symm x)).trans
        (congrArg (NFin.{u + 1}.σ 0) hx))
  have e : opCast p a = opCast ((evalVertex_eq_moduleForget A).trans p)
      ((opCast (evalVertex_eq_moduleForget A)).symm a) :=
    eq_of_heq ((opCast_heq _ _).trans ((cast_heq _ _).symm.trans (opCast_heq _ _).symm))
  rw [e, transMap_eq_opMap (markedCylinder h) _ _ (evalEdge h) hf _
    ((evalVertex_eq_moduleForget A').trans p')]
  exact eq_of_heq ((opCast_heq _ _).trans
    ((map_algebraFunctor h a).symm.trans (opCast_heq _ _).symm))

/-- **A map of algebras keeps the unit.** -/
theorem map_algebraFunctor_unitCls (h : Edge A A') :
    Cls.map (algebraFunctor h) (unitCls A) = unitCls A' := by
  let r := regularModule proj.{w, u} A
  let r' := regularModule proj.{w, u} A'
  refine (toFree r').injective ?_
  refine (transMap_markedCylinder h (x := freePoint) (ComposableArrows.ext₀ rfl)
    ((regular_app_freePoint A).trans (markedMap_eq_of_null r fun _ => rfl))
    ((regular_app_freePoint A').trans (markedMap_eq_of_null r' fun _ => rfl)) _).symm.trans ?_
  change transMap _ _ _ _ (toFree r (unitCls A)) = _
  rw [unitCls, unitCls, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine (transMap_naturality (markedCylinder h) _ _ (nerve.edgeMk emptyPoint) _).trans ?_
  have hs : Subsingleton (objCls (markedMap r') noPoint.{u + 1}) :=
    (nonempty_unique_opCls (((congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm noPoint))
      (markedMap_proj r')).trans (ComposableArrows.ext₀ rfl)))).some.instSubsingleton
  exact congrArg _ (Subsingleton.elim (α := objCls (markedMap r') noPoint.{u + 1}) _ _)

/-- **A map of algebras keeps the product.** -/
theorem map_algebraFunctor_act (h : Edge A A') (a b : AlgCls A) :
    Cls.map (algebraFunctor h) (act (regularModule proj.{w, u} A) a b) =
      act (regularModule proj.{w, u} A') (Cls.map (algebraFunctor h) a)
        (Cls.map (algebraFunctor h) b) := by
  let r := regularModule proj.{w, u} A
  let r' := regularModule proj.{w, u} A'
  let T : ∀ y : MarkedPointed.{u + 1}, objCls (markedMap r) y → objCls (markedMap r') y :=
    fun y => transMap (markedCylinder h) (endMap_markedCylinder h).1 (endMap_markedCylinder h).2
      (nerveEquiv.symm y)
  have hnat : ∀ {y z : MarkedPointed.{u + 1}} (g : y ⟶ z) (t : objCls (markedMap r) y),
      T z (arrowMap (markedMap r) g t) = arrowMap (markedMap r') g (T y t) := fun g t =>
    transMap_naturality (markedCylinder h) _ _ (nerve.edgeMk g) t
  have hm : ∀ c, T markedPoint (toMarked r c) = toMarked r' (Cls.map (algebraFunctor h) c) :=
    fun c => transMap_markedCylinder h (x := markedPoint) (ComposableArrows.ext₀ rfl)
      (markedMap_app_base r).symm (markedMap_app_base r').symm c
  have hfree : ∀ c, T freePoint (toFree r c) = toFree r' (Cls.map (algebraFunctor h) c) :=
    fun c => transMap_markedCylinder h (x := freePoint) (ComposableArrows.ext₀ rfl)
      ((regular_app_freePoint A).trans (markedMap_eq_of_null r fun _ => rfl))
      ((regular_app_freePoint A').trans (markedMap_eq_of_null r' fun _ => rfl)) c
  have hpair : T markedPair (pairCls r a b) =
      pairCls r' (Cls.map (algebraFunctor h) a) (Cls.map (algebraFunctor h) b) := by
    refine (bijective_pairMap r').1 (Prod.ext ?_ ?_)
    · exact (hnat keepMarked _).symm.trans ((congrArg (T markedPoint)
        (keepMarked_pairCls r a b)).trans ((hm b).trans (keepMarked_pairCls r' _ _).symm))
    · exact (hnat keepFree _).symm.trans ((congrArg (T freePoint)
        (keepFree_pairCls r a b)).trans ((hfree a).trans (keepFree_pairCls r' _ _).symm))
  refine (toMarked r').injective ((hm _).symm.trans ?_)
  rw [toMarked_act, hnat, hpair, toMarked_act]

end FurtherTheory
