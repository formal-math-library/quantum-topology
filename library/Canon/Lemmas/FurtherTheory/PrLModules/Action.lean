import Canon.Lemmas.FurtherTheory.PrLModules.Families
import Canon.Lemmas.FurtherTheory.PrLModules.Members

/-!
# The action of an algebra on the classes of objects of a module

An algebra among presentable infinity-categories acts on the objects up to equivalence of each of
its modules, functors of modules commute with the action, and on the algebra the action is a
commutative unital product.  So an endomorphism of a module that is equivalent to the algebra is
the product with the image of the unit, whatever the equivalence.

## Main definitions and results

* `FurtherTheory.act`, `FurtherTheory.unitCls`, `FurtherTheory.act_moduleFunctor`
* `FurtherTheory.act_unitCls`, `FurtherTheory.act_comm`
* `FurtherTheory.apply_eq_act_unitCls`, `FurtherTheory.eq_of_invertible_edges`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.PrLTensor

noncomputable section

namespace FurtherTheory

/-! ### Arrows and transformations -/

section Arrows

variable {J : Type (u + 1)} [Category.{0} J] (F : nerve J ⟶ PrLTensor.{w, u})

/-- The classes at an object. -/
abbrev objCls (x : J) : Type u := OpCls (F.app (op ⦋0⦌) (nerveEquiv.symm x))

/-- The map of classes of an arrow. -/
abbrev arrowMap {x y : J} (g : x ⟶ y) : objCls F x → objCls F y :=
  opMap ((nerve.edgeMk g).map F)

/-- Composites. -/
theorem arrowMap_comp {x y z : J} (g : x ⟶ y) (g' : y ⟶ z) (a : objCls F x) :
    arrowMap F (g ≫ g') a = arrowMap F g' (arrowMap F g a) :=
  opMap_comp (((nerve.nonempty_compStruct_iff g g' (g ≫ g')).2 rfl).some.map F) a

/-- Identities. -/
theorem arrowMap_id (x : J) (a : objCls F x) : arrowMap F (𝟙 x) a = a :=
  opMap_id ((nerve.edgeMk (𝟙 x)).map F) ((congrArg (fun e => F.app (op ⦋1⦌) e)
    (congrArg Edge.edge (nerve.edgeMk_id x))).trans (σ_naturality_apply F 0 _)) a

end Arrows

section Transformations

variable {K : SSet.{u + 1}} (Φ : K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ PrLTensor.{w, u})
  {G H : K ⟶ PrLTensor.{w, u}} (hG : endMap Φ 0 = G) (hH : endMap Φ 1 = H)

/-- The map of classes of a transformation between the given ends. -/
def transMap (x : K _⦋0⦌) : OpCls (G.app _ x) → OpCls (H.app _ x) := fun a =>
  opCast (congrArg (fun φ => φ.app (op ⦋0⦌) x) hH) (opMap (componentEdge Φ x)
    (opCast (congrArg (fun φ => φ.app (op ⦋0⦌) x) hG).symm a))

/-- It commutes with the values at edges. -/
theorem transMap_naturality {x y : K _⦋0⦌} (e : Edge x y) (a : OpCls (G.app _ x)) :
    transMap Φ hG hH y (opMap (e.map G) a) = opMap (e.map H) (transMap Φ hG hH x a) := by
  subst hG hH
  exact opMap_naturality Φ e a

/-- It is the map of any edge with the simplex of the component. -/
theorem transMap_eq_opMap {x : K _⦋0⦌} {a b : PrLTensor.{w, u} _⦋0⦌} (f : Edge a b)
    (hf : (componentEdge Φ x).edge = f.edge) (ha : a = G.app _ x) (hb : b = H.app _ x)
    (z : OpCls a) : transMap Φ hG hH x (opCast ha z) = opCast hb (opMap f z) := by
  subst hG hH ha hb
  exact congrArg (fun e => opMap e z) (Edge.ext hf)

end Transformations

/-- An equality of vertices does not move the classes. -/
theorem opCast_heq {x y : PrLTensor.{w, u} _⦋0⦌} (h : x = y) (a : OpCls x) :
    HEq (opCast h a) a :=
  cast_heq _ _

/-- Successive equalities of vertices. -/
theorem opCast_opCast {x y z : PrLTensor.{w, u} _⦋0⦌} (h : x = y) (h' : y = z) (a : OpCls x) :
    opCast h' (opCast h a) = opCast (h.trans h') a := by
  subst h h'
  rfl

/-! ### The marked sets in use -/

/-- Two points, the first marked. -/
abbrev markedPair : MarkedPointed.{u} :=
  Under.mk (show FinPtd.of.{u} 1 ⟶ FinPtd.of 2 from fun _ => some 0)

/-- One point, marked. -/
abbrev markedPoint : MarkedPointed.{u} := Under.mk (𝟙 (FinPtd.of.{u} 1))

/-- One point, with the base point marked. -/
abbrev freePoint : MarkedPointed.{u} :=
  Under.mk (show FinPtd.of.{u} 1 ⟶ FinPtd.of 1 from fun _ => none)

/-- No point. -/
abbrev noPoint : MarkedPointed.{u} :=
  Under.mk (show FinPtd.of.{u} 1 ⟶ FinPtd.of 0 from fun _ => none)

/-- The two points to the marked one, the other forgotten. -/
def keepMarked : markedPair.{u} ⟶ markedPoint :=
  Under.homMk (show FinPtd.of.{u} 2 ⟶ FinPtd.of 1 from keepIndex 0) (by
    funext (i : Fin 1)
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl)

/-- The two points to the free one, the marked one forgotten. -/
def keepFree : markedPair.{u} ⟶ freePoint :=
  Under.homMk (show FinPtd.of.{u} 2 ⟶ FinPtd.of 1 from keepIndex 1) (by
    funext (i : Fin 1)
    rfl)

/-- The two points to one. -/
def multiply : markedPair.{u} ⟶ markedPoint :=
  Under.homMk (show FinPtd.of.{u} 2 ⟶ FinPtd.of 1 from fun _ => some 0) (by
    funext (i : Fin 1)
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl)

/-- A second point, missed by the map. -/
def insertFree : markedPoint.{u} ⟶ markedPair :=
  Under.homMk (show FinPtd.of.{u} 1 ⟶ FinPtd.of 2 from fun _ => some 0) (by
    funext (i : Fin 1)
    rfl)

/-- The marked point forgotten. -/
def forgetPoint : markedPoint.{u} ⟶ noPoint :=
  Under.homMk (show FinPtd.of.{u} 1 ⟶ FinPtd.of 0 from fun _ => none) (by
    funext (i : Fin 1)
    rfl)

/-- No point into the free point. -/
def emptyPoint : noPoint.{u} ⟶ freePoint :=
  Under.homMk (show FinPtd.of.{u} 0 ⟶ FinPtd.of 1 from fun i => i.elim0) (by
    funext (i : Fin 1)
    rfl)

/-- Inserting and keeping the marked point. -/
theorem insertFree_keepMarked : insertFree.{u} ≫ keepMarked = 𝟙 _ := by
  apply Under.UnderMorphism.ext
  funext (i : Fin 1)
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rfl

/-- Inserting and multiplying. -/
theorem insertFree_multiply : insertFree.{u} ≫ multiply = 𝟙 _ := by
  apply Under.UnderMorphism.ext
  funext (i : Fin 1)
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rfl

/-- Inserting and keeping the free point factors through no point. -/
theorem insertFree_keepFree : insertFree.{u} ≫ keepFree = forgetPoint ≫ emptyPoint := by
  apply Under.UnderMorphism.ext
  funext (i : Fin 1)
  rfl

/-! ### The action -/

variable {A : (InfinityCat.operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌}

/-- The objects of a module up to equivalence. -/
abbrev ModCls (m : (Modules A) _⦋0⦌) : Type u := Cls (moduleCategory A m)

variable (A) in
/-- The objects of the algebra up to equivalence. -/
abbrev AlgCls : Type u := ModCls (regularModule proj.{w, u} A)

/-- A vertex marked at the base point. -/
theorem mem_null_of_isNull {x : MarkedPointed.{u}} (h : FinPtd.IsNull x.hom) :
    nerveEquiv.symm x ∈ MarkedPointed.null.obj (op ⦋0⦌) :=
  fun _ => h

/-- An arrow between sets marked at the base point. -/
theorem mem_null_edgeMk {x y : MarkedPointed.{u}} (g : x ⟶ y) (hx : FinPtd.IsNull x.hom)
    (hy : FinPtd.IsNull y.hom) : (nerve.edgeMk g).edge ∈ MarkedPointed.null.obj (op ⦋1⦌) := by
  intro i
  fin_cases i
  exacts [hx, hy]

/-- The value of the family at a set marked at the base point is that of the algebra. -/
theorem markedMap_eq_of_null (m : (Modules A) _⦋0⦌) {x : MarkedPointed.{u + 1}}
    (h : FinPtd.IsNull x.hom) :
    (markedMap (regularModule proj.{w, u} A)).app (op ⦋0⦌) (nerveEquiv.symm x) =
      (markedMap m).app (op ⦋0⦌) (nerveEquiv.symm x) :=
  (markedMap_app_null m (mem_null_of_isNull h)).symm

/-- A module read at the marked point. -/
def toMarked (m : (Modules A) _⦋0⦌) : ModCls m ≃ objCls (markedMap m) markedPoint :=
  opCast (markedMap_app_base m).symm

variable (A) in
/-- The category of the algebra is its value at one point. -/
theorem regular_app_freePoint :
    ((moduleForget proj.{w, u} A).app _ (regularModule proj.{w, u} A)).1 =
      (markedMap (regularModule proj.{w, u} A)).app (op ⦋0⦌) (nerveEquiv.symm freePoint) :=
  (markedMap_app_base (regularModule proj.{w, u} A)).symm.trans
    (congrArg ((algebraSection proj.{w, u} A).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))

/-- The algebra read at the free point of a module. -/
def toFree (m : (Modules A) _⦋0⦌) : AlgCls A ≃ objCls (markedMap m) freePoint :=
  opCast ((regular_app_freePoint A).trans (markedMap_eq_of_null m fun _ => rfl))

/-- An edge over an arrow of marked sets lies over the map of the points. -/
theorem proj_markedMap_edgeMk (m : (Modules A) _⦋0⦌) {x y : MarkedPointed.{u + 1}} (g : x ⟶ y) :
    proj.{w, u}.app _ ((nerve.edgeMk g).map (markedMap m)).edge =
      ComposableArrows.mk₁ g.right := by
  refine (congrArg (fun φ => φ.app (op ⦋1⦌) (nerve.edgeMk g).edge) (markedMap_proj m)).trans ?_
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The pairs of classes at two points. -/
theorem bijective_pairMap (m : (Modules A) _⦋0⦌) :
    Function.Bijective fun t : objCls (markedMap m) markedPair =>
      (arrowMap (markedMap m) keepMarked t, arrowMap (markedMap m) keepFree t) := by
  have hinert : ∀ {y : MarkedPointed.{u + 1}} (g : markedPair ⟶ y),
      FinPtd.IsInert g.right → IsCoCartesianEdge proj.{w, u}
        ((nerve.edgeMk g).map (markedMap m)).edge := fun g hg =>
    isInertPreserving_markedMap m _ hg
  have hkeep : ∀ i : Fin 2, FinPtd.IsInert
      (show FinPtd.of.{u + 1} 2 ⟶ FinPtd.of 1 from keepIndex i) := fun i (j : Fin 1) =>
    ⟨i, show keepIndex i i = some j by simp [keepIndex, Subsingleton.elim j 0],
      fun _ h => eq_of_keepIndex h⟩
  refine bijective_opMap_pair _ _ (hinert keepMarked (hkeep 0)) (hinert keepFree (hkeep 1)) ?_
    (proj_markedMap_edgeMk m keepMarked) (proj_markedMap_edgeMk m keepFree)
  exact (congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm markedPair))
    (markedMap_proj m)).trans (ComposableArrows.ext₀ rfl)

/-- The pair of an object of a module and one of the algebra. -/
def pairCls (m : (Modules A) _⦋0⦌) (a : AlgCls A) (x : ModCls m) :
    objCls (markedMap m) markedPair :=
  (Equiv.ofBijective _ (bijective_pairMap m)).symm (toMarked m x, toFree m a)

/-- Its member in the module. -/
theorem keepMarked_pairCls (m : (Modules A) _⦋0⦌) (a : AlgCls A) (x : ModCls m) :
    arrowMap (markedMap m) keepMarked (pairCls m a x) = toMarked m x :=
  congrArg Prod.fst ((Equiv.ofBijective _ (bijective_pairMap m)).apply_symm_apply
    (toMarked m x, toFree m a))

/-- Its member in the algebra. -/
theorem keepFree_pairCls (m : (Modules A) _⦋0⦌) (a : AlgCls A) (x : ModCls m) :
    arrowMap (markedMap m) keepFree (pairCls m a x) = toFree m a :=
  congrArg Prod.snd ((Equiv.ofBijective _ (bijective_pairMap m)).apply_symm_apply
    (toMarked m x, toFree m a))

/-- The action of the algebra on a module. -/
def act (m : (Modules A) _⦋0⦌) (a : AlgCls A) (x : ModCls m) : ModCls m :=
  (toMarked m).symm (arrowMap (markedMap m) multiply (pairCls m a x))

/-- The action at the marked point. -/
theorem toMarked_act (m : (Modules A) _⦋0⦌) (a : AlgCls A) (x : ModCls m) :
    toMarked m (act m a x) = arrowMap (markedMap m) multiply (pairCls m a x) :=
  (toMarked m).apply_symm_apply _

/-- **Functors of modules commute with the action.** -/
theorem act_moduleFunctor {m m' : (Modules A) _⦋0⦌} (e : Edge m m') (a : AlgCls A)
    (x : ModCls m) :
    Cls.map (moduleFunctor e) (act m a x) = act m' a (Cls.map (moduleFunctor e) x) := by
  obtain ⟨hG, hH⟩ := endMap_moduleMap e
  let T : ∀ y : MarkedPointed.{u + 1}, objCls (markedMap m) y → objCls (markedMap m') y :=
    fun y => transMap (moduleMap e.edge) hG hH (nerveEquiv.symm y)
  have hnat : ∀ {y z : MarkedPointed.{u + 1}} (g : y ⟶ z) (t : objCls (markedMap m) y),
      T z (arrowMap (markedMap m) g t) = arrowMap (markedMap m') g (T y t) := fun g t =>
    transMap_naturality (moduleMap e.edge) hG hH (nerve.edgeMk g) t
  have hbase : ∀ v : ModCls m,
      T markedPoint (toMarked m v) = toMarked m' (Cls.map (moduleFunctor e) v) := fun v =>
    transMap_eq_opMap (moduleMap e.edge) hG hH
      (e.map (moduleForget proj.{w, u} A ≫ (underlying proj.{w, u}).ι))
      (componentEdge_base e) (markedMap_app_base m).symm (markedMap_app_base m').symm v
  have hfree : T freePoint (toFree m a) = toFree m' a := by
    have h : FinPtd.IsNull (freePoint.{u + 1}).hom := fun _ => rfl
    let c := componentEdge (moduleMap e.edge) (nerveEquiv.symm freePoint)
    have hc := componentEdge_null e (mem_null_of_isNull h)
    have hc₀ : (markedMap m).app (op ⦋0⦌) (nerveEquiv.symm freePoint) =
        (markedMap m').app (op ⦋0⦌) (nerveEquiv.symm freePoint) :=
      (markedMap_eq_of_null m h).symm.trans (markedMap_eq_of_null m' h)
    let f : Edge ((markedMap m).app (op ⦋0⦌) (nerveEquiv.symm freePoint))
        ((markedMap m').app (op ⦋0⦌) (nerveEquiv.symm freePoint)) :=
      Edge.mk c.edge
        (c.src_eq.trans (congrArg (fun φ : nerve MarkedPointed.{u + 1} ⟶ PrLTensor.{w, u} =>
          φ.app (op ⦋0⦌) (nerveEquiv.symm freePoint)) hG))
        (c.tgt_eq.trans (congrArg (fun φ : nerve MarkedPointed.{u + 1} ⟶ PrLTensor.{w, u} =>
          φ.app (op ⦋0⦌) (nerveEquiv.symm freePoint)) hH))
    refine (transMap_eq_opMap (moduleMap e.edge) hG hH f rfl rfl rfl _).trans ?_
    refine (opMap_eq_cast f hc₀ (hc.trans (congrArg (PrLTensor.{w, u}.σ 0)
      (markedMap_app_null m (mem_null_of_isNull h)).symm)) _).trans ?_
    exact opCast_opCast ((regular_app_freePoint A).trans (markedMap_eq_of_null m h)) hc₀ a
  have hpair : T markedPair (pairCls m a x) = pairCls m' a (Cls.map (moduleFunctor e) x) := by
    refine (bijective_pairMap m').1 (Prod.ext ?_ ?_)
    · exact (hnat keepMarked _).symm.trans ((congrArg (T markedPoint)
        (keepMarked_pairCls m a x)).trans ((hbase x).trans (keepMarked_pairCls m' a _).symm))
    · exact (hnat keepFree _).symm.trans ((congrArg (T freePoint)
        (keepFree_pairCls m a x)).trans (hfree.trans (keepFree_pairCls m' a _).symm))
  refine (toMarked m').injective ((hbase _).symm.trans ?_)
  rw [toMarked_act, hnat, hpair, toMarked_act]

variable (A) in
/-- The unit of the algebra. -/
def unitCls : AlgCls A :=
  (toFree (regularModule proj.{w, u} A)).symm
    (arrowMap (markedMap (regularModule proj.{w, u} A)) emptyPoint
      (nonempty_unique_opCls (x := (markedMap (regularModule proj.{w, u} A)).app (op ⦋0⦌)
        (nerveEquiv.symm noPoint))
        ((congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm noPoint))
          (markedMap_proj _)).trans (ComposableArrows.ext₀ rfl))).some.default)

/-- **The unit acts as the identity.** -/
theorem act_unitCls (m : (Modules A) _⦋0⦌) (x : ModCls m) : act m (unitCls A) x = x := by
  let t := arrowMap (markedMap m) insertFree (toMarked m x)
  have hnull : FinPtd.IsNull (noPoint.{u + 1}).hom := fun _ => rfl
  have hfree : FinPtd.IsNull (freePoint.{u + 1}).hom := fun _ => rfl
  have h0 : arrowMap (markedMap m) keepMarked t = toMarked m x := by
    rw [← arrowMap_comp, insertFree_keepMarked, arrowMap_id]
  have h1 : arrowMap (markedMap m) keepFree t = toFree m (unitCls A) := by
    rw [← arrowMap_comp, insertFree_keepFree, arrowMap_comp]
    have hs : Subsingleton (objCls (markedMap m) noPoint.{u + 1}) :=
      (nonempty_unique_opCls (((congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm noPoint))
        (markedMap_proj m)).trans (ComposableArrows.ext₀ rfl)))).some.instSubsingleton
    rw [Subsingleton.elim (arrowMap (markedMap m) forgetPoint (toMarked m x))
      (opCast (markedMap_eq_of_null m hnull) (nonempty_unique_opCls
        (x := (markedMap (regularModule proj.{w, u} A)).app (op ⦋0⦌) (nerveEquiv.symm noPoint))
        ((congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm noPoint))
          (markedMap_proj _)).trans (ComposableArrows.ext₀ rfl))).some.default)]
    refine (opMap_cast ((nerve.edgeMk emptyPoint).map (markedMap (regularModule proj.{w, u} A)))
      ((nerve.edgeMk emptyPoint).map (markedMap m))
      (markedMap_app_null m (mem_null_edgeMk emptyPoint hnull hfree)).symm
      (markedMap_eq_of_null m hnull) (markedMap_eq_of_null m hfree) _).trans ?_
    refine Eq.trans (congrArg (opCast (markedMap_eq_of_null m hfree))
      ((toFree (regularModule proj.{w, u} A)).apply_symm_apply _).symm) ?_
    exact opCast_opCast ((regular_app_freePoint A).trans (markedMap_eq_of_null _ hfree))
      (markedMap_eq_of_null m hfree) _
  have ht : pairCls m (unitCls A) x = t :=
    (bijective_pairMap m).1 (Prod.ext ((keepMarked_pairCls _ _ _).trans h0.symm)
      ((keepFree_pairCls _ _ _).trans h1.symm))
  refine (toMarked m).injective ?_
  rw [toMarked_act, ht, ← arrowMap_comp, insertFree_multiply, arrowMap_id]

/-! ### The product of the algebra is commutative -/

/-- An arrow of the regular module is the arrow of the algebra. -/
theorem arrowMap_regular {x y : MarkedPointed.{u + 1}} (g : x ⟶ y)
    (hx : (markedMap (regularModule proj.{w, u} A)).app (op ⦋0⦌) (nerveEquiv.symm x) =
      (algebraSection proj.{w, u} A).app (op ⦋0⦌) (nerveEquiv.symm x.right))
    (hy : (markedMap (regularModule proj.{w, u} A)).app (op ⦋0⦌) (nerveEquiv.symm y) =
      (algebraSection proj.{w, u} A).app (op ⦋0⦌) (nerveEquiv.symm y.right))
    (t : objCls (markedMap (regularModule proj.{w, u} A)) x) :
    arrowMap (J := FinPtd.{u + 1}) (algebraSection proj.{w, u} A) g.right (opCast hx t) =
      opCast hy (arrowMap (markedMap (regularModule proj.{w, u} A)) g t) :=
  opMap_cast ((nerve.edgeMk g).map (markedMap (regularModule proj.{w, u} A)))
    ((nerve.edgeMk (show x.right ⟶ y.right from g.right)).map
      (algebraSection proj.{w, u} A))
    (congrArg ((algebraSection proj.{w, u} A).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm))
    hx hy t

/-- **The product of the algebra is commutative.** -/
theorem act_comm (a b : AlgCls A) :
    act (regularModule proj.{w, u} A) a b = act (regularModule proj.{w, u} A) b a := by
  let S := algebraSection proj.{w, u} A
  let r := regularModule proj.{w, u} A
  have hv : ∀ x : MarkedPointed.{u + 1}, (markedMap r).app (op ⦋0⦌) (nerveEquiv.symm x) =
      S.app (op ⦋0⦌) (nerveEquiv.symm x.right) := fun x =>
    congrArg (S.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  let σ : FinPtd.of.{u + 1} 2 ⟶ FinPtd.of 2 := fun k => some k.rev
  let t := pairCls r a b
  let t' : objCls (markedMap r) markedPair :=
    (opCast (hv markedPair)).symm (arrowMap (J := FinPtd.{u + 1}) S σ (opCast (hv markedPair) t))
  have key : ∀ {y y' : MarkedPointed.{u + 1}} (g : markedPair ⟶ y) (g' : markedPair ⟶ y')
      (hy : y.right = y'.right), σ ≫ g.right = g'.right ≫ eqToHom hy.symm →
      opCast (hv y) (arrowMap (markedMap r) g t') =
        opCast (congrArg (fun z => S.app (op ⦋0⦌) (nerveEquiv.symm z)) hy.symm)
          (opCast (hv y') (arrowMap (markedMap r) g' t)) := by
    intro y y' g g' hy hg
    rw [← arrowMap_regular g (hv markedPair) (hv y), ← arrowMap_regular g' (hv markedPair) (hv y')]
    change arrowMap (J := FinPtd.{u + 1}) S g.right (opCast (hv markedPair)
      ((opCast (hv markedPair)).symm _)) = _
    rw [Equiv.apply_symm_apply]
    refine (arrowMap_comp (J := FinPtd.{u + 1}) S σ g.right _).symm.trans ?_
    generalize hz : opCast (hv markedPair) t = z
    have gen : ∀ {p q : FinPtd.{u + 1}} (h : q = p) (f : FinPtd.of.{u + 1} 2 ⟶ p)
        (f' : FinPtd.of.{u + 1} 2 ⟶ q), f = f' ≫ eqToHom h →
        arrowMap (J := FinPtd.{u + 1}) S f z =
          opCast (congrArg (fun z => S.app (op ⦋0⦌) (nerveEquiv.symm z)) h)
            (arrowMap (J := FinPtd.{u + 1}) S f' z) := by
      rintro p q rfl f f' rfl
      rw [eqToHom_refl, Category.comp_id]
      rfl
    exact gen hy.symm _ _ hg
  have hswap : pairCls r b a = t' := by
    refine (bijective_pairMap r).1 (Prod.ext ?_ ?_)
    · refine (keepMarked_pairCls r b a).trans ((opCast (hv markedPoint)).injective ?_)
      refine Eq.trans ?_ (key keepMarked keepFree rfl (funext fun k => by fin_cases k <;> rfl)).symm
      rw [keepFree_pairCls]
      simp only [toMarked, toFree]
      exact eq_of_heq ((opCast_heq _ _).trans ((opCast_heq _ _).trans
        ((opCast_heq _ _).trans ((opCast_heq _ _).trans (opCast_heq _ _))).symm))
    · refine (keepFree_pairCls r b a).trans ((opCast (hv freePoint)).injective ?_)
      refine Eq.trans ?_ (key keepFree keepMarked rfl (funext fun k => by fin_cases k <;> rfl)).symm
      rw [keepMarked_pairCls]
      simp only [toMarked, toFree]
      exact eq_of_heq ((opCast_heq _ _).trans ((opCast_heq _ _).trans
        ((opCast_heq _ _).trans ((opCast_heq _ _).trans (opCast_heq _ _))).symm))
  refine (toMarked r).injective ((opCast (hv markedPoint)).injective ?_)
  rw [toMarked_act, toMarked_act, hswap,
    key multiply multiply rfl (funext fun k => by fin_cases k <;> rfl)]
  rfl

/-! ### Maps that commute with the action -/

/-- The unit on the other side. -/
theorem act_unitCls_right (a : AlgCls A) :
    act (regularModule proj.{w, u} A) a (unitCls A) = a :=
  (act_comm a _).trans (act_unitCls _ a)

/-- A map of the algebra that commutes with the action is the product with the image of the
unit. -/
theorem apply_eq_act_unitCls {f : AlgCls A → AlgCls A}
    (hf : ∀ a x, f (act (regularModule proj.{w, u} A) a x) =
      act (regularModule proj.{w, u} A) a (f x)) (x : AlgCls A) :
    f x = act (regularModule proj.{w, u} A) x (f (unitCls A)) :=
  (congrArg f (act_unitCls_right x).symm).trans (hf x _)

/-- Two maps of the algebra that commute with the action commute. -/
theorem commute_of_act {f g : AlgCls A → AlgCls A}
    (hf : ∀ a x, f (act (regularModule proj.{w, u} A) a x) =
      act (regularModule proj.{w, u} A) a (f x))
    (hg : ∀ a x, g (act (regularModule proj.{w, u} A) a x) =
      act (regularModule proj.{w, u} A) a (g x)) (x : AlgCls A) : g (f x) = f (g x) := by
  rw [apply_eq_act_unitCls hf x, act_comm, hg, apply_eq_act_unitCls hf (g x), act_comm]

/-- An invertible edge of modules gives a bijection. -/
theorem bijective_moduleFunctor {m m' : (Modules A) _⦋0⦌} {i : Edge m m'}
    (hi : IsInvertibleEdge i) : Function.Bijective (Cls.map (moduleFunctor i)) :=
  bijective_catMap (hi.map (forgetModule A))

/-- **Whether an endomorphism carries `x` to `y` does not depend on the identification with the
algebra.** -/
theorem eq_of_invertible_edges {m : (Modules A) _⦋0⦌}
    {i i' : Edge (regularModule proj.{w, u} A) m} (hi : IsInvertibleEdge i) (e : Edge m m)
    {x y : AlgCls A}
    (h : Cls.map (moduleFunctor e) (Cls.map (moduleFunctor i) x) =
      Cls.map (moduleFunctor i) y) :
    Cls.map (moduleFunctor e) (Cls.map (moduleFunctor i') x) =
      Cls.map (moduleFunctor i') y := by
  let F := Equiv.ofBijective _ (bijective_moduleFunctor hi)
  have hinv : ∀ a z, F.symm (act m a z) = act (regularModule proj.{w, u} A) a (F.symm z) :=
    fun a z => F.symm_apply_eq.2 ((congrArg (act m a) (F.apply_symm_apply z).symm).trans
      (act_moduleFunctor i a (F.symm z)).symm)
  let g : AlgCls A → AlgCls A := fun z =>
    F.symm (Cls.map (moduleFunctor e) (Cls.map (moduleFunctor i) z))
  let j : AlgCls A → AlgCls A := fun z => F.symm (Cls.map (moduleFunctor i') z)
  have hg : ∀ a z, g (act (regularModule proj.{w, u} A) a z) =
      act (regularModule proj.{w, u} A) a (g z) := fun a z => by
    change F.symm _ = _
    rw [act_moduleFunctor i, act_moduleFunctor e, hinv]
  have hj : ∀ a z, j (act (regularModule proj.{w, u} A) a z) =
      act (regularModule proj.{w, u} A) a (j z) := fun a z => by
    change F.symm _ = _
    rw [act_moduleFunctor i', hinv]
  have hFj : ∀ z, Cls.map (moduleFunctor i) (j z) = Cls.map (moduleFunctor i') z := fun z =>
    F.apply_symm_apply _
  have hFg : ∀ z, Cls.map (moduleFunctor i) (g z) =
      Cls.map (moduleFunctor e) (Cls.map (moduleFunctor i) z) := fun z => F.apply_symm_apply _
  have hgx : g x = y := F.symm_apply_eq.2 h
  rw [← hFj x, ← hFg, commute_of_act hj hg, hgx, hFj]

end FurtherTheory
