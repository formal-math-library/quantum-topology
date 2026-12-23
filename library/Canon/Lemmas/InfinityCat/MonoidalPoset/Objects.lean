import Canon.InfinityCat.TensorPairing
import Canon.Lemmas.InfinityCat.CoCartesianEdgeComp
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.InfinityCat.MonoidNerveEdges
import Canon.Lemmas.InfinityCat.OrderedElementsLift
import Canon.Lemmas.InfinityCat.OrderedMonoidModule
import Canon.Lemmas.FurtherNotions.SelfModule.Basic
import Canon.Lemmas.FurtherNotions.SelfModule.Restriction

/-!
# The objects of a monoidal poset as linear functors out of the point

An ordered commutative monoid `G` is a monoidal poset.  Its unit is a symmetric monoidal functor out
of the point, and each `t : G` gives a linear functor from the point to `G`, as a module over
itself.  For `t ≤ t'` the families `(1, …, 1, t)` have natural edges to `(1, …, 1, t')` along every
natural map of marked sets, and these are coCartesian exactly for `t = t'`.

## Main definitions and results

* `InfinityCat.MonoidalPoset.unitMap`, `InfinityCat.MonoidalPoset.isSymMonFunctor_unitMap`
* `InfinityCat.MonoidalPoset.object`, `InfinityCat.MonoidalPoset.objectOver`
* `InfinityCat.MonoidalPoset.edge`, `InfinityCat.MonoidalPoset.isCoCartesianEdge_edge_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat.OrderedMonoidModule

namespace InfinityCat.MonoidalPoset

/-- A map to the edges of ordered elements is determined by its ends and its image in the edges of
the base. -/
theorem arrow_ext {B : Type u} [Category.{0} B] (F : B ⥤ PartOrd.{u}) {Y : SSet.{u}}
    {a b : Y ⟶ (ihom (Δ[1] : SSet.{u})).obj (nerve (OrderedElements F))}
    (h : a ≫ (ihom (Δ[1] : SSet.{u})).map (nerveMap (OrderedElements.π F)) =
      b ≫ (ihom (Δ[1] : SSet.{u})).map (nerveMap (OrderedElements.π F)))
    (h' : ∀ i : Fin 2, a ≫ arrowEnd _ i = b ≫ arrowEnd _ i) : a = b := by
  refine MonoidalClosed.uncurry_injective (OrderedElements.nerve_hom_ext F ?_ fun k => ?_)
  · rw [← MonoidalClosed.uncurry_natural_right, ← MonoidalClosed.uncurry_natural_right, h]
  · obtain ⟨t, y⟩ := k
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    have h := h' i
    rw [← InfinityCat.lift_const_uncurry, ← InfinityCat.lift_const_uncurry] at h
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) y

section TransformationArrow

variable {C C' D D' : Type u} [Category.{0} C] [Category.{0} C'] [Category.{0} D]
  [Category.{0} D']

/-- The edges of a transformation followed by a functor. -/
theorem transformationArrow_map {F F' : C ⥤ D} (α : F ⟶ F') (P : D ⥤ D') :
    transformationArrow α ≫ (ihom (Δ[1] : SSet.{u})).map (nerveMap P) =
      transformationArrow (Functor.whiskerRight α P) :=
  (MonoidalClosed.curry_natural_right _ _).symm.trans (congrArg MonoidalClosed.curry
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (nerveHomotopy_whiskerRight α P))))

/-- The edges of a transformation restricted along a functor. -/
theorem nerveMap_transformationArrow (S : C' ⥤ C) {F F' : C ⥤ D} (α : F ⟶ F') :
    nerveMap S ≫ transformationArrow α = transformationArrow (Functor.whiskerLeft S α) := by
  refine (MonoidalClosed.curry_natural_left _ _).symm.trans (congrArg MonoidalClosed.curry ?_)
  rw [← nerveMap_whiskerRight_nerveHomotopy]
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  exact congrArg (· ≫ nerveHomotopy α) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))

/-- Transformations between equal functors with the same components have the same edges. -/
theorem transformationArrow_congr {F F' H H' : C ⥤ D} {α : F ⟶ F'} {β : H ⟶ H'} (h : F = H)
    (h' : F' = H') (e : ∀ x, HEq (α.app x) (β.app x)) :
    transformationArrow α = transformationArrow β :=
  congrArg (fun f => MonoidalClosed.curry (lift (snd _ _) (fst _ _) ≫ f))
    (nerveHomotopy_congr h h' e)

end TransformationArrow

variable (G : Type u) [CommMonoid G] [PartialOrder G] [MulLeftMono G]

/-- Products of units are units. -/
theorem map_one {m n : FinPtd.{u}} (f : m ⟶ n) :
    (monoidFunctor G).map f (fun _ => (1 : G)) = fun _ => (1 : G) :=
  funext fun j => by
    change ∏ i with f i = some j, (1 : G) = 1
    exact Finset.prod_const_one

/-- The families all of whose entries are the unit. -/
def unitFunctor : FinPtd.{u} ⥤ OrderedElements (monoidFunctor G) :=
  OrderedElements.lift _ (𝟭 _) (fun _ _ => (1 : G)) fun f => (map_one G f).le

/-- The unit of the monoidal poset, as a functor out of the point. -/
noncomputable def unitMap : NFin.{u} ⟶ nerve (OrderedElements (monoidFunctor G)) :=
  nerveMap (unitFunctor G)

/-- The unit is a symmetric monoidal functor. -/
theorem isSymMonFunctor_unitMap : IsSymMonFunctor (𝟙 NFin.{u}) (proj G) (unitMap G) := by
  refine ⟨congrArg nerveMap (Functor.id_comp (𝟭 FinPtd.{u})), fun e _ => ?_⟩
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  refine (congrArg (IsCoCartesianEdge (proj G)) (nerveMap_app_mk₁ (unitFunctor G) f)).mpr
    ((OrderedElements.isCoCartesianEdge_iff _ _).2 (map_one G f))

/-- The family `(1, …, 1, t)`. -/
def entry (t : G) (n : ℕ) : Fin (n + 1) → G :=
  Pi.mulSingle (Fin.last n) t

variable {G}

omit [PartialOrder G] [MulLeftMono G] in
/-- The image of a family `(1, …, 1, t)` along a map that keeps the last point. -/
theorem prod_entry (t : G) {m n : ℕ} (g : Fin (m + 1) → Option (Fin (n + 1)))
    (hg : g (Fin.last m) = some (Fin.last n)) (j : Fin (n + 1)) :
    ∏ i with g i = some j, entry G t m i = entry G t n j := by
  refine (Finset.prod_pi_mulSingle' (Fin.last m) t _).trans ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hg, Option.some.injEq, entry,
    Pi.mulSingle_apply, eq_comm]

/-- Maps of marked sets take `(1, …, 1, t)` to `(1, …, 1, t)`. -/
theorem map_entry (t : G) {x y : MarkedFin.{u} Unit} (f : x ⟶ y) :
    (actionFunctor G).map f (entry G t x.card) = entry G t y.card :=
  funext fun j => prod_entry t (MarkedFin.withMarked.map f)
    (Fin.lastCases_last (motive := fun _ => Option (Fin (y.card + 1)))) j

omit [MulLeftMono G] in
/-- The families are ordered as their marked elements. -/
theorem entry_le_iff {t t' : G} (n : ℕ) : entry G t n ≤ entry G t' n ↔ t ≤ t' := by
  refine ⟨fun h => by simpa [entry] using h (Fin.last n), fun h i => ?_⟩
  by_cases hi : i = Fin.last n
  · subst hi
    simpa [entry] using h
  · simp [entry, hi]

omit [PartialOrder G] [MulLeftMono G] in
/-- The entries before the last are units. -/
theorem entry_castSucc (t : G) {n : ℕ} (j : Fin n) : entry G t n j.castSucc = 1 := by
  simp [entry, (Fin.castSucc_lt_last j).ne]

/-- The element `t`, as a functor that takes a marked set to the family `(1, …, 1, t)`. -/
def objectFunctor (t : G) : MarkedFin.{u} Unit ⥤ OrderedElements (actionFunctor G) :=
  OrderedElements.lift _ (𝟭 _) (fun x => entry G t x.card) fun f => (map_entry t f).le

/-- For `t ≤ t'` the map from the families `(1, …, 1, t)` to the families `(1, …, 1, t')` over a
natural map of marked sets. -/
def push {K : Type u} [Category.{0} K] {R S : K ⥤ MarkedFin.{u} Unit} (α : R ⟶ S) {t t' : G}
    (h : t ≤ t') : R ⋙ objectFunctor t ⟶ S ⋙ objectFunctor t' where
  app x := ⟨α.app x, (map_entry t (α.app x)).le.trans ((entry_le_iff _).2 h)⟩
  naturality _ _ f := Subtype.ext (α.naturality f)

variable (G) in
/-- The family of all elements, the marked one last. -/
def family : OrderedElements (actionFunctor G) ⥤ OrderedElements (monoidFunctor G) :=
  OrderedElements.lift _ (OrderedElements.π _ ⋙ MarkedFin.withMarked) (fun x => x.val)
    fun f => f.2

variable (G) in
/-- Leaving out the marked element. -/
def dropMarked : family G ⟶ OrderedElementsModule.toOrdered (forgetMap G) where
  app x := ⟨MarkedFin.forgetMarked.app x.base, le_rfl⟩
  naturality _ _ f := Subtype.ext (MarkedFin.forgetMarked.naturality f.1)

variable (G) in
/-- The edges that leave out the marked element are coCartesian. -/
theorem range_dropMarked_le :
    Subcomplex.range (transformationArrow (dropMarked G)) ≤ coCartesianArrows (proj G) :=
  range_le_fullSubcomplex _ fun k => by
    obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective k
    exact (congrArg (IsCoCartesianEdge (proj G))
      (ihomEdge_curry_nerveHomotopy (dropMarked G) x)).mpr
      ((OrderedElements.isCoCartesianEdge_iff _ ((dropMarked G).app x)).2 rfl)

variable (G) in
/-- The families with a marked element as objects of the monoidal poset as a module over itself. -/
noncomputable def toSelf : nerve (OrderedElements (actionFunctor G)) ⟶ selfModule (proj G) :=
  pullback.lift (Subcomplex.lift _ (range_dropMarked_le G)) (toBase G) (by
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (Subcomplex.lift_ι _ (range_dropMarked_le G))).trans ?_)
    refine (transformationArrow_map _ _).trans
      (Eq.trans ?_ (nerveMap_transformationArrow (OrderedElements.π _) MarkedFin.forgetMarked).symm)
    exact transformationArrow_congr rfl rfl fun _ => HEq.rfl)

variable (G) in
/-- The edge of a family leaves out the marked element. -/
theorem toSelf_arrow : toSelf G ≫ selfModule.arrow (proj G) = transformationArrow (dropMarked G) :=
  (pullback.lift_fst_assoc _ _ _ _).trans (Subcomplex.lift_ι _ (range_dropMarked_le G))

variable (G) in
/-- The families keep their marked sets. -/
theorem toSelf_toBase : toSelf G ≫ selfModule.toBase (proj G) = toBase G :=
  pullback.lift_snd _ _ _

variable (G) in
/-- The families keep their images in the monoidal poset. -/
theorem toSelf_toAlgebra : toSelf G ≫ selfModule.toAlgebra (proj G) = toAlgebra G :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ arrowEnd _ 1) (toSelf_arrow G)).trans
    (transformationArrow_arrowEnd_one (dropMarked G)))

/-! ### The objects and the edges between them -/

/-- The element `t`, as a linear functor from the point to the monoidal poset. -/
noncomputable def object (t : G) : NMarked.{u} Unit ⟶ selfModule (proj G) :=
  nerveMap (objectFunctor t) ≫ toSelf G

/-- The object keeps the marked set. -/
theorem object_toBase (t : G) : object t ≫ selfModule.toBase (proj G) = 𝟙 _ :=
  (Category.assoc _ _ _).trans (congrArg (nerveMap (objectFunctor t) ≫ ·) (toSelf_toBase G))

/-- Without `t` the families `(1, …, 1, t)` are those of the unit. -/
theorem objectFunctor_toOrdered (t : G) :
    objectFunctor t ⋙ OrderedElementsModule.toOrdered (forgetMap G) =
      MarkedFin.collapse ⋙ unitFunctor G := by
  refine OrderedElements.functor_ext _ rfl fun x => ?_
  refine congrArg (OrderedElements.mk (FinPtd.of.{u} x.card)) (funext fun (j : Fin x.card) => ?_)
  exact (map_forgetMarked G x.card _ j).trans (entry_castSucc t j)

/-- The point acts through the unit. -/
theorem object_toAlgebra (t : G) :
    object t ≫ selfModule.toAlgebra (proj G) = NMarked.collapse ≫ unitMap G :=
  (Category.assoc _ _ _).trans ((congrArg (nerveMap (objectFunctor t) ≫ ·)
    (toSelf_toAlgebra G)).trans (congrArg nerveMap (objectFunctor_toOrdered t)))

/-- The object `1` is given by the unit of the point. -/
theorem object_one_arrow : object (1 : G) ≫ selfModule.arrow (proj G) =
    NMarked.forgetMarkedArrow ≫ (ihom (Δ[1] : SSet.{u})).map (unitMap G) := by
  have h₁ : object (1 : G) ≫ selfModule.arrow (proj G) =
      transformationArrow (Functor.whiskerLeft (objectFunctor (1 : G)) (dropMarked G)) :=
    (Category.assoc _ _ _).trans ((congrArg (nerveMap _ ≫ ·) (toSelf_arrow G)).trans
      (nerveMap_transformationArrow _ _))
  have h₂ : NMarked.forgetMarkedArrow ≫ (ihom (Δ[1] : SSet.{u})).map (unitMap G) =
      transformationArrow (Functor.whiskerRight MarkedFin.forgetMarked (unitFunctor G)) :=
    transformationArrow_map _ _
  refine h₁.trans (Eq.trans (arrow_ext _ ?_ fun i => ?_) h₂.symm)
  · exact (transformationArrow_map _ _).trans (Eq.trans
      (transformationArrow_congr rfl rfl fun _ => HEq.rfl) (transformationArrow_map
        (Functor.whiskerRight MarkedFin.forgetMarked (unitFunctor G)) (OrderedElements.π _)).symm)
  · fin_cases i
    · refine (transformationArrow_arrowEnd_zero _).trans
        (Eq.trans ?_ (transformationArrow_arrowEnd_zero _).symm)
      refine congrArg nerveMap (OrderedElements.functor_ext _ rfl fun x => ?_)
      exact congrArg (OrderedElements.mk (FinPtd.of.{u} (x.card + 1))) (Pi.mulSingle_one _)
    · refine (transformationArrow_arrowEnd_one _).trans
        (Eq.trans ?_ (transformationArrow_arrowEnd_one _).symm)
      exact congrArg nerveMap (objectFunctor_toOrdered 1)

section Edge

variable {K : Type u} [Category.{0} K] {R S : K ⥤ MarkedFin.{u} Unit} (α : R ⟶ S) {t t' : G}
  (h : t ≤ t')

/-- For `t ≤ t'` the edges from `t` to `t'` over a natural map of marked sets. -/
noncomputable def edge : nerve K ⟶ (ihom (Δ[1] : SSet.{u})).obj (selfModule (proj G)) :=
  transformationArrow (push α h) ≫ (ihom (Δ[1] : SSet.{u})).map (toSelf G)

/-- The edges lie over the map of marked sets. -/
theorem edge_toBase :
    edge α h ≫ (ihom (Δ[1] : SSet.{u})).map (selfModule.toBase (proj G)) =
      transformationArrow α := by
  rw [edge, Category.assoc, ← Functor.map_comp, toSelf_toBase]
  exact (transformationArrow_map _ _).trans (transformationArrow_congr rfl rfl fun _ => HEq.rfl)

/-- The edges start at `t`. -/
theorem edge_start : edge α h ≫ arrowEnd _ 0 = nerveMap R ≫ object t := by
  rw [edge, Category.assoc, map_arrowEnd, ← Category.assoc, transformationArrow_arrowEnd_zero]
  rfl

/-- The edges end at `t'`. -/
theorem edge_end : edge α h ≫ arrowEnd _ 1 = nerveMap S ≫ object t' := by
  rw [edge, Category.assoc, map_arrowEnd, ← Category.assoc, transformationArrow_arrowEnd_one]
  rfl

/-- The point acts through the unit along the edges. -/
theorem edge_toAlgebra :
    edge α h ≫ (ihom (Δ[1] : SSet.{u})).map (selfModule.toAlgebra (proj G)) =
      transformationArrow α ≫
        (ihom (Δ[1] : SSet.{u})).map (NMarked.collapse ≫ unitMap G) := by
  refine arrow_ext _ ?_ fun i => ?_
  · have h₁ : selfModule.toAlgebra (proj G) ≫ proj G =
        selfModule.toBase (proj G) ≫ NMarked.collapse := selfModule.toAlgebra_comp _
    have h₂ : (NMarked.collapse (ι := Unit) ≫ unitMap G) ≫ proj G = NMarked.collapse :=
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (isSymMonFunctor_unitMap G).1).trans
        (Category.comp_id _))
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
    refine (congrArg (fun f => edge α h ≫ (ihom (Δ[1] : SSet.{u})).map f) h₁).trans (Eq.trans ?_
      (congrArg (fun f => transformationArrow α ≫ (ihom (Δ[1] : SSet.{u})).map f) h₂).symm)
    rw [Functor.map_comp, reassoc_of% edge_toBase α h]
    rfl
  · simp only [Category.assoc, map_arrowEnd]
    fin_cases i
    · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (edge_start α h))).trans
        ((Category.assoc _ _ _).trans ((congrArg (nerveMap R ≫ ·) (object_toAlgebra t)).trans
          ((congrArg (· ≫ _) (transformationArrow_arrowEnd_zero α)).symm.trans
            (Category.assoc _ _ _))))
    · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (edge_end α h))).trans
        ((Category.assoc _ _ _).trans ((congrArg (nerveMap S ≫ ·) (object_toAlgebra t')).trans
          ((congrArg (· ≫ _) (transformationArrow_arrowEnd_one α)).symm.trans
            (Category.assoc _ _ _))))

/-- The edges are coCartesian exactly for `t = t'`. -/
theorem isCoCartesianEdge_edge_iff (x : K) :
    IsCoCartesianEdge (selfModule.toBase (proj G))
      (ihomEdge ((edge α h).app _ (nerveEquiv.symm x))) ↔ t = t' := by
  have e : (selfModule.arrow (proj G) ≫ arrowEnd _ 0).app _
      (ihomEdge ((edge α h).app _ (nerveEquiv.symm x))) =
        ComposableArrows.mk₁ ((family G).map ((push α h).app x)) := by
    have h₁ : ihomEdge ((edge α h).app _ (nerveEquiv.symm x)) =
        (toSelf G).app (op ⦋1⦌) (ComposableArrows.mk₁ ((push α h).app x)) :=
      (ihomEdge_map_app (toSelf G) _).trans
        (congrArg ((toSelf G).app _) (ihomEdge_curry_nerveHomotopy (push α h) x))
    have h₂ : toSelf G ≫ selfModule.arrow (proj G) ≫ arrowEnd _ 0 = nerveMap (family G) :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ arrowEnd _ 0) (toSelf_arrow G)).trans
        (transformationArrow_arrowEnd_zero _))
    exact (congrArg _ h₁).trans ((congrArg (fun f : nerve _ ⟶ nerve _ =>
      f.app (op ⦋1⦌) (ComposableArrows.mk₁ ((push α h).app x))) h₂).trans (nerveMap_app_mk₁ _ _))
  rw [selfModule.isCoCartesianEdge_toBase_iff
    (OrderedMonoidModule.isCommutativeModule G).isSymmetricMonoidal.isCoCartesianFibration, e]
  refine (OrderedElements.isCoCartesianEdge_iff _ _).trans ?_
  have key : (actionFunctor G).map (α.app x) (entry G t (R.obj x).card) =
    entry G t' (S.obj x).card ↔ t = t' := by
    rw [map_entry]
    exact ⟨fun h => by simpa [entry] using congrFun h (Fin.last _), fun h => h ▸ rfl⟩
  exact key

end Edge

/-! ### The objects as linear functors to the monoidal poset as a module over the point -/

/-- The families of the object `t`. -/
theorem object_family (t : G) : object t ≫ selfModule.arrow (proj G) ≫ arrowEnd _ 0 =
    nerveMap (objectFunctor t ⋙ family G) :=
  have h : toSelf G ≫ selfModule.arrow (proj G) ≫ arrowEnd _ 0 = nerveMap (family G) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ arrowEnd _ 0) (toSelf_arrow G)).trans
      (transformationArrow_arrowEnd_zero _))
  (Category.assoc _ _ _).trans (congrArg (nerveMap (objectFunctor t) ≫ ·) h)

/-- The value at the empty set of a functor out of the marked sets. -/
theorem nerveMap_pt
    (R : MarkedFin.{u} (Fin 2) ⥤ OrderedElements (monoidFunctor G)) :
    (nerveMap R : NMarked.{u} (Fin 2) ⟶ _).app _ (NMarked.pt 0) =
      nerveEquiv.symm (R.obj (MarkedFin.of 0)) :=
  nerveMap_app_mk₀ R _

/-- The object `t` is linear: it takes all maps of marked sets to coCartesian edges. -/
theorem isCoCartesianEdge_object (t : G) (e : (NMarked.{u} Unit) _⦋1⦌) :
    IsCoCartesianEdge (selfModule.toBase (proj G)) ((object t).app _ e) := by
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  rw [selfModule.isCoCartesianEdge_toBase_iff
    (OrderedMonoidModule.isCommutativeModule G).isSymmetricMonoidal.isCoCartesianFibration]
  refine (congrArg (IsCoCartesianEdge (proj G)) ((ConcreteCategory.congr_hom
    (NatTrans.congr_app (object_family t) _) _).trans (nerveMap_app_mk₁ _ f))).mpr ?_
  exact (OrderedElements.isCoCartesianEdge_iff _ _).2 (map_entry t f)

/-- The element `t` as a linear functor from the point to the monoidal poset as a module over the
point. -/
noncomputable def objectOver (t : G) :
    NMarked.{u} Unit ⟶ pullback (selfModule.toAlgebra (proj G)) (unitMap G) :=
  pullback.lift (object t) NMarked.collapse (object_toAlgebra t)

/-- Its object is `t`. -/
theorem objectOver_fst (t : G) : objectOver t ≫ pullback.fst _ _ = object t :=
  pullback.lift_fst _ _ _

/-- The points of the marked set act on it. -/
theorem objectOver_snd (t : G) : objectOver t ≫ pullback.snd _ _ = NMarked.collapse :=
  pullback.lift_snd _ _ _

/-- It takes all maps of marked sets to coCartesian edges. -/
theorem isCoCartesianEdge_objectOver (t : G) (e : (NMarked.{u} Unit) _⦋1⦌) :
    IsCoCartesianEdge (pullback.fst _ _ ≫ selfModule.toBase (proj G))
      ((objectOver t).app _ e) := by
  have hm := FurtherNotions.isCommutativeModule_selfModule
    (OrderedMonoidModule.isCommutativeModule G).isSymmetricMonoidal
  have hf := (isSymMonFunctor_unitMap G).1
  have he : IsCoCartesianEdge (selfModule.toBase (proj G))
      ((pullback.fst _ _ : pullback (selfModule.toAlgebra (proj G)) (unitMap G) ⟶ _).app _
        ((objectOver t).app _ e)) :=
    (congrArg (fun φ : NMarked.{u} Unit ⟶ _ => IsCoCartesianEdge (selfModule.toBase (proj G))
      (φ.app _ e)) (pullback.lift_fst _ _ _)).mpr (isCoCartesianEdge_object t e)
  have hc := (IsCoCartesianEdge.of_isPullback (FurtherNotions.isPullback_restrictAlong hm hf)
    (hm.isCoCartesianEdge_toAlgebraOver_of_base he)).comp_of_app
      (q := pullback.snd (𝟙 NFin.{u}) NMarked.collapse)
      (IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _) (isCoCartesianEdge_id _))
  rwa [pullback.lift_snd] at hc

/-- Over a natural map of marked sets there are coCartesian edges from `t` to itself. -/
theorem hasCoCartesianEdges_object {K : Type u} [Category.{0} K] {R S : K ⥤ MarkedFin.{u} Unit}
    (α : R ⟶ S) (t : G) :
    HasCoCartesianEdges (selfModule.toBase (proj G)) (selfModule.toAlgebra (proj G))
      (nerveMap R ≫ object t) (nerveMap S ≫ object t) (transformationArrow α)
      (transformationArrow α ≫ (ihom (Δ[1] : SSet.{u})).map (NMarked.collapse ≫ unitMap G)) :=
  ⟨edge α le_rfl, fun x => by
    obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
    exact (isCoCartesianEdge_edge_iff α le_rfl x).2 rfl,
    edge_start α _, edge_end α _, edge_toBase α _, edge_toAlgebra α _⟩

end InfinityCat.MonoidalPoset
