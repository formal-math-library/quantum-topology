/-
The map from contexts to numbered coverings with lifts.
-/
import Canon.HigherFusion.FusionTwo.Classification.Witt
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Contexts
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Coverings.CoveringSpace

/-!
# Contexts as numbered coverings with lifts

A string of Morita contexts gives a numbered covering of a simplex by their objects, the contexts on
each of the objects, and for every selection of objects a string of contexts on the selected ones.

## Main definitions

* `Context.restrict`: the restriction of a family of contexts along compatible maps to their
  objects.
* `Context.toCoveringSpace`: the map from the nerve of the contexts to the superspace of numbered
  coverings with lifts.
-/

universe v u w

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherFusion

namespace FurtherProofs.MultifusionClassification

variable {k : Type u} [Field k] {I : Type w} [Category.{v} I]

/-! ### Restriction of families of contexts -/

namespace Context

/-- The restriction of a morphism of contexts along compatible maps to the objects. -/
def restrictHom {X Y : Context k} (f : X ⟶ Y) {T : ℕ} {r : Fin (T + 1) → Fin (X.objects.last + 1)}
    {r' : Fin (T + 1) → Fin (Y.objects.last + 1)} (h : Equiv.toFun f.1 ∘ r = r') :
    (WittContext.reindex r).obj X.toWittContext ⟶ (WittContext.reindex r').obj Y.toWittContext :=
  (WittContext.reindex r).map f.2 ≫
    eqToHom (congrArg (fun g => (WittContext.reindex g).obj Y.toWittContext) h)

theorem restrictHom_id {X : Context k} {T : ℕ} {r : Fin (T + 1) → Fin (X.objects.last + 1)}
    (h : Equiv.toFun (𝟙 X : X ⟶ X).1 ∘ r = r) : restrictHom (𝟙 X) h = 𝟙 _ :=
  Category.comp_id _

theorem restrictHom_congr {X Y : Context k} {f g : X ⟶ Y} (e : f = g) {T : ℕ}
    {r : Fin (T + 1) → Fin (X.objects.last + 1)} {r' : Fin (T + 1) → Fin (Y.objects.last + 1)}
    (h : Equiv.toFun f.1 ∘ r = r') (h' : Equiv.toFun g.1 ∘ r = r') :
    restrictHom f h = restrictHom g h' := by
  subst e
  rfl

theorem restrictHom_comp {X Y Z : Context k} (f : X ⟶ Y) (g : Y ⟶ Z) {T : ℕ}
    {r : Fin (T + 1) → Fin (X.objects.last + 1)} {r' : Fin (T + 1) → Fin (Y.objects.last + 1)}
    {r'' : Fin (T + 1) → Fin (Z.objects.last + 1)} (h : Equiv.toFun f.1 ∘ r = r')
    (h' : Equiv.toFun g.1 ∘ r' = r'') (h'' : Equiv.toFun (f ≫ g).1 ∘ r = r'') :
    restrictHom (f ≫ g) h'' = restrictHom f h ≫ restrictHom g h' := by
  subst h h'
  refine (Category.comp_id _).trans (((WittContext.reindex r).map_comp f.2 _).trans ?_)
  exact (congrArg₂ (· ≫ ·) (Category.comp_id _) (Category.comp_id _)).symm

theorem reindex_map_restrictHom {X Y : Context k} (f : X ⟶ Y) {S T : ℕ}
    (g : Fin (S + 1) → Fin (T + 1)) {r : Fin (T + 1) → Fin (X.objects.last + 1)}
    {r' : Fin (T + 1) → Fin (Y.objects.last + 1)} (h : Equiv.toFun f.1 ∘ r = r')
    (h' : Equiv.toFun f.1 ∘ r ∘ g = r' ∘ g) :
    (WittContext.reindex g).map (restrictHom f h) = restrictHom f h' := by
  subst h
  rfl

/-- Maps from a finite set to the objects of a family of contexts that are compatible with the
renumbering. -/
@[ext]
structure Marking (c : I ⥤ Context k) (T : ℕ) where
  /-- The maps. -/
  toFun (i : I) : Fin (T + 1) → Fin ((c.obj i).objects.last + 1)
  /-- They are compatible. -/
  map_comp {i j : I} (f : i ⟶ j) : Equiv.toFun (c.map f).1 ∘ toFun i = toFun j

/-- The restriction of a family of contexts along a marking. -/
def restrict (c : I ⥤ Context k) {T : ℕ} (r : Marking c T) : I ⥤ WittContext.{u, u} k T where
  obj i := (WittContext.reindex (r.toFun i)).obj (c.obj i).toWittContext
  map f := restrictHom (c.map f) (r.map_comp f)
  map_id i := (restrictHom_congr (c.map_id i) _ rfl).trans (restrictHom_id rfl)
  map_comp {i _ _} f g := (restrictHom_congr (c.map_comp f g) _
    ((congrArg (fun f => Equiv.toFun f.1 ∘ r.toFun i) (c.map_comp f g)).symm.trans
      (r.map_comp (f ≫ g)))).trans (restrictHom_comp _ _ _ _ _)

theorem restrict_comp_reindex (c : I ⥤ Context k) {S T : ℕ} (r : Marking c T)
    (g : Fin (S + 1) → Fin (T + 1)) (r' : Marking c S) (h : ∀ i, r'.toFun i = r.toFun i ∘ g) :
    restrict c r ⋙ WittContext.reindex g = restrict c r' := by
  obtain ⟨f', hf'⟩ := r'
  obtain rfl : f' = fun i => r.toFun i ∘ g := funext h
  exact CategoryTheory.Functor.ext (fun _ => rfl) fun i j f =>
    (reindex_map_restrictHom (c.map f) g (r.map_comp f) (hf' f)).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm

end Context

/-! ### Strings of bijections -/

/-- The bijections between the members of a string. -/
def Numbers.carry {n : ℕ} (t : ComposableArrows Numbers n) (i j : Fin (n + 1)) :
    t.obj i ⟶ t.obj j :=
  Groupoid.inv (t.map (homOfLE (Fin.zero_le i))) ≫ t.map (homOfLE (Fin.zero_le j))

theorem Numbers.carry_comp_map {n : ℕ} (t : ComposableArrows Numbers n) (i : Fin (n + 1))
    {j l : Fin (n + 1)} (f : j ⟶ l) : Numbers.carry t i j ≫ t.map f = Numbers.carry t i l := by
  rw [carry, Category.assoc, ← t.map_comp]
  rfl

theorem Numbers.map_eq_carry {n : ℕ} (t : ComposableArrows Numbers n) {i j : Fin (n + 1)}
    (f : i ⟶ j) : t.map f = Numbers.carry t i j := by
  rw [← carry_comp_map t i f, carry, Groupoid.inv_comp, Category.id_comp]

theorem Numbers.inv_carry_comp_carry {n : ℕ} (t : ComposableArrows Numbers n)
    (i j l : Fin (n + 1)) :
    Groupoid.inv (Numbers.carry t i j) ≫ Numbers.carry t i l = Numbers.carry t j l := by
  have h : Numbers.carry t i j ≫ Numbers.carry t j l = Numbers.carry t i l := by
    rw [carry, carry, Category.assoc, ← Category.assoc (t.map _) (Groupoid.inv _),
      Groupoid.comp_inv, Category.id_comp]
    rfl
  rw [← h, ← Category.assoc, Groupoid.inv_comp, Category.id_comp]

/-- The bijections of a restricted string. -/
theorem Numbers.carry_restrict {m n : SimplexCategory} (φ : m ⟶ n)
    (t : ComposableArrows Numbers n.len) (i j : Fin (m.len + 1)) :
    Numbers.carry (φ.toOrderHom.monotone.functor ⋙ t : ComposableArrows Numbers m.len) i j =
      Numbers.carry t (φ.toOrderHom i) (φ.toOrderHom j) :=
  (congrArg₂ (fun f g => Groupoid.inv f ≫ g) (map_eq_carry t _) (map_eq_carry t _)).trans
    (inv_carry_comp_carry t _ _ _)

/-! ### The comparison -/

namespace Context

variable {J : Type*} [Category J]

/-- Points of a covering by the objects of contexts mark these objects. -/
def pointMarking (c : I ⥤ Context k) (y : J ⥤ ((c ⋙ numbers) ⋙ Numbers.elements).Elements)
    (T : ℕ) : Marking (y ⋙ CategoryOfElements.π _ ⋙ c) T where
  toFun j _ := (y.obj j).2
  map_comp f := funext fun _ => (y.map f).2

/-- Selected objects of a string of contexts, carried to all contexts. -/
def selectionMarking {m : ℕ} (c : I ⥤ Context k)
    (y : ComposableArrows (Selection (c ⋙ numbers)) m) :
    Marking (y ⋙ Selection.forget _ ⋙ c) m where
  toFun j a := Equiv.toFun (Numbers.carry (y ⋙ Selection.forget _ ⋙ c ⋙ numbers) a j)
    (y.obj a).point
  map_comp f := funext fun a => congrArg (fun g => Equiv.toFun g (y.obj a).point)
    (Numbers.carry_comp_map (y ⋙ Selection.forget _ ⋙ c ⋙ numbers) a f)

/-- Points of a string of coverings are carried to each other. -/
theorem carry_point {m : ℕ} (c : I ⥤ Context k)
    (y : ComposableArrows ((c ⋙ numbers) ⋙ Numbers.elements).Elements m) (a j : Fin (m + 1)) :
    Equiv.toFun (Numbers.carry (y ⋙ CategoryOfElements.π _ ⋙ c ⋙ numbers) a j) (y.obj a).2 =
      (y.obj j).2 := by
  have h (l : Fin (m + 1)) : Equiv.toFun ((y ⋙ CategoryOfElements.π _ ⋙ c ⋙ numbers).map
      (homOfLE (Fin.zero_le l))) (y.obj 0).2 = (y.obj l).2 := (y.map (homOfLE (Fin.zero_le l))).2
  exact (congrArg (Equiv.toFun ((y ⋙ CategoryOfElements.π _ ⋙ c ⋙ numbers).map
    (homOfLE (Fin.zero_le j)))) ((Equiv.symm_apply_eq _).2 (h a).symm)).trans (h j)

/-! ### The map -/

variable {B W : Superspace.{u + 1}} (v : wittVertices k ⟶ B) (w : witt k ⟶ W) {Br : B ⟶ W}
  (h : v ≫ Br = wittClass k ≫ w)

/-- A string of contexts as a covering with lifts. -/
def toCoveringSimplex {n : SimplexCategory} (x : ComposableArrows (Context k) n.len) :
    CoveringSimplex Br n where
  sheets := x ⋙ numbers
  lift :=
    { app := fun m y => v.hom.app (op m) (restrict _ (pointMarking x y 0))
      map_app := fun _ _ φ _ => (NatTrans.naturality_apply v.hom φ.op _).symm }
  value :=
    { app := fun m y => w.hom.app (op m) (restrict _ (selectionMarking x y))
      map_app := fun m _ φ y => (NatTrans.naturality_apply w.hom φ.op _).symm.trans
        (congrArg (w.hom.app (op m)) (restrict_comp_reindex _
          { toFun := fun j => (selectionMarking x y).toFun (φ.toOrderHom j)
            map_comp := fun f =>
              (selectionMarking x y).map_comp (φ.toOrderHom.monotone.functor.map f) }
          φ.toOrderHom (selectionMarking x (φ.toOrderHom.monotone.functor ⋙ y)) fun j =>
            funext fun a => congrArg (fun g => Equiv.toFun g (y.obj (φ.toOrderHom a)).point)
              (Numbers.carry_restrict φ (y ⋙ Selection.forget _ ⋙ x ⋙ numbers) a j))) }
  comm m y := (congrArg (fun f => f.hom.app (op m) (restrict _ (pointMarking x y 0))) h).trans
    (congrArg (w.hom.app (op m)) (restrict_comp_reindex _ (pointMarking x y 0) _
      (selectionMarking x (y ⋙ Selection.ofElements _)) fun j =>
        funext fun a => carry_point x y a j))

/-! ### The parity -/

theorem parityAction_pow (z : Parity.{u + 1}) (X : Context k) :
    parityAction.pow z X = ⟨𝟙 X.objects,
      (WittContext.parityAction X.objects.last).pow z X.toWittContext⟩ := by
  unfold IdInvolution.pow
  split <;> rfl

theorem restrictHom_pow {X Y : Context k} (f : X ⟶ Y) (z : Parity.{u + 1}) {T : ℕ}
    {r : Fin (T + 1) → Fin (X.objects.last + 1)} {r' : Fin (T + 1) → Fin (Y.objects.last + 1)}
    (h : Equiv.toFun f.1 ∘ r = r') (h' : Equiv.toFun (f ≫ parityAction.pow z Y).1 ∘ r = r') :
    restrictHom (f ≫ parityAction.pow z Y) h' = restrictHom f h ≫
      (WittContext.parityAction T).pow z ((WittContext.reindex r').obj Y.toWittContext) := by
  have e := congrArg (f ≫ ·) (parityAction_pow z Y)
  refine (restrictHom_congr e h' h).trans ?_
  subst h
  refine (Category.comp_id _).trans (((WittContext.reindex r).map_comp f.2 _).trans ?_)
  exact congrArg₂ (· ≫ ·) (Category.comp_id _).symm (WittContext.reindex_map_pow _ z _)

/-- The action on a string of contexts, with the string of objects unchanged. -/
noncomputable def twist {n : ℕ} (z : ComposableArrows ParityCat.{u + 1} n)
    (x : ComposableArrows (Context k) n) : ComposableArrows (Context k) n where
  obj := x.obj
  map {i j} f := x.map f ≫ ⟨𝟙 (x.obj j).objects,
    (WittContext.parityAction (x.obj j).objects.last).pow (z.map f) (x.obj j).toWittContext⟩
  map_id i := (congrArg (x.map (𝟙 i) ≫ ·) (parityAction_pow (z.map (𝟙 i)) (x.obj i))).symm.trans
    ((Functor.prod' z x ⋙ parityAction.actFunctor).map_id i)
  map_comp {i j l} f g := by
    rw [← parityAction_pow, ← parityAction_pow, ← parityAction_pow]
    exact (Functor.prod' z x ⋙ parityAction.actFunctor).map_comp f g

theorem twist_eq {n : ℕ} (z : ComposableArrows ParityCat.{u + 1} n)
    (x : ComposableArrows (Context k) n) :
    Functor.prod' z x ⋙ parityAction.actFunctor = twist z x :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ j f =>
    (congrArg (x.map f ≫ ·) (parityAction_pow (z.map f) (x.obj j))).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm

theorem restrict_twist {m n T : ℕ} (z : ComposableArrows ParityCat.{u + 1} n)
    (x : ComposableArrows (Context k) n) (F : Fin (m + 1) ⥤ Fin (n + 1))
    (r : Marking (F ⋙ x) T) (r' : Marking (F ⋙ twist z x) T) (h : r'.toFun = r.toFun) :
    restrict (F ⋙ twist z x) r' =
      Functor.prod' (F ⋙ z) (restrict (F ⋙ x) r) ⋙ (WittContext.parityAction T).actFunctor := by
  obtain ⟨f, hf⟩ := r'
  obtain rfl : f = r.toFun := h
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  have e := congrArg (x.map (F.map f) ≫ ·) (parityAction_pow (z.map (F.map f)) (x.obj (F.obj j)))
  have h := (congrArg (fun g => Equiv.toFun g.1 ∘ r.toFun i) e).trans (hf f)
  exact (restrictHom_congr e h (hf f)).symm.trans (restrictHom_pow _ _ (r.map_comp f) h)

theorem app_pointMarking_twist {m : SimplexCategory} {n : ℕ}
    (z : ComposableArrows ParityCat.{u + 1} n) (x : ComposableArrows (Context k) n)
    (y : ComposableArrows ((x ⋙ numbers) ⋙ Numbers.elements).Elements m.len) :
    v.hom.app (op m) (restrict _ (pointMarking (twist z x) y 0)) =
      smulApp BZTwo.{u + 1}.X B.X (n := op m)
        (y ⋙ CategoryOfElements.π _ ⋙ z : ComposableArrows ParityCat.{u + 1} m.len)
        (v.hom.app (op m) (restrict _ (pointMarking x y 0))) :=
  (congrArg (v.hom.app (op m)) (restrict_twist z x (y ⋙ CategoryOfElements.π _)
    (pointMarking x y 0) (pointMarking (twist z x) y 0) rfl)).trans
      ((isModHom_iff_smulApp BZTwo.{u + 1}.X _ _ v.hom).1 inferInstance (op m)
        (y ⋙ CategoryOfElements.π _ ⋙ z : ComposableArrows ParityCat.{u + 1} m.len)
        (restrict _ (pointMarking x y 0)))

theorem app_selectionMarking_twist {m : SimplexCategory} {n : ℕ}
    (z : ComposableArrows ParityCat.{u + 1} n) (x : ComposableArrows (Context k) n)
    (y : ComposableArrows (Selection (x ⋙ numbers)) m.len) :
    w.hom.app (op m) (restrict _ (selectionMarking (twist z x) y)) =
      smulApp BZTwo.{u + 1}.X W.X (n := op m)
        (y ⋙ Selection.forget _ ⋙ z : ComposableArrows ParityCat.{u + 1} m.len)
        (w.hom.app (op m) (restrict _ (selectionMarking x y))) :=
  (congrArg (w.hom.app (op m)) (restrict_twist z x (y ⋙ Selection.forget _)
    (selectionMarking x y) (selectionMarking (twist z x) y) rfl)).trans
      ((isModHom_iff_smulApp BZTwo.{u + 1}.X _ _ w.hom).1 inferInstance (op m)
        (y ⋙ Selection.forget _ ⋙ z : ComposableArrows ParityCat.{u + 1} m.len)
        (restrict _ (selectionMarking x y)))

/-- The map from contexts to coverings with lifts. -/
noncomputable def toCoveringSpace :
    (parityAction (k := k)).superspace ⟶ coveringSpace Br where
  hom := { app := fun _ => ↾(toCoveringSimplex v w h), naturality := fun _ _ _ => rfl }
  isModHom := (isModHom_iff_smulApp _ _ _ _).2 fun _ z x =>
    (congrArg (toCoveringSimplex v w h) (twist_eq z x)).trans (CoveringSimplex.ext_maps
      (t := x ⋙ numbers) (fun _ y => app_pointMarking_twist v z x y)
      fun _ y => app_selectionMarking_twist w z x y)

variable (k) in
/-- The finite sets of objects of strings of contexts. -/
def numbersNerve : nerve (Context k) ⟶ numbersSpace.{u + 1}.X where
  app _ := ↾fun x => ⟨x ⋙ numbers⟩

end Context

end FurtherProofs.MultifusionClassification
