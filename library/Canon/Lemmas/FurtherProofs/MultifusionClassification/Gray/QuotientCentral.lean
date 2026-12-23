/-
Central functors of parts of linear Gray categories.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Central
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Quotient

/-!
# Central functors of parts of linear Gray categories

A central functor of a linear Gray category gives one of each of its parts, and morphisms of linear
Gray categories with central functors that respect parts give morphisms of the parts.

## Main definitions

* `Cells.classes`: the homomorphism that takes 2-morphisms to their classes in a quotient.
* `Cells.partCore`: the central functor of a part.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion LinearTwoCat

namespace FurtherProofs.Cells

open GrayCategories (TwoIdeal GrayPart)

/-- Casts do not change the element of an isomorphism. -/
theorem cell_castIso {B : Type*} [Bicategory B] {a b : B} {f f' g g' : a ⟶ b} (h : f = f')
    (e : f' ≅ g') (h' : g' = g) : cell (eqToIso h ≪≫ e ≪≫ eqToIso h').hom = cell e.hom := by
  subst h h'
  simp

/-- A cast does not change the element of an isomorphism. -/
theorem cell_eqToIso_trans {B : Type*} [Bicategory B] {a b : B} {f f' g : a ⟶ b} (h : f = f')
    (e : f' ≅ g) : cell (eqToIso h ≪≫ e).hom = cell e.hom := by
  subst h
  simp

variable {k : Type w} [Field k]

section

variable {B : LinearTwoCat.{w, u} k} (I : TwoIdeal B) (P : B → Prop)

open Classical in
/-- The homomorphism of universal monoids that takes a 2-morphism between objects of the quotient
to its class. -/
noncomputable def classes : Cells B →* Cells (I.quotient P) :=
  lift (fun {a b : B} {f g : a ⟶ b} (η : f ⟶ g) => if h : P a ∧ P b then
      cell (I.cls (P := P) (x := ⟨a, h.1⟩) (y := ⟨b, h.2⟩) η) else 1)
    (fun {a b _ _ _} η θ => by
      by_cases h : P a ∧ P b
      · simp only [dif_pos h]
        exact cell_comp (I.cls (P := P) (x := ⟨a, h.1⟩) (y := ⟨b, h.2⟩) η) (I.cls θ)
      · simp only [dif_neg h, mul_one])
    (fun {a b} f => by
      by_cases h : P a ∧ P b
      · simp only [dif_pos h]
        exact cell_id (I.of (P := P) (x := ⟨a, h.1⟩) (y := ⟨b, h.2⟩) f)
      · simp only [dif_neg h])

theorem classes_cell {x y : I.quotient P} {f g : x.1 ⟶ y.1} (θ : f ⟶ g) :
    classes I P (cell θ) = cell (I.cls (x := x) (y := y) θ) :=
  dif_pos ⟨x.2, y.2⟩

/-- The class of a whiskering on the right. -/
theorem classes_right {x y z : I.quotient P} (g : y.1 ⟶ z.1) {f f' : x.1 ⟶ y.1} (θ : f ⟶ f') :
    classes I P (right g (cell θ)) =
      right (I.of (x := y) (y := z) g) (cell (I.cls (x := x) (y := y) θ)) := by
  rw [right_cell, right_cell]
  exact classes_cell I P (x := x) (y := z) _

/-- The class of a whiskering on the left. -/
theorem classes_left {x y z : I.quotient P} (f : x.1 ⟶ y.1) {g g' : y.1 ⟶ z.1} (θ : g ⟶ g') :
    classes I P (left f (cell θ)) =
      left (I.of (x := x) (y := y) f) (cell (I.cls (x := y) (y := z) θ)) := by
  rw [left_cell, left_cell]
  exact classes_cell I P (x := x) (y := z) _

/-- Identifications of the endomorphisms of equal objects of a quotient. -/
theorem castEnd_of {x y : I.quotient P} (h : x = y) (f : x.1 ⟶ x.1) :
    (castEnd h).obj (I.of f) = I.of ((castEnd (congrArg Subtype.val h)).obj f) := by
  subst h; rfl

end

section

open MonoidalCategory

variable {ι₀ ι : Type} {D : LinearGrayCat.{w, u} k ι₀} {s : ι → ι₀} (R : GrayPart D s)
  {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] (J : D.CentralFunctor E)

/-- The class of a 2-morphism between endomorphisms of a unit. -/
theorem classes_unit {i : ι} {z z' : D.EndUnit (s i)} (θ : z ⟶ z') :
    classes (R.ideal i i) R.obj (cell θ) =
      cell ((R.ideal i i).cls (x := R.toGrayCat.unit i) (y := R.toGrayCat.unit i) θ) :=
  classes_cell _ _ (x := R.toGrayCat.unit i) (y := R.toGrayCat.unit i) θ

section

variable {i j l : ι} {a a' : R.hom i j} {b b' : R.hom j l} (f : a.1 ⟶ a'.1) (g : b.1 ⟶ b'.1)

/-- The class of an interchange. -/
theorem classes_cross : classes (R.ideal i l) R.obj (cross D f g) =
    cross R.toGrayCat ((R.ideal i j).of (x := a) (y := a') f) ((R.ideal j l).of g) :=
  classes_cell _ _ (x := R.toGrayCat.tensor a b) (y := R.toGrayCat.tensor a' b')
    (D.interchange f g).hom

/-- The class of an inverse interchange. -/
theorem classes_crossInv : classes (R.ideal i l) R.obj (crossInv D f g) =
    crossInv R.toGrayCat ((R.ideal i j).of (x := a) (y := a') f) ((R.ideal j l).of g) :=
  classes_cell _ _ (x := R.toGrayCat.tensor a b) (y := R.toGrayCat.tensor a' b')
    (D.interchange f g).inv

/-- The class of a tensor product with an object on the right. -/
theorem classes_tensorRight {f f' : a.1 ⟶ a'.1} (θ : f ⟶ f') :
    classes (R.ideal i l) R.obj (tensorRight D b.1 (cell θ)) =
      tensorRight R.toGrayCat b (cell ((R.ideal i j).cls (x := a) (y := a') θ)) :=
  classes_cell _ _ (x := R.toGrayCat.tensor a b) (y := R.toGrayCat.tensor a' b) _

/-- The class of a tensor product with an object on the left. -/
theorem classes_tensorLeft {g g' : b.1 ⟶ b'.1} (θ : g ⟶ g') :
    classes (R.ideal i l) R.obj (tensorLeft D a.1 (cell θ)) =
      tensorLeft R.toGrayCat a (cell ((R.ideal j l).cls (x := b) (y := b') θ)) :=
  classes_cell _ _ (x := R.toGrayCat.tensor a b) (y := R.toGrayCat.tensor a b') _

end

/-- The values of the central functor of a part. -/
def partFn (i : ι) : E ⥤ R.toGrayCat.EndUnit i := J.fn (s i) ⋙ (R.ideal i i).projection _ _

/-- The action of an endomorphism of a unit on the right. -/
theorem actRight_of {i j : ι} (x : R.toGrayCat.hom i j) (z : D.EndUnit (s i)) :
    (R.toGrayCat.actRight x).obj z = (R.ideal i j).of (x := x) (y := x) ((D.actRight x.1).obj z) :=
  castEnd_of (R.ideal i j) R.obj (R.toGrayCat.unit_tensor x) _

/-- The action of an endomorphism of a unit on the left. -/
theorem actLeft_of {i j : ι} (x : R.toGrayCat.hom i j) (z : D.EndUnit (s j)) :
    (R.toGrayCat.actLeft x).obj z = (R.ideal i j).of (x := x) (y := x) ((D.actLeft x.1).obj z) :=
  castEnd_of (R.ideal i j) R.obj (R.toGrayCat.tensor_unit x) _

/-- The half-braiding of a value past an object of a part. -/
def partHalf (e : E) {i j : ι} (x : R.toGrayCat.hom i j) :
    (R.toGrayCat.actRight x).obj ((partFn R J i).obj e) ≅
      (R.toGrayCat.actLeft x).obj ((partFn R J j).obj e) :=
  eqToIso (actRight_of R x _) ≪≫ R.clsIso (x := x) (y := x) (J.halfBraiding e x.1) ≪≫
    eqToIso (actLeft_of R x _).symm

/-- The half-braiding is the class of the given one. -/
theorem cell_partHalf (e : E) {i j : ι} (x : R.toGrayCat.hom i j) : cell (partHalf R J e x).hom =
    cell ((R.ideal i j).cls (x := x) (y := x) (J.halfBraiding e x.1).hom) :=
  cell_castIso _ (R.clsIso (x := x) (y := x) (J.halfBraiding e x.1)) _

/-- The central functor of a part. -/
def partCore : CentralCore R.toGrayCat E where
  fn := partFn R J
  linear i := by
    have := (J.linear (s i)).1
    have := (J.linear (s i)).2
    exact ⟨inferInstanceAs (J.fn (s i) ⋙ (R.ideal i i).projection _ _).Additive,
      inferInstanceAs ((J.fn (s i) ⋙ (R.ideal i i).projection _ _).Linear k)⟩
  unit i := R.clsIso (x := R.toGrayCat.unit i) (y := R.toGrayCat.unit i) (unitIso J (s i))
  mul i e e' := R.clsIso (x := R.toGrayCat.unit i) (y := R.toGrayCat.unit i) (mulIso J (s i) e e')
  natural_left i e₁ e₂ a e := by
    have h := congrArg (classes (R.ideal i i) R.obj) ((centralCore J).natural_left (s i) a e)
    rw [map_mul, map_mul, right_cell, classes_unit, classes_unit, classes_unit, classes_unit] at h
    rw [right_cell]
    exact h
  natural_right i e e₁ e₂ a := by
    have h := congrArg (classes (R.ideal i i) R.obj) ((centralCore J).natural_right (s i) e a)
    rw [map_mul, map_mul, left_cell, classes_unit, classes_unit, classes_unit, classes_unit] at h
    rw [left_cell]
    exact h
  associative i e e' e'' := by
    have h := congrArg (classes (R.ideal i i) R.obj) ((centralCore J).associative (s i) e e' e'')
    rw [map_mul, map_mul, map_mul, right_cell, left_cell, classes_unit, classes_unit, classes_unit,
      classes_unit, classes_unit] at h
    rw [right_cell, left_cell]
    exact h
  unit_left i e := by
    have h := congrArg (classes (R.ideal i i) R.obj) ((centralCore J).unit_left (s i) e)
    rw [map_mul, map_mul, map_one, right_cell, classes_unit, classes_unit, classes_unit] at h
    rw [right_cell]
    exact h
  unit_right i e := by
    have h := congrArg (classes (R.ideal i i) R.obj) ((centralCore J).unit_right (s i) e)
    rw [map_mul, map_mul, map_one, left_cell, classes_unit, classes_unit, classes_unit] at h
    rw [left_cell]
    exact h
  braided i e e' := by
    have h := congrArg (classes (R.ideal i i) R.obj) ((centralCore J).braided (s i) e e')
    rw [map_mul, map_mul, classes_unit, classes_unit, classes_unit] at h
    exact h.trans (congrArg (· * _) (classes_crossInv R (a := R.toGrayCat.unit i)
      (a' := R.toGrayCat.unit i) (b := R.toGrayCat.unit i) (b' := R.toGrayCat.unit i) _ _))
  half := partHalf R J
  half_natural e i j x y f := by
    have h := congrArg (classes (R.ideal i j) R.obj)
      ((centralCore J).half_natural e (x := x.1) (y := y.1) f)
    rw [map_mul, map_mul] at h
    refine Eq.trans (congrArg₂ (· * ·) ?_ ?_) (h.trans (congrArg₂ (· * ·) ?_ ?_))
    · exact (congrArg (right f) (cell_partHalf R J e x)).trans
        (classes_right _ _ (x := x) (y := x) (z := y) f _).symm
    · exact (classes_crossInv R (a := x) (a' := y) (b := R.toGrayCat.unit j)
        (b' := R.toGrayCat.unit j) f _).symm
    · exact classes_cross R (a := R.toGrayCat.unit i) (a' := R.toGrayCat.unit i) (b := x) (b' := y)
        _ f
    · exact (classes_left _ _ (x := x) (y := y) (z := y) f _).trans
        (congrArg (left f) (cell_partHalf R J e y)).symm
  half_tensor e i j l x y := by
    have h := congrArg (classes (R.ideal i l) R.obj) ((centralCore J).half_tensor e x.1 y.1)
    rw [map_mul] at h
    refine (cell_partHalf R J e (R.toGrayCat.tensor x y)).trans
      ((classes_cell _ _ (x := R.toGrayCat.tensor x y) (y := R.toGrayCat.tensor x y) _).symm.trans
        (h.trans (congrArg₂ (· * ·) ?_ ?_)))
    · exact (classes_tensorRight R (a := x) (a' := x) (b := y) _).trans
        (congrArg (tensorRight R.toGrayCat y) (cell_partHalf R J e x)).symm
    · exact (classes_tensorLeft R (a := x) (b := y) (b' := y) _).trans
        (congrArg (tensorLeft R.toGrayCat x) (cell_partHalf R J e y)).symm
  half_hom {e e'} a {i j} x := by
    have h := congrArg (classes (R.ideal i j) R.obj) ((centralCore J).half_hom a x.1)
    rw [map_mul, map_mul] at h
    refine Eq.trans (congrArg₂ (· * ·) ?_ ?_) (h.trans (congrArg₂ (· * ·) ?_ ?_))
    · exact (classes_tensorRight R (a := R.toGrayCat.unit i) (a' := R.toGrayCat.unit i) (b := x)
        _).symm
    · exact (cell_partHalf R J e' x).trans (classes_cell _ _ (x := x) (y := x) _).symm
    · exact (classes_cell _ _ (x := x) (y := x) _).trans (cell_partHalf R J e x).symm
    · exact classes_tensorLeft R (a := x) (b := R.toGrayCat.unit j) (b' := R.toGrayCat.unit j) _
  half_mul e e' i j x := by
    have h := congrArg (classes (R.ideal i j) R.obj) ((centralCore J).half_mul e e' x.1)
    rw [map_mul, map_mul, map_mul] at h
    refine Eq.trans (congrArg₂ (· * ·) ?_ ?_)
      (h.trans (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_))
    · exact (classes_tensorRight R (a := R.toGrayCat.unit i) (a' := R.toGrayCat.unit i) (b := x)
        _).symm
    · exact (cell_partHalf R J (e ⊗ e') x).trans (classes_cell _ _ (x := x) (y := x) _).symm
    · exact (classes_right _ _ (x := x) (y := x) (z := x) _ _).trans
        (congrArg₂ (fun f w => right f w) (actRight_of R x _) (cell_partHalf R J e x)).symm
    · exact (classes_left _ _ (x := x) (y := x) (z := x) _ _).trans
        (congrArg₂ (fun f w => left f w) (actLeft_of R x _) (cell_partHalf R J e' x)).symm
    · exact classes_tensorLeft R (a := x) (b := R.toGrayCat.unit j) (b' := R.toGrayCat.unit j) _

end

section

open MonoidalCategory

variable {ι₀ ι : Type} {s : ι → ι₀} {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E] {X Y : CentralCat.{w, u} k ι₀ E}
  (R : GrayPart X.toGrayCat s) (R' : GrayPart Y.toGrayCat s) (Ψ : X ⟶ Y)
  (hobj : ∀ {i j : ι} (x : X.toGrayCat.hom (s i) (s j)), R.obj x → R'.obj (Ψ.functor.obj _ _ x))
  (hideal : ∀ {i j : ι} {x y : X.toGrayCat.hom (s i) (s j)} {f g : x ⟶ y} {θ : f ⟶ g},
    R.obj x → R.obj y → θ ∈ (R.ideal i j).mem f g →
      ((Ψ.functor.fn _ _).map x y).map θ ∈ (R'.ideal i j).mem _ _)

/-- A part of a linear Gray category with its central functor. -/
def partCat : CentralCat.{w, u} k ι E := ⟨R.toGrayCat, (partCore R X.central).toCentralFunctor⟩

/-- The isomorphisms of a morphism of parts. -/
def partIso (i : ι) (e : E) :
    (LinearGrayCat.Functor.endMap (GrayPart.map Ψ.functor hobj hideal) i).obj
      ((partFn R X.central i).obj e) ≅ (partFn R' Y.central i).obj e :=
  eqToIso (castEnd_of (R'.ideal i i) R'.obj ((GrayPart.map Ψ.functor hobj hideal).obj_unit i) _) ≪≫
    R'.clsIso (x := R'.toGrayCat.unit i) (y := R'.toGrayCat.unit i) (compatIso Ψ (s i) e)

/-- The isomorphisms of a morphism of parts are the classes of the given ones. -/
theorem classes_compatIso (i : ι) (e : E) :
    classes (R'.ideal i i) R'.obj (cell (compatIso Ψ (s i) e).hom) =
      cell (partIso R R' Ψ hobj hideal i e).hom :=
  (classes_unit R' _).trans (cell_eqToIso_trans _
    (R'.clsIso (x := R'.toGrayCat.unit i) (y := R'.toGrayCat.unit i) (compatIso Ψ (s i) e))).symm

/-- The class of a value of a morphism. -/
theorem classes_mapFun {i j : ι} {x y : R.hom i j} {f g : x.1 ⟶ y.1} (θ : f ⟶ g) :
    classes (R'.ideal i j) R'.obj (mapFun (Ψ.functor.fn (s i) (s j)) (cell θ)) =
      mapFun ((GrayPart.map Ψ.functor hobj hideal).fn i j)
        (cell ((R.ideal i j).cls (x := x) (y := y) θ)) :=
  classes_cell _ _ (x := (GrayPart.map Ψ.functor hobj hideal).obj i j x)
    (y := (GrayPart.map Ψ.functor hobj hideal).obj i j y) _

/-- A morphism of parts. -/
def partHom : partCat R ⟶ partCat R' :=
  centralHom (GrayPart.map Ψ.functor hobj hideal) (partIso R R' Ψ hobj hideal)
    (fun i e e' a => by
      have h := congrArg (classes (R'.ideal i i) R'.obj) (compatIso_natural Ψ (s i) a)
      rw [map_mul, map_mul, classes_compatIso R R' Ψ hobj hideal,
        classes_compatIso R R' Ψ hobj hideal] at h
      refine Eq.trans (congrArg (· * _) ?_) (h.trans (congrArg₂ (· * ·) rfl ?_))
      · exact (classes_mapFun R R' Ψ hobj hideal (x := R.toGrayCat.unit i)
          (y := R.toGrayCat.unit i) _).symm
      · exact classes_unit R' _)
    (fun i => by
      have h := congrArg (classes (R'.ideal i i) R'.obj) (compatIso_unit Ψ (s i))
      rw [map_mul, classes_compatIso R R' Ψ hobj hideal] at h
      refine Eq.trans (congrArg (· * _) ?_) (h.trans ?_)
      · exact (classes_mapFun R R' Ψ hobj hideal (x := R.toGrayCat.unit i)
          (y := R.toGrayCat.unit i) _).symm
      · exact classes_unit R' _)
    (fun i e e' => by
      have h := congrArg (classes (R'.ideal i i) R'.obj) (compatIso_mul Ψ (s i) e e')
      rw [map_mul, map_mul, map_mul, classes_compatIso R R' Ψ hobj hideal] at h
      refine Eq.trans (congrArg (· * _) ?_)
        (h.trans (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_))
      · exact (classes_mapFun R R' Ψ hobj hideal (x := R.toGrayCat.unit i)
          (y := R.toGrayCat.unit i) _).symm
      · exact (classes_right _ _ (x := R'.toGrayCat.unit i) (y := R'.toGrayCat.unit i)
          (z := R'.toGrayCat.unit i) _ _).trans (congrArg₂ (fun f w => right f w)
            (castEnd_of (R'.ideal i i) R'.obj
              ((GrayPart.map Ψ.functor hobj hideal).obj_unit i) _).symm
            ((classes_unit R' _).symm.trans (classes_compatIso R R' Ψ hobj hideal i e)))
      · exact (classes_left _ _ (x := R'.toGrayCat.unit i) (y := R'.toGrayCat.unit i)
          (z := R'.toGrayCat.unit i) _ _).trans (congrArg (left _)
            ((classes_unit R' _).symm.trans (classes_compatIso R R' Ψ hobj hideal i e')))
      · exact classes_unit R' _)
    (fun e i j x => by
      have h := congrArg (classes (R'.ideal i j) R'.obj) (compatIso_half Ψ e x.1)
      rw [map_mul, map_mul] at h
      refine Eq.trans (congrArg₂ (· * ·) ?_ ?_) (h.trans (congrArg₂ (· * ·) ?_ ?_))
      · exact (congrArg (mapFun _) (cell_partHalf R X.central e x)).trans
          (classes_mapFun R R' Ψ hobj hideal (x := x) (y := x) _).symm
      · exact ((classes_tensorLeft R' (a := (GrayPart.map Ψ.functor hobj hideal).obj i j x)
          (b := R'.toGrayCat.unit j) (b' := R'.toGrayCat.unit j) _).trans (congrArg (tensorLeft _ _)
            ((classes_unit R' _).symm.trans (classes_compatIso R R' Ψ hobj hideal j e)))).symm
      · exact (classes_tensorRight R' (a := R'.toGrayCat.unit i) (a' := R'.toGrayCat.unit i)
          (b := (GrayPart.map Ψ.functor hobj hideal).obj i j x) _).trans (congrArg (tensorRight _ _)
            ((classes_unit R' _).symm.trans (classes_compatIso R R' Ψ hobj hideal i e)))
      · exact (classes_cell _ _ (x := (GrayPart.map Ψ.functor hobj hideal).obj i j x)
          (y := (GrayPart.map Ψ.functor hobj hideal).obj i j x) _).trans
            (cell_partHalf R' Y.central e _).symm)

/-- The isomorphisms of a morphism of parts. -/
theorem cell_compatIso_partHom (i : ι) (e : E) :
    cell (compatIso (partHom R R' Ψ hobj hideal) i e).hom =
      classes (R'.ideal i i) R'.obj (cell (compatIso Ψ (s i) e).hom) :=
  (classes_compatIso R R' Ψ hobj hideal i e).symm

end

end FurtherProofs.Cells
