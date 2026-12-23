import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Actions

/-!
# Values of central functors as coherent sections

Let `F` be a functor to linear Gray categories over `E`. Its central functors have values in the
coherent sections of the underlying linear Gray categories.

## Main definitions

* `centralSections F hF`, `centralValue F hF p`: the coherent sections and their values;
* `centralFn`: the functors from `E` to the endomorphisms of the unit sections;
* `centralHalf`: the half-braidings of their values.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open Cells TwoDiagram
open GrayCategories (arr arr_comp)

variable {k : Type w} [Field k] {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E]

section

variable {X Y Z : CentralCat.{w, u} k ι E}

theorem cell_compatIso_congr {Φ Ψ : X ⟶ Y} (h : Φ = Ψ) (i : ι) (e : E) :
    cell (compatIso Φ i e).hom = cell (compatIso Ψ i e).hom := by
  subst h; rfl

theorem cell_compatIso_comp (Φ : X ⟶ Y) (Ψ : Y ⟶ Z) (i : ι) (e : E) :
    cell (compatIso (Φ ≫ Ψ) i e).hom =
      mapFun (Ψ.functor.fn i i) (cell (compatIso Φ i e).hom) * cell (compatIso Ψ i e).hom := by
  refine (congrArg cell (CentralCat.comp_app Φ Ψ i e)).trans ((cell_comp _ _).trans ?_)
  refine (congrArg₂ (· * ·) (cell_eqToHom _) (cell_comp _ _)).trans ((one_mul _).trans ?_)
  exact congrArg (· * _) (cell_endMap Ψ.functor _)

end

/-- Half-braidings past the ends of a 1-morphism from a value of a morphism over `E`. -/
theorem compatIso_half_natural {X Y : CentralCat.{w, u} k ι E} (Φ : X ⟶ Y) (e : E) {i j : ι}
    {a : X.toGrayCat.hom i j} {b : Y.toGrayCat.hom i j} (m : Φ.functor.obj i j a ⟶ b) :
    right m (mapFun (Φ.functor.fn i j) (cell (X.central.halfBraiding e a).hom)) *
        (right m (tensorLeft Y.toGrayCat (Φ.functor.obj i j a) (cell (compatIso Φ j e).hom)) *
          crossInv Y.toGrayCat m ((Y.central.fn j).obj e)) =
      right m (tensorRight Y.toGrayCat (Φ.functor.obj i j a) (cell (compatIso Φ i e).hom)) *
          cross Y.toGrayCat ((Y.central.fn i).obj e) m *
        left m (cell (Y.central.halfBraiding e b).hom) := by
  rw [← mul_assoc, ← map_mul, compatIso_half, map_mul, mul_assoc, mul_assoc]
  exact congrArg _ ((centralCore Y.central).half_natural e m)

variable (k ι E) in
/-- The underlying linear Gray category. -/
def underlying : CentralCat.{w, u} k ι E ⥤ LinearGrayCat.{w, u} k ι where
  obj X := X.toGrayCat
  map f := f.functor

variable {P : Type u} [SmallCategory P] (F : P ⥤ CentralCat.{w, u} k ι E)
  (hF : ∀ {p q : P} (u : p ⟶ q) (i j : ι) (x y : (F.obj p).toGrayCat.hom i j),
    (((F.map u).functor.fn i j).map x y).Faithful)

section

variable {P : Type u} [SmallCategory P] {D : GrayDiagram.{w, u} k P ι} {i : ι}
  {f g : D.unit i ⟶ D.unit i}

/-- A 2-morphism between endomorphisms of the unit section. -/
def endUnitHom (app : ∀ p, f.app p ⟶ g.app p) (h : ∀ {p q : P} (u : p ⟶ q),
    cell ((D.hom i i).act₂ u (app p)) * cell (g.naturality u).hom =
      cell (f.naturality u).hom * cell (app q)) : f ⟶ g :=
  Section.Hom₂.ofCells app fun u => by rw [right_eqToHom_cell, left_eqToHom_cell, h]

/-- An isomorphism between endomorphisms of the unit section. -/
def endUnitIso (app : ∀ p, f.app p ≅ g.app p) (h : ∀ {p q : P} (u : p ⟶ q),
    cell ((D.hom i i).act₂ u (app p).hom) * cell (g.naturality u).hom =
      cell (f.naturality u).hom * cell (app q).hom) : f ≅ g :=
  Section.isoOfCells app fun u => by rw [right_eqToHom_cell, left_eqToHom_cell, h]

end

/-- The diagram of linear Gray categories of a functor to linear Gray categories over `E`. -/
abbrev centralDiagram : GrayDiagram.{w, u} k P ι :=
  GrayDiagram.ofFunctor (F ⋙ underlying k ι E) fun u i j x y => hF u i j x y

/-- The square of a value of the central functor. -/
def centralSquare (i : ι) (e : E) {p q : P} (u : p ⟶ q) :
    ((centralDiagram F hF).hom i i).act u (((F.obj p).central.fn i).obj e) ≫
        ((centralDiagram F hF).unit i).map u ≅
      ((centralDiagram F hF).unit i).map u ≫ ((F.obj q).central.fn i).obj e :=
  castIso ((arr_comp_eqToHom _ (((centralDiagram F hF).map u).obj_unit i)).trans
    (arr_castEnd _ _).symm) (arr_eqToHom_comp (((centralDiagram F hF).map u).obj_unit i) _)
    (compatIso (F.map u) i e)

theorem cell_centralSquare (i : ι) (e : E) {p q : P} (u : p ⟶ q) :
    cell (centralSquare F hF i e u).hom = cell (compatIso (F.map u) i e).hom :=
  cell_castIso _ _ _

/-- The squares compose. -/
theorem cell_centralSquare_comp (i : ι) (e : E) {p q r : P} (u : p ⟶ q) (v : q ⟶ r) :
    cell (centralSquare F hF i e (u ≫ v)).hom =
      cell (((centralDiagram F hF).hom i i).act₂ v (centralSquare F hF i e u).hom) *
        cell (centralSquare F hF i e v).hom :=
  (cell_centralSquare F hF i e (u ≫ v)).trans ((cell_compatIso_congr (F.map_comp u v) i e).trans
    ((cell_compatIso_comp (F.map u) (F.map v) i e).trans
      (congrArg₂ (fun a b => mapFun ((F.map v).functor.fn i i) a * b)
        (cell_centralSquare F hF i e u) (cell_centralSquare F hF i e v)).symm))

/-- The value of the central functor at an object. -/
def centralObj (i : ι) (e : E) : (centralDiagram F hF).unit i ⟶ (centralDiagram F hF).unit i where
  app p := ((F.obj p).central.fn i).obj e
  naturality u := centralSquare F hF i e u
  comp {p q r} u v := by
    rw [GrayDiagram.cell_unit_comp, map_one, map_one, one_mul, mul_one, act_eqToHom,
      right_eqToHom_cell, left_eqToHom_cell]
    exact cell_centralSquare_comp F hF i e u v

/-- The image of a morphism under the central functor. -/
def centralMap (i : ι) {e e' : E} (a : e ⟶ e') : centralObj F hF i e ⟶ centralObj F hF i e' :=
  endUnitHom (fun p => ((F.obj p).central.fn i).map a) fun {_ _} u =>
    (congrArg _ (cell_centralSquare F hF i e' u)).trans
      ((compatIso_natural (F.map u) i a).trans
        (congrArg (· * _) (cell_centralSquare F hF i e u).symm))

/-- The functor to the endomorphisms of the unit section. -/
def centralFn (i : ι) : E ⥤ ((centralDiagram F hF).unit i ⟶ (centralDiagram F hF).unit i) where
  obj e := centralObj F hF i e
  map a := centralMap F hF i a
  map_id e := Section.hom₂_ext fun p => ((F.obj p).central.fn i).map_id e
  map_comp a b := Section.hom₂_ext fun p => ((F.obj p).central.fn i).map_comp a b

open MonoidalCategory

/-- The comparison of the identity with the value at the unit. -/
def centralUnit (i : ι) : 𝟙 ((centralDiagram F hF).unit i) ≅ centralObj F hF i (𝟙_ E) :=
  endUnitIso (fun p => unitIso (F.obj p).central i) fun {_ _} u =>
    (congrArg _ (cell_centralSquare F hF i _ u)).trans
      ((compatIso_unit (F.map u) i).trans ((one_mul _).symm.trans
        (congrArg (· * _) (Section.Hom.cell_id ((centralDiagram F hF).unit i) u).symm)))

/-- The comparison of composites with the values at tensor products. -/
def centralMul (i : ι) (e e' : E) :
    centralObj F hF i e ≫ centralObj F hF i e' ≅ centralObj F hF i (e ⊗ e') :=
  endUnitIso (fun p => mulIso (F.obj p).central i e e') fun {p q} u => by
    refine (congrArg _ (cell_centralSquare F hF i _ u)).trans
      ((compatIso_mul (F.map u) i e e').trans (congrArg (· * _) ?_))
    refine Eq.trans ?_ (Section.Hom.cell_comp₁ (centralObj F hF i e) (centralObj F hF i e') u).symm
    refine Eq.trans ?_ (congrArg₂ (· * ·) (congrArg _ (cell_centralSquare F hF i e' u).symm)
      (congrArg _ (cell_centralSquare F hF i e u).symm))
    exact (exchange (compatIso (F.map u) i e).hom (compatIso (F.map u) i e').hom).symm.trans
      (congrArg (· * _) (DFunLike.congr_fun (left_arr (arr_castEnd _ _)) _))

variable [Finite (ConnectedComponents P)]

/-- The linear Gray category of coherent sections of a functor to linear Gray categories over
`E`. -/
def centralSections : LinearGrayCat.{w, u} k ι :=
  sectionsCat (F := F ⋙ underlying k ι E) fun u i j x y => hF u i j x y

/-- The values of coherent sections at an object. -/
def centralValue (p : P) : centralSections F hF ⟶ (F.obj p).toGrayCat :=
  sectionsValue (F := F ⋙ underlying k ι E) (fun u i j x y => hF u i j x y) p

/-- The half-braidings of the values of the central functor. -/
def centralHalf (e : E) {i j : ι} (x : (centralSections F hF).hom i j) :
    ((centralSections F hF).actRight x).obj (centralObj F hF i e) ≅
      ((centralSections F hF).actLeft x).obj (centralObj F hF j e) :=
  halfIso _ x (centralObj F hF i e) (centralObj F hF j e)
    (fun p => (F.obj p).central.halfBraiding e ((centralValue F hF p).obj i j x)) fun {p q} u => by
      let G := (F.obj q).toGrayCat
      let a : G.hom i j := (F.map u).functor.obj i j (x.obj p)
      let m : a ⟶ (centralValue F hF q).obj i j x := x.map u
      refine (congrArg (fun c => right m (mapFun ((F.map u).functor.fn i j) _) *
          (right m (tensorLeft G a c) * crossInv G m (((F.obj q).central.fn j).obj e)))
        (cell_centralSquare F hF j e u)).trans ((compatIso_half_natural (F.map u) e m).trans
          (congrArg (fun c => right m (tensorRight G a c) *
            cross G (((F.obj q).central.fn i).obj e) m * left m _)
          (cell_centralSquare F hF i e u).symm))

theorem cell_centralHalf (e : E) {i j : ι} (x : (centralSections F hF).hom i j) (p : P) :
    mapFun ((centralValue F hF p).fn i j) (cell (centralHalf F hF e x).hom) =
      cell ((F.obj p).central.halfBraiding e ((centralValue F hF p).obj i j x)).hom :=
  cell_halfApp _ x (centralObj F hF i e) (centralObj F hF j e) p
    ((F.obj p).central.halfBraiding e ((centralValue F hF p).obj i j x))

end FurtherProofs.CoherentSections
