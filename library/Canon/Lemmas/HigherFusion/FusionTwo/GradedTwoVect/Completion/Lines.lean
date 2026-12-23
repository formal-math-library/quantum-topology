/-
The functor of lines from the linearised set of degrees to the graded 2-vector spaces.
-/
import Canon.Lemmas.Bicategory.LinearisationLinear
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Scaled

/-!
# Lines of graded 2-vector spaces

An element `g` of `G` has a line: the graded 2-vector space with one summand, of degree `g`.  The
lines are the values of a functor from the linearised set `G`, which sends a scalar to the
multiplication by it.

## Main definitions

* `HigherFusion.GradedTwoVect.line`: the functor of lines.
-/

universe u v

open CategoryTheory Bicategory CategoryTheory.Linearisation
open scoped Classical

noncomputable section

namespace HigherFusion.GradedTwoVect

variable {k : Type u} [Field k] {G : Type v}

/-- The line of a degree. -/
@[implicit_reducible]
def lineObj (g : G) : GradedTwoVect k G := ⟨Unit, fun _ => g⟩

/-- The identity between the lines of equal degrees. -/
@[implicit_reducible]
def lineMap {g h : G} (e : g = h) : (lineObj g : GradedTwoVect k G) ⟶ lineObj h :=
  ⟨Unit, id, id, fun _ => e.symm⟩

omit [Field k] in
theorem injective_lineMap {g h : G} (e : g = h) :
    Function.Injective (Hom.src (lineMap (k := k) e)) := fun _ _ h => h

/-- The basis vectors of a composite of two identities. -/
def lineMeetEquiv {g h l : G} (e : g = h) (e' : h = l) (e'' : g = l) :
    Hom.basis (lineMap (k := k) e'') ≃ (lineMap (k := k) e ≫ lineMap e').basis where
  toFun _ := Meet.mk () () rfl
  invFun _ := ()
  left_inv _ := rfl
  right_inv _ := rfl

/-- A scalar as a 2-morphism between lines. -/
def lineCell {g h : G} (e : g = h) (c : k) : lineMap (k := k) e ⟶ lineMap e :=
  monoHom (Equiv.refl Unit) (fun _ => c) (fun _ => rfl) fun _ => rfl

theorem scalesBy_lineCell {g h : G} (e : g = h) (c : k) : ScalesBy (lineCell e c) fun _ => c :=
  ⟨Equiv.refl Unit, fun _ => rfl, fun _ => rfl, rfl⟩

instance isPlain_lineCell {g h : G} (e : g = h) : IsPlain (lineCell (k := k) e 1) :=
  isPlain_monoHom (k := k) (Equiv.refl Unit) (fun _ => rfl) fun _ => rfl

theorem lineCell_mat {g h : G} (e : g = h) (c : k) (x y : Unit) : (lineCell e c).mat x y = c :=
  if_pos rfl

/-- The comparison of the identities with their composites. -/
def lineComp {g h l : G} (e : g = h) (e' : h = l) (e'' : g = l) :
    lineMap (k := k) e'' ≅ lineMap e ≫ lineMap e' :=
  monoIso (lineMeetEquiv _ _ _) (fun _ => 1) (fun _ => rfl) fun _ => rfl

instance isPlain_lineComp {g h l : G} (e : g = h) (e' : h = l) (e'' : g = l) :
    IsPlain (lineComp (k := k) e e' e'').hom :=
  isPlain_monoIso (k := k) (lineMeetEquiv _ _ _) (fun _ => rfl) fun _ => rfl

/-- The functor that sends a degree to its line and a scalar to the multiplication by it. -/
def line : Linearisation k (Discrete G) ⥤ᵖ GradedTwoVect k G where
  obj X := lineObj X.as.as
  map f := lineMap (Discrete.eq_of_hom f.as)
  map₂ η := lineCell _ (scalar η)
  map₂_id _ := (id_eq_monoHom _).symm
  map₂_comp _ _ := ScalesBy.eq (injective_lineMap _) (scalesBy_lineCell _ _)
    ((scalesBy_lineCell _ _).comp (scalesBy_lineCell _ _)) fun _ => rfl
  mapId _ := Iso.refl _
  mapComp _ _ := lineComp _ _ _
  map₂_whisker_left _ _ _ _ :=
    ScalesBy.eq (injective_lineMap _) (scalesBy_lineCell _ _) ((ScalesBy.of_isPlain _).comp
      (((scalesBy_lineCell _ _).whiskerLeft _ (φ := fun _ => ()) fun _ => rfl).comp
        (ScalesBy.of_isPlain _))) fun _ => ((one_mul _).trans (mul_one _)).symm
  map₂_whisker_right _ _ :=
    ScalesBy.eq (injective_lineMap _) (scalesBy_lineCell _ _) ((ScalesBy.of_isPlain _).comp
      (((scalesBy_lineCell _ _).whiskerRight _).comp (ScalesBy.of_isPlain _)))
        fun _ => ((one_mul _).trans (mul_one _)).symm
  map₂_associator _ _ _ :=
    @eq_of_isPlain _ _ _ _ _ _ _ (injective_lineMap _) _ _
      (inferInstanceAs (IsPlain (lineCell _ 1))) inferInstance
  map₂_left_unitor _ :=
    @eq_of_isPlain _ _ _ _ _ _ _ (injective_lineMap _) _ _
      (inferInstanceAs (IsPlain (lineCell _ 1))) inferInstance
  map₂_right_unitor _ :=
    @eq_of_isPlain _ _ _ _ _ _ _ (injective_lineMap _) _ _
      (inferInstanceAs (IsPlain (lineCell _ 1))) inferInstance

instance isPlain_line_mapId (A : Linearisation k (Discrete G)) : IsPlain (line.mapId A).hom :=
  isPlain_id _

instance isPlain_line_mapComp {A B C : Linearisation k (Discrete G)} (f : A ⟶ B) (g : B ⟶ C) :
    IsPlain (line.mapComp f g).hom :=
  inferInstanceAs (IsPlain (lineComp _ _ _).hom)

theorem scalesBy_line_map₂ {A B : Linearisation k (Discrete G)} {f g : A ⟶ B} (η : f ⟶ g) :
    ScalesBy (line.map₂ η) fun _ => scalar η :=
  scalesBy_lineCell _ _

end HigherFusion.GradedTwoVect
