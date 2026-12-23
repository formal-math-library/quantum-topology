import Canon.Lemmas.FurtherNotions.TheorySpaces.SpanSpace

/-!
# The singular complex of a span of naive spectra

Geometric realisation and the singular complex are an adjunction between spans of spectra of
simplicial sets with an action and spans of naive spectra. The homotopy pullback of positivity of a
span is that of its singular complex.

## Main definitions

* `FurtherNotions.TheorySpaces.singularSpan`: the singular complex of a span.
* `FurtherNotions.TheorySpaces.realisationSpanAdjunction`: the adjunction.
-/

open CategoryTheory HigherCat CobordismProgram

noncomputable section

namespace FurtherNotions.TheorySpaces

/-- The singular complex of an equivariant map to a spectrum with the trivial action. -/
def singularToTrivial {X : GSpectrum.{0} ℤˣ} {P : SequentialSpectrum.{0}}
    (f : X ⟶ (GSpectrum.trivial ℤˣ).obj P) :
    (GSpectrum.singularAction ℤˣ).obj X ⟶ (trivialAction ℤˣ).obj (singularSpectrum.obj P) where
  hom := singularSpectrum.map f.hom
  comm g :=
    have h : X.actMap g ≫ f.hom = f.hom := SequentialSpectrum.hom_ext fun n x => f.hom_act n g x
    (singularSpectrum.map_comp _ _).symm.trans
      ((congrArg singularSpectrum.map h).trans (Category.comp_id _).symm)

/-- The singular complex of a span of naive spectra. -/
def singularSpan : PositivitySpan (GSpectrum.trivial ℤˣ) ⥤ PositivitySpan (trivialAction ℤˣ) where
  obj D :=
    { bulk := (GSpectrum.singularAction ℤˣ).obj D.bulk
      boundary := (GSpectrum.singularAction ℤˣ).obj D.boundary
      positive := singularSpectrum.obj D.positive
      incl := (GSpectrum.singularAction ℤˣ).map D.incl
      proj := singularToTrivial D.proj }
  map f :=
    { bulk := (GSpectrum.singularAction ℤˣ).map f.bulk
      boundary := (GSpectrum.singularAction ℤˣ).map f.boundary
      positive := singularSpectrum.map f.positive
      incl_comm := by
        rw [← Functor.map_comp, f.incl_comm, Functor.map_comp]
      proj_comm := Action.hom_ext _ _ ((singularSpectrum.map_comp _ _).symm.trans
        ((congrArg (fun k => singularSpectrum.map (GSpectrum.Hom.hom k)) f.proj_comm).trans
          (singularSpectrum.map_comp _ _))) }
  map_id _ := PositivitySpan.Hom.ext ((GSpectrum.singularAction ℤˣ).map_id _)
    ((GSpectrum.singularAction ℤˣ).map_id _) (singularSpectrum.map_id _)
  map_comp _ _ := PositivitySpan.Hom.ext ((GSpectrum.singularAction ℤˣ).map_comp _ _)
    ((GSpectrum.singularAction ℤˣ).map_comp _ _) (singularSpectrum.map_comp _ _)

/-- The realisation of an equivariant map to a spectrum with the trivial action. -/
def realisationToTrivial {E : Action SSet.Spectrum.{0} ℤˣ} {Q : SSet.Spectrum.{0}}
    (f : E ⟶ (trivialAction ℤˣ).obj Q) :
    (GSpectrum.realisationAction ℤˣ).obj E ⟶
      (GSpectrum.trivial ℤˣ).obj (spectrumRealisation.obj Q) where
  hom := spectrumRealisation.map f.hom
  hom_act n g x := congrArg (fun k => SequentialSpectrum.Hom.app k n x)
    ((spectrumRealisation.map_comp _ _).symm.trans
      (congrArg spectrumRealisation.map ((f.comm g).trans (Category.comp_id _))))

/-- The realisation of a span. -/
def realisationSpan : PositivitySpan (trivialAction ℤˣ) ⥤
    PositivitySpan (GSpectrum.trivial ℤˣ) where
  obj X :=
    { bulk := (GSpectrum.realisationAction ℤˣ).obj X.bulk
      boundary := (GSpectrum.realisationAction ℤˣ).obj X.boundary
      positive := spectrumRealisation.obj X.positive
      incl := (GSpectrum.realisationAction ℤˣ).map X.incl
      proj := realisationToTrivial X.proj }
  map f :=
    { bulk := (GSpectrum.realisationAction ℤˣ).map f.bulk
      boundary := (GSpectrum.realisationAction ℤˣ).map f.boundary
      positive := spectrumRealisation.map f.positive
      incl_comm := by
        rw [← Functor.map_comp, f.incl_comm, Functor.map_comp]
      proj_comm := GSpectrum.hom_ext ((spectrumRealisation.map_comp _ _).symm.trans
        ((congrArg (fun k => spectrumRealisation.map (Action.Hom.hom k)) f.proj_comm).trans
          (spectrumRealisation.map_comp _ _))) }
  map_id _ := PositivitySpan.Hom.ext ((GSpectrum.realisationAction ℤˣ).map_id _)
    ((GSpectrum.realisationAction ℤˣ).map_id _) (spectrumRealisation.map_id _)
  map_comp _ _ := PositivitySpan.Hom.ext ((GSpectrum.realisationAction ℤˣ).map_comp _ _)
    ((GSpectrum.realisationAction ℤˣ).map_comp _ _) (spectrumRealisation.map_comp _ _)

/-- The unit of the adjunction. -/
def spanUnit (X : PositivitySpan (trivialAction ℤˣ)) :
    X ⟶ singularSpan.obj (realisationSpan.obj X) where
  bulk := (GSpectrum.realisationActionAdjunction ℤˣ).unit.app X.bulk
  boundary := (GSpectrum.realisationActionAdjunction ℤˣ).unit.app X.boundary
  positive := realisationUnit.app X.positive
  incl_comm := (GSpectrum.realisationActionAdjunction ℤˣ).unit.naturality X.incl
  proj_comm := Action.hom_ext _ _ (realisationUnit.naturality X.proj.hom)

theorem spanUnit_naturality {X X' : PositivitySpan (trivialAction ℤˣ)} (f : X ⟶ X') :
    f ≫ spanUnit X' = spanUnit X ≫ singularSpan.map (realisationSpan.map f) :=
  PositivitySpan.Hom.ext
    ((GSpectrum.realisationActionAdjunction ℤˣ).unit.naturality f.bulk)
    ((GSpectrum.realisationActionAdjunction ℤˣ).unit.naturality f.boundary)
    (realisationUnit.naturality f.positive)

/-- The counit of the adjunction. -/
def spanCounit (D : PositivitySpan (GSpectrum.trivial ℤˣ)) :
    realisationSpan.obj (singularSpan.obj D) ⟶ D where
  bulk := (GSpectrum.realisationActionAdjunction ℤˣ).counit.app D.bulk
  boundary := (GSpectrum.realisationActionAdjunction ℤˣ).counit.app D.boundary
  positive := realisationCounit.app D.positive
  incl_comm := (GSpectrum.realisationActionAdjunction ℤˣ).counit.naturality D.incl
  proj_comm := GSpectrum.hom_ext (realisationCounit.naturality D.proj.hom)

theorem spanCounit_naturality {D D' : PositivitySpan (GSpectrum.trivial ℤˣ)} (f : D ⟶ D') :
    realisationSpan.map (singularSpan.map f) ≫ spanCounit D' = spanCounit D ≫ f :=
  PositivitySpan.Hom.ext
    ((GSpectrum.realisationActionAdjunction ℤˣ).counit.naturality f.bulk)
    ((GSpectrum.realisationActionAdjunction ℤˣ).counit.naturality f.boundary)
    (realisationCounit.naturality f.positive)

theorem spanUnit_comp_spanCounit (X : PositivitySpan (trivialAction ℤˣ)) :
    realisationSpan.map (spanUnit X) ≫ spanCounit (realisationSpan.obj X) = 𝟙 _ :=
  PositivitySpan.Hom.ext
    ((GSpectrum.realisationActionAdjunction ℤˣ).left_triangle_components X.bulk)
    ((GSpectrum.realisationActionAdjunction ℤˣ).left_triangle_components X.boundary)
    (realisationAdjunction.left_triangle_components X.positive)

theorem spanUnit_comp_singularSpan (D : PositivitySpan (GSpectrum.trivial ℤˣ)) :
    spanUnit (singularSpan.obj D) ≫ singularSpan.map (spanCounit D) = 𝟙 _ :=
  PositivitySpan.Hom.ext
    ((GSpectrum.realisationActionAdjunction ℤˣ).right_triangle_components D.bulk)
    ((GSpectrum.realisationActionAdjunction ℤˣ).right_triangle_components D.boundary)
    (realisationAdjunction.right_triangle_components D.positive)

/-- **Realisation is left adjoint to the singular complex**, for spans. -/
def realisationSpanAdjunction : realisationSpan ⊣ singularSpan where
  unit :=
    { app := spanUnit
      naturality := fun _ _ f => spanUnit_naturality f }
  counit :=
    { app := spanCounit
      naturality := fun _ _ f => spanCounit_naturality f }
  left_triangle_components := spanUnit_comp_spanCounit
  right_triangle_components := spanUnit_comp_singularSpan

end FurtherNotions.TheorySpaces
