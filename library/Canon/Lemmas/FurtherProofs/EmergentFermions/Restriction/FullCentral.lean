/-
Central homomorphisms to all 1-morphisms between marked objects.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.UnitLift
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.Central
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.MarkedBraiding

/-!
# Central homomorphisms and all 1-morphisms between marked objects

Let `K` be a central homomorphism to the marked objects of a restriction. If the half-braidings of
its values extend to all 1-morphisms between marked objects, and if the cells of `K` are natural for
all these 1-morphisms, then `K` is a central homomorphism to the marked objects with all
1-morphisms. All cells and all other laws are those of `K`.

## Main definitions and results

* `FurtherProofs.EmergentFermions.Restriction.homomorphismBelow`: monoidal homomorphisms to marked
  objects, without the marks.
* `FurtherProofs.EmergentFermions.Restriction.fullCentral`: the central homomorphism.
* `FurtherProofs.EmergentFermions.Restriction.full_lift_fullCentral`,
  `FurtherProofs.EmergentFermions.Restriction.faithful_lift_fullCentral`: the 2-morphisms of the
  centre between values stay the same.
-/

universe x w v u w₁ v₁ u₁

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions.Restriction

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M} {R : Restriction.{x} MC}
  {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}

/-- A pseudofunctor to marked objects, without the marks. -/
def pseudofunctorBelow (F : Z ⥤ᵖ R.Obj) : Z ⥤ᵖ M where
  obj b := (F.obj b).obj
  map f := Hom.hom (F.map f)
  map₂ η := Cell.val (F.map₂ η)
  map₂_id f := congrArg Cell.val (F.map₂_id f)
  map₂_comp η θ := congrArg Cell.val (F.map₂_comp η θ)
  mapId b := isoBelow (F.mapId b)
  mapComp f g := isoBelow (F.mapComp f g)
  map₂_whisker_left f _ _ η := congrArg Cell.val (F.map₂_whisker_left f η)
  map₂_whisker_right η h := congrArg Cell.val (F.map₂_whisker_right η h)
  map₂_associator f g h := congrArg Cell.val (F.map₂_associator f g h)
  map₂_left_unitor f := congrArg Cell.val (F.map₂_left_unitor f)
  map₂_right_unitor f := congrArg Cell.val (F.map₂_right_unitor f)

/-- A monoidal homomorphism to marked objects, without the marks. -/
def homomorphismBelow (K : MonoidalHomomorphism MZ R.monoidal) : MonoidalHomomorphism MZ MC where
  toPseudofunctor := pseudofunctorBelow K.toPseudofunctor
  χ := Pseudofunctor.equivalenceOfApp
    (F := ((pseudofunctorBelow K.toPseudofunctor).prod
      (pseudofunctorBelow K.toPseudofunctor)).comp MC.tensor)
    (G := MZ.tensor.comp (pseudofunctorBelow K.toPseudofunctor))
    (fun X => belowEquivalence (appEquivalence K.χ X))
    (fun f => isoBelow (K.χ.hom.naturality f))
    (fun η => congrArg Cell.val (K.χ.hom.naturality_naturality η))
    (fun X => congrArg Cell.val (K.χ.hom.naturality_id X))
    (fun f g => congrArg Cell.val (K.χ.hom.naturality_comp f g))
  ι := belowEquivalence K.ι
  ω X Y W := isoBelow (K.ω X Y W)
  ω_naturality f g h := congrArg Cell.val (K.ω_naturality f g h)
  γ X := isoBelow (K.γ X)
  γ_naturality f := congrArg Cell.val (K.γ_naturality f)
  δ X := isoBelow (K.δ X)
  δ_naturality f := congrArg Cell.val (K.δ_naturality f)
  hta1 X Y W V := congrArg Cell.val (K.hta1 X Y W V)
  hta2 X Y := congrArg Cell.val (K.hta2 X Y)

/-- A monoidal homomorphism to marked objects, among all 1-morphisms between them. -/
def fullHomomorphism (K : MonoidalHomomorphism MZ R.monoidal) :
    MonoidalHomomorphism MZ R.full.monoidal :=
  (⟨fun _ => trivial, fun _ _ => trivial, fun _ _ => trivial, trivial, trivial⟩ :
    R.full.MonoidalLifts (homomorphismBelow K) fun z => (K.obj z).mark).homomorphism

/-- The half-braiding that an extension to all 1-morphisms gives. -/
def fullBraiding {X : R.Obj} {h : TwoHalfBraiding R.monoidal X}
    (q : (MarkedBraiding.ofHalfBraiding h).Extension) :
    TwoHalfBraiding R.full.monoidal ⟨X.obj, X.mark⟩ :=
  q.full.halfBraiding X.mark (fun _ => trivial) fun _ _ _ => trivial

/-- The squares of an extended half-braiding at the 1-morphisms of the class. -/
theorem fullBraiding_squares {X : R.Obj} {h : TwoHalfBraiding R.monoidal X}
    (q : (MarkedBraiding.ofHalfBraiding h).Extension) {y z : R.full.Obj} (f : y ⟶ z)
    (hf : R.Mem y.mark z.mark (Hom.hom (R := R.full) f)) : (fullBraiding q).squares f =
      iso (R := R.full) (isoBelow (R := R) (h.squares (x := ⟨y.obj, y.mark⟩)
        (x' := ⟨z.obj, z.mark⟩) ⟨Hom.hom (R := R.full) f, hf⟩)) :=
  Iso.ext (Cell.ext (congrArg Iso.hom (q.square_eq hf)))

variable {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} (K : CentralHomomorphism Br R.monoidal)
  (q : ∀ b, (MarkedBraiding.ofHalfBraiding (K.halfBraiding b)).Extension)

/-- The cells over the values on 1-morphisms. -/
def fullCell {b b' : Z} (f : b ⟶ b') : CellOver R.full.monoidal.toTensorAssociator
    (fullBraiding (q b)).app (fullBraiding (q b')).app
    ((fullHomomorphism K.toMonoidalHomomorphism).map f) :=
  fun y => iso (isoBelow (R := R) (K.cell f ⟨y.obj, y.mark⟩))

/-- The cells over the tensor comparisons. -/
def fullTensorLift (b b' : Z) : CellOver R.full.monoidal.toTensorAssociator
    (tensorFamily (fullBraiding (q b)).app (fullBraiding (q b')).app)
    (fullBraiding (q (MZ.tensorObj b b'))).app
    ((fullHomomorphism K.toMonoidalHomomorphism).χ.hom.app (b, b')) :=
  fun y => iso (isoBelow (R := R) (K.tensorLift b b' ⟨y.obj, y.mark⟩))

/-- The comparison of the braidings. -/
def fullComparison (b b' : Z) : CentralBraidingCell Br
    (fullHomomorphism K.toMonoidalHomomorphism) (fun b => fullBraiding (q b)) b b' :=
  iso (isoBelow (R := R) (K.u b b'))

section Laws

set_option backward.isDefEq.lazyWhnfCore false

private theorem cellMonoidal_fullCell {b b' : Z} (f : b ⟶ b') :
    CellMonoidal (fullBraiding (q b)).monoidality (fullBraiding (q b')).monoidality
      (fullCell K q f) := fun y z =>
  Cell.ext (congrArg (Cell.val (R := R)) (K.cell_monoidal f ⟨y.obj, y.mark⟩ ⟨z.obj, z.mark⟩))

private theorem fullCell_map₂ {b b' : Z} {f g : b ⟶ b'} (η : f ⟶ g) :
    CellCompatible (fullCell K q f) (fullCell K q g)
      ((fullHomomorphism K.toMonoidalHomomorphism).map₂ η) := fun y =>
  Cell.ext (congrArg (Cell.val (R := R)) (K.cell_map₂ η ⟨y.obj, y.mark⟩))

private theorem fullCell_id (b : Z) :
    CellCompatible (fullCell K q (𝟙 b)) (idCell (fullBraiding (q b)).app)
      ((fullHomomorphism K.toMonoidalHomomorphism).mapId b).hom := fun y =>
  Cell.ext (congrArg (Cell.val (R := R)) (K.cell_id b ⟨y.obj, y.mark⟩))

private theorem fullCell_comp {b b' b'' : Z} (f : b ⟶ b') (g : b' ⟶ b'') :
    CellCompatible (fullCell K q (f ≫ g)) (compCell (fullCell K q f) (fullCell K q g))
      ((fullHomomorphism K.toMonoidalHomomorphism).mapComp f g).hom := fun y =>
  Cell.ext (congrArg (Cell.val (R := R)) (K.cell_comp f g ⟨y.obj, y.mark⟩))

theorem cellMonoidal_fullTensorLift (b b' : Z) : CellMonoidal
    (tensorMonoidality R.full.monoidal.pentagonator (fullBraiding (q b)).monoidality
      (fullBraiding (q b')).monoidality)
    (fullBraiding (q (MZ.tensorObj b b'))).monoidality (fullTensorLift K q b b') := fun y z =>
  Cell.ext (congrArg (Cell.val (R := R))
    (K.tensorLift_monoidal b b' ⟨y.obj, y.mark⟩ ⟨z.obj, z.mark⟩))

private theorem fullTensorLift_square {b b' d d' : Z} (f : b ⟶ d) (g : b' ⟶ d') : CellCompatible
    (compCell (tensorCell (fullCell K q f) (fullCell K q g)) (fullTensorLift K q d d'))
    (compCell (fullTensorLift K q b b') (fullCell K q (MZ.tensorHom f g)))
    (tensorComparisonNat (fullHomomorphism K.toMonoidalHomomorphism).χ.hom f g).hom := fun y =>
  Cell.ext (congrArg (Cell.val (R := R)) (K.tensorLift_square f g ⟨y.obj, y.mark⟩))

private theorem fullTensorLift_assoc (a b d : Z) : CellCompatible
    (compCell (tensorCell (fullTensorLift K q a b) (idCell (fullBraiding (q d)).app))
      (compCell (fullTensorLift K q (MZ.tensorObj a b) d) (fullCell K q (MZ.assocApp a b d))))
    (compCell (associatorCell R.full.monoidal.pentagonator (fullBraiding (q a)).app
      (fullBraiding (q b)).app (fullBraiding (q d)).app)
      (compCell (tensorCell (idCell (fullBraiding (q a)).app) (fullTensorLift K q b d))
        (fullTensorLift K q a (MZ.tensorObj b d))))
    ((fullHomomorphism K.toMonoidalHomomorphism).ω a b d).hom := fun y =>
  Cell.ext (congrArg (Cell.val (R := R)) (K.tensorLift_assoc a b d ⟨y.obj, y.mark⟩))

private theorem fullComparison_naturality {b b' d d' : Z} (f : b ⟶ d) (g : b' ⟶ d') :
    R.full.monoidal.tensorHom ((fullHomomorphism K.toMonoidalHomomorphism).map f)
        ((fullHomomorphism K.toMonoidalHomomorphism).map g) ◁ (fullComparison K q d d').hom ≫
        (pasteNat (tensorComparisonNat (fullHomomorphism K.toMonoidalHomomorphism).χ.hom f g)
          ((fullHomomorphism K.toMonoidalHomomorphism).toPseudofunctor.mapSquare
            (Br.braiding.bNat f g))).hom =
      (pasteNat (crossSquare (fullBraiding (q b)).squares (fullCell K q f)
          ((fullHomomorphism K.toMonoidalHomomorphism).map g))
          (tensorComparisonNat (fullHomomorphism K.toMonoidalHomomorphism).χ.hom g f)).hom ≫
        (fullComparison K q b b').hom ▷
          (fullHomomorphism K.toMonoidalHomomorphism).map (MZ.tensorHom g f) := by
  have h := fullBraiding_squares (q b) ((fullHomomorphism K.toMonoidalHomomorphism).map g)
    (Hom.mem (K.map g))
  unfold crossSquare
  beta_reduce
  rw [h]
  exact Cell.ext (congrArg (Cell.val (R := R)) (K.u_naturality f g))

private theorem fullComparison_comm (b b' : Z) : CellCompatible
    (compCell (braidingCell (fullBraiding (q b)).squares (fullBraiding (q b)).monoidality
      (fullBraiding (q b')).app) (fullTensorLift K q b' b))
    (compCell (fullTensorLift K q b b') (fullCell K q (Br.braiding.bApp b b')))
    (fullComparison K q b b').hom := by
  intro y
  have h := fullBraiding_squares (q b) ((fullBraiding (q b')).app y)
    (Hom.mem ((K.halfBraiding b').app ⟨y.obj, y.mark⟩))
  unfold braidingCell compCell
  beta_reduce
  rw [h]
  exact Cell.ext (congrArg (Cell.val (R := R)) (K.u_comm b b' ⟨y.obj, y.mark⟩))

private theorem respectsFirstHexagon_full : RespectsFirstHexagon Br
    (fullHomomorphism K.toMonoidalHomomorphism) (fun b => fullBraiding (q b))
    (fullComparison K q) := by
  intro A B D
  have h := fullBraiding_squares (q A)
    ((fullHomomorphism K.toMonoidalHomomorphism).χ.hom.app (B, D)) (Hom.mem (K.χ.hom.app (B, D)))
  unfold centralHexagonA
  rw [h]
  exact Cell.ext (congrArg (Cell.val (R := R)) (K.hexagon₁ A B D))

private theorem respectsSecondHexagon_full : RespectsSecondHexagon Br
    (fullHomomorphism K.toMonoidalHomomorphism) (fun b => fullBraiding (q b)) (fullComparison K q)
    (fullTensorLift K q) := fun A B D =>
  Cell.ext (congrArg (Cell.val (R := R)) (K.hexagon₂ A B D))

end Laws

/-- **The central homomorphism to all 1-morphisms between marked objects.** -/
def fullCentral
    (hf : ∀ {b b' : Z} (f : b ⟶ b'), CellNatural (fullBraiding (q b)).squares
      (fullBraiding (q b')).squares (fullCell K q f))
    (ht : ∀ b b', CellNatural
      (tensorFamilySquares (fullBraiding (q b)).squares (fullBraiding (q b')).squares)
      (fullBraiding (q (MZ.tensorObj b b'))).squares (fullTensorLift K q b b')) :
    CentralHomomorphism Br R.full.monoidal where
  toMonoidalHomomorphism := fullHomomorphism K.toMonoidalHomomorphism
  halfBraiding b := fullBraiding (q b)
  cell := fullCell K q
  cell_natural := hf
  cell_monoidal := cellMonoidal_fullCell K q
  cell_map₂ := fullCell_map₂ K q
  cell_id := fullCell_id K q
  cell_comp := fullCell_comp K q
  tensorLift := fullTensorLift K q
  tensorLift_natural := ht
  tensorLift_monoidal := cellMonoidal_fullTensorLift K q
  tensorLift_square := fullTensorLift_square K q
  tensorLift_assoc := fullTensorLift_assoc K q
  liftsUnit := LiftLaws.liftsUnit ⟨hf, cellMonoidal_fullCell K q, fullCell_map₂ K q, fullCell_id K q,
    fullCell_comp K q, ht, cellMonoidal_fullTensorLift K q, fullTensorLift_square K q,
    fullTensorLift_assoc K q⟩
  u := fullComparison K q
  u_naturality := fullComparison_naturality K q
  u_comm := fullComparison_comm K q
  hexagon₁ := respectsFirstHexagon_full K q
  hexagon₂ := respectsSecondHexagon_full K q

variable {K q}
  {hf : ∀ {b b' : Z} (f : b ⟶ b'), CellNatural (fullBraiding (q b)).squares
    (fullBraiding (q b')).squares (fullCell K q f)}
  {ht : ∀ b b', CellNatural
    (tensorFamilySquares (fullBraiding (q b)).squares (fullBraiding (q b')).squares)
    (fullBraiding (q (MZ.tensorObj b b'))).squares (fullTensorLift K q b b')} {b b' : Z}

/-- The lift stays faithful. -/
theorem faithful_lift_fullCentral (h : (K.lift b b').Faithful) :
    ((fullCentral K q hf ht).lift b b').Faithful :=
  ⟨fun {_ _ _ _} e => h.map_injective (Subtype.ext (Cell.ext
    (congrArg (fun η => Cell.val (R := R.full) η.1) e)))⟩

/-- The lift stays full. -/
theorem full_lift_fullCentral (h : (K.lift b b').Full) :
    ((fullCentral K q hf ht).lift b b').Full :=
  ⟨fun {f g} η => by
    obtain ⟨θ, hθ⟩ := h.map_surjective (X := f) (Y := g) ⟨⟨Cell.val (R := R.full) η.1⟩, fun y =>
      Cell.ext (congrArg (Cell.val (R := R.full)) (η.2 ⟨y.obj, y.mark⟩))⟩
    exact ⟨θ, Subtype.ext (Cell.ext (congrArg (fun η => Cell.val (R := R) η.1) hθ))⟩⟩

end FurtherProofs.EmergentFermions.Restriction

end
