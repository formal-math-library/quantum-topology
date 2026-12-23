/-
Braided monoidal homomorphisms to half-braided objects are central homomorphisms.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.UnitLift
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Braided

/-!
# Forgetting half-braidings along a braided monoidal homomorphism

A braided monoidal homomorphism `G` to the half-braided objects of `C`, followed by the forgetful
homomorphism, is central: the half-braiding of its value at `b` is that of `G b`.

* `FurtherProofs.EmergentFermions.CentreLaws.centralOf`: the central homomorphism.
* `FurtherProofs.EmergentFermions.CentreLaws.respectsFirstHexagon_iff`,
  `FurtherProofs.EmergentFermions.CentreLaws.respectsSecondHexagon_iff`: the two hexagon
  conditions are the two axioms of a braided monoidal homomorphism.
-/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion TensorComparison
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {C : Type u} [Bicategory.{w, v} C] {MC : MonoidalBicategory C}
  {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}

/-- An invertible 2-morphism of the centre as one below. -/
abbrev isoVal {X Y : HalfBraided MC} {f g : X ⟶ Y} (e : f ≅ g) :
    TwoHalfBraiding.Hom.hom f ≅ TwoHalfBraiding.Hom.hom g where
  hom := e.hom.1
  inv := e.inv.1
  hom_inv_id := congrArg Subtype.val e.hom_inv_id
  inv_hom_id := congrArg Subtype.val e.inv_hom_id

/-- A pseudofunctor to half-braided objects, forgetting the half-braidings. -/
def below (F : Z ⥤ᵖ HalfBraided MC) : Z ⥤ᵖ C where
  obj b := (F.obj b).obj
  map f := TwoHalfBraiding.Hom.hom (F.map f)
  map₂ η := (F.map₂ η).1
  map₂_id f := congrArg Subtype.val (F.map₂_id f)
  map₂_comp η θ := congrArg Subtype.val (F.map₂_comp η θ)
  mapId b := isoVal (F.mapId b)
  mapComp f g := isoVal (F.mapComp f g)
  map₂_whisker_left f _ _ η := congrArg Subtype.val (F.map₂_whisker_left f η)
  map₂_whisker_right η h := congrArg Subtype.val (F.map₂_whisker_right η h)
  map₂_associator f g h := congrArg Subtype.val (F.map₂_associator f g h)
  map₂_left_unitor f := congrArg Subtype.val (F.map₂_left_unitor f)
  map₂_right_unitor f := congrArg Subtype.val (F.map₂_right_unitor f)

/-- An equivalence of half-braided objects as one below. -/
def equivalenceVal {X Y : HalfBraided MC} (e : Bicategory.Equivalence X Y) :
    Bicategory.Equivalence X.obj Y.obj where
  hom := TwoHalfBraiding.Hom.hom e.hom
  inv := TwoHalfBraiding.Hom.hom e.inv
  unit := isoVal e.unit
  counit := isoVal e.counit
  left_triangle := Iso.ext (congrArg Subtype.val (congrArg Iso.hom e.left_triangle))

namespace CentreLaws

variable (L : CentreLaws MC)

/-- The monoidal homomorphism below. -/
def belowHomomorphism (G : MonoidalHomomorphism MZ L.monoidal) : MonoidalHomomorphism MZ MC where
  toPseudofunctor := below G.toPseudofunctor
  χ := Pseudofunctor.equivalenceOfApp
    (F := ((below G.toPseudofunctor).prod (below G.toPseudofunctor)).comp MC.tensor)
    (G := MZ.tensor.comp (below G.toPseudofunctor))
    (fun X => equivalenceVal (appEquivalence G.χ X))
    (fun f => isoVal (G.χ.hom.naturality f))
    (fun η => congrArg Subtype.val (G.χ.hom.naturality_naturality η))
    (fun X => congrArg Subtype.val (G.χ.hom.naturality_id X))
    (fun f g => congrArg Subtype.val (G.χ.hom.naturality_comp f g))
  ι := equivalenceVal G.ι
  ω X Y W := isoVal (G.ω X Y W)
  ω_naturality f g h := congrArg Subtype.val (G.ω_naturality f g h)
  γ X := isoVal (G.γ X)
  γ_naturality f := congrArg Subtype.val (G.γ_naturality f)
  δ X := isoVal (G.δ X)
  δ_naturality f := congrArg Subtype.val (G.δ_naturality f)
  hta1 X Y W V := congrArg Subtype.val (G.hta1 X Y W V)
  hta2 X Y := congrArg Subtype.val (G.hta2 X Y)

section Hexagons

variable (G : MonoidalHomomorphism MZ L.monoidal) (u : ∀ X Y, BraidingCell G.χ.hom Br L.braided X Y)

/-- **The first hexagon condition is the first axiom of a braided monoidal homomorphism** to the
half-braided objects. -/
theorem respectsFirstHexagon_iff :
    RespectsFirstHexagon Br (L.belowHomomorphism G) (fun b => (G.obj b).braiding)
        (fun b b' => isoVal (u b b')) ↔
      ∀ X Y W, (bha1a G.χ.hom G.ω u X Y W).hom = (bha1b G.χ.hom G.ω u X Y W).hom := by
  refine forall_congr' fun X => forall_congr' fun Y => forall_congr' fun W => ?_
  unfold centralHexagonA
  rw [← crossSquare_idCell (h := (G.obj X).braiding)]
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- **The second hexagon condition is the second axiom of a braided monoidal homomorphism** to the
half-braided objects. -/
theorem respectsSecondHexagon_iff :
    RespectsSecondHexagon Br (L.belowHomomorphism G) (fun b => (G.obj b).braiding)
        (fun b b' => isoVal (u b b')) (fun b b' => TwoHalfBraiding.Hom.cell (G.χ.hom.app (b, b'))) ↔
      ∀ X Y W, (bha2a G.χ.hom G.ω u X Y W).hom = (bha2b G.χ.hom G.ω u X Y W).hom := by
  have e : (fun b b' => TwoHalfBraiding.Hom.cell (G.χ.hom.app (b, b')) :
      ∀ b b', CellOver MC.toTensorAssociator
        (tensorFamily (G.obj b).braiding.app (G.obj b').braiding.app)
        (G.obj (MZ.tensorObj b b')).braiding.app (TwoHalfBraiding.Hom.hom (G.χ.hom.app (b, b')))) =
      fun b b' x => crossSquare
        (L.tensorBraiding (G.obj b).braiding (G.obj b').braiding).squares
        (TwoHalfBraiding.Hom.cell (G.χ.hom.app (b, b'))) (𝟙 x) := by
    funext b b' x
    exact (crossSquare_id (h := L.tensorBraiding (G.obj b).braiding (G.obj b').braiding)
      (h' := (G.obj (MZ.tensorObj b b')).braiding)
      (TwoHalfBraiding.Hom.cell (G.χ.hom.app (b, b'))) x).symm
  refine (iff_of_eq (congrArg (RespectsSecondHexagon Br (L.belowHomomorphism G)
    (fun b => (G.obj b).braiding) (fun b b' => isoVal (u b b'))) e)).trans ?_
  exact forall_congr' fun X => forall_congr' fun Y => forall_congr' fun W =>
    ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

end Hexagons

variable (G : BraidedMonoidalHomomorphism Br L.braided)

/-- The cells of a homomorphism to half-braided objects lift the homomorphism below. -/
theorem liftLaws_below :
    LiftLaws (L.belowHomomorphism G.toMonoidalHomomorphism).toMonoidalHomomorphismData
      (fun b => (G.obj b).braiding) (fun f => TwoHalfBraiding.Hom.cell (G.map f))
      (fun b b' => TwoHalfBraiding.Hom.cell (G.χ.hom.app (b, b'))) where
  cell_natural f := TwoHalfBraiding.Hom.natural (G.map f)
  cell_monoidal f := TwoHalfBraiding.Hom.monoidal (G.map f)
  cell_map₂ η := (G.map₂ η).2
  cell_id b := (G.mapId b).hom.2
  cell_comp f g := (G.mapComp f g).hom.2
  tensorLift_natural b b' := TwoHalfBraiding.Hom.natural (G.χ.hom.app (b, b'))
  tensorLift_monoidal b b' := TwoHalfBraiding.Hom.monoidal (G.χ.hom.app (b, b'))
  tensorLift_square f g := (G.χ.hom.naturality (f ×ₘ g)).hom.2
  tensorLift_assoc a b d := (G.ω a b d).hom.2

/-- **A braided monoidal homomorphism to half-braided objects is a central homomorphism.** -/
def centralOf : CentralHomomorphism Br MC where
  toMonoidalHomomorphism := L.belowHomomorphism G.toMonoidalHomomorphism
  halfBraiding b := (G.obj b).braiding
  cell f := TwoHalfBraiding.Hom.cell (G.map f)
  tensorLift b b' := TwoHalfBraiding.Hom.cell (G.χ.hom.app (b, b'))
  __ := L.liftLaws_below G
  liftsUnit := (L.liftLaws_below G).liftsUnit
  u b b' := isoVal (G.u b b')
  u_naturality f g := congrArg Subtype.val (G.u_naturality f g)
  u_comm b b' := (G.u b b').hom.2
  hexagon₁ := (L.respectsFirstHexagon_iff G.toMonoidalHomomorphism G.u).2 G.bha1
  hexagon₂ := (L.respectsSecondHexagon_iff G.toMonoidalHomomorphism G.u).2 G.bha2

end CentreLaws

end FurtherProofs.EmergentFermions
end
