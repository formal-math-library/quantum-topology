/-
Central homomorphisms as braided monoidal homomorphisms to the half-braided objects.
-/
import Canon.Lemmas.Bicategory.Presemisimple.ZeroObject
import Canon.Lemmas.FurtherNotions.FusionTwo.UnitUnique
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Braided
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.HomomorphismUnit

/-!
# The lift of a central homomorphism to the half-braided objects

A central homomorphism `K : Z → C` has half-braidings on its values, so it lifts to the half-braided
objects of `C`. The lift is compatible with tensor products and braidings by definition. So it is a
braided monoidal homomorphism as soon as the image of the unit is equivalent to the unit among
half-braided objects. For a Drinfeld centre this is clear, as every half-braided object is
equivalent to the lift of some object.

## Main definitions and results

* `FurtherProofs.EmergentFermions.CentreLaws.exists_isEquivalence_unit`: the image of the unit
  under a Drinfeld centre is equivalent to the unit.
* `FurtherProofs.EmergentFermions.CentreLaws.lift`: the lift as a braided monoidal homomorphism.
-/

universe w v u w₁ v₁ u₁

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FurtherNotions.UnitUnique
open FarTopology.Fusion.CentralHomomorphism (toHalfBraided)
open SymBicatGeneral (isEquivalence_tensorHom isEquivalence_pseudofunctor_map)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {C : Type u} [Bicategory.{w, v} C] {MC : MonoidalBicategory C}
  {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}

namespace CentreLaws

variable (L : CentreLaws MC) (K : CentralHomomorphism Br MC)

/-- The tensor comparison of a central homomorphism at half-braided objects. -/
def liftχ : Bicategory.Equivalence (((toHalfBraided K).prod (toHalfBraided K)).comp L.tensor)
    (MZ.tensor.comp (toHalfBraided K)) :=
  Pseudofunctor.equivalenceOfApp
    (fun X => equivalenceOver
      (X := L.tensor.obj ((toHalfBraided K).obj X.1, (toHalfBraided K).obj X.2))
      (Y := (toHalfBraided K).obj (MZ.tensorObj X.1 X.2)) (appEquivalence K.χ X)
      (K.tensorLift X.1 X.2) (K.tensorLift_natural X.1 X.2) (K.tensorLift_monoidal X.1 X.2))
    (fun f => HalfBraided.isoMk (K.χ.hom.naturality f) (K.tensorLift_square f.1 f.2))
    (fun η => Subtype.ext (K.χ.hom.naturality_naturality η))
    (fun X => Subtype.ext (K.χ.hom.naturality_id X))
    (fun f g => Subtype.ext (K.χ.hom.naturality_comp f g))

/-- The image of the unit under a Drinfeld centre is equivalent to the unit among half-braided
objects. -/
theorem exists_isEquivalence_unit (hK : K.IsDrinfeldCentre) :
    ∃ p : L.unitObj ⟶ (toHalfBraided K).obj MZ.tensorUnit.unit, Bicategory.IsEquivalence p := by
  obtain ⟨b, f, e, he⟩ := hK.exists_equivalence MC.tensorUnit.unit L.unitObj.braiding
  have hf : Bicategory.IsEquivalence (B := HalfBraided MC) (a := (toHalfBraided K).obj b)
      (b := L.unitObj) f := isEquivalence_of_below _ (he ▸ ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩)
  obtain ⟨g, hg, -, -⟩ := hf.exists_inverse
  obtain ⟨l, hl, -, -⟩ := (isEquivalence_lApp MZ.tensorUnit b).exists_inverse
  let e := appEquivalence (L.liftχ K) (MZ.tensorUnit.unit, b)
  exact ⟨_, hg.comp ((isEquivalence_pseudofunctor_map (toHalfBraided K) hl).comp
    (.comp ⟨e.hom, ⟨e.counit.symm⟩, ⟨e.unit.symm⟩⟩
      ((isEquivalence_tensorHom L.tensorAssociator (.id _) hf).comp
        (isEquivalence_rApp L.tensorUnit _))))⟩

/-- The unit comparison of the lift of a Drinfeld centre. -/
def liftUnit (hK : K.IsDrinfeldCentre) :
    Bicategory.Equivalence L.unitObj ((toHalfBraided K).obj MZ.tensorUnit.unit) :=
  .mkOfAdjointifyCounit (L.exists_isEquivalence_unit K hK).choose_spec.choose_spec.1.some
    (L.exists_isEquivalence_unit K hK).choose_spec.choose_spec.2.some

/-- The lift of a central homomorphism to the half-braided objects as a monoidal homomorphism, for
an equivalence of the unit with the image of the unit. -/
def liftMonoidal (e : Bicategory.Equivalence L.unitObj ((toHalfBraided K).obj MZ.tensorUnit.unit)) :
    MonoidalHomomorphism MZ L.monoidal :=
  homomorphismOfTensor (F := toHalfBraided K) (L.liftχ K) e
    (fun X Y W => HalfBraided.isoMk (K.ω X Y W) (K.tensorLift_assoc X Y W))
    (fun f g h => Subtype.ext (K.ω_naturality f g h))
    (fun X Y W V => Subtype.ext (K.hta1 X Y W V))

/-- The square of the braiding at the tensor comparison and an identity is the cell of the tensor
comparison. -/
theorem crossSquare_tensorLift_id (b b' : Z) (x : C) :
    crossSquare (L.tensorBraiding (K.halfBraiding b) (K.halfBraiding b')).squares
        (h' := (K.halfBraiding (MZ.tensorObj b b')).app) (K.tensorLift b b') (𝟙 x) =
      K.tensorLift b b' x :=
  crossSquare_id (h := L.tensorBraiding (K.halfBraiding b) (K.halfBraiding b'))
    (h' := K.halfBraiding (MZ.tensorObj b b')) (K.tensorLift b b') x

/-- **The lift of a central homomorphism to the half-braided objects.** -/
def lift (e : Bicategory.Equivalence L.unitObj ((toHalfBraided K).obj MZ.tensorUnit.unit)) :
    BraidedMonoidalHomomorphism Br L.braided where
  toMonoidalHomomorphism := L.liftMonoidal K e
  u X Y := HalfBraided.isoMk (K.u X Y) (K.u_comm X Y)
  u_naturality f g := Subtype.ext (K.u_naturality f g)
  bha1 X Y W := by
    have h := K.hexagon₁ X Y W
    unfold centralHexagonA at h
    rw [← crossSquare_idCell (h := K.halfBraiding X) (K.χ.hom.app (Y, W))] at h
    exact Subtype.ext h
  bha2 X Y W := by
    have h := K.hexagon₂ X Y W
    unfold centralHexagonC at h
    rw [← L.crossSquare_tensorLift_id K X Y (K.obj W)] at h
    exact Subtype.ext h

end CentreLaws

end FurtherProofs.EmergentFermions
end
