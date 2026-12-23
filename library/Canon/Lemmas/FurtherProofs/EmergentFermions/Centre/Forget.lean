/-
The forgetful monoidal homomorphism from half-braided objects.
-/
import Canon.Lemmas.Bicategory.IdentityHomomorphism
import Canon.Lemmas.Bicategory.IdentityHomomorphismHTA2
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Monoidal

/-!
# Forgetting half-braidings

* `FurtherProofs.EmergentFermions.CentreLaws.forget`: the forgetful homomorphism from
  half-braided objects is monoidal; its cells are those of the identity of `C`.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions.CentreLaws

variable {C : Type u} [Bicategory.{w, v} C] {MC : MonoidalBicategory C} (L : CentreLaws MC)

/-- The identity homomorphism, whose cells are those of the forgetful homomorphism. -/
abbrev idData (MC : MonoidalBicategory C) := SymBicatId.monoidalId MC.tensorUnit

/-- The cells of the forgetful homomorphism. -/
def forgetData : MonoidalHomomorphismData L.monoidal.tensorUnit MC.tensorUnit where
  toPseudofunctor := HalfBraided.forget MC
  χ := Pseudofunctor.equivalenceOfApp
    (F := ((HalfBraided.forget MC).prod (HalfBraided.forget MC)).comp MC.tensor)
    (G := L.tensor.comp (HalfBraided.forget MC))
    (fun X => Bicategory.Equivalence.id (MC.tensorObj X.1.obj X.2.obj))
    (fun f => (idData MC).χ.hom.naturality (pair f.1 f.2))
    (fun η => (idData MC).χ.hom.naturality_naturality (pair₂ η.1 η.2))
    (fun X => (idData MC).χ.hom.naturality_id (X.1.obj, X.2.obj))
    (fun f g => (idData MC).χ.hom.naturality_comp (pair f.1 f.2) (pair g.1 g.2))
  ι := (idData MC).ι
  ω X Y Z := (idData MC).ω X.obj Y.obj Z.obj
  ω_naturality f g h := (idData MC).ω_naturality (TwoHalfBraiding.Hom.hom f)
    (TwoHalfBraiding.Hom.hom g) (TwoHalfBraiding.Hom.hom h)
  γ X := (idData MC).γ X.obj
  γ_naturality f := (idData MC).γ_naturality (TwoHalfBraiding.Hom.hom f)
  δ X := (idData MC).δ X.obj
  δ_naturality f := (idData MC).δ_naturality (TwoHalfBraiding.Hom.hom f)

/-- **The forgetful monoidal homomorphism.** -/
def forget : MonoidalHomomorphism L.monoidal MC :=
  MonoidalHomomorphism.ofData L.forgetData
    (fun X Y Z W => SymBicatId.monoidalId_hta1 MC X.obj Y.obj Z.obj W.obj)
    (fun X Y => SymBicatId.monoidalId_hta2 MC X.obj Y.obj)

end FurtherProofs.EmergentFermions.CentreLaws
end
