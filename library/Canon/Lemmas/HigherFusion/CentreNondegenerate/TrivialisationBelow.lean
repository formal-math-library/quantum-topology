/-
Objects of the sylleptic centre under a central homomorphism.
-/
import Canon.Lemmas.Bicategory.OverUnder
import Canon.Lemmas.TopologicalTheories.Fusion.Descent.Centre

/-!
# Images of the sylleptic centre

Let `K : Z ⟶ C` be a central homomorphism and `a` an object of the sylleptic centre of `Z`. The
double half-braidings of `K a` with the images of `K` have trivialisations under those of the double
braidings of `a`, and these are natural and compatible with tensor products. A 1-morphism between
objects of the sylleptic centre is compatible when its image commutes with them.

## Main definitions and results

* `HigherFusion.CentreNondegenerate.trivialisationBelow`: the trivialisations.
* `HigherFusion.CentreNondegenerate.trivialisationBelow_natural`,
  `HigherFusion.CentreNondegenerate.exists_trivialisationBelow_tensor`: their laws.
* `HigherFusion.CentreNondegenerate.isCompatible_iff_below`: compatible 1-morphisms.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory FarTopology.Fusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData
open scoped CategoryTheory.Prod

noncomputable section

namespace HigherFusion.CentreNondegenerate

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} {M : Type u₂} [Bicategory.{w₂, v₂} M] {C : MonoidalBicategory M}
  (K : CentralHomomorphism Br C) (a : SyllepticCentre Br)

/-- The trivialisation of the double half-braiding of the image under that of an object of the
sylleptic centre. -/
def trivialisationBelow (y : Z) :
    (K.halfBraiding a.obj).app (K.obj y) ≫ (K.halfBraiding y).app (K.obj a.obj) ≅ 𝟙 _ :=
  Pseudofunctor.under₂Iso (F := (Descent.hom K).toPseudofunctor) (isEquivalence_χ K a.obj y)
    ((Descent.hom K).toPseudofunctor.compOver (K.u a.obj y) (K.u y a.obj))
    ((Descent.hom K).toPseudofunctor.idOver ((Descent.hom K).χApp a.obj y)) (a.trivialisation y)

/-- It lies under the trivialisation. -/
theorem overCell_trivialisationBelow (y : Z) : (Descent.hom K).toPseudofunctor.OverCell
    ((Descent.hom K).toPseudofunctor.compOver (K.u a.obj y) (K.u y a.obj))
    ((Descent.hom K).toPseudofunctor.idOver ((Descent.hom K).χApp a.obj y))
    (trivialisationBelow K a y).hom (a.trivialisation y).hom :=
  Pseudofunctor.overCell_under₂ (F := (Descent.hom K).toPseudofunctor) (isEquivalence_χ K a.obj y)
    _ _ _

/-- The trivialisations of the image are natural. -/
theorem trivialisationBelow_natural {y y' : Z} (g : y ⟶ y') :
    (pasteNat ((K.halfBraiding a.obj).squares (K.map g)) (K.cell g (K.obj a.obj))).hom ≫
        (trivialisationBelow K a y).hom ▷ C.tensorHom (𝟙 (K.obj a.obj)) (K.map g) ≫ (λ_ _).hom =
      C.tensorHom (𝟙 (K.obj a.obj)) (K.map g) ◁ (trivialisationBelow K a y').hom ≫ (ρ_ _).hom := by
  have h := Descent.overCell_natural K (x := a.obj) (g := g) (overCell_trivialisationBelow K a y)
    (overCell_trivialisationBelow K a y')
  exact Pseudofunctor.OverCell.unique_under (F := (Descent.hom K).toPseudofunctor)
    (isEquivalence_χ K a.obj y') h.1 h.2 (a.natural g)

/-- The trivialisations of the image are compatible with tensor products. -/
theorem exists_trivialisationBelow_tensor (y z : Z) :
    ∃ T : (K.halfBraiding a.obj).app (C.tensorObj (K.obj y) (K.obj z)) ≫
        tensorFamily (K.halfBraiding y).app (K.halfBraiding z).app (K.obj a.obj) ≅ 𝟙 _,
      LegsComm (Bicategory.sqVPaste
          ((K.halfBraiding a.obj).squares ((Descent.hom K).χApp y z)).symm
          (K.tensorLift y z (K.obj a.obj)).symm) (Bicategory.unitSquare _) T.hom
          (trivialisationBelow K a (MZ.tensorObj y z)).hom ∧
        Descent.tensorCell C.toTensorAssociator (K.obj a.obj) (K.obj y) (K.obj z) T =
          Descent.factorsCell ((K.halfBraiding a.obj).monoidality (K.obj y) (K.obj z))
            (hexagonCell (K.halfBraiding y).app (K.halfBraiding z).app (K.obj a.obj))
            (trivialisationBelow K a y) (trivialisationBelow K a z) := by
  have hc : Bicategory.IsEquivalence (C.tensorHom (𝟙 (K.obj a.obj)) ((Descent.hom K).χApp y z)) :=
    SymBicatGeneral.isEquivalence_tensorHom C.toTensorAssociator (.id _) (isEquivalence_χ K y z)
  let n := Bicategory.sqVPaste ((K.halfBraiding a.obj).squares ((Descent.hom K).χApp y z)).symm
    (K.tensorLift y z (K.obj a.obj)).symm
  let t := trivialisationBelow K a (MZ.tensorObj y z)
  let T : (K.halfBraiding a.obj).app (C.tensorObj (K.obj y) (K.obj z)) ≫
      tensorFamily (K.halfBraiding y).app (K.halfBraiding z).app (K.obj a.obj) ≅ 𝟙 _ :=
    Pseudofunctor.under₂Iso (F := Pseudofunctor.id M) hc n (Bicategory.unitSquare _) t
  have hT : LegsComm n (Bicategory.unitSquare _) T.hom t.hom :=
    Pseudofunctor.overCell_under₂ (F := Pseudofunctor.id M) hc n (Bicategory.unitSquare _) t.hom
  refine ⟨T, hT, Pseudofunctor.OverCell.unique_under (Descent.isEquivalence_χLeft K a.obj y z)
    (Descent.overCell_tensorCell (H := Descent.hom K) (x := a.obj) (y := y) (z := z) _ _
      (Descent.overCell_outer K hT (overCell_trivialisationBelow K a (MZ.tensorObj y z))))
    (Descent.overCell_factorsCell (H := Descent.hom K) (x := a.obj) (y := y) (z := z)
      (Descent.outerRight K a.obj y z) (Descent.outerLeft K y z a.obj)
      (Descent.overCell_hexR K a.obj y z) (Descent.overCell_hexS K y z a.obj)
      (overCell_trivialisationBelow K a y) (overCell_trivialisationBelow K a z)) ?_⟩
  have h := a.tensor y z
  rwa [Descent.trivialiseTensor_eq, Descent.trivialiseFactors_eq] at h

variable {a} in
/-- **Compatible 1-morphisms** of the sylleptic centre are those whose images commute with the
trivialisations of the images. -/
theorem isCompatible_iff_below [∀ b b', (K.lift b b').Faithful] {b : SyllepticCentre Br}
    (f : a.obj ⟶ b.obj) : SyllepticCentre.IsCompatible a b f ↔
      ∀ y, (pasteNat (K.cell f (K.obj y)) ((K.halfBraiding y).squares (K.map f))).hom ≫
          (trivialisationBelow K a y).hom ▷ C.tensorHom (K.map f) (𝟙 (K.obj y)) ≫ (λ_ _).hom =
        C.tensorHom (K.map f) (𝟙 (K.obj y)) ◁ (trivialisationBelow K b y).hom ≫ (ρ_ _).hom := by
  refine forall_congr' fun y => ?_
  have h₁ := ((Descent.overCell_bNat_left K y f).pasteNat (Descent.overCell_bNat_right K y f)).comp
    (((overCell_trivialisationBelow K a y).whiskerRight (Descent.passSquare' K y f)).comp
      (Pseudofunctor.OverCell.leftUnitor_hom _))
  have h₂ := ((overCell_trivialisationBelow K b y).whiskerLeft (Descent.passSquare' K y f)).comp
    (Pseudofunctor.OverCell.rightUnitor_hom _)
  exact ⟨fun h => Pseudofunctor.OverCell.unique_under (F := (Descent.hom K).toPseudofunctor)
      (isEquivalence_χ K b.obj y) h₁ h₂ h,
    fun h => Descent.overCell_unique K (isEquivalence_χ K a.obj y) h₁ (h ▸ h₂)⟩

end HigherFusion.CentreNondegenerate

end
