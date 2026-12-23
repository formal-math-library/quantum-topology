import Canon.Lemmas.HigherFusion.FusionTwo.HalfBraidingNatural.BraidingCell
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.Squares

/-!
# The cocycle law is natural

Both sides of the cocycle law of a half-braiding are modifications in three variables.

## Main results

* `FurtherProofs.EmergentFermions.cocycleA_squareComm`
* `FurtherProofs.EmergentFermions.cocycleB_squareComm`
-/

universe w v u

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} {a : M}
  {h : BraidFamily S a} (n : FamilySquares S h) {x y z x' y' z' : M} (f : x ⟶ x') (g : y ⟶ y')
  (k : z ⟶ z')

/-- The square of the first side of the cocycle law. -/
abbrev cocycleSourceNat :=
  pasteNat (S.tensorNat (S.assocNat (𝟙 a) f g) (idNat k))
    (pasteNat (S.assocNat (𝟙 a) (S.tensorHom f g) k)
      (pasteNat (n (S.tensorHom (S.tensorHom f g) k))
        (pasteNat (S.assocNat (S.tensorHom f g) k (𝟙 a)) (S.assocNat f g (S.tensorHom k (𝟙 a))))))

/-- The square of the second side of the cocycle law. -/
abbrev cocycleTargetNat :=
  pasteNat (S.tensorNat (S.tensorNat (n f) (idNat g)) (idNat k))
    (pasteNat (S.tensorNat (S.assocNat f (𝟙 a) g) (idNat k))
      (pasteNat (S.assocNat f (S.tensorHom (𝟙 a) g) k)
        (pasteNat (S.tensorNat (idNat f) (S.assocNat (𝟙 a) g k))
          (pasteNat (S.tensorNat (idNat f) (n (S.tensorHom g k)))
            (S.tensorNat (idNat f) (S.assocNat g k (𝟙 a)))))))

variable {R : ∀ x y, MonoidalityCell S h x y}
  (hn : ∀ {b c b' c' : M} {u : b ⟶ b'} {v : c ⟶ c'} {f : b ⟶ c} {f' : b' ⟶ c'}
    (σ : u ≫ f' ≅ f ≫ v), SquareComm (pasteNat (n u) (S.tensorNat σ (idNat (𝟙 a))))
      (pasteNat (S.tensorNat (idNat (𝟙 a)) σ) (n v)) (n f).inv (n f').inv)
  (hR : ∀ {x y x' y' : M} (g : x ⟶ x') (g' : y ⟶ y'),
    SquareComm (pasteNat (S.assocNat (𝟙 a) g g')
        (pasteNat (n (S.tensorHom g g')) (S.assocNat g g' (𝟙 a))))
      (pasteNat (S.tensorNat (n g) (idNat g'))
        (pasteNat (S.assocNat g (𝟙 a) g') (S.tensorNat (idNat g) (n g'))))
      (R x y).hom (R x' y').hom) (π : Pentagonator S)

include hn hR in
/-- The first side of the cocycle law is natural. -/
theorem cocycleA_squareComm : SquareComm (cocycleSourceNat n f g k) (cocycleTargetNat n f g k)
    (cocycleA π n R x y z) (cocycleA π n R x' y' z') := by
  simp only [cocycleA, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom]
  repeat' first
    | simp only [Iso.refl_inv]
    | with_reducible exact SquareComm.refl _
    | with_reducible apply SquareComm.comp
    | with_reducible apply SquareComm.whiskerLeft
    | with_reducible apply SquareComm.whiskerRight
    | with_reducible exact SquareComm.associator_hom _ _ _
    | with_reducible exact SquareComm.associator_inv _ _ _
    | with_reducible exact SquareComm.leftUnitor_hom _
    | with_reducible exact SquareComm.leftUnitor_inv _
    | with_reducible exact SquareComm.rightUnitor_hom _
    | with_reducible exact (SquareComm.rightUnitor_hom _).inv (ρ_ _) (ρ_ _)
    | with_reducible exact S.tensorIdIso_squareComm
    | with_reducible exact S.tensorIdIso_inv_squareComm
    | with_reducible exact S.assocNat_squareComm _ _ _
    | with_reducible exact S.assocNat_inv_squareComm _ _ _
    | with_reducible exact π.app_squareComm _ _ _ _
    | with_reducible exact π.app_inv_squareComm _ _ _ _
    | with_reducible exact hn _
    | with_reducible exact hR _ _
    | with_reducible apply S.tensorHomIso_squareComm
    | with_reducible apply S.tensorHomIso_inv_squareComm

include hR in
/-- The second side of the cocycle law is natural. -/
theorem cocycleB_squareComm : SquareComm (cocycleSourceNat n f g k) (cocycleTargetNat n f g k)
    (cocycleB π R x y z) (cocycleB π R x' y' z') := by
  simp only [cocycleB, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.symm_hom,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, TensorAssociator.tensorRightIso3,
    TensorAssociator.tensorLeftIso3]
  repeat' first
    | simp only [Iso.refl_hom, Iso.symm_hom]
    | with_reducible exact SquareComm.refl _
    | with_reducible apply SquareComm.comp
    | with_reducible apply SquareComm.whiskerLeft
    | with_reducible apply SquareComm.whiskerRight
    | with_reducible exact SquareComm.associator_hom _ _ _
    | with_reducible exact SquareComm.associator_inv _ _ _
    | with_reducible exact SquareComm.leftUnitor_hom _
    | with_reducible exact SquareComm.leftUnitor_inv _
    | with_reducible exact SquareComm.rightUnitor_hom _
    | with_reducible exact (SquareComm.rightUnitor_hom _).inv (ρ_ _) (ρ_ _)
    | with_reducible exact S.tensorIdIso_squareComm
    | with_reducible exact S.tensorIdIso_inv_squareComm
    | with_reducible exact S.tensorator_squareComm _ _ _ _
    | with_reducible exact S.tensorator_inv_squareComm _ _ _ _
    | with_reducible exact S.assocNat_squareComm _ _ _
    | with_reducible exact S.assocNat_inv_squareComm _ _ _
    | with_reducible exact π.app_squareComm _ _ _ _
    | with_reducible exact π.app_inv_squareComm _ _ _ _
    | with_reducible exact hR _ _
    | with_reducible exact (hR _ _).inv _ _
    | with_reducible apply S.tensorHomIso_squareComm

end FurtherProofs.EmergentFermions

end
