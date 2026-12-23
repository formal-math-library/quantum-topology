import Canon.Lemmas.Bicategory.MonoidalTransformationUnit
import Canon.Lemmas.Bicategory.TensorSquares
import Canon.Lemmas.TopologicalTheories.Fusion.Descent.Factors

/-!
# Trivialised double passages are natural

A double passage of `x` past `y ⊗ z` is trivialised at once, or factor by factor through two hexagon
cells. Along 1-morphisms of `x`, `y` and `z` the second trivialisation is natural if its
constituents are, and the first one is natural only if the trivialisation inside it is.

## Main results

* `FurtherProofs.EmergentFermions.squareComm_factorsCell`
* `FurtherProofs.EmergentFermions.squareComm_of_tensorCell`
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M}

section Double

variable {a b a' b' y y' : M} {u : a ⟶ a'} {v : b ⟶ b'} {f : a ⟶ b} {g : b ⟶ a} {f' : a' ⟶ b'}
  {g' : b' ⟶ a'} {n : u ≫ f' ≅ f ≫ v} {m : v ≫ g' ≅ g ≫ u} {t : f ≫ g ≅ 𝟙 a}
  {t' : f' ≫ g' ≅ 𝟙 a'}

/-- A trivialised composite tensored on the left is natural. -/
theorem squareComm_leftDouble (p : y ⟶ y')
    (h : SquareComm (pasteNat n m) (idNat u) t.hom t'.hom) :
    SquareComm (pasteNat (S.tensorNat (idNat p) n) (S.tensorNat (idNat p) m))
      (idNat (S.tensorHom p u))
      ((leftComp y f g).inv ≫ leftMap₂ y t.hom ≫ (S.tensorIdIso y a).hom)
      ((leftComp y' f' g').inv ≫ leftMap₂ y' t'.hom ≫ (S.tensorIdIso y' a').hom) := by
  rw [Descent.leftComp_eq, Descent.leftComp_eq]
  simp only [Iso.trans_inv, Iso.symm_inv]
  exact ((S.tensorator_squareComm _ _ _ _).comp
    (S.tensorHomIso_inv_squareComm (e := (ρ_ _).symm) (e' := (ρ_ _).symm) (f := Iso.refl _)
      (f' := Iso.refl _) (SquareComm.rightUnitor_hom _) (SquareComm.refl _))).comp
    ((S.tensorNat_squareComm (SquareComm.refl _) h).comp S.tensorIdIso_squareComm)

/-- A trivialised composite tensored on the right is natural. -/
theorem squareComm_rightDouble (p : y ⟶ y')
    (h : SquareComm (pasteNat n m) (idNat u) t.hom t'.hom) :
    SquareComm (pasteNat (S.tensorNat n (idNat p)) (S.tensorNat m (idNat p)))
      (idNat (S.tensorHom u p))
      ((rightComp f g y).inv ≫ rightMap₂ t.hom y ≫ (S.tensorIdIso a y).hom)
      ((rightComp f' g' y').inv ≫ rightMap₂ t'.hom y' ≫ (S.tensorIdIso a' y').hom) := by
  rw [Descent.rightComp_eq, Descent.rightComp_eq]
  simp only [Iso.trans_inv, Iso.symm_inv]
  exact ((S.tensorator_squareComm _ _ _ _).comp
    (S.tensorHomIso_inv_squareComm (f := (λ_ _).symm) (f' := (λ_ _).symm) (e := Iso.refl _)
      (e' := Iso.refl _) (SquareComm.refl _) (SquareComm.leftUnitor_hom _))).comp
    ((S.tensorNat_squareComm h (SquareComm.refl _)).comp S.tensorIdIso_squareComm)

end Double

variable {x x' y y' z z' : M} {g : x ⟶ x'} {p : y ⟶ y'} {q : z ⟶ z'}
  {P : S.tensorObj x (S.tensorObj y z) ⟶ S.tensorObj (S.tensorObj y z) x}
  {Q : S.tensorObj (S.tensorObj y z) x ⟶ S.tensorObj x (S.tensorObj y z)}
  {P' : S.tensorObj x' (S.tensorObj y' z') ⟶ S.tensorObj (S.tensorObj y' z') x'}
  {Q' : S.tensorObj (S.tensorObj y' z') x' ⟶ S.tensorObj x' (S.tensorObj y' z')}

/-- A trivialised double passage is natural if it is so between the associators. -/
theorem squareComm_of_tensorCell {N : S.tensorHom g (S.tensorHom p q) ≫ P' ≫ Q' ≅
      (P ≫ Q) ≫ S.tensorHom g (S.tensorHom p q)} {T : P ≫ Q ≅ 𝟙 _} {T' : P' ≫ Q' ≅ 𝟙 _}
    (h : SquareComm (pasteNat (S.assocNat g p q) (pasteNat N (S.assocInvNat g p q)))
      (idNat (S.tensorHom (S.tensorHom g p) q)) (Descent.tensorCell S x y z T)
      (Descent.tensorCell S x' y' z' T')) :
    SquareComm N (idNat _) T.hom T'.hom := by
  have e (x y z : M) {P : S.tensorObj x (S.tensorObj y z) ⟶ S.tensorObj (S.tensorObj y z) x}
      {Q : S.tensorObj (S.tensorObj y z) x ⟶ S.tensorObj x (S.tensorObj y z)} (T : P ≫ Q ≅ 𝟙 _) :
      Descent.tensorCell S x y z T = S.assocApp x y z ◁ (T.hom ▷ S.assocInvApp x y z) ≫
        (whiskerLeftIso (S.assocApp x y z) (λ_ _) ≪≫ (S.assocUnitIso x y z).symm).hom := by
    simp [Descent.tensorCell, bicategoricalComp]
  rw [e, e] at h
  exact SquareComm.of_whiskerRight (S.assocInvNat g p q) (S.assocCounitIso x' y' z') <|
    SquareComm.of_whiskerLeft (S.assocNat g p q) (S.assocCounitIso x y z) <|
    SquareComm.of_comp_right ((SquareComm.whiskerLeft _ (SquareComm.leftUnitor_hom _)).comp
      (S.assocUnitIso_inv_squareComm _ _ _)) h

variable {bxy : S.tensorObj x y ⟶ S.tensorObj y x} {byx : S.tensorObj y x ⟶ S.tensorObj x y}
  {bxz : S.tensorObj x z ⟶ S.tensorObj z x} {bzx : S.tensorObj z x ⟶ S.tensorObj x z}
  {bxy' : S.tensorObj x' y' ⟶ S.tensorObj y' x'} {byx' : S.tensorObj y' x' ⟶ S.tensorObj x' y'}
  {bxz' : S.tensorObj x' z' ⟶ S.tensorObj z' x'} {bzx' : S.tensorObj z' x' ⟶ S.tensorObj x' z'}
  {nP : S.tensorHom g (S.tensorHom p q) ≫ P' ≅ P ≫ S.tensorHom (S.tensorHom p q) g}
  {nQ : S.tensorHom (S.tensorHom p q) g ≫ Q' ≅ Q ≫ S.tensorHom g (S.tensorHom p q)}
  {nxy : S.tensorHom g p ≫ bxy' ≅ bxy ≫ S.tensorHom p g}
  {nyx : S.tensorHom p g ≫ byx' ≅ byx ≫ S.tensorHom g p}
  {nxz : S.tensorHom g q ≫ bxz' ≅ bxz ≫ S.tensorHom q g}
  {nzx : S.tensorHom q g ≫ bzx' ≅ bzx ≫ S.tensorHom g q}
  {ty : bxy ≫ byx ≅ 𝟙 _} {tz : bxz ≫ bzx ≅ 𝟙 _} {ty' : bxy' ≫ byx' ≅ 𝟙 _}
  {tz' : bxz' ≫ bzx' ≅ 𝟙 _}
  {R : S.assocApp x y z ≫ P ≫ S.assocApp y z x ≅
    S.tensorHom bxy (𝟙 z) ≫ S.assocApp y x z ≫ S.tensorHom (𝟙 y) bxz}
  {R' : S.assocApp x' y' z' ≫ P' ≫ S.assocApp y' z' x' ≅
    S.tensorHom bxy' (𝟙 z') ≫ S.assocApp y' x' z' ≫ S.tensorHom (𝟙 y') bxz'}
  {V : S.assocInvApp y z x ≫ Q ≫ S.assocInvApp x y z ≅
    S.tensorHom (𝟙 y) bzx ≫ S.assocInvApp y x z ≫ S.tensorHom byx (𝟙 z)}
  {V' : S.assocInvApp y' z' x' ≫ Q' ≫ S.assocInvApp x' y' z' ≅
    S.tensorHom (𝟙 y') bzx' ≫ S.assocInvApp y' x' z' ≫ S.tensorHom byx' (𝟙 z')}

/-- A double passage trivialised factor by factor is natural. -/
theorem squareComm_factorsCell
    (hR : SquareComm (pasteNat (S.assocNat g p q) (pasteNat nP (S.assocNat p q g)))
      (pasteNat (S.tensorNat nxy (idNat q))
        (pasteNat (S.assocNat p g q) (S.tensorNat (idNat p) nxz))) R.hom R'.hom)
    (hV : SquareComm (pasteNat (S.assocInvNat p q g) (pasteNat nQ (S.assocInvNat g p q)))
      (pasteNat (S.tensorNat (idNat p) nzx)
        (pasteNat (S.assocInvNat p g q) (S.tensorNat nyx (idNat q)))) V.hom V'.hom)
    (hy : SquareComm (pasteNat nxy nyx) (idNat _) ty.hom ty'.hom)
    (hz : SquareComm (pasteNat nxz nzx) (idNat _) tz.hom tz'.hom) :
    SquareComm (pasteNat (S.assocNat g p q) (pasteNat (pasteNat nP nQ) (S.assocInvNat g p q)))
      (idNat (S.tensorHom (S.tensorHom g p) q)) (Descent.factorsCell R V ty tz)
      (Descent.factorsCell R' V' ty' tz') := by
  simp only [Descent.factorsCell, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat' first
    | with_reducible exact SquareComm.refl _
    | with_reducible exact squareComm_leftDouble _ hz
    | with_reducible exact squareComm_rightDouble _ hy
    | with_reducible exact hR
    | with_reducible exact hV
    | with_reducible exact S.assocUnitIso_squareComm _ _ _
    | with_reducible exact S.assocUnitIso_inv_squareComm _ _ _
    | with_reducible exact SquareComm.associator_hom _ _ _
    | with_reducible exact SquareComm.associator_inv _ _ _
    | with_reducible exact SquareComm.leftUnitor_hom _
    | with_reducible exact SquareComm.leftUnitor_inv _
    | with_reducible exact SquareComm.rightUnitor_hom _
    | with_reducible exact (SquareComm.rightUnitor_hom _).inv (ρ_ _) (ρ_ _)
    | with_reducible apply SquareComm.comp
    | with_reducible apply SquareComm.whiskerLeft
    | with_reducible apply SquareComm.whiskerRight

end FurtherProofs.EmergentFermions
