/-
The cell of an associator of half-braided endofunctors, at an object.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.AssociatorCell
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.Monoidal
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.CompositionMonoidality
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.TensorBraidingReading

/-!
# Associators of half-braided endofunctors at an object

The two bracketings of a threefold tensor product of half-braided endofunctors pass an endofunctor
through the same composite. At an object the cell of the associator is an identity between the two
readings of it.

* `FurtherProofs.EmergentFermions.reads_endAssociatorCell`: the cell.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

open HigherFusion.LinearModuleEnd (cellApp cellIso)
open FarTopology.Fusion.OppEnd (readLeft readRight cohIso cohIso_inv)

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- A chain of factors that reads as an identity, with the units removed from its source. -/
theorem core_readsPre {p q r : Q} {f : p ⟶ q} {g : q ⟶ r} {z : p ⟶ r} {T T' : p ⟶ r} {η : T ⟶ T'}
    {t : T ≅ 𝟙 p ≫ f ≫ 𝟙 q ≫ g ≫ 𝟙 r} {t' : T' ≅ 𝟙 p ≫ f ≫ 𝟙 q ≫ g ≫ 𝟙 r} {e : T ≅ z}
    (ν : z ≅ f ≫ g) (he : e ≪≫ ν = t ≪≫ readDrop f g) (h : Reads η t t' (𝟙 _)) :
    Reads η e t' (𝟙 z ⊗≫ ν.hom ⊗≫ 𝟙 (𝟙 p ≫ f ≫ 𝟙 q ≫ g ≫ 𝟙 r)) := by
  have e' : (readDrop f g).hom ≫ (𝟙 (f ≫ g) ⊗≫ 𝟙 (𝟙 p ≫ f ≫ 𝟙 q ≫ g ≫ 𝟙 r)) = 𝟙 _ := by
    simp only [readDrop, Iso.trans_hom, whiskerLeftIso_hom]
    bicategory
  have e'' : e.hom ≫ (𝟙 z ⊗≫ ν.hom ⊗≫ 𝟙 (𝟙 p ≫ f ≫ 𝟙 q ≫ g ≫ 𝟙 r)) =
      (e ≪≫ ν).hom ≫ (𝟙 (f ≫ g) ⊗≫ 𝟙 (𝟙 p ≫ f ≫ 𝟙 q ≫ g ≫ 𝟙 r)) := by
    rw [Iso.trans_hom]
    bicategory
  unfold Reads at h ⊢
  rw [h, e'', he, Iso.trans_hom, Category.assoc, e']

/-- The inverse of the factors of an image, joined. -/
theorem core_readsJoin {p q r : Q} {f : p ⟶ q} {g : q ⟶ r} {z : p ⟶ r} {T T' : p ⟶ r}
    {μ : T ≅ T'} {t : T ≅ z} {t' : T' ≅ 𝟙 p ≫ f ≫ 𝟙 q ≫ g ≫ 𝟙 r} (c : z ≅ f ≫ g)
    (h : Reads μ.hom t t' (𝟙 z ⊗≫ c.hom ⊗≫ 𝟙 (𝟙 p ≫ f ≫ 𝟙 q ≫ g ≫ 𝟙 r))) :
    Reads μ.inv t' (t ≪≫ c) (𝟙 (𝟙 p ≫ f ≫ 𝟙 q ≫ g ≫ 𝟙 r) ⊗≫ 𝟙 (f ≫ g)) := by
  have e : (𝟙 z ⊗≫ c.hom ⊗≫ 𝟙 (𝟙 p ≫ f ≫ 𝟙 q ≫ g ≫ 𝟙 r)) ≫
      (𝟙 (𝟙 p ≫ f ≫ 𝟙 q ≫ g ≫ 𝟙 r) ⊗≫ 𝟙 (f ≫ g)) = c.hom := by
    bicategory
  unfold Reads at h ⊢
  rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, e, Iso.trans_hom]

/-- A read cell between ends read further. -/
theorem core_readsFurtherEnds {p q : Q} {T₀ : p ⟶ p} {T' : q ⟶ q} {Rf Lf U V E : p ⟶ q}
    {r₀ : T₀ ≅ 𝟙 p} {l₀ : T' ≅ 𝟙 q} {u : Rf ≅ U} {v : Lf ≅ V} {u' : U ≅ E} {v' : V ≅ E}
    {κ : T₀ ≫ Rf ⟶ Lf ≫ T'} {η' : 𝟙 p ≫ U ⟶ V ≫ 𝟙 q}
    (hκ : Reads κ (readComp r₀ u) (readComp v l₀) η')
    (hη : η' ≫ v'.hom ▷ 𝟙 q ≫ (ρ_ E).hom = 𝟙 p ◁ u'.hom ≫ (λ_ E).hom) :
    Reads κ (readComp r₀ (u ≪≫ u')) (readComp (v ≪≫ v') l₀) ((λ_ E).hom ≫ (ρ_ E).inv) := by
  have hη' : η' ≫ v'.hom ▷ 𝟙 q = 𝟙 p ◁ u'.hom ≫ (λ_ E).hom ≫ (ρ_ E).inv := by
    rw [← reassoc_of% hη]; simp
  unfold Reads at hκ ⊢
  simp only [readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc] at hκ ⊢
  rw [← hη', ← reassoc_of% hκ, whisker_exchange]

/-- The cell of an associator against the readings of the two sides. -/
theorem core_associatorEnds {p₀ p₁ p₂ p₃ : Q} {E₁ : p₀ ⟶ p₁} {E₂ : p₁ ⟶ p₂} {EL : p₀ ⟶ p₂}
    (E₃ : p₂ ⟶ p₃) (ν : EL ≅ E₁ ≫ E₂) :
    (𝟙 (𝟙 p₀ ≫ 𝟙 p₀ ≫ EL ≫ 𝟙 p₂ ≫ E₃ ≫ 𝟙 p₃) ⊗≫ ν.hom ▷ E₃ ⊗≫
        𝟙 ((𝟙 p₀ ≫ E₁ ≫ 𝟙 p₁ ≫ (E₂ ≫ E₃) ≫ 𝟙 p₃) ≫ 𝟙 p₃)) ≫
      (λ_ _ ≪≫ whiskerLeftIso E₁ (λ_ _ ≪≫ ρ_ (E₂ ≫ E₃)) ≪≫ (α_ _ _ _).symm).hom ▷ 𝟙 p₃ ≫
        (ρ_ ((E₁ ≫ E₂) ≫ E₃)).hom =
    𝟙 p₀ ◁ (λ_ _ ≪≫ whiskerLeftIso EL (λ_ _ ≪≫ ρ_ E₃) ≪≫ whiskerRightIso ν E₃).hom ≫
      (λ_ ((E₁ ≫ E₂) ≫ E₃)).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  bicategory

/-- Whiskering an identity at the end of a comparison changes nothing. -/
theorem core_transReflWhisker {p q r : Q} {f f' f'' : p ⟶ r} {g : p ⟶ q} {h : q ⟶ r} (x : f ≅ f')
    (y : f' ≅ f'') (z : f'' ≅ g ≫ h) :
    x ≪≫ y ≪≫ z ≪≫ whiskerRightIso (Iso.refl g) h = x ≪≫ y ≪≫ z :=
  Iso.ext (by simp)

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}

variable (L : CentreLaws (LinearModuleEnd.monoidal k A))
  (P Q R : HalfBraided (LinearModuleEnd.monoidal k A)) (X : LinearModuleEnd k A) (m : M)

set_option maxHeartbeats 1000000 in
/-- **The cell of an associator of composition reads as an identity** between the readings of the
two bracketings of a threefold composite half-braiding. -/
theorem reads_endAssociatorCell :
    Reads (cellApp k A (associatorCell (LinearModuleEnd.monoidal k A).pentagonator P.braiding.app
        Q.braiding.app R.braiding.app X).hom m)
      (readComp (readLeft k A X ((LinearModuleEnd.monoidal k A).assocApp P.obj Q.obj R.obj) m ≪≫
          X.1.mapId _)
        (readTensorBraiding P (L.tensor.obj (Q, R)) X m ≪≫
          whiskerRightIso (readTensorBraiding Q R X (P.obj.1.obj m)) _))
      (readComp (readTensorBraiding (L.tensor.obj (P, Q)) R X m ≪≫
          whiskerLeftIso _ (R.obj.1.map₂Iso (readTensorBraiding P Q X m) ≪≫ R.obj.1.mapComp _ _) ≪≫
            (α_ _ _ _).symm)
        (readRight k A ((LinearModuleEnd.monoidal k A).assocApp P.obj Q.obj R.obj) X m ≪≫
          readEndAssoc k A P.obj Q.obj R.obj (X.1.obj m)))
      ((λ_ _).hom ≫ (ρ_ _).inv) := by
  let E := LinearModuleEnd.monoidal k A
  let S := E.toTensorAssociator
  let a := P.obj
  let b := Q.obj
  let c := R.obj
  let n := a.1.obj m
  let E₁ := (R.braiding.app X).hom.trans.app (b.1.obj n)
  let E₂ := c.1.map ((Q.braiding.app X).hom.trans.app n)
  let E₃ := c.1.map (b.1.map ((P.braiding.app X).hom.trans.app m))
  let f₁ : (S.assocApp b c X).hom.trans.app n ≅ 𝟙 _ := Iso.refl _
  let f₂ := readRight k A (R.braiding.app X) b n
  let f₃ := readInvAssoc k A b X c n
  let f₄ := readLeft k A c (Q.braiding.app X) n
  let f₅ : (S.assocApp X b c).hom.trans.app n ≅ 𝟙 _ := Iso.refl _
  have hL₀ := (reads_endLeftComp k A a (S.assocApp b c X)
      (S.tensorHom (𝟙 b) (R.braiding.app X) ≫ S.assocInvApp b X c ≫
        S.tensorHom (Q.braiding.app X) (𝟙 c) ≫ S.assocApp X b c) m f₁
      (readComp f₂ (readComp f₃ (readComp f₄ f₅)))).comp
    (Reads.whiskerLeft ((reads_endLeftComp k A a (S.tensorHom (𝟙 b) (R.braiding.app X))
        (S.assocInvApp b X c ≫ S.tensorHom (Q.braiding.app X) (𝟙 c) ≫ S.assocApp X b c) m f₂
        (readComp f₃ (readComp f₄ f₅))).comp
      (Reads.whiskerLeft ((reads_endLeftComp k A a (S.assocInvApp b X c)
          (S.tensorHom (Q.braiding.app X) (𝟙 c) ≫ S.assocApp X b c) m f₃ (readComp f₄ f₅)).comp
        (Reads.whiskerLeft (reads_endLeftComp k A a (S.tensorHom (Q.braiding.app X) (𝟙 c))
          (S.assocApp X b c) m f₄ f₅))))))
  have hL := core_readsPre (Q := M) (z := E₁ ≫ E₂)
    (e := readRight k A (tensorFamily Q.braiding.app R.braiding.app X) a m ≪≫
      readTensorBraiding Q R X n) (Iso.refl (E₁ ≫ E₂))
    ((Iso.trans_refl _).trans ((congrArg (_ ≪≫ ·) (readTensorBraiding_eq Q R X n)).trans
      (Iso.trans_assoc _ _ _).symm))
    (hL₀.of_eq rfl (core_idChain (Q := M)))
  let g₁ : (S.assocApp a b X).hom.trans.app m ≅ 𝟙 _ := Iso.refl _
  let g₂ := readRight k A (Q.braiding.app X) a m
  let g₃ := readInvAssoc k A a X b m
  let g₄ := readLeft k A b (P.braiding.app X) m
  let g₅ : (S.assocApp X a b).hom.trans.app m ≅ 𝟙 _ := Iso.refl _
  have hR₀ := (reads_endRightComp k A (S.assocApp a b X)
      (S.tensorHom (𝟙 a) (Q.braiding.app X) ≫ S.assocInvApp a X b ≫
        S.tensorHom (P.braiding.app X) (𝟙 b) ≫ S.assocApp X a b) c m g₁
      (readComp g₂ (readComp g₃ (readComp g₄ g₅)))).comp
    (Reads.whiskerLeft ((reads_endRightComp k A (S.tensorHom (𝟙 a) (Q.braiding.app X))
        (S.assocInvApp a X b ≫ S.tensorHom (P.braiding.app X) (𝟙 b) ≫ S.assocApp X a b) c m g₂
        (readComp g₃ (readComp g₄ g₅))).comp
      (Reads.whiskerLeft ((reads_endRightComp k A (S.assocInvApp a X b)
          (S.tensorHom (P.braiding.app X) (𝟙 b) ≫ S.assocApp X a b) c m g₃ (readComp g₄ g₅)).comp
        (Reads.whiskerLeft (reads_endRightComp k A (S.tensorHom (P.braiding.app X) (𝟙 b))
          (S.assocApp X a b) c m g₄ g₅))))))
  have hR₁ := core_imageFactors (Q := M) (P := M) c.1.toPseudofunctor hR₀
  have hR := core_readsJoin (Q := M) (μ := cellIso k A
      (rightComp (S := S) (S.assocApp a b X) _ c ≪≫
      whiskerLeftIso _ (rightComp (S := S) (S.tensorHom (𝟙 a) (Q.braiding.app X)) _ c ≪≫
      whiskerLeftIso _ (rightComp (S := S) (S.assocInvApp a X b) _ c ≪≫
      whiskerLeftIso _ (rightComp (S := S) (S.tensorHom (P.braiding.app X) (𝟙 b))
        (S.assocApp X a b) c)))) m) (c.1.mapComp _ _) hR₁
  have hR' := core_reads_congr (Q := M) hR
    (congrArg₂ readComp
      (show (readLeft k A c (S.assocApp a b X) m ≪≫ c.1.map₂Iso g₁) ≪≫ c.1.mapId _ =
          readLeft k A c (S.assocApp a b X) m ≪≫ c.1.mapId _ from
        core_refl_map₂ (Q := M) (P := M) c.1.toPseudofunctor _ _ rfl)
      (congrArg₂ readComp rfl (congrArg₂ readComp (Iso.trans_assoc _ _ _)
        (congrArg₂ readComp rfl
          (show (readLeft k A c (S.assocApp X a b) m ≪≫ c.1.map₂Iso g₅) ≪≫ c.1.mapId _ =
              readLeft k A c (S.assocApp X a b) m ≪≫ c.1.mapId _ from
            core_refl_map₂ (Q := M) (P := M) c.1.toPseudofunctor _ _ rfl)))))
    ((Iso.trans_assoc _ _ _).trans (congrArg
      (fun t ↦ readLeft k A c (tensorFamily P.braiding.app Q.braiding.app X) m ≪≫
        c.1.map₂Iso t ≪≫ c.1.mapComp _ _) (readTensorBraiding_eq P Q X m).symm))
  have key := core_associatorCell (Q := M)
    (eT₀ := readLeft k A X (S.assocApp a b c) m ≪≫ X.1.mapId _)
    (eA₁ := Iso.refl _)
    (eL₁ := readRight k A (S.assocApp b c X) a m ≪≫ Iso.refl _)
    (eB₁ := Iso.refl _)
    (eB₂ := Iso.refl _)
    (eC₁ := Iso.refl _)
    (eC₂ := readInvAssoc k A (S.tensorObj a b) X c m)
    (eC₃ := readLeft k A c (S.assocApp a b X) m ≪≫ c.1.mapId _)
    (eC₄ := Iso.refl _)
    (eL₃ := readRight k A (S.assocInvApp b X c) a m ≪≫ readInvAssoc k A b X c n)
    (eC₅ := Iso.refl _)
    (eL₅ := readRight k A (S.assocApp X b c) a m ≪≫ Iso.refl _)
    (eB := readInvAssoc k A a X (S.tensorObj b c) m)
    (eC₆ := readLeft k A c (S.assocInvApp a X b) m ≪≫ c.1.map₂Iso (readInvAssoc k A a X b m) ≪≫
      c.1.mapId _)
    (eC₇ := Iso.refl _)
    (eC₈ := Iso.refl _)
    (eA₃ := Iso.refl _)
    (eD₁ := readLeft k A c (S.assocApp X a b) m ≪≫ c.1.mapId _)
    (eD₂ := Iso.refl _)
    (eT' := readRight k A (S.assocApp a b c) X m ≪≫ Iso.refl _)
    (eL₂ := readRight k A (S.tensorHom (𝟙 b) (R.braiding.app X)) a m ≪≫
      readRight k A (R.braiding.app X) b n)
    (eL₂' := readRight k A (R.braiding.app X) (S.tensorObj a b) m)
    (eL₄ := readRight k A (S.tensorHom (Q.braiding.app X) (𝟙 c)) a m ≪≫
      readLeft k A c (Q.braiding.app X) n)
    (eL₄' := readLeft k A c (S.tensorHom (𝟙 a) (Q.braiding.app X)) m ≪≫
      c.1.map₂Iso (readRight k A (Q.braiding.app X) a m))
    (eR := readLeft k A (S.tensorObj b c) (P.braiding.app X) m)
    (eR' := readLeft k A c (S.tensorHom (P.braiding.app X) (𝟙 b)) m ≪≫
      c.1.map₂Iso (readLeft k A b (P.braiding.app X) m))
    (eL := readRight k A (tensorFamily Q.braiding.app R.braiding.app X) a m ≪≫
      readTensorBraiding Q R X n)
    (eN := readLeft k A c (tensorFamily P.braiding.app Q.braiding.app X) m ≪≫
      c.1.map₂Iso (readTensorBraiding P Q X m) ≪≫ c.1.mapComp _ _)
    (Iso.refl _)
    (cellIso k A (leftComp (S := S) a _ _ ≪≫ whiskerLeftIso _ (leftComp (S := S) a _ _ ≪≫
      whiskerLeftIso _ (leftComp (S := S) a _ _ ≪≫
        whiskerLeftIso _ (leftComp (S := S) a _ _)))) m)
    (cellIso k A (E.pentagonator.app a b c X) m)
    (cellIso k A ((S.assocNat (𝟙 a) (𝟙 b) (R.braiding.app X)).symm ≪≫
      whiskerRightIso (S.tensorHomIso (S.tensorIdIso a b) (Iso.refl (R.braiding.app X))) _) m)
    (cellIso k A (pentagonRightIso E.pentagonator a b X c) m)
    (cellIso k A (S.assocNat (𝟙 a) (Q.braiding.app X) (𝟙 c)).symm m)
    (cellIso k A (pentagonLeftIso E.pentagonator a X b c).symm m)
    (cellIso k A (whiskerLeftIso _ (S.tensorHomIso (Iso.refl (P.braiding.app X))
      (S.tensorIdIso b c).symm) ≪≫ (S.assocNat (P.braiding.app X) (𝟙 b) (𝟙 c)).symm) m)
    (cellIso k A (E.pentagonator.app X a b c).symm m)
    (cellIso k A (rightComp (S := S) (S.assocApp a b X) _ c ≪≫
      whiskerLeftIso _ (rightComp (S := S) (S.tensorHom (𝟙 a) (Q.braiding.app X)) _ c ≪≫
      whiskerLeftIso _ (rightComp (S := S) (S.assocInvApp a X b) _ c ≪≫
      whiskerLeftIso _ (rightComp (S := S) (S.tensorHom (P.braiding.app X) (𝟙 b))
        (S.assocApp X a b) c)))).symm m)
    hL
    (reads_endPentagonator a b c X m)
    (core_natChange (Q := M)
      (T := cellIso k A (S.tensorHomIso (S.tensorIdIso a b) (Iso.refl (R.braiding.app X))) m)
      (N := cellIso k A (S.assocNat (𝟙 a) (𝟙 b) (R.braiding.app X)) m)
      (reads_endAssocNat_right k A a b (R.braiding.app X) m))
    (reads_endPentagonRight k A a b X c m)
    (Reads.inv (η := cellIso k A (S.assocNat (𝟙 a) (Q.braiding.app X) (𝟙 c)) m)
      (η' := ρ_ E₂ ≪≫ (λ_ _).symm)
      (reads_endAssocNat_middle k A a (Q.braiding.app X) c m))
    (reads_endPentagonLeft k A a X b c m)
    (core_natChangeRight (Q := M)
      (T := cellIso k A (S.tensorHomIso (Iso.refl (P.braiding.app X)) (S.tensorIdIso b c)) m)
      (T₀ := cellIso k A (S.tensorHomIso (Iso.refl (P.braiding.app X))
        (S.tensorIdIso b c).symm) m) rfl
      (N := cellIso k A (S.assocNat (P.braiding.app X) (𝟙 b) (𝟙 c)) m)
      (reads_endAssocNat_left k A (P.braiding.app X) b c m))
    ((Reads.inv (η := cellIso k A (E.pentagonator.app X a b c) m)
      (η' := cohIso (Q := M) (c.1.obj (b.1.obj (a.1.obj (X.1.obj m)))))
      (reads_endPentagonator X a b c m)).of_eq rfl (cohIso_inv (Q := M) _))
    hR'
  refine core_reads_congr (Q := M) (core_readsFurtherEnds (Q := M) key
      (core_associatorEnds (Q := M) E₃ (Iso.refl (E₁ ≫ E₂)))) (congrArg (readComp _) ?_)
    (congrArg (readComp · _) ?_)
  · refine Eq.trans ?_ (congrArg (· ≪≫ whiskerRightIso (readTensorBraiding Q R X n) _)
      (readTensorBraiding_eq P (L.tensor.obj (Q, R)) X m)).symm
    exact (core_transReflWhisker (Q := M) _ _ _).trans
      (core_familyFirst (Q := M) _ _ (readTensorBraiding Q R X n) _ _ _).symm
  · refine Eq.trans ?_ (congrArg (· ≪≫ whiskerLeftIso _ (c.1.map₂Iso (readTensorBraiding P Q X m) ≪≫
        c.1.mapComp _ _) ≪≫ (α_ _ _ _).symm)
      (readTensorBraiding_eq (L.tensor.obj (P, Q)) R X m)).symm
    exact (core_familyTail (Q := M) _ _ _ _
      (c.1.map₂Iso (readTensorBraiding P Q X m) ≪≫ c.1.mapComp _ _) _ (α_ _ _ _).symm).symm

end FurtherProofs.EmergentFermions

end
