/-
The associativity cell of the comparison of tensor products is natural.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.SquareComm
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.SharpOmegaReading
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.TensorEquivalence

/-!
# The associativity cell of the comparison is natural

The comparison of tensor products for half-braided endofunctors of a module 2-category is the
braiding at every object, and its associativity cell compares the two orders in which three
half-braided endofunctors pass each other. This comparison is natural for 1-morphisms of the
centre, so that the associativity cell is a modification.

* `FurtherProofs.EmergentFermions.sharpOmega_natural`.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- Two trivial squares with the same sides and different trivial ends. -/
theorem core_squareTrivialEnds {p q : Q} {u v : p ⟶ q} (φ : u ⟶ v) {S : u ≫ 𝟙 q ≅ 𝟙 p ≫ v}
    (hS : S.hom = (ρ_ u).hom ≫ φ ≫ (λ_ v).inv) {j : p ⟶ p} {j' : q ⟶ q} (i : j ≅ 𝟙 p)
    (i' : j' ≅ 𝟙 q) {K : u ≫ j' ≅ j ≫ v}
    (hK : K.hom = u ◁ i'.hom ≫ (ρ_ u).hom ≫ φ ≫ (λ_ v).inv ≫ i.inv ▷ v) :
    SquareComm S K (Iso.refl (𝟙 p) ≪≫ i.symm).hom (Iso.refl (𝟙 q) ≪≫ i'.symm).hom := by
  simp [SquareComm, hS, hK]

/-- The square of inverse identities, along their trivialisations. -/
theorem core_inverseSquareTriv {p q : Q} {u v : p ⟶ q} (φ : u ≅ v) (S : u ≫ 𝟙 q ≅ 𝟙 p ≫ v)
    (hS : S.hom = (ρ_ u).hom ≫ φ.hom ≫ (λ_ v).inv) {j : p ⟶ p} {j' : q ⟶ q}
    (K : v ≫ j' ≅ j ≫ u) (ε : 𝟙 p ≅ 𝟙 p ≫ j) (ε' : 𝟙 q ≅ 𝟙 q ≫ j')
    (h : SquareComm (idNat u) (pasteNat S K) ε.hom ε'.hom) :
    K.hom = v ◁ ((λ_ j').symm ≪≫ ε'.symm).hom ≫ (ρ_ v).hom ≫ φ.inv ≫ (λ_ u).inv ≫
      ((λ_ j).symm ≪≫ ε.symm).inv ▷ u := by
  have h' := OppEnd.core_inverseSquare φ S hS K ε ε' h
  rwa [core_trivInverse, core_trivInverse] at h'

/-- Two readings of a composite compared. -/
theorem core_readComp_symm {a b c : Q} {f f' f'' : a ⟶ b} {g g' g'' : b ⟶ c} (e : f ≅ f')
    (e' : f'' ≅ f') (d : g ≅ g') (d' : g'' ≅ g') :
    readComp (e ≪≫ e'.symm) (d ≪≫ d'.symm) = readComp e d ≪≫ (readComp e' d').symm := by
  ext
  simp [readComp, whisker_exchange, whisker_exchange_assoc]

/-- Two readings of a composite of three compared. -/
theorem core_readTarget {a b c d : Q} {f f' f'' : a ⟶ b} {g g' g'' : b ⟶ c} {h h' : c ⟶ d}
    (e : f ≅ f') (e' : f'' ≅ f') (i : g ≅ g') (i' : g'' ≅ g') (j : h ≅ h') :
    readComp (e ≪≫ e'.symm) (readComp (i ≪≫ i'.symm) j) =
      readComp e (readComp i j) ≪≫ (readComp e' (readComp i' (Iso.refl h'))).symm := by
  rw [← core_readComp_symm, ← core_readComp_symm, Iso.refl_symm, Iso.trans_refl]

/-- Two readings of a composite of three compared, only one of which changes the second factor. -/
theorem core_readSource {a b c d : Q} {f f' f'' : a ⟶ b} {g g' : b ⟶ c} {h : c ⟶ d} (e : f ≅ f')
    (e' : f'' ≅ f') (i : g ≅ g') :
    readComp (e ≪≫ e'.symm) (readComp i (Iso.refl h)) = readComp e (readComp i (Iso.refl h)) ≪≫
      (readComp e' (readComp (Iso.refl g') (Iso.refl h))).symm := by
  simpa using core_readTarget e e' i (Iso.refl g') (Iso.refl h)

/-- Two cells with the same reading are compared. -/
theorem core_readsCompare {a b : Q} {f g f' g' f'' g'' : a ⟶ b} {ω : f ⟶ g} {τ : f'' ⟶ g''}
    {K : f' ⟶ g'} {e : f ≅ f'} {d : g ≅ g'} {e' : f'' ≅ f'} {d' : g'' ≅ g'} (h : Reads ω e d K)
    (h' : Reads τ e' d' K) {i : f ≅ f''} {j : g ≅ g''} (hi : i = e ≪≫ e'.symm)
    (hj : j = d ≪≫ d'.symm) : Reads ω i j τ := by
  subst hi hj
  unfold Reads at *
  rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, h, Iso.comp_inv_eq, Iso.trans_hom,
    Iso.symm_hom, Category.assoc, Category.assoc, h', Iso.inv_hom_id_assoc]

end Plain

open HigherFusion.LinearModuleEnd (cellApp cellIso)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}

section

variable {F G H F' G' H' : LinearModuleEnd k A}

/-- The naturality of the inverse associators of the endofunctors at an object. -/
theorem cellApp_endAssocInvNat (f : F ⟶ F') (g : G ⟶ G') (h : H ⟶ H') (m : M) :
    cellApp k A ((LinearModuleEnd.monoidal k A).assocInvNat f g h).hom m =
      ((LinearModuleEnd.monoidal k A).tensorHom f
          ((LinearModuleEnd.monoidal k A).tensorHom g h)).hom.trans.app m ◁
          (readInvAssoc k A F' G' H' m).hom ≫
        (ρ_ _).hom ≫ (OppEnd.assocRebracket k A h g f m).hom ≫ (λ_ _).inv ≫
          (readInvAssoc k A F G H m).inv ▷ _ := by
  exact core_inverseSquareTriv (Q := M) (OppEnd.assocRebracket k A h g f m).symm
    (cellIso k A ((LinearModuleEnd.monoidal k A).assocNat f g h) m)
    (cellApp_endAssocNat f g h m)
    (cellIso k A ((LinearModuleEnd.monoidal k A).assocInvNat f g h) m)
    (cellIso k A ((LinearModuleEnd.monoidal k A).assocUnitIso F G H) m)
    (cellIso k A ((LinearModuleEnd.monoidal k A).assocUnitIso F' G' H') m)
    (congrArg (fun θ ↦ cellApp k A θ m)
      ((LinearModuleEnd.monoidal k A).assocUnitIso_squareComm f g h))

end

variable (L : CentreLaws (LinearModuleEnd.monoidal k A))
  {X Y Z X' Y' Z' : HalfBraided (LinearModuleEnd.monoidal k A)}

/-- The comparison of tensor products has the naturality squares of the braiding. -/
theorem squareComm_sharpTensor_naturality (X Y : HalfBraided (LinearModuleEnd.monoidal k A))
    {m m' : M} (t : m ⟶ m') :
    SquareComm (((sharpTensor L).app (X, Y)).hom.trans.naturality t)
      ((Y.braiding.app X.obj).hom.trans.naturality t) (readSharpTensor L X Y m).hom
      (readSharpTensor L X Y m').hom := by
  have h : ((sharpTensor L).app (X, Y)).hom.trans.naturality t =
      pasteNat (idNat _) ((Y.braiding.app X.obj).hom.trans.naturality t) :=
    naturality_comp_eq_pasteNat (𝟙 (Y.obj.1.toPseudofunctor.comp X.obj.1.toPseudofunctor))
      (Y.braiding.app X.obj).hom.trans t
  rw [h]
  exact SquareComm.leftUnitor_hom (C := M) _

variable (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') (m : M)

/-- The naturality square of the comparison agrees with that of the braiding. -/
theorem squareComm_sharpTensorNat :
    SquareComm (cellIso k (evalModule k A) (sharpTensorNat L f g) m)
      (cellIso k A (crossSquare Y.braiding.squares (TwoHalfBraiding.Hom.cell g)
        (TwoHalfBraiding.Hom.hom f)) m)
      (readSharpTensor L X Y m).hom (readSharpTensor L X' Y' m).hom :=
  squareComm_of_reads (D := M) (n := cellIso k (evalModule k A) (sharpTensorNat L f g) m)
    (reads_sharpTensorNat L f g m)

/-- The naturality square of the comparison with a tensor product in second place. -/
theorem squareComm_sharpTensorNat_tensor :
    SquareComm (cellIso k (evalModule k A) (sharpTensorNat L f (L.tensor.map (g ×ₘ h))) m)
      (cellIso k A (tensorSquare (crossSquare Y.braiding.squares (TwoHalfBraiding.Hom.cell g)
        (TwoHalfBraiding.Hom.hom f)) (crossSquare Z.braiding.squares (TwoHalfBraiding.Hom.cell h)
        (TwoHalfBraiding.Hom.hom f))) m)
      (readSharpTensor L X (L.tensor.obj (Y, Z)) m).hom
      (readSharpTensor L X' (L.tensor.obj (Y', Z')) m).hom := by
  have h₁ := squareComm_sharpTensorNat L f (L.tensor.map (g ×ₘ h)) m
  have h₂ := crossSquare_tensor g h (TwoHalfBraiding.Hom.hom f)
  exact h₂ ▸ h₁

/-- The naturality square of the comparison, beside a third object on the right. -/
theorem squareComm_sharpTensorNat_right :
    SquareComm (cellIso k (evalModule k A) ((OppEnd.monoidal k (evalModule k A)).tensorNat
        (sharpTensorNat L f g) (idNat (sharp.map h))) m)
      (cellIso k A ((LinearModuleEnd.monoidal k A).tensorNat (idNat (TwoHalfBraiding.Hom.hom h))
        (crossSquare Y.braiding.squares (TwoHalfBraiding.Hom.cell g)
        (TwoHalfBraiding.Hom.hom f))) m)
      ((OppEnd.readRight k (evalModule k A) ((sharpTensor L).app (X, Y)) (sharpObj Z) m ≪≫
        readSharpTensor L X Y (Z.obj.1.obj m)) ≪≫
          (OppEnd.readRight k A (Y.braiding.app X.obj) Z.obj m).symm).hom
      ((OppEnd.readRight k (evalModule k A) ((sharpTensor L).app (X', Y')) (sharpObj Z') m ≪≫
        readSharpTensor L X' Y' (Z'.obj.1.obj m)) ≪≫
          (OppEnd.readRight k A (Y'.braiding.app X'.obj) Z'.obj m).symm).hom := by
  have h₁ := squareComm_of_reads (D := M)
    (n := cellIso k (evalModule k A) ((OppEnd.monoidal k (evalModule k A)).tensorNat
      (sharpTensorNat L f g) (idNat (sharp.map h))) m)
    (OppEnd.reads_tensorNat_idRight k (evalModule k A) (sharpTensorNat L f g) (sharp.map h) m)
  have h₂ := (squareComm_sharpTensor_naturality L X Y
    ((TwoHalfBraiding.Hom.hom h).hom.trans.app m)).sqVPaste
      (squareComm_sharpTensorNat L f g (Z'.obj.1.obj m))
  have h₃ := squareComm_of_reads (D := M)
    (n := cellIso k A ((LinearModuleEnd.monoidal k A).tensorNat (idNat (TwoHalfBraiding.Hom.hom h))
        (crossSquare Y.braiding.squares (TwoHalfBraiding.Hom.cell g)
        (TwoHalfBraiding.Hom.hom f))) m)
    (OppEnd.reads_tensorNat_idRight k A (crossSquare Y.braiding.squares (TwoHalfBraiding.Hom.cell g)
        (TwoHalfBraiding.Hom.hom f)) (TwoHalfBraiding.Hom.hom h) m)
  exact (h₁.comp h₂).comp (SquareComm.inv _ _ h₃)

/-- The naturality square of the comparison, beside a third object on the left. -/
theorem squareComm_sharpTensorNat_left :
    SquareComm (cellIso k (evalModule k A) ((OppEnd.monoidal k (evalModule k A)).tensorNat
        (idNat (sharp.map f)) (sharpTensorNat L g h)) m)
      (cellIso k A ((LinearModuleEnd.monoidal k A).tensorNat
        (crossSquare Z.braiding.squares (TwoHalfBraiding.Hom.cell h)
        (TwoHalfBraiding.Hom.hom g)) (idNat (TwoHalfBraiding.Hom.hom f))) m)
      ((OppEnd.readLeft k (evalModule k A) (sharpObj X) ((sharpTensor L).app (Y, Z)) m ≪≫
        X.obj.1.map₂Iso (readSharpTensor L Y Z m)) ≪≫
          (OppEnd.readLeft k A X.obj (Z.braiding.app Y.obj) m).symm).hom
      ((OppEnd.readLeft k (evalModule k A) (sharpObj X') ((sharpTensor L).app (Y', Z')) m ≪≫
        X'.obj.1.map₂Iso (readSharpTensor L Y' Z' m)) ≪≫
          (OppEnd.readLeft k A X'.obj (Z'.braiding.app Y'.obj) m).symm).hom := by
  have h₁ := squareComm_of_reads (D := M)
    (n := cellIso k (evalModule k A) ((OppEnd.monoidal k (evalModule k A)).tensorNat
      (idNat (sharp.map f)) (sharpTensorNat L g h)) m)
    (OppEnd.reads_tensorNat_idLeft k (evalModule k A) (sharp.map f) (sharpTensorNat L g h) m)
  have h₂ : SquareComm ((TwoHalfBraiding.Hom.hom f).hom.trans.naturality
        (((sharpTensor L).app (Y', Z')).hom.trans.app m)).symm
      ((TwoHalfBraiding.Hom.hom f).hom.trans.naturality (sharpApp Z' Y'.obj m)).symm
      (X.obj.1.map₂ (readSharpTensor L Y' Z' m).hom)
      (X'.obj.1.map₂ (readSharpTensor L Y' Z' m).hom) :=
    SquareComm.of_legsComm ((TwoHalfBraiding.Hom.hom f).hom.trans.naturality_naturality
      (readSharpTensor L Y' Z' m).hom)
  have h₃ := ((squareComm_sharpTensorNat L g h m).map X.obj.1.toPseudofunctor).sqVPaste h₂
  have h₄ := squareComm_of_reads (D := M)
    (n := cellIso k A ((LinearModuleEnd.monoidal k A).tensorNat
      (crossSquare Z.braiding.squares (TwoHalfBraiding.Hom.cell h)
        (TwoHalfBraiding.Hom.hom g)) (idNat (TwoHalfBraiding.Hom.hom f))) m)
    (OppEnd.reads_tensorNat_idLeft k A (TwoHalfBraiding.Hom.hom f)
      (crossSquare Z.braiding.squares (TwoHalfBraiding.Hom.cell h) (TwoHalfBraiding.Hom.hom g)) m)
  exact (h₁.comp h₃).comp (SquareComm.inv _ _ h₄)

/-- The image of the naturality of the associators of the centre. -/
theorem squareComm_sharpAssocNat :
    SquareComm (cellIso k (evalModule k A) (sharp.mapSquare (L.tensorAssociator.assocNat f g h)) m)
      (cellIso k A ((LinearModuleEnd.monoidal k A).assocNat (TwoHalfBraiding.Hom.hom f)
        (TwoHalfBraiding.Hom.hom g) (TwoHalfBraiding.Hom.hom h)) m) (𝟙 _) (𝟙 _) := by
  have e : cellIso k (evalModule k A) (sharp.mapSquare (L.tensorAssociator.assocNat f g h)) m =
      cellIso k A ((LinearModuleEnd.monoidal k A).assocNat (TwoHalfBraiding.Hom.hom f)
        (TwoHalfBraiding.Hom.hom g) (TwoHalfBraiding.Hom.hom h)) m :=
    Iso.ext ((Category.id_comp _).trans (Category.comp_id _))
  exact e ▸ SquareComm.refl _

/-- The naturality of the associators of module 2-functors is that of the inverse associators of
endofunctors. -/
theorem squareComm_endAssocNat_sharp :
    SquareComm (cellIso k (evalModule k A) ((OppEnd.monoidal k (evalModule k A)).assocNat
        (sharp.map f) (sharp.map g) (sharp.map h)) m)
      (cellIso k A ((LinearModuleEnd.monoidal k A).assocInvNat (TwoHalfBraiding.Hom.hom h)
        (TwoHalfBraiding.Hom.hom g) (TwoHalfBraiding.Hom.hom f)) m)
      (OppEnd.readAssoc k (evalModule k A) (sharpObj X) (sharpObj Y) (sharpObj Z) m ≪≫
        (readInvAssoc k A Z.obj Y.obj X.obj m).symm).hom
      (OppEnd.readAssoc k (evalModule k A) (sharpObj X') (sharpObj Y') (sharpObj Z') m ≪≫
        (readInvAssoc k A Z'.obj Y'.obj X'.obj m).symm).hom :=
  core_squareTrivialEnds (Q := M) _ (OppEnd.cellApp_assocNat_eq k (evalModule k A) (sharp.map f)
    (sharp.map g) (sharp.map h) m) _ _ (cellApp_endAssocInvNat (TwoHalfBraiding.Hom.hom h)
      (TwoHalfBraiding.Hom.hom g) (TwoHalfBraiding.Hom.hom f) m)

/-- The comparison of the two orders of three half-braided endofunctors is natural. -/
theorem squareComm_cellApp_triplePass :
    SquareComm
      (CategoryTheory.Bicategory.pasteNat (cellIso k A ((LinearModuleEnd.monoidal k A).tensorNat
          (idNat (TwoHalfBraiding.Hom.hom h)) (crossSquare Y.braiding.squares
            (TwoHalfBraiding.Hom.cell g) (TwoHalfBraiding.Hom.hom f))) m)
        (CategoryTheory.Bicategory.pasteNat (cellIso k A (crossSquare Z.braiding.squares
            (TwoHalfBraiding.Hom.cell h) (TwoHalfBraiding.Hom.hom (L.tensor.map (f ×ₘ g)))) m)
          (cellIso k A ((LinearModuleEnd.monoidal k A).assocNat (TwoHalfBraiding.Hom.hom f)
            (TwoHalfBraiding.Hom.hom g) (TwoHalfBraiding.Hom.hom h)) m)))
      (CategoryTheory.Bicategory.pasteNat (cellIso k A ((LinearModuleEnd.monoidal k A).assocInvNat
          (TwoHalfBraiding.Hom.hom h) (TwoHalfBraiding.Hom.hom g) (TwoHalfBraiding.Hom.hom f)) m)
        (CategoryTheory.Bicategory.pasteNat (cellIso k A ((LinearModuleEnd.monoidal k A).tensorNat
            (crossSquare Z.braiding.squares (TwoHalfBraiding.Hom.cell h)
              (TwoHalfBraiding.Hom.hom g)) (idNat (TwoHalfBraiding.Hom.hom f))) m)
          (cellIso k A (tensorSquare (crossSquare Y.braiding.squares (TwoHalfBraiding.Hom.cell g)
            (TwoHalfBraiding.Hom.hom f)) (crossSquare Z.braiding.squares
              (TwoHalfBraiding.Hom.cell h) (TwoHalfBraiding.Hom.hom f))) m)))
      (cellApp k A (triplePass Z.braiding.squares Z.braiding.monoidality Y.braiding.app
        X.obj).hom m)
      (cellApp k A (triplePass Z'.braiding.squares Z'.braiding.monoidality Y'.braiding.app
        X'.obj).hom m) :=
  congrArg (fun z ↦ cellApp k A z m) (triplePass_squareComm
    (show TwoHalfBraiding.Hom Z.braiding Z'.braiding from h)
    (crossSquare Y.braiding.squares (TwoHalfBraiding.Hom.cell g) (TwoHalfBraiding.Hom.hom f)))

/-- **The associativity cell of the comparison is natural.** -/
theorem sharpOmega_natural : TensorComparison.AssocCellNatural
    (S := L.monoidal.toTensorAssociator)
    (S' := (OppEnd.monoidal k (evalModule k A)).toTensorAssociator)
    (sharpTensorEquivalence L).hom (sharpOmega L) := by
  intro X Y Z X' Y' Z' f g h
  refine InducedBicategory.hom₂_ext (HigherFusion.ModuleTwoFunctor.modification_ext fun m ↦ ?_)
  have hn := squareComm_readPaste (D := M) (squareComm_sharpTensorNat_right L f g h m)
    (squareComm_readPaste (D := M) (squareComm_sharpTensorNat L (L.tensor.map (f ×ₘ g)) h m)
      (i := Iso.refl _) (i' := Iso.refl _) (squareComm_sharpAssocNat L f g h m))
  have hm := squareComm_readPaste (D := M) (squareComm_endAssocNat_sharp f g h m)
    (squareComm_readPaste (D := M) (squareComm_sharpTensorNat_left L f g h m)
      (squareComm_sharpTensorNat_tensor L f g h m))
  have hσ := core_readsCompare (Q := M) (reads_sharpOmega L X Y Z m) (reads_triplePass X Y Z m)
    (core_readSource (Q := M) _ _ _) (core_readTarget (Q := M) _ _ _ _ _)
  have hσ' := core_readsCompare (Q := M) (reads_sharpOmega L X' Y' Z' m)
    (reads_triplePass X' Y' Z' m) (core_readSource (Q := M) _ _ _)
    (core_readTarget (Q := M) _ _ _ _ _)
  exact squareComm_conj (D := M) hn hm hσ hσ' (squareComm_cellApp_triplePass L f g h m)

end FurtherProofs.EmergentFermions

end
