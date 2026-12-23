/-
The double braiding of the unit with a tensor product of module endofunctors.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Descent.Factors
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.HexagonCell
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.UnitorReading
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.Exchange

/-!
# The unit and tensor products

Two trivialised double passages of the unit, past `a` and past `b`, trivialise that past `a ⊗ b`. At
an object every 2-morphism involved compares trivialised 1-morphisms, so the composite is the
trivialisation from those of the half-braidings.

* `FurtherProofs.EmergentFermions.tensorCell_eq_factorsCell_unit`
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FarTopology.Fusion.OppEnd
open HigherFusion.LinearModuleEnd (cellApp cellIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {o : Q}
  {A B D A' B' D' b b' f₁ f₂ g₁ g₂ X₁ X₂ Y₁ Y₂ : o ⟶ o}
  {tA : A ≅ 𝟙 o} {tB : B ≅ 𝟙 o} {tD : D ≅ 𝟙 o} {tA' : A' ≅ 𝟙 o} {tB' : B' ≅ 𝟙 o} {tD' : D' ≅ 𝟙 o}
  {tb : b ≅ 𝟙 o} {tb' : b' ≅ 𝟙 o}
  {tf₁ : f₁ ≅ 𝟙 o} {tf₂ : f₂ ≅ 𝟙 o} {tg₁ : g₁ ≅ 𝟙 o} {tg₂ : g₂ ≅ 𝟙 o}
  {tX₁ : X₁ ≅ 𝟙 o} {tX₂ : X₂ ≅ 𝟙 o} {tY₁ : Y₁ ≅ 𝟙 o} {tY₂ : Y₂ ≅ 𝟙 o}

/-- A trivialised endomorphism between cancelling 1-morphisms is trivialised. -/
theorem core_isTriv_tensorCell {T : b ≫ b' ≅ 𝟙 o} {u : 𝟙 o ≅ A ≫ A'}
    (hT : IsTriv T.hom (trivComp tb tb') (Iso.refl _))
    (hu : IsTriv u.hom (Iso.refl _) (trivComp tA tA')) :
    IsTriv (𝟙 (A ≫ (b ≫ b') ≫ A') ⊗≫ A ◁ (T.hom ▷ A') ⊗≫ u.inv ⊗≫ 𝟙 (𝟙 o))
      (trivComp tA (trivComp (trivComp tb tb') tA')) (Iso.refl _) := by
  simp only [bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.refl_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, Category.id_comp, Category.comp_id]
  repeat' first
    | exact hT
    | exact hu.inv
    | with_reducible apply IsTriv.whiskerLeft
    | with_reducible apply IsTriv.whiskerRight
    | with_reducible apply IsTriv.comp
    | exact IsTriv.associator_hom
    | exact IsTriv.associator_inv
    | exact IsTriv.leftUnitor_hom
    | exact IsTriv.rightUnitor_hom
    | exact IsTriv.leftUnitor_inv
    | exact IsTriv.rightUnitor_inv
    | exact IsTriv.id

/-- A double passage trivialised factor by factor is trivialised. -/
theorem core_isTriv_factorsCell {u₁ : 𝟙 o ≅ B ≫ B'} {R : A ≫ b ≫ B ≅ f₁ ≫ D ≫ f₂}
    {S : B' ≫ b' ≫ A' ≅ g₂ ≫ D' ≫ g₁} {lc : X₁ ≅ f₂ ≫ g₂} {lt : X₁ ⟶ X₂} {li : X₂ ≅ 𝟙 o}
    {u₂ : 𝟙 o ≅ D ≫ D'} {rc : Y₁ ≅ f₁ ≫ g₁} {rt : Y₁ ⟶ Y₂} {ri : Y₂ ≅ 𝟙 o}
    (hu₁ : IsTriv u₁.hom (Iso.refl _) (trivComp tB tB'))
    (hR : IsTriv R.hom (trivComp tA (trivComp tb tB)) (trivComp tf₁ (trivComp tD tf₂)))
    (hS : IsTriv S.hom (trivComp tB' (trivComp tb' tA')) (trivComp tg₂ (trivComp tD' tg₁)))
    (hlc : IsTriv lc.hom tX₁ (trivComp tf₂ tg₂)) (hlt : IsTriv lt tX₁ tX₂)
    (hli : IsTriv li.hom tX₂ (Iso.refl _)) (hu₂ : IsTriv u₂.hom (Iso.refl _) (trivComp tD tD'))
    (hrc : IsTriv rc.hom tY₁ (trivComp tf₁ tg₁)) (hrt : IsTriv rt tY₁ tY₂)
    (hri : IsTriv ri.hom tY₂ (Iso.refl _)) :
    IsTriv (𝟙 (A ≫ (b ≫ b') ≫ A') ⊗≫ (A ≫ b) ◁ (u₁.hom ▷ (b' ≫ A')) ⊗≫
        R.hom ▷ (B' ≫ b' ≫ A') ⊗≫ (f₁ ≫ D ≫ f₂) ◁ S.hom ⊗≫
        (f₁ ≫ D) ◁ ((lc.inv ≫ lt ≫ li.hom) ▷ (D' ≫ g₁)) ⊗≫ f₁ ◁ (u₂.inv ▷ g₁) ⊗≫
        (rc.inv ≫ rt ≫ ri.hom) ⊗≫ 𝟙 (𝟙 o))
      (trivComp tA (trivComp (trivComp tb tb') tA')) (Iso.refl _) := by
  simp only [bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc,
    Category.id_comp, Category.comp_id, comp_whiskerRight, whiskerLeft_comp]
  repeat' first
    | exact hu₁
    | exact hR
    | exact hS
    | exact hlc.inv
    | exact hlt
    | exact hli
    | exact hu₂.inv
    | exact hrc.inv
    | exact hrt
    | exact hri
    | with_reducible apply IsTriv.whiskerLeft
    | with_reducible apply IsTriv.whiskerRight
    | with_reducible apply IsTriv.comp
    | exact IsTriv.associator_hom
    | exact IsTriv.associator_inv
    | exact IsTriv.leftUnitor_hom
    | exact IsTriv.rightUnitor_hom
    | exact IsTriv.leftUnitor_inv
    | exact IsTriv.rightUnitor_inv
    | exact IsTriv.id

/-- Moving an identity between two trivialised factors. -/
theorem core_isTriv_middleUnit :
    IsTriv (middleUnit f₁ f₂) (trivComp (Iso.refl _) (trivComp (trivComp tf₁ tf₂) (Iso.refl _)))
      (trivComp tf₁ (trivComp (Iso.refl _) tf₂)) := by
  simp only [middleUnit, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
    Iso.refl_hom, whiskerLeftIso_hom, Category.id_comp, Category.comp_id]
  repeat' first
    | with_reducible apply IsTriv.whiskerLeft
    | with_reducible apply IsTriv.whiskerRight
    | with_reducible apply IsTriv.comp
    | exact IsTriv.associator_hom
    | exact IsTriv.associator_inv
    | exact IsTriv.leftUnitor_hom
    | exact IsTriv.rightUnitor_hom
    | exact IsTriv.leftUnitor_inv

/-- The trivialisation of a composite between two 1-morphisms, read in two steps. -/
theorem core_readBetween (i : A ≅ 𝟙 o) (r : b ≅ f₁ ≫ f₂) (s : f₁ ≅ g₁) (t : g₁ ≅ 𝟙 o) (e : f₂ ≅ 𝟙 o)
    (j : A' ≅ 𝟙 o) :
    readComp i (readComp (r ≪≫ readComp s e) j) ≪≫ trivComp (Iso.refl _)
        (trivComp (trivComp t (Iso.refl _)) (Iso.refl _)) =
      trivComp i (trivComp (r ≪≫ trivComp (s ≪≫ t) e) j) := by
  rw [core_trivComp_trans, core_trivComp_trans, Iso.trans_assoc, core_trivComp_trans]
  simp only [Iso.trans_refl]

/-- The trivialisation of a composite around a 1-morphism, read in two steps. -/
theorem core_readAround (i : A ≅ 𝟙 o) (r : b ≅ f₁) (s : f₁ ≅ g₁) (t : g₁ ≅ 𝟙 o) (j : A' ≅ 𝟙 o) :
    readComp (r ≪≫ s) (readComp i j) ≪≫ trivComp t (trivComp (Iso.refl _) (Iso.refl _)) =
      trivComp (r ≪≫ s ≪≫ t) (trivComp i j) := by
  rw [core_trivComp_trans, core_trivComp_trans, Iso.trans_assoc]
  simp only [Iso.trans_refl]

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  {a b : LinearModuleEnd k A} {h : BraidFamily (OppEnd.monoidal k A).toTensorAssociator a}
  {g : BraidFamily (OppEnd.monoidal k A).toTensorAssociator b}

/-- The hexagonator of two half-braidings trivialised at the unit is trivialised. -/
theorem isTriv_hexagonCell {m : M}
    (e : (h (OppEnd.monoidal k A).tensorUnit.unit).hom.trans.app (b.1.obj m) ≅
      𝟙 (a.1.obj (b.1.obj m)))
    (e' : (g (OppEnd.monoidal k A).tensorUnit.unit).hom.trans.app m ≅ 𝟙 (b.1.obj m)) :
    IsTriv (Q := M) (cellApp k A (hexagonCell h g (OppEnd.monoidal k A).tensorUnit.unit).hom m)
      (trivComp (Q := M) (readAssocInv k A a b (OppEnd.monoidal k A).tensorUnit.unit m)
        (trivComp (Q := M) (readTensorFamily k A h g (OppEnd.monoidal k A).tensorUnit.unit m ≪≫
            trivComp (Q := M) (trivMap a.1.toPseudofunctor e') e)
          (readAssocInv k A (OppEnd.monoidal k A).tensorUnit.unit a b m)))
      (trivComp (Q := M) (readLeft k A a (g (OppEnd.monoidal k A).tensorUnit.unit) m ≪≫
          trivMap a.1.toPseudofunctor e')
        (trivComp (Q := M) (readAssocInv k A a (OppEnd.monoidal k A).tensorUnit.unit b m)
          (readRight k A (h (OppEnd.monoidal k A).tensorUnit.unit) b m ≪≫ e))) := by
  let I := (OppEnd.monoidal k A).tensorUnit.unit
  have h₀ := core_isTriv_of_reads (Q := M) (reads_hexagonCell h g I m e' e)
    (core_isTriv_middleUnit (Q := M) (tf₁ := a.1.mapId (b.1.obj m)) (tf₂ := Iso.refl _))
  exact core_isTriv_congr (Q := M) h₀ (core_readBetween (Q := M) _ _ _ _ _ _)
    (core_readAround (Q := M) _ _ _ _ _)

/-- **The double braiding of the unit with a tensor product** is trivialised factor by factor. -/
theorem tensorCell_eq_factorsCell_unit
    {e : ∀ m : M, (h (OppEnd.monoidal k A).tensorUnit.unit).hom.trans.app m ≅ 𝟙 (a.1.obj m)}
    {e' : ∀ m : M, (g (OppEnd.monoidal k A).tensorUnit.unit).hom.trans.app m ≅ 𝟙 (b.1.obj m)}
    {t : (unitBraid (OppEnd.monoidal k A)).app a ≫ h (OppEnd.monoidal k A).tensorUnit.unit ≅
      𝟙 ((OppEnd.monoidal k A).tensorObj (OppEnd.monoidal k A).tensorUnit.unit a)}
    {s : (unitBraid (OppEnd.monoidal k A)).app b ≫ g (OppEnd.monoidal k A).tensorUnit.unit ≅
      𝟙 ((OppEnd.monoidal k A).tensorObj (OppEnd.monoidal k A).tensorUnit.unit b)}
    {T : (unitBraid (OppEnd.monoidal k A)).app ((OppEnd.monoidal k A).tensorObj a b) ≫
        tensorFamily h g (OppEnd.monoidal k A).tensorUnit.unit ≅
      𝟙 ((OppEnd.monoidal k A).tensorObj (OppEnd.monoidal k A).tensorUnit.unit
        ((OppEnd.monoidal k A).tensorObj a b))}
    (ht : ∀ m, IsTriv (Q := M) (cellApp k A t.hom m)
      (trivComp (Q := M) (readUnitBraid k A a m) (e m)) (Iso.refl (𝟙 (a.1.obj m))))
    (hs : ∀ m, IsTriv (Q := M) (cellApp k A s.hom m)
      (trivComp (Q := M) (readUnitBraid k A b m) (e' m)) (Iso.refl (𝟙 (b.1.obj m))))
    (hT : ∀ m, IsTriv (Q := M) (cellApp k A T.hom m)
      (trivComp (Q := M) (readUnitBraid k A ((OppEnd.monoidal k A).tensorObj a b) m)
        (readTensorFamily k A h g (OppEnd.monoidal k A).tensorUnit.unit m ≪≫
          trivComp (Q := M) (trivMap a.1.toPseudofunctor (e' m)) (e (b.1.obj m))))
      (Iso.refl (𝟙 (a.1.obj (b.1.obj m))))) :
    Descent.tensorCell (OppEnd.monoidal k A).toTensorAssociator
        (OppEnd.monoidal k A).tensorUnit.unit a b T =
      Descent.factorsCell (unitMonoidality (OppEnd.monoidal k A) a b)
        (hexagonCell h g (OppEnd.monoidal k A).tensorUnit.unit) t s := by
  let U := OppEnd.monoidal k A
  let I := U.tensorUnit.unit
  refine eq_of_cellApp fun m ↦ ?_
  have h₁ := core_isTriv_congr (Q := M) (core_isTriv_of_reads (Q := M)
    (reads_leftComp k A a ((unitBraid U).app b) (g I) m)
    (IsTriv.mapComp_hom (Q := M) (P := M) a.1.toPseudofunctor (ex := readUnitBraid k A b m)
      (ey := e' m))) rfl (core_trivComp_trans (Q := M) _ _ _ _)
  have h₂ := core_isTriv_of_reads (Q := M) (reads_leftMap₂ k A s.hom a m)
    (core_isTriv_congr (Q := M) (IsTriv.map₂ (Q := M) (P := M) a.1.toPseudofunctor (hs m)) rfl
      (core_trivMap_refl (Q := M) a.1.toPseudofunctor _))
  have h₃ : IsTriv (Q := M) (cellIso k A (U.tensorIdIso a (U.tensorObj I b)) m).hom
      (readLeft k A a (𝟙 (U.tensorObj I b)) m ≪≫ a.1.mapId _) (Iso.refl _) :=
    (congrArg (· ≫ _) (cellApp_tensorIdIso k A a (U.tensorObj I b) m)).trans (Category.comp_id _)
  have h₄ := core_isTriv_congr (Q := M) (core_isTriv_of_reads (Q := M)
    (reads_rightComp k A ((unitBraid U).app a) (h I) b m) (IsTriv.id (Q := M)
      (ef := trivComp (Q := M) (readUnitBraid k A a (b.1.obj m)) (e (b.1.obj m))))) rfl
    (core_trivComp_trans (Q := M) _ _ _ _)
  have h₅ := core_isTriv_congr (Q := M) (core_isTriv_of_reads (Q := M)
    (reads_rightMap₂ k A t.hom b m) (ht (b.1.obj m))) rfl (Iso.trans_refl _)
  have h₆ : IsTriv (Q := M) (cellIso k A (U.tensorIdIso (U.tensorObj I a) b) m).hom
      (readRight k A (𝟙 (U.tensorObj I a)) b m) (Iso.refl _) :=
    ((congrArg (· ≫ _) (cellApp_tensorIdIso k A (U.tensorObj I a) b m)).trans
      (core_readUnitRight (Q := M) ((U.tensorObj I a).1.mapId (b.1.obj m)))).trans
        (Category.comp_id _)
  have key := core_isTriv_factorsCell (Q := M) (u₁ := cellIso k A (U.assocUnitIso a b I) m)
    (R := cellIso k A (unitMonoidality U a b) m) (S := cellIso k A (hexagonCell h g I) m)
    (lc := cellIso k A (leftComp (S := U.toTensorAssociator) a ((unitBraid U).app b) (g I)) m)
    (li := cellIso k A (U.tensorIdIso a (U.tensorObj I b)) m)
    (u₂ := cellIso k A (U.assocUnitIso a I b) m)
    (rc := cellIso k A (rightComp (S := U.toTensorAssociator) ((unitBraid U).app a) (h I) b) m)
    (ri := cellIso k A (U.tensorIdIso (U.tensorObj I a) b) m)
    (isTriv_assocUnitIso k A m a b I) (isTriv_unitMonoidality k A a b m)
    (isTriv_hexagonCell k A (e (b.1.obj m)) (e' m)) h₁ h₂ h₃ (isTriv_assocUnitIso k A m a I b)
    h₄ h₅ h₆
  exact IsTriv.eq (Q := M) (core_isTriv_tensorCell (Q := M) (T := cellIso k A T m)
    (u := cellIso k A (U.assocUnitIso I a b) m) (hT m) (isTriv_assocUnitIso k A m I a b)) key

end FurtherProofs.EmergentFermions

end
