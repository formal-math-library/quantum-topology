/-
The associativity equation of a module 2-functor from the joined actions.
-/
import Canon.Lemmas.Bicategory.OverInverse
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.PairTrans
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.PairPost
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.ConjOver
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.UnitCells.Tensor

/-!
# The associativity equation from the joined actions

Let `F` be a pseudofunctor between module 2-categories that commutes with the actions, with cells
`ω` for the associativity. The mates of `ω` are squares over the inverse associativities. If the
cells that join three acting objects lie over one another along these squares, then so do the
pentagonators, which are recovered from them by units and counits, and `ω` satisfies the
associativity equation of a module 2-functor.

* `FurtherProofs.EmergentFermions.liftOver`, `FurtherProofs.EmergentFermions.liftAlong`: the
  squares over the inverse associativities.
* `FurtherProofs.EmergentFermions.overCell_actOver_counit`: counits under an acting object.
* `FurtherProofs.EmergentFermions.overCell_pentagonator_of_joinCell`: the pentagonators.
* `FurtherProofs.EmergentFermions.assocAxiom_of_joinCell`: the associativity equation.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]

/-- A 2-morphism between left adjoints, recovered from its conjugate joined with a counit. -/
theorem core_eq_of_join {o p q r : B} {s₁ : o ⟶ p} {s₂ : p ⟶ q} {s₁' : p ⟶ o} {s₂' : q ⟶ p}
    {f : o ⟶ r} {f' : r ⟶ o} {t : r ⟶ q} {t' : q ⟶ r}
    (adjS : Bicategory.Adjunction (s₁ ≫ s₂) (s₂' ≫ s₁')) (adjF : Bicategory.Adjunction f f')
    (adjT : Bicategory.Adjunction t t') (π : f ≫ t ⟶ s₁ ≫ s₂) (ε : f' ≫ f ⟶ 𝟙 r)
    (hε : adjF.counit = ε) :
    π = (λ_ _).inv ≫ adjS.unit ▷ (f ≫ t) ⊗≫ (s₁ ≫ s₂) ◁ ((α_ s₂' s₁' f).inv ≫
      (conjugateEquiv adjS (adjF.comp adjT) π) ▷ f ≫ (α_ _ _ _).hom ≫ t' ◁ ε ≫ (ρ_ t').hom) ▷ t ⊗≫
      (s₁ ≫ s₂) ◁ adjT.counit ≫ (ρ_ _).hom := by
  subst hε
  generalize hκ : conjugateEquiv adjS (adjF.comp adjT) π = κ
  rw [← (conjugateEquiv adjS (adjF.comp adjT)).eq_symm_apply] at hκ
  rw [hκ, conjugateEquiv_symm_apply']
  simp only [Bicategory.Adjunction.comp, Bicategory.Adjunction.compCounit]
  bicategory

/-- The associativity equation of a module 2-functor from a commuting pair of 2-morphisms between
the legs of pasted squares. -/
theorem core_assoc_of_legsComm {o₁ o₂ o₃ o₄ o₅ o₆ o₇ o₈ o₉ p₁ p₂ p₃ p₄ p₅ : B}
    {u₁ : o₁ ⟶ o₂} {u₂ : o₂ ⟶ o₃} {u₀ : o₁ ⟶ o₄} {u₃ : o₄ ⟶ o₅} {u₄ : o₅ ⟶ o₃}
    {v₁ : p₁ ⟶ p₂} {v₂ : p₂ ⟶ p₃} {v₀ v₀' : p₁ ⟶ p₄} {v₃ : p₄ ⟶ p₅} {v₄ : p₅ ⟶ p₃}
    {y : p₁ ⟶ o₁} {w₁ : p₂ ⟶ o₆} {w₂ : o₆ ⟶ o₂} {q₃ : p₃ ⟶ o₈} {q₂ : o₈ ⟶ o₇} {q₁ : o₇ ⟶ o₃}
    {k' : p₄ ⟶ o₄} {g₂' : p₅ ⟶ o₉} {g₁' : o₉ ⟶ o₅} {i : o₉ ⟶ o₇} {j : o₆ ⟶ o₈}
    {Q : p₃ ⟶ o₇}
    (Z₁ : v₁ ≫ w₁ ≫ w₂ ≅ y ≫ u₁) (Z₂ : j ≫ q₂ ≫ q₁ ≅ w₂ ≫ u₂) (N' : v₂ ≫ q₃ ≅ w₁ ≫ j)
    (Zχ₀ : v₀' ≫ k' ≅ y ≫ u₀) (ι₀ : v₀' ≅ v₀) (Z₃ : v₃ ≫ g₂' ≫ g₁' ≅ k' ≫ u₃)
    (Zχ₄ : i ≫ q₁ ≅ g₁' ≫ u₄) (P' : v₄ ≫ Q ≅ g₂' ≫ i) (f : q₃ ≫ q₂ ≅ Q)
    (σ : u₀ ≫ u₃ ≫ u₄ ⟶ u₁ ≫ u₂) (τ : v₀ ≫ v₃ ≫ v₄ ⟶ v₁ ≫ v₂)
    (h : LegsComm
      (sqVPaste (whiskerRightIso ι₀.symm k' ≪≫ Zχ₀) (sqVPaste Z₃ (pasteNat P' Zχ₄)))
      (sqVPaste Z₁ (whiskerLeftIso v₂ (whiskerRightIso f.symm q₁ ≪≫ α_ _ _ _) ≪≫
        pasteNat N' Z₂)) τ σ) :
    𝟙 (y ≫ u₀ ≫ u₃ ≫ u₄) ⊗≫ (Zχ₀.inv ≫ ι₀.hom ▷ k') ▷ (u₃ ≫ u₄) ⊗≫
        v₀ ◁ Z₃.inv ▷ u₄ ⊗≫ (v₀ ≫ v₃ ≫ g₂') ◁ Zχ₄.inv ⊗≫
        (v₀ ≫ v₃) ◁ (P'.inv ≫ v₄ ◁ f.inv) ▷ q₁ ⊗≫
        τ ▷ (q₃ ≫ q₂ ≫ q₁) ⊗≫ 𝟙 (v₁ ≫ v₂ ≫ q₃ ≫ q₂ ≫ q₁) =
      𝟙 _ ⊗≫ y ◁ σ ⊗≫ Z₁.inv ▷ u₂ ⊗≫ (v₁ ≫ w₁) ◁ Z₂.inv ⊗≫
        v₁ ◁ N'.inv ▷ (q₂ ≫ q₁) ⊗≫ 𝟙 _ := by
  let L := sqVPaste (whiskerRightIso ι₀.symm k' ≪≫ Zχ₀) (sqVPaste Z₃ (pasteNat P' Zχ₄))
  let R := sqVPaste Z₁ (whiskerLeftIso v₂ (whiskerRightIso f.symm q₁ ≪≫ α_ _ _ _) ≪≫
    pasteNat N' Z₂)
  have e : L.inv ≫ τ ▷ (Q ≫ q₁) = y ◁ σ ≫ R.inv := by
    rw [← cancel_mono R.hom, Category.assoc, Category.assoc, R.inv_hom_id, Category.comp_id,
      show τ ▷ (Q ≫ q₁) ≫ R.hom = L.hom ≫ y ◁ σ from h, Iso.inv_hom_id_assoc]
  calc
    _ = 𝟙 _ ⊗≫ (Zχ₀.inv ≫ ι₀.hom ▷ k') ▷ (u₃ ≫ u₄) ⊗≫
        v₀ ◁ Z₃.inv ▷ u₄ ⊗≫ (v₀ ≫ v₃ ≫ g₂') ◁ Zχ₄.inv ⊗≫ (v₀ ≫ v₃) ◁ P'.inv ▷ q₁ ⊗≫
        ((v₀ ≫ v₃ ≫ v₄) ◁ f.inv ≫ τ ▷ (q₃ ≫ q₂)) ▷ q₁ ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (L.inv ≫ τ ▷ (Q ≫ q₁)) ⊗≫ (v₁ ≫ v₂) ◁ f.inv ▷ q₁ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      simp only [L, sqVPaste, pasteNat, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv,
        whiskerLeftIso_inv]
      bicategory
    _ = 𝟙 _ ⊗≫ y ◁ σ ⊗≫ Z₁.inv ▷ u₂ ⊗≫ (v₁ ≫ w₁) ◁ Z₂.inv ⊗≫
        v₁ ◁ N'.inv ▷ (q₂ ≫ q₁) ⊗≫ (v₁ ≫ v₂) ◁ (f.hom ≫ f.inv) ▷ q₁ ⊗≫ 𝟙 _ := by
      rw [e]
      simp only [R, sqVPaste, pasteNat, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv,
        whiskerLeftIso_inv]
      bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {F : ModuleTwoFunctorData A B}

open ModuleTwoFunctorData ActionData Pseudofunctor

/-- The action on the square over an identity. -/
theorem overCell_actOver_id (a : C) {n : N} {m : M} (x : n ⟶ F.obj m) :
    F.OverCell (actOver F (𝟙 a) (F.idOver x)) (F.idOver (B.actHom (𝟙 a) x ≫ F.χApp a m))
      ((B.actBy a).mapId n).hom ((A.actBy a).mapId m).hom := by
  have hK : LegsComm ((B.actBy a).mapSquare (F.idOver x)) (unitSquare (B.actHom (𝟙 a) x))
      ((B.actBy a).mapId n).hom
      ((B.actBy a).map₂ (F.mapId m).hom ≫ ((B.actBy a).mapId (F.obj m)).hom) :=
    ((LegsComm.inv (Iso.refl _) ((B.actBy a).map₂Iso (F.mapId m).symm)
      (((B.actBy a).mapSquare_legsComm (OverCell.idOver_legsComm x)).of_eq
        ((B.actBy a).map₂_id _) rfl)).comp (mapSquare_unitSquare (B.actBy a) x)).of_eq
      (Category.id_comp _) rfl
  have hχ : LegsComm (F.χNat (𝟙 a) (𝟙 m)) (unitSquare (F.χApp a m))
      ((B.actBy a).map₂ (F.mapId m).hom ≫ ((B.actBy a).mapId (F.obj m)).hom)
      (F.map₂ ((A.actBy a).mapId m).hom ≫ (F.mapId (A.actObj a m)).hom) := by
    unfold LegsComm
    simp only [unitSquare, Iso.trans_hom, Iso.symm_hom]
    rw [FarTopology.Fusion.actBy_mapId, FarTopology.Fusion.actBy_mapId]
    exact (F.χ.naturality_id (a, m)).symm
  have h : LegsComm (actOver F (𝟙 a) (F.idOver x))
      (unitSquare (B.actHom (𝟙 a) x ≫ F.χApp a m)) ((B.actBy a).mapId n).hom
      (F.map₂ ((A.actBy a).mapId m).hom ≫ (F.mapId (A.actObj a m)).hom) := by
    rw [← pasteNat_unitSquare, actOver, ← B.actBy_mapSquare]
    exact hK.pasteNat hχ
  exact (h.comp (OverCell.idOver_legsComm (B.actHom (𝟙 a) x ≫ F.χApp a m))).of_eq
    (Category.comp_id _) ((Iso.comp_inv_eq (F.mapId (A.actObj a m))).2 rfl)

/-- Merging and mapping to an identity is the image of a counit. -/
theorem mergeMap_mapId (A : ModuleTwoCategory MC M) (a : C) {m m' : M} {y : m ⟶ m'} {z : m' ⟶ m}
    (t : y ≫ z ≅ 𝟙 m) :
    A.mergeMap a t.hom ≫ ((A.actBy a).mapId m).hom = ((A.actBy a).mapUnitIso t.symm).inv := by
  rw [mergeMap_eq, ← A.actBy_mapComp]
  rfl

/-- The action on squares over a counit. -/
theorem overCell_actOver_counit (a : C) {n n' : N} {m m' : M} {x : n ⟶ F.obj m}
    {x' : n' ⟶ F.obj m'} {p : n ⟶ n'} {q : n' ⟶ n} {y : m ⟶ m'} {z : m' ⟶ m}
    {P : p ≫ x' ≅ x ≫ F.map y} {Q : q ≫ x ≅ x' ≫ F.map z} {s : p ≫ q ≅ 𝟙 n} {t : y ≫ z ≅ 𝟙 m}
    (h : F.OverCell (F.compOver P Q) (F.idOver x) s.hom t.hom) :
    F.OverCell (F.compOver (actOver F (𝟙 a) P) (actOver F (𝟙 a) Q))
      (F.idOver (B.actHom (𝟙 a) x ≫ F.χApp a m)) ((B.actBy a).mapUnitIso s.symm).inv
      ((A.actBy a).mapUnitIso t.symm).inv := by
  exact ((overCell_actOver_mergeMap a h).comp (overCell_actOver_id a x)).of_eq
    (mergeMap_mapId B a s) (congrArg F.map₂ (mergeMap_mapId A a t))

variable (ω : ∀ a b m, F.AssocCell a b m)

/-- The square over the inverse associativity. -/
def liftOver (a b : C) (m : M) :
    actInvApp B a b (F.obj m) ≫ F.χApp (MC.tensorObj a b) m ≅
      (B.actHom (𝟙 a) (F.χApp b m) ≫ F.χApp a (A.actObj b m)) ≫ F.map (actInvApp A a b m) :=
  F.mateOver (A.assocUnit a b m) (actCounit B a b (F.obj m)) (ω a b m).symm

/-- The square over the inverse associativity, along a 1-morphism. -/
def liftAlong (a b : C) {n : N} {m : M} (x : n ⟶ F.obj m) :
    actInvApp B a b n ≫ B.actHom (𝟙 (MC.tensorObj a b)) x ≫ F.χApp (MC.tensorObj a b) m ≅
      (B.actHom (𝟙 a) (B.actHom (𝟙 b) x ≫ F.χApp b m) ≫ F.χApp a (A.actObj b m)) ≫
        F.map (actInvApp A a b m) :=
  F.mateOver (A.assocUnit a b m) (actCounit B a b n) (assocOver ω a b x)

/-- The pentagonator from the cell that joins two acting objects. -/
theorem pentagonator_hom_eq (A : ModuleTwoCategory MC M) (a b c : C) (m : M) :
    (A.pentagonator a b c m).hom = (λ_ _).inv ≫
      ((actAdjunction A (MC.tensorObj a b) c m).comp (actAdjunction A a b (A.actObj c m))).unit ▷
        (A.actHom (MC.assocApp a b c) (𝟙 m) ≫ A.assocApp a (MC.tensorObj b c) m ≫
          A.actHom (𝟙 a) (A.assocApp b c m)) ⊗≫
      (A.assocApp (MC.tensorObj a b) c m ≫ A.assocApp a b (A.actObj c m)) ◁
        (joinCell A a b c m).hom ▷
          (A.assocApp a (MC.tensorObj b c) m ≫ A.actHom (𝟙 a) (A.assocApp b c m)) ⊗≫
      (A.assocApp (MC.tensorObj a b) c m ≫ A.assocApp a b (A.actObj c m)) ◁
        ((actAdjunction A a (MC.tensorObj b c) m).comp
          (A.act.mapAdjunction ((Adjunction.id a).prod (actAdjunction A b c m)))).counit ≫
      (ρ_ _).hom :=
  core_eq_of_join _ (A.act.mapAdjunction ((MC.assocAdjunction a b c).prod (Adjunction.id m))) _ _
    _ (pointAdjunction_counit A m (MC.assocAdjunction a b c) (MC.assocCounitIso a b c).symm rfl)

variable {ω} {a b c : C} {m : M}

-- The coherence of squares over squares is found up to unfolding the ends.
set_option backward.isDefEq.respectTransparency false in
/-- The pentagonators lie over one another if the joined actions do. -/
theorem overCell_pentagonator_of_joinCell (h : F.OverCell
    (F.compOver (liftAlong ω a b (F.χApp c m))
      (F.compOver (liftOver ω (MC.tensorObj a b) c m) (idSquare F (MC.assocApp a b c) m)))
    (F.compOver (actOver F (𝟙 a) (liftOver ω b c m)) (liftOver ω a (MC.tensorObj b c) m))
    (joinCell B a b c (F.obj m)).hom (joinCell A a b c m).hom) :
    F.OverCell
      (F.compOver (idSquare F (MC.assocApp a b c) m)
        (F.compOver (ω a (MC.tensorObj b c) m).symm (actOver F (𝟙 a) (ω b c m).symm)))
      (F.compOver (ω (MC.tensorObj a b) c m).symm (assocOver ω a b (F.χApp c m)))
      (B.pentagonator a b c (F.obj m)).hom (A.pentagonator a b c m).hom := by
  have hu := overCell_compUnit (F := F.toPseudofunctor)
    (adj₁ := actAdjunction B (MC.tensorObj a b) c (F.obj m))
    (Adj₁ := actAdjunction A (MC.tensorObj a b) c m)
    (adj₂ := actAdjunction B a b (B.actObj c (F.obj m)))
    (Adj₂ := actAdjunction A a b (A.actObj c m))
    (nl₁ := (ω (MC.tensorObj a b) c m).symm) (nr₁ := liftOver ω (MC.tensorObj a b) c m)
    (nl₂ := assocOver ω a b (F.χApp c m)) (nr₂ := liftAlong ω a b (F.χApp c m))
    (overCell_unit (η := A.assocUnit (MC.tensorObj a b) c m)
      (η₁ := B.assocUnit (MC.tensorObj a b) c (F.obj m))
      (actAdjunction B (MC.tensorObj a b) c (F.obj m)) rfl rfl (ω (MC.tensorObj a b) c m).symm)
    (overCell_unit (η := A.assocUnit a b (A.actObj c m))
      (η₁ := B.assocUnit a b (B.actObj c (F.obj m)))
      (actAdjunction B a b (B.actObj c (F.obj m))) rfl rfl (assocOver ω a b (F.χApp c m)))
  have hm := overCell_actOver_counit a (s := actCounit B b c (F.obj m)) (t := actCounit A b c m)
    (overCell_counit (η := A.assocUnit b c m) (ε := actCounit A b c m)
      (ε₁ := actCounit B b c (F.obj m)) (actAdjunction A b c m) rfl rfl (ω b c m).symm)
  have hc := overCell_compCounit (F := F.toPseudofunctor)
    (adj₁ := actAdjunction B a (MC.tensorObj b c) (F.obj m))
    (Adj₁ := actAdjunction A a (MC.tensorObj b c) m)
    (adj₂ := B.act.mapAdjunction ((Adjunction.id a).prod (actAdjunction B b c (F.obj m))))
    (Adj₂ := A.act.mapAdjunction ((Adjunction.id a).prod (actAdjunction A b c m)))
    (nl₁ := (ω a (MC.tensorObj b c) m).symm) (nr₁ := liftOver ω a (MC.tensorObj b c) m)
    (nl₂ := actOver F (𝟙 a) (ω b c m).symm) (nr₂ := actOver F (𝟙 a) (liftOver ω b c m))
    (overCell_counit (ε := actCounit A a (MC.tensorObj b c) m)
      (ε₁ := actCounit B a (MC.tensorObj b c) (F.obj m))
      (actAdjunction A a (MC.tensorObj b c) m) rfl rfl (ω a (MC.tensorObj b c) m).symm)
    (by
      rw [objectAdjunction_counit B a (actAdjunction B b c (F.obj m))
          (actCounit B b c (F.obj m)).symm rfl,
        objectAdjunction_counit A a (actAdjunction A b c m) (actCounit A b c m).symm rfl]
      exact hm)
  rw [pentagonator_hom_eq, pentagonator_hom_eq]
  refine (OverCell.leftUnitor_inv _).comp (OverCell.bicategoricalComp (cD := _) (cA := _)
    (hu.whiskerRight _) (OverCell.bicategoricalComp (cD := _) (cA := _)
      ((h.whiskerRight (F.compOver (ω a (MC.tensorObj b c) m).symm
        (actOver F (𝟙 a) (ω b c m).symm))).whiskerLeft _)
      ((hc.whiskerLeft _).comp (OverCell.rightUnitor_hom _))))

variable (ω) in
/-- **The associativity equation from the joined actions.** -/
theorem assocAxiom_of_joinCell (h : ∀ a b c m, F.OverCell
    (F.compOver (liftAlong ω a b (F.χApp c m))
      (F.compOver (liftOver ω (MC.tensorObj a b) c m) (idSquare F (MC.assocApp a b c) m)))
    (F.compOver (actOver F (𝟙 a) (liftOver ω b c m)) (liftOver ω a (MC.tensorObj b c) m))
    (joinCell B a b c (F.obj m)).hom (joinCell A a b c m).hom) : F.AssocAxiom ω := by
  intro a b c m
  have hE : (B.actNat (idNat (𝟙 a)) (ω b c m).symm).inv ≫
      B.actHom (𝟙 a) (B.assocApp b c (F.obj m)) ◁ (B.mergeRight a _ _).inv =
      (B.actIso3 (whiskerLeftIso (𝟙 a) (λ_ (𝟙 a))) (ω b c m).symm).inv := by
    rw [← B.actBy_mapSquare, ← B.actBy_mapComp]
    exact congrArg Iso.inv (Iso.ext (B.actBy_mapSquare_merge a (ω b c m).symm) :
      whiskerLeftIso _ ((B.actBy a).mapComp _ _).symm ≪≫ (B.actBy a).mapSquare _ = _)
  simp only [actIso3, Iso.trans_inv, Category.assoc, whiskerLeftIso_inv] at hE
  have e := core_assoc_of_legsComm _ _ _ _ _ _ _ _ _ _ _
    (overCell_compOver₃_iff.1 (overCell_pentagonator_of_joinCell (h a b c m)))
  rw [hE] at e
  exact e

end FurtherProofs.EmergentFermions
