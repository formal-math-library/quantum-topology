/-
The action of an object as a module 2-functor over the endofunctors.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ActionPassSplit
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ExchangeCoherence
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.UnitCells

/-!
# The action of an object over the endofunctors

Let `M` be a module 2-category over `C`. The action of an object of `C` on `M` is a module 2-functor
over the endofunctors of `M` over `C`.

* `FurtherProofs.EmergentFermions.actPassCell_axiom`: its cells are coherent.
* `FurtherProofs.EmergentFermions.actPassFunctor`: the module 2-functor.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {R : Type u₁} [Bicategory.{w₁, v₁} R] {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- The inverse of a square reads as the comparison of its sides. -/
theorem reads_sidesIso {o p : Q} {e e' : o ⟶ p} {u u' : o ⟶ o} {v : p ⟶ p} (n : u ≫ e' ≅ e ≫ v)
    (α : u ≅ u') (s : u' ≅ 𝟙 o) (t : v ≅ 𝟙 p) :
    Reads (n.inv ≫ α.hom ▷ e') (readComp (Iso.refl e) t) (readComp s (Iso.refl e'))
      ((ρ_ e).hom ≫ (sidesIso n α s t).hom ≫ (λ_ e').inv) := by
  simp [Reads, readComp, sidesIso]

/-- The inverse of a square that drops to an identity square. -/
theorem core_reads_unitSquare {o p : Q} {e : o ⟶ p} {u : o ⟶ o} {v : p ⟶ p} {n : u ≫ e ≅ e ≫ v}
    {s : u ≅ 𝟙 o} {t : v ≅ 𝟙 p} (h : LegsComm n (unitSquare e) s.hom t.hom) :
    Reads n.inv (readComp (Iso.refl e) t) (readComp s (Iso.refl e)) ((ρ_ e).hom ≫ (λ_ e).inv) := by
  have h' : s.hom ▷ e ≫ (λ_ e).hom ≫ (ρ_ e).inv = n.hom ≫ e ◁ t.hom := h
  have h'' : n.inv ≫ s.hom ▷ e = e ◁ t.hom ≫ (ρ_ e).hom ≫ (λ_ e).inv := by
    rw [Iso.inv_comp_eq, ← reassoc_of% h']
    simp
  simpa [Reads, readComp] using h''

/-- The image of a 2-morphism to an identity, next to an identity. -/
theorem core_trivLeg (P : R ⥤ᵖ Q) {o : R} {x : o ⟶ o} (i : x ≅ 𝟙 o) :
    (P.map₂ i.hom ▷ 𝟙 (P.obj o) ≫ P.map (𝟙 o) ◁ 𝟙 (𝟙 (P.obj o))) ≫ (ρ_ _).hom ≫ (P.mapId o).hom =
      (ρ_ (P.map x) ≪≫ trivMap P i).hom := by
  simp

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  (F G H : LinearModuleEnd k A) (c : C) (m : M)

/-- The exchange at identities reads as an identity square. -/
theorem reads_backNat_id :
    Reads (backNat (𝟙 F) (𝟙 c) (𝟙 m)).inv
      (readComp (Iso.refl _) (trivMap (A.actBy c) (evalTriv k A F m)))
      (readComp (ρ_ _ ≪≫ trivMap F.1.toPseudofunctor ((A.actBy c).mapId m)) (Iso.refl _))
      ((ρ_ (backApp F c m)).hom ≫ (λ_ _).inv) := by
  refine core_reads_unitSquare (Q := M) ((backNat_id F c m).of_eq ?_ ?_)
  · refine Eq.trans ?_ (core_trivLeg (R := M) (Q := M) F.1.toPseudofunctor ((A.actBy c).mapId m))
    exact congrArg (fun i => (F.1.map₂ i ▷ 𝟙 _ ≫ _ ◁ 𝟙 _) ≫ _) (actBy_mapId A c m).symm
  · exact congrArg₂ (fun i j => A.act.map₂ (𝟙 (𝟙 c) ×ₘ i) ≫ j)
      (congrArg Iso.hom (core_evalTriv (R := M) (Q := M) F.1.toPseudofunctor m)).symm
      (actBy_mapId A c _).symm

/-- The image of an associativity cell under an endofunctor. -/
theorem reads_act_actPassCell :
    Reads ((evalData k A).actComp (𝟙 F) (𝟙 F)
          (backApp ((OppEnd.monoidal k A).tensorObj G H) c m)
          ((A.actBy c).map (𝟙 (G.1.obj (H.1.obj m)))) ≪≫
        (evalData k A).actHomIso (whiskerLeftIso (𝟙 F) (λ_ (𝟙 F)).symm) (actPassCell c G H m) ≪≫
        ((evalData k A).actComp (𝟙 F) (𝟙 F ≫ 𝟙 F) (𝟙 (G.1.obj (H.1.obj (A.actObj c m))))
          ((G.1.map (backApp H c m) ≫ 𝟙 _) ≫ backApp G c (H.1.obj m))).symm ≪≫
        whiskerLeftIso _ ((evalData k A).actComp (𝟙 F) (𝟙 F) (G.1.map (backApp H c m) ≫ 𝟙 _)
          (backApp G c (H.1.obj m))).symm).hom
      (readComp (ρ_ (F.1.map (backApp ((OppEnd.monoidal k A).tensorObj G H) c m)))
        (ρ_ _ ≪≫ trivMap F.1.toPseudofunctor ((A.actBy c).mapId (G.1.obj (H.1.obj m)))))
      (readComp (evalTriv k A F _) (readComp (ρ_ _ ≪≫ F.1.map₂Iso (ρ_ _)) (ρ_ _)))
      ((ρ_ _).hom ≫ (F.1.map₂ (backSplit G H c m).hom ≫ (F.1.mapComp _ _).hom) ≫
        (λ_ _).inv) := by
  rw [actPassCell_eq]
  have h := core_reads_congr (Q := M) ((reads_actThree k A F _).trans
    (core_readsAssocMap (R := M) (Q := M) F.1.toPseudofunctor ((A.actBy c).mapId _)
      (backSplit G H c m) (ρ_ _))) (readComp_trans (Q := M) _ _ _ _).symm
        (readComp₃_trans (Q := M) _ _ _ _ _ _).symm
  exact core_reads_congr (Q := M) h
    (congrArg (readComp · _) (Iso.trans_refl _))
    (congrArg₂ readComp (core_evalTriv (R := M) (Q := M) _ _).symm
      (congrArg (readComp _) (Iso.trans_refl _)))

/-- An associativity cell reads as the splitting. -/
theorem reads_actPassCell :
    Reads (actPassCell c F G m).hom
      (readComp (Iso.refl (backApp ((OppEnd.monoidal k A).tensorObj F G) c m))
        (trivMap (A.actBy c) (Iso.refl (𝟙 (F.1.obj (G.1.obj m))))))
      (readComp (Iso.refl (𝟙 _)) (readComp (ρ_ (F.1.map (backApp G c m)))
        (Iso.refl (backApp F c (G.1.obj m)))))
      ((ρ_ _).hom ≫ (backSplit F G c m).hom ≫ (λ_ _).inv) := by
  rw [actPassCell_eq]
  exact core_readsAssoc (R := M) (Q := M) (A.actBy c) (backSplit F G c m) (ρ_ _)

/-- **The associativity cells are coherent.** -/
theorem actPassCell_axiom :
    (actPassData k A c).AssocAxiom (fun F G m => actPassCell c F G m) := by
  intro F G H m
  let T := OppEnd.monoidal k A
  exact core_assocAxiom (Q := M)
    (reads_sidesIso (Q := M) (backNat ((OppEnd.monoidal k A).assocApp F G H) (𝟙 c) (𝟙 m)) _ _ _)
    (reads_actPassCell F (T.tensorObj G H) c m) (reads_backNat_id F c (G.1.obj (H.1.obj m)))
    (reads_act_actPassCell F G H c m) (reads_evalPentagon k A F G H (A.actObj c m))
    (core_readsImagePentagon (R := M) (Q := M) (A.actBy c) (IsTriv.of_iso (Q := M) _ _))
    (reads_actPassCell (T.tensorObj F G) H c m) (reads_actPassCell F G c (H.1.obj m))
    (reads_evalAssocNat k A F G (backApp H c m)) (backSplit_cocycle F G H c m)

variable (k A)

/-- The action of an object as a module 2-functor over the endofunctors. -/
def actPassFunctor (c : C) : ModuleTwoFunctor (evalModule k A) (evalModule k A) :=
  functorOfAssoc (actPassData k A c) (fun F G m => actPassCell c F G m)
    (fun f g x => actPassCell_naturality c f g x) (actPassCell_axiom c)

end FurtherProofs.EmergentFermions

end
