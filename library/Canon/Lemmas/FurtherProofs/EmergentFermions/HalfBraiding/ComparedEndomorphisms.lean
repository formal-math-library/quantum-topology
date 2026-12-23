/-
Comparisons of endomorphisms that correspond to a third one.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.NaturalPassages

/-!
# Endomorphisms that correspond to a third one

Let endomorphisms of two objects correspond, along 1-morphisms `e` and `r`, to the same endomorphism
of a third object. If `r` is `e` after an equivalence, the endomorphisms are compared by a pasting,
and a 2-morphism between them that is compatible with 2-morphisms to the identities is this pasting.

* `FurtherProofs.EmergentFermions.comparePaste`
* `FurtherProofs.EmergentFermions.whiskerRight_eq_comparePaste`
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {B : Type u} [Bicategory.{w, v} B] {p q o : B} {a : p ⟶ q} {a' : q ⟶ p} {e : q ⟶ o}
  {r : p ⟶ o} {P₂ : q ⟶ q} {P : o ⟶ o} {Q : p ⟶ p}

/-- The comparison of two endomorphisms that correspond to a third one. -/
def comparePaste (ε : r ≅ a ≫ e) (κ : a' ≫ a ≅ 𝟙 q) (σ : e ≫ P ≅ P₂ ≫ e) (m : Q ≫ r ≅ r ≫ P) :
    (a ≫ P₂ ≫ a') ≫ r ≅ Q ≫ r :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso (a ≫ P₂ ≫ a') ε ≪⊗≫ whiskerLeftIso (a ≫ P₂) (whiskerRightIso κ e)
    ≪⊗≫ whiskerLeftIso a σ.symm ≪⊗≫ whiskerRightIso ε.symm P ≪⊗≫ m.symm ≪⊗≫ Iso.refl _

/-- A 2-morphism between two endomorphisms that commutes with compatible 2-morphisms to the
identities is the comparison of the endomorphisms. -/
theorem whiskerRight_eq_comparePaste {A : a ≫ P₂ ≫ a' ⟶ Q} {D : Q ≅ 𝟙 p} {T : P₂ ⟶ 𝟙 q}
    {t : P ⟶ 𝟙 o} {υ : 𝟙 p ≅ a ≫ a'} (ε : r ≅ a ≫ e) {κ : a' ≫ a ≅ 𝟙 q} {σ : e ≫ P ≅ P₂ ≫ e}
    {m : Q ≫ r ≅ r ≫ P}
    (hυ : υ.inv ▷ a ≫ (λ_ a).hom = (α_ _ _ _).hom ≫ a ◁ κ.hom ≫ (ρ_ a).hom)
    (hσ : SquareComm σ (idNat e) T t) (hm : m.hom ≫ r ◁ t ≫ (ρ_ r).hom = D.hom ▷ r ≫ (λ_ r).hom)
    (hA : A ≫ D.hom = a ◁ (T ▷ a') ≫ a ◁ (λ_ a').hom ≫ υ.inv) :
    A ▷ r = (comparePaste ε κ σ m).hom := by
  have hσ' : σ.inv ≫ e ◁ t ≫ (ρ_ e).hom = T ▷ e ≫ (λ_ e).hom := by
    have h := congrArg (σ.inv ≫ · ≫ (λ_ e).hom) hσ
    simpa [idNat] using h
  have hm' : m.inv ≫ D.hom ▷ r ≫ (λ_ r).hom = r ◁ t ≫ (ρ_ r).hom := by
    rw [← hm, Iso.inv_hom_id_assoc]
  rw [← cancel_mono (D.hom ▷ r ≫ (λ_ r).hom)]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (a ≫ P₂ ≫ a') ◁ ε.hom ⊗≫ (a ≫ P₂) ◁ (κ.hom ▷ e) ⊗≫ a ◁ σ.inv ⊗≫ ε.inv ▷ P ⊗≫
        (m.inv ≫ D.hom ▷ r ≫ (λ_ r).hom) := by
      simp [comparePaste, bicategoricalIsoComp, bicategoricalComp]
    _ = 𝟙 _ ⊗≫ (a ≫ P₂ ≫ a') ◁ ε.hom ⊗≫ (a ≫ P₂) ◁ (κ.hom ▷ e) ⊗≫ a ◁ σ.inv ⊗≫
        (ε.inv ▷ P ≫ r ◁ t) ⊗≫ 𝟙 _ := by
      rw [hm']; bicategory
    _ = 𝟙 _ ⊗≫ (a ≫ P₂ ≫ a') ◁ ε.hom ⊗≫ (a ≫ P₂) ◁ (κ.hom ▷ e) ⊗≫
        a ◁ (σ.inv ≫ e ◁ t ≫ (ρ_ e).hom) ⊗≫ ε.inv ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (a ≫ P₂ ≫ a') ◁ ε.hom ⊗≫ a ◁ (P₂ ◁ (κ.hom ▷ e) ≫ T ▷ (𝟙 q ≫ e)) ⊗≫ ε.inv ⊗≫
        𝟙 _ := by
      rw [hσ']; bicategory
    _ = 𝟙 _ ⊗≫ a ◁ (P₂ ◁ (a' ◁ ε.hom) ≫ T ▷ (a' ≫ a ≫ e)) ⊗≫
        ((α_ _ _ _).hom ≫ a ◁ κ.hom ≫ (ρ_ a).hom) ▷ e ⊗≫ ε.inv ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ a ◁ (T ▷ (a' ≫ r)) ⊗≫ ((a ≫ a') ◁ ε.hom ≫ υ.inv ▷ (a ≫ e)) ⊗≫ ε.inv ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, ← hυ]; bicategory
    _ = 𝟙 _ ⊗≫ a ◁ (T ▷ (a' ≫ r)) ⊗≫ υ.inv ▷ r ⊗≫ (ε.hom ≫ ε.inv) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = (A ≫ D.hom) ▷ r ≫ (λ_ r).hom := by
      rw [hA, Iso.hom_inv_id]; bicategory
    _ = _ := by rw [comp_whiskerRight, Category.assoc]

variable {p₁ q₁ o₁ : B} {a₁ : p₁ ⟶ q₁} {a₁' : q₁ ⟶ p₁} {e₁ : q₁ ⟶ o₁} {r₁ : p₁ ⟶ o₁}
  {P₃ : q₁ ⟶ q₁} {P₁ : o₁ ⟶ o₁} {Q₁ : p₁ ⟶ p₁} {u : p ⟶ p₁} {v : q ⟶ q₁} {z : o ⟶ o₁}
  {na : u ≫ a₁ ≅ a ≫ v} {na' : v ≫ a₁' ≅ a' ≫ u} {ne : v ≫ e₁ ≅ e ≫ z} {nr : u ≫ r₁ ≅ r ≫ z}
  {n₂ : v ≫ P₃ ≅ P₂ ≫ v} {nP : z ≫ P₁ ≅ P ≫ z} {nQ : u ≫ Q₁ ≅ Q ≫ u}

/-- The comparison of two endomorphisms that correspond to a third one is natural. -/
theorem squareComm_comparePaste {ε : r ≅ a ≫ e} {κ : a' ≫ a ≅ 𝟙 q} {σ : e ≫ P ≅ P₂ ≫ e}
    {m : Q ≫ r ≅ r ≫ P} {ε₁ : r₁ ≅ a₁ ≫ e₁} {κ₁ : a₁' ≫ a₁ ≅ 𝟙 q₁} {σ₁ : e₁ ≫ P₁ ≅ P₃ ≫ e₁}
    {m₁ : Q₁ ≫ r₁ ≅ r₁ ≫ P₁} (hε : SquareComm nr (pasteNat na ne) ε.hom ε₁.hom)
    (hκ : SquareComm (pasteNat na' na) (idNat v) κ.hom κ₁.hom)
    (hσ : SquareComm (pasteNat ne nP) (pasteNat n₂ ne) σ.hom σ₁.hom)
    (hm : SquareComm (pasteNat nQ nr) (pasteNat nr nP) m.hom m₁.hom) :
    SquareComm (pasteNat (pasteNat na (pasteNat n₂ na')) nr) (pasteNat nQ nr)
      (comparePaste ε κ σ m).hom (comparePaste ε₁ κ₁ σ₁ m₁).hom := by
  have hε' := SquareComm.inv ε ε₁ hε
  have hσ' := SquareComm.inv σ σ₁ hσ
  have hm' := SquareComm.inv m m₁ hm
  simp only [comparePaste, bicategoricalIsoComp, BicategoricalCoherence.iso, Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  repeat' first
    | with_reducible exact SquareComm.refl _
    | with_reducible exact hε
    | with_reducible exact hε'
    | with_reducible exact hκ
    | with_reducible exact hσ'
    | with_reducible exact hm'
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

end
