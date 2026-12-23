/-
The square of a composite half-braiding at an associator, read at an object.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.HalfBraid.MonoidalityNatural
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.FamilySquares
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.SplitIso

/-!
# Regrouping a composite half-braiding

The square of a half-braiding at an associator compares its values at the two bracketings of a
threefold product. For a composite of two half-braidings the comparison is made of those of the
factors.

* `FurtherProofs.EmergentFermions.squareCompare`: the comparison given by a square with trivial
  sides.
* `FurtherProofs.EmergentFermions.regroupIso_tensorFamilySquares`: composite half-braidings.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FarTopology.Fusion.OppEnd
open HigherFusion.LinearModuleEnd (cellIso)

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₁} [Bicategory.{w₁, v₁} Q] {o p : Q}

/-- The comparison of two 1-morphisms given by a square with trivial sides. -/
def squareCompare {g₀ : o ⟶ o} {H₂ H₁ : o ⟶ p} {t : p ⟶ p} (a : g₀ ≅ 𝟙 o) (d : t ≅ 𝟙 p)
    (n : g₀ ≫ H₂ ≅ H₁ ≫ t) : H₂ ≅ H₁ :=
  (λ_ _).symm ≪≫ whiskerRightIso a.symm _ ≪≫ n ≪≫ whiskerLeftIso _ d ≪≫ ρ_ _

/-- The comparison along readings of the square. -/
theorem squareCompare_reads {g₀ g : o ⟶ o} {H₂ H₁ F₂ F₁ : o ⟶ p} {t : p ⟶ p} (l : g₀ ≅ g)
    (a : g ≅ 𝟙 o) (d : t ≅ 𝟙 p) (r₂ : H₂ ≅ F₂) (r₁ : H₁ ≅ F₁) {n : g₀ ≫ H₂ ≅ H₁ ≫ t}
    {n' : g ≫ F₂ ≅ F₁ ≫ 𝟙 p} (h : Reads n.hom (readComp l r₂) (readComp r₁ d) n'.hom) :
    squareCompare (l ≪≫ a) (d ≪≫ Iso.refl _) n ≪≫ r₁ =
      r₂ ≪≫ squareCompare a (Iso.refl _) n' := by
  have hn : n'.hom = (readComp l r₂).inv ≫ n.hom ≫ (readComp r₁ d).hom := by
    rw [Iso.eq_inv_comp]
    exact h.symm
  ext
  simp only [squareCompare, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    hn, readComp, Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Iso.refl_hom,
    Category.comp_id, Bicategory.whiskerLeft_id, Category.id_comp, comp_whiskerRight,
    Category.assoc]
  rw [← whisker_exchange_assoc r₁.hom, whiskerRight_id]
  simp [← whisker_exchange_assoc]

/-- A square reads as its conjugate along its sides. -/
theorem core_readsConjugate {o' p' : Q} {u u₀ : o ⟶ o'} {H₂ : o' ⟶ p'} {H₁ : o ⟶ p}
    {t t₀ : p ⟶ p'} (l : u ≅ u₀) (d : t ≅ t₀) (n : u ≫ H₂ ≅ H₁ ≫ t) :
    Reads n.hom (readComp l (Iso.refl H₂)) (readComp (Iso.refl H₁) d)
      (whiskerRightIso l.symm H₂ ≪≫ n ≪≫ whiskerLeftIso H₁ d).hom := by
  simp [Reads, readComp]

/-- The comparison along a conjugate square. -/
theorem squareCompare_conj {g₀ g : o ⟶ o} {H₂ H₁ : o ⟶ p} {t : p ⟶ p} (l : g₀ ≅ g)
    (a : g ≅ 𝟙 o) (d : t ≅ 𝟙 p) (n : g₀ ≫ H₂ ≅ H₁ ≫ t) :
    squareCompare a (Iso.refl _) (whiskerRightIso l.symm H₂ ≪≫ n ≪≫ whiskerLeftIso H₁ d) =
      squareCompare (l ≪≫ a) (d ≪≫ Iso.refl _) n := by
  simpa using (squareCompare_reads l a d _ _ (core_readsConjugate l d n)).symm

/-- Identity readings drop out of a comparison. -/
theorem core_dropRefl {H₂ H₁ F₂ F₁ : o ⟶ p} {s : H₂ ≅ H₁} {r₁ : H₁ ≅ F₁} {r₂ : H₂ ≅ F₂}
    {j₁ : F₁ ≅ F₁} {j₂ : F₂ ≅ F₂} {t t' : F₂ ≅ F₁} (e : s ≪≫ r₁ ≪≫ j₁ = (r₂ ≪≫ j₂) ≪≫ t)
    (h₁ : j₁ = Iso.refl _) (h₂ : j₂ = Iso.refl _) (ht : t = t') : s ≪≫ r₁ = r₂ ≪≫ t' := by
  subst h₁ h₂ ht
  simpa using e

variable {P : Type u₂} [Bicategory.{w₂, v₂} P] (G : P ⥤ᵖ Q) {x y : P} {z : Q}

/-- The comparison of a square pasted from an image and a square. -/
theorem squareCompare_pasteNat {β : x ⟶ x} (b : β ≅ 𝟙 x) {f' f : x ⟶ y} (s : β ≫ f' ≅ f ≫ 𝟙 y)
    {q' q : G.obj y ⟶ z} (s' : G.map (𝟙 y) ≫ q' ≅ q ≫ 𝟙 z) :
    squareCompare (G.map₂Iso b ≪≫ G.mapId x) (Iso.refl _)
        (CategoryTheory.Bicategory.pasteNat (G.mapSquare s) s') =
      readComp (G.map₂Iso (squareCompare b (Iso.refl _) s))
        (squareCompare (G.mapId y) (Iso.refl _) s') := by
  have hl : G.map₂ (λ_ f').inv = (λ_ (G.map f')).inv ≫ (G.mapId x).inv ▷ G.map f' ≫
      (G.mapComp (𝟙 x) f').inv := by
    rw [← cancel_epi (G.map₂ (λ_ f').hom), ← G.map₂_comp, Iso.hom_inv_id]
    simp
  ext
  simp only [squareCompare, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    readComp, Iso.refl_hom, CategoryTheory.Bicategory.pasteNat, Pseudofunctor.mapSquare,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp, Bicategory.whiskerLeft_id,
    Category.id_comp, hl, Pseudofunctor.map₂_right_unitor,
    Pseudofunctor.map₂_whisker_right, Iso.trans_inv, comp_whiskerRight,
    Bicategory.whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc, PrelaxFunctor.map₂Iso_inv]
  have hI : (G.map f ◁ (G.mapId y).hom) ▷ q' ≫ (ρ_ (G.map f)).hom ▷ q' ≫
      G.map f ◁ (λ_ q').inv ≫ G.map f ◁ (G.mapId y).inv ▷ q' = (α_ _ _ _).hom := by
    calc
      _ = 𝟙 _ ⊗≫ G.map f ◁ ((G.mapId y).hom ≫ (G.mapId y).inv) ▷ q' ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [Iso.hom_inv_id]; bicategory
  rw [reassoc_of% hI]
  bicategory

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  {a b : LinearModuleEnd k A} {h : BraidFamily (OppEnd.monoidal k A).toTensorAssociator a}
  {g : BraidFamily (OppEnd.monoidal k A).toTensorAssociator b}

/-- The square of a composite half-braiding at an associator. -/
theorem regroupIso_tensorFamilySquares
    (n : FamilySquares (OppEnd.monoidal k A).toTensorAssociator h)
    (n₂ : FamilySquares (OppEnd.monoidal k A).toTensorAssociator g)
    (X Y Z : LinearModuleEnd k A) (m : M) :
    regroupIso k A (tensorFamilySquares n n₂) X Y Z m ≪≫
        readTensorFamily k A h g ((OppEnd.monoidal k A).tensorObj
          ((OppEnd.monoidal k A).tensorObj X Y) Z) m =
      readTensorFamily k A h g ((OppEnd.monoidal k A).tensorObj X
          ((OppEnd.monoidal k A).tensorObj Y Z)) m ≪≫
        readComp (a.1.toPseudofunctor.map₂Iso (regroupIso k A n₂ X Y Z m))
          (regroupIso k A n X Y Z (b.1.obj m)) := by
  let θ := (tensorAssociator k A).assocApp X Y Z
  have key := squareCompare_reads (Q := M) (n := cellIso k A (tensorFamilySquares n n₂ θ) m) _
    (((OppEnd.monoidal k A).tensorObj a b).1.mapId (X.1.obj (Y.1.obj (Z.1.obj m)))) _ _ _
    (reads_tensorFamilySquares k A n n₂ θ m (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (core_readsConjugate (Q := M) (readLeft k A b θ m) (readRight k A θ b m)
        (cellIso k A (n₂ θ) m))
      (core_readsConjugate (Q := M) (readLeft k A a θ (b.1.obj m))
        (readRight k A θ a (b.1.obj m)) (cellIso k A (n θ) (b.1.obj m))))
  exact core_dropRefl (Q := M) key (readComp_map₂_refl _ _ _) (readComp_map₂_refl _ _ _)
    ((squareCompare_pasteNat (P := M) (Q := M) a.1.toPseudofunctor (b.1.mapId _) _ _).trans
      (congrArg₂ (fun s t => readComp (a.1.toPseudofunctor.map₂Iso s) t)
        (squareCompare_conj (Q := M) (readLeft k A b θ m) (b.1.mapId _) (readRight k A θ b m)
          (cellIso k A (n₂ θ) m))
        (squareCompare_conj (Q := M) (readLeft k A a θ (b.1.obj m)) (a.1.mapId _)
          (readRight k A θ a (b.1.obj m)) (cellIso k A (n θ) (b.1.obj m)))))

end FurtherProofs.EmergentFermions

end
