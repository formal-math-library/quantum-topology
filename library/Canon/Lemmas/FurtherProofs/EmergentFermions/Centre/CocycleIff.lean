/-
The cocycle law of monoidality cells, read at an object.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.SplitTensor
import Canon.Lemmas.TopologicalTheories.Fusion.HalfBraid.Cocycle

/-!
# The cocycle law at an object

A half-braiding `h` of a linear module endofunctor has monoidality cells, which compare `h_{X ⊗ Y}`
with `h_X` followed by the image of `h_Y`. At an object they obey the cocycle law exactly when both
ways of splitting `h_{X ⊗ (Y ⊗ Z)}` into three factors agree. That the law suffices is
`FarTopology.Fusion.OppEnd.cocycle_at`; it is necessary since the side through a grouped pair
determines its square at the associator.

* `FurtherProofs.EmergentFermions.cocycle_iff`: the cocycle law, object by object.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FarTopology.Fusion.OppEnd
open HigherFusion.LinearModuleEnd (cellApp cellIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₁} [Bicategory.{w₁, v₁} Q] {o₀ o₁ o₂ o₃ : Q}

variable {a : o₀ ⟶ o₀} {H : o₀ ⟶ o₂} {b : o₂ ⟶ o₂} {F f f' : o₀ ⟶ o₁} {c : o₁ ⟶ o₁}
  {G g g' : o₁ ⟶ o₂} {η : a ≫ H ≫ b ⟶ F ≫ c ≫ G} {ea : a ≅ 𝟙 o₀} {eb : b ≅ 𝟙 o₂} {ec : c ≅ 𝟙 o₁}
  {eF : F ≅ f} {eG : G ≅ g} {s : H ≅ f ≫ g}

/-- A cell that passes through two factors, read further along the first. -/
theorem core_readSplit_left
    (h : Reads η (readComp ea (readComp s eb)) (readComp eF (readComp ec eG)) (passTensorCell f g))
    (i : f ≅ f') :
    Reads η (readComp ea (readComp (s ≪≫ whiskerRightIso i g) eb))
      (readComp (eF ≪≫ i) (readComp ec eG)) (passTensorCell f' g) := by
  have hi : whiskerRightIso i g = readComp i (Iso.refl g) := Iso.ext (by simp [readComp])
  rw [hi]
  simpa only [Iso.trans_refl] using core_readSplit_trans h i (Iso.refl g)

/-- A cell that passes through two factors, read further along the second. -/
theorem core_readSplit_right
    (h : Reads η (readComp ea (readComp s eb)) (readComp eF (readComp ec eG)) (passTensorCell f g))
    (j : g ≅ g') :
    Reads η (readComp ea (readComp (s ≪≫ whiskerLeftIso f j) eb))
      (readComp eF (readComp ec (eG ≪≫ j))) (passTensorCell f g') := by
  have hj : whiskerLeftIso f j = readComp (Iso.refl f) j := Iso.ext (by simp [readComp])
  rw [hj]
  simpa only [Iso.trans_refl] using core_readSplit_trans h (Iso.refl f) j

/-- Two whiskered cells follow one another. -/
theorem core_whiskerLeft_trans {p : o₀ ⟶ o₁} {t : o₀ ⟶ o₃} {w w' : o₁ ⟶ o₃} {x : o₀ ⟶ o₃}
    (s : t ≅ p ≫ w) (j : w ≅ w') {w'' : o₁ ⟶ o₃} (μ : w' ⟶ w'') (z : p ≫ w'' ⟶ x) :
    (s ≪≫ whiskerLeftIso p j).hom ≫ p ◁ μ ≫ z = s.hom ≫ p ◁ (j.hom ≫ μ) ≫ z := by
  simp

/-- Whiskering by 1-morphisms isomorphic to identities is faithful. -/
theorem core_whisker_injective {s : o₀ ⟶ o₀} {t : o₁ ⟶ o₁} (c : s ≅ 𝟙 o₀) (d : t ≅ 𝟙 o₁)
    {x y : o₀ ⟶ o₁} {ζ ζ' : x ⟶ y} (h : (s ◁ ζ) ▷ t = (s ◁ ζ') ▷ t) : ζ = ζ' := by
  have e (ξ : x ⟶ y) : ((s ◁ ξ) ▷ t) ≫ (s ≫ y) ◁ d.hom ≫ (ρ_ _).hom ≫ c.hom ▷ y ≫ (λ_ y).hom =
      ((s ≫ x) ◁ d.hom ≫ (ρ_ _).hom ≫ c.hom ▷ x ≫ (λ_ x).hom) ≫ ξ := by
    rw [← whisker_exchange_assoc, whiskerRight_id_assoc]
    simp [whisker_exchange_assoc]
  rw [← cancel_epi ((s ≫ x) ◁ d.hom ≫ (ρ_ _).hom ≫ c.hom ▷ x ≫ (λ_ x).hom), ← e, h, e]

/-- A cell that reads as the regrouping of three factors. -/
theorem core_reads_regroup {p : o₀ ⟶ o₁} {q₁ : o₁ ⟶ o₂} {r₁ : o₂ ⟶ o₃} {w : o₁ ⟶ o₃}
    (μ : w ≅ q₁ ≫ r₁) {g₀ : o₀ ⟶ o₀} {H₁ H₂ : o₀ ⟶ o₃} {t₁ : o₃ ⟶ o₃} (a : g₀ ≅ 𝟙 o₀)
    (e₁ : H₁ ≅ (p ≫ q₁) ≫ r₁) (e₂ : H₂ ≅ p ≫ w) (d : t₁ ≅ 𝟙 o₃) (n : g₀ ≫ H₂ ≅ H₁ ≫ t₁) :
    Reads n.hom (readComp a e₂) (readComp e₁ d)
        ((λ_ (p ≫ w)).hom ≫ p ◁ μ.hom ≫ (α_ p q₁ r₁).inv ≫ (ρ_ ((p ≫ q₁) ≫ r₁)).inv) ↔
      ((λ_ _).symm ≪≫ whiskerRightIso a.symm _ ≪≫ n ≪≫ whiskerLeftIso _ d ≪≫ ρ_ _).hom ≫
          e₁.hom = e₂.hom ≫ p ◁ μ.hom ≫ (α_ p q₁ r₁).inv := by
  have hd : (readComp e₁ d).hom = H₁ ◁ d.hom ≫ (ρ_ H₁).hom ≫ e₁.hom ≫ (ρ_ _).inv := by
    rw [readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, ← whisker_exchange,
      whiskerRight_id]
  rw [← cancel_epi (whiskerRightIso a H₂ ≪≫ λ_ H₂).hom, ← cancel_mono (ρ_ ((p ≫ q₁) ≫ r₁)).inv,
    Reads, hd]
  simp [readComp, -Iso.cancel_iso_inv_right]

/-- **The cocycle law determines the square at the associator.** -/
theorem core_cocycleA_iff {s₁ s₂ g₀ u₁ u₂ : o₀ ⟶ o₀} {H₁ H₂ : o₀ ⟶ o₃}
    {s₄ s₅ t₁ t₂ t₃ : o₃ ⟶ o₃} {F G₁ : o₀ ⟶ o₁} {v₁ v₂ g₂ g₃ g₄ : o₁ ⟶ o₁} {G₅ : o₁ ⟶ o₃}
    {p : o₀ ⟶ o₁} {q₁ : o₁ ⟶ o₂} {r₁ : o₂ ⟶ o₃} {w : o₁ ⟶ o₃} (μ : w ≅ q₁ ≫ r₁)
    {es₁ : s₁ ≅ 𝟙 o₀} {es₂ : s₂ ≅ 𝟙 o₀} {eg₀ : g₀ ≅ 𝟙 o₀} {eu₁ : u₁ ≅ 𝟙 o₀} {eu₂ : u₂ ≅ 𝟙 o₀}
    {eH₁ : H₁ ≅ (p ≫ q₁) ≫ r₁} {eH₂ : H₂ ≅ p ≫ w} {es₄ : s₄ ≅ 𝟙 o₃} {es₅ : s₅ ≅ 𝟙 o₃}
    {et₁ : t₁ ≅ 𝟙 o₃} {et₂ : t₂ ≅ 𝟙 o₃} {et₃ : t₃ ≅ 𝟙 o₃} {eF : F ≅ p} {eG₁ : G₁ ≅ p}
    {ev₁ : v₁ ≅ 𝟙 o₁} {ev₂ : v₂ ≅ 𝟙 o₁} {eg₂ : g₂ ≅ 𝟙 o₁} {eg₃ : g₃ ≅ 𝟙 o₁} {eg₄ : g₄ ≅ 𝟙 o₁}
    {eG₅ : G₅ ≅ w}
    {π₁ : t₁ ≫ t₂ ≫ t₃ ≅ s₄ ≫ s₅} {n₀ : g₀ ≫ H₂ ≅ H₁ ≫ t₁}
    {π₂ : s₁ ≫ s₂ ≫ g₀ ≅ u₁ ≫ u₂} {R₁ : u₂ ≫ H₂ ≫ t₂ ≅ F ≫ v₂ ≫ G₅}
    {N₁ : G₁ ≫ v₁ ≅ u₁ ≫ F} {π₃ : g₂ ≫ g₃ ≫ g₄ ≅ v₁ ≫ v₂}
    (h₁ : Reads π₁.hom (readComp et₁ (readComp et₂ et₃)) (readComp es₄ es₅) (cohThreeTwo o₃))
    (h₂ : Reads π₂.hom (readComp es₁ (readComp es₂ eg₀)) (readComp eu₁ eu₂) (cohThreeTwo o₀))
    (hR : Reads R₁.hom (readComp eu₂ (readComp eH₂ et₂)) (readComp eF (readComp ev₂ eG₅))
      (passTensorCell p w))
    (hN : Reads N₁.hom (readComp eG₁ ev₁) (readComp eu₁ eF) ((ρ_ p).hom ≫ (λ_ p).inv))
    (h₃ : Reads π₃.hom (readComp eg₂ (readComp eg₃ eg₄)) (readComp ev₁ ev₂) (cohThreeTwo o₁))
    {B : s₁ ≫ s₂ ≫ H₁ ≫ s₄ ≫ s₅ ⟶ G₁ ≫ g₂ ≫ g₃ ≫ g₄ ≫ G₅ ≫ t₃}
    (hB : Reads B (readComp es₁ (readComp es₂ (readComp eH₁ (readComp es₄ es₅))))
      (readComp eG₁ (readComp eg₂ (readComp eg₃ (readComp eg₄ (readComp eG₅ et₃)))))
      (passCocycle μ)) :
    𝟙 _ ⊗≫ (s₁ ≫ s₂ ≫ H₁) ◁ π₁.inv ⊗≫
        ((s₁ ≫ s₂) ◁ n₀.inv) ▷ (t₂ ≫ t₃) ⊗≫ π₂.hom ▷ (H₂ ≫ t₂ ≫ t₃) ⊗≫
        (u₁ ◁ R₁.hom) ▷ t₃ ⊗≫ N₁.inv ▷ (v₂ ≫ G₅ ≫ t₃) ⊗≫
        (G₁ ◁ π₃.inv) ▷ (G₅ ≫ t₃) ⊗≫ 𝟙 _ = B ↔
      ((λ_ _).symm ≪≫ whiskerRightIso eg₀.symm _ ≪≫ n₀ ≪≫ whiskerLeftIso _ et₁ ≪≫ ρ_ _).hom ≫
          eH₁.hom = eH₂.hom ≫ p ◁ μ.hom ≫ (α_ p q₁ r₁).inv := by
  rw [← core_reads_regroup]
  refine ⟨fun e => ?_, fun hn => Reads.eq
    (core_reads_cocycleA μ h₁ hn h₂ hR hN h₃) hB rfl⟩
  let n₁ : g₀ ≫ H₂ ≅ H₁ ≫ t₁ := readComp eg₀ eH₂ ≪≫ λ_ _ ≪≫ whiskerLeftIso p μ ≪≫
    (α_ _ _ _).symm ≪≫ (ρ_ _).symm ≪≫ (readComp eH₁ et₁).symm
  have hn₁ : Reads n₁.hom (readComp eg₀ eH₂) (readComp eH₁ et₁)
      ((λ_ (p ≫ w)).hom ≫ p ◁ μ.hom ≫ (α_ p q₁ r₁).inv ≫ (ρ_ ((p ≫ q₁) ≫ r₁)).inv) := by
    simp [Reads, n₁]
  have h := e.trans (Reads.eq (core_reads_cocycleA μ h₁ hn₁ h₂ hR hN h₃) hB rfl).symm
  simp only [bicategoricalComp, cancel_epi, cancel_mono] at h
  have h' := core_whisker_injective (readComp es₁ es₂ ≪≫ λ_ _) (readComp et₂ et₃ ≪≫ λ_ _)
    (ζ := n₀.inv) (ζ' := n₁.inv) (by
      exact h)
  rwa [show n₀ = n₁ from Iso.ext_inv h']

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  {P : LinearModuleEnd k A} {h : BraidFamily (OppEnd.monoidal k A).toTensorAssociator P}

/-- The cocycle law, at one object. -/
theorem cocycle_app_iff (n : FamilySquares (OppEnd.monoidal k A).toTensorAssociator h)
    (R : ∀ X Y, MonoidalityCell (OppEnd.monoidal k A).toTensorAssociator h X Y)
    (X Y Z : LinearModuleEnd k A) (m : M) :
    cellApp k A (cocycleA (OppEnd.monoidal k A).pentagonator (fun g => n g) R X Y Z) m =
        cellApp k A (cocycleB (OppEnd.monoidal k A).pentagonator R X Y Z) m ↔
      (regroupIso k A n X Y Z m).hom ≫
          (splitIso k A (R ((OppEnd.monoidal k A).tensorObj X Y) Z) m).hom ≫
          (splitIso k A (R X Y) (Z.1.obj m)).hom ▷ X.1.map (Y.1.map ((h Z).hom.trans.app m)) =
        (splitIso k A (R X ((OppEnd.monoidal k A).tensorObj Y Z)) m).hom ≫
          (h X).hom.trans.app (Y.1.obj (Z.1.obj m)) ◁
            (X.1.map₂ (splitIso k A (R Y Z) m).hom ≫ (X.1.mapComp _ _).hom) ≫ (α_ _ _ _).inv := by
  let S := tensorAssociator k A
  let p := (h X).hom.trans.app (Y.1.obj (Z.1.obj m))
  let q := (h Y).hom.trans.app (Z.1.obj m)
  let r := (h Z).hom.trans.app m
  have N₁ := core_idSquarePost
    (core_readsSelf (cellIso k A (S.tensorHomIso (Iso.refl (h X)) (S.tensorIdIso Y Z)) m)
      (readRight k A (h X) (S.tensorObj Y Z) m))
    (reads_assocNat_right k A (h X) Y Z m)
  have N₂ := core_idSquarePre
    (core_readsSelf_inv (cellIso k A (S.tensorHomIso (S.tensorIdIso X Y) (Iso.refl (h Z))) m)
      (readLeft k A (S.tensorObj X Y) (h Z) m))
    (reads_assocNat_left k A X Y (h Z) m)
  have N₃ := reads_assocNat_middle k A X (h Y) Z m
  have hR₁ := core_readSplit_right (Q := M) (reads_splitIso k A (R X (S.tensorObj Y Z)) m)
    (X.1.toPseudofunctor.map₂Iso (splitIso k A (R Y Z) m))
  have hR₂ := core_readSplit_left (Q := M) (reads_splitIso k A (R (S.tensorObj X Y) Z) m)
    (splitIso k A (R X Y) (Z.1.obj m))
  have R₃ := (reads_tensorRightIso3 k A (R X Y) Z m).trans₃
    (reads_splitIso k A (R X Y) (Z.1.obj m))
  have hi := reads_mapThree X.1.toPseudofunctor
    (Reads.inv (η := cellIso k A (R Y Z) m) (η' := passTensorCellIso q (Y.1.map r))
      (reads_splitIso k A (R Y Z) m))
  have R₄ := (reads_tensorLeftIso3 k A X (R Y Z).symm m).trans₃
    (hi.trans₃ (reads_mapThree_passTensor X.1.toPseudofunctor q (Y.1.map r)))
  have R₄' := core_reads_congr (Q := M) R₄
    (congrArg₂ readComp (congrArg (_ ≪≫ ·) (Iso.trans_refl _))
      (congrArg₂ readComp (core_map₂Iso_refl (Q := M) (R := M) X.1.toPseudofunctor _ _)
        (congrArg (_ ≪≫ ·) (Iso.trans_refl _))))
    (congrArg₂ readComp (core_map₂Iso_refl (Q := M) (R := M) X.1.toPseudofunctor _ _)
      (congrArg₂ readComp (congrArg (_ ≪≫ ·) (Iso.trans_refl _))
        (core_map₂Iso_refl (Q := M) (R := M) X.1.toPseudofunctor _ _)))
  have hB := core_reads_cocycleB (Q := M) (X.1.mapComp q (Y.1.map r))
      (R₂ := cellIso k A (R (S.tensorObj X Y) Z) m)
      (N₂ := cellIso k A (whiskerRightIso
        (S.tensorHomIso (S.tensorIdIso X Y).symm (Iso.refl (h Z))) _ ≪≫
          S.assocNat (𝟙 X) (𝟙 Y) (h Z)) m)
      (π₄ := cellIso k A ((monoidal k A).pentagonator.app X Y P Z) m)
      (R₃ := cellIso k A (S.tensorRightIso3 (R X Y) Z) m)
      (N₃ := cellIso k A (S.assocNat (𝟙 X) (h Y) (𝟙 Z)) m)
      (R₄ := cellIso k A (S.tensorLeftIso3 X (R Y Z).symm) m)
      hR₂ N₂ (reads_pentagonator k A m X Y P Z) R₃ N₃ R₄'
  have key := core_cocycleA_iff (Q := M) (X.1.mapComp q (Y.1.map r))
      (eg₀ := readLeft k A P (S.assocApp X Y Z) m ≪≫ P.1.mapId _)
      (π₁ := cellIso k A ((monoidal k A).pentagonator.app X Y Z P) m)
      (n₀ := cellIso k A (n (S.assocApp X Y Z)) m)
      (π₂ := cellIso k A ((monoidal k A).pentagonator.app P X Y Z) m)
      (R₁ := cellIso k A (R X (S.tensorObj Y Z)) m)
      (N₁ := cellIso k A (S.assocNat (h X) (𝟙 Y) (𝟙 Z) ≪≫ whiskerLeftIso _
        (S.tensorHomIso (Iso.refl (h X)) (S.tensorIdIso Y Z))) m)
      (π₃ := cellIso k A ((monoidal k A).pentagonator.app X P Y Z) m)
      (reads_pentagonator k A m X Y Z P) (reads_pentagonator k A m P X Y Z) hR₁ N₁
      (reads_pentagonator k A m X P Y Z) hB
  have e : (splitIso k A (R X (S.tensorObj Y Z)) m ≪≫ whiskerLeftIso _
      (X.1.toPseudofunctor.map₂Iso (splitIso k A (R Y Z) m))).hom ≫
        p ◁ (X.1.mapComp q (Y.1.map r)).hom ≫ (α_ p _ _).inv =
      (splitIso k A (R X (S.tensorObj Y Z)) m).hom ≫
        p ◁ (X.1.map₂ (splitIso k A (R Y Z) m).hom ≫ (X.1.mapComp q (Y.1.map r)).hom) ≫
          (α_ p _ _).inv :=
    core_whiskerLeft_trans (Q := M) _ _ _ _
  exact Iff.trans key (Eq.congr_right e)

/-- **The cocycle law at an object.** -/
theorem cocycle_iff (n : FamilySquares (OppEnd.monoidal k A).toTensorAssociator h)
    (R : ∀ X Y, MonoidalityCell (OppEnd.monoidal k A).toTensorAssociator h X Y)
    (X Y Z : LinearModuleEnd k A) :
    cocycleA (OppEnd.monoidal k A).pentagonator (fun g => n g) R X Y Z =
        cocycleB (OppEnd.monoidal k A).pentagonator R X Y Z ↔
      ∀ m : M, (regroupIso k A n X Y Z m).hom ≫
          (splitIso k A (R ((OppEnd.monoidal k A).tensorObj X Y) Z) m).hom ≫
          (splitIso k A (R X Y) (Z.1.obj m)).hom ▷ X.1.map (Y.1.map ((h Z).hom.trans.app m)) =
        (splitIso k A (R X ((OppEnd.monoidal k A).tensorObj Y Z)) m).hom ≫
          (h X).hom.trans.app (Y.1.obj (Z.1.obj m)) ◁
            (X.1.map₂ (splitIso k A (R Y Z) m).hom ≫ (X.1.mapComp _ _).hom) ≫ (α_ _ _ _).inv :=
  ⟨fun e m => (cocycle_app_iff k A n R X Y Z m).1 (congrArg (fun η => cellApp k A η m) e),
    fun e => InducedBicategory.hom₂_ext (Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext
      fun m => (cocycle_app_iff k A n R X Y Z m).2 (e m)))⟩

end FurtherProofs.EmergentFermions
