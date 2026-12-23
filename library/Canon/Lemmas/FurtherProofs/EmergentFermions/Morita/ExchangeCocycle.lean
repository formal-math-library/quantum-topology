/-
The half-braiding at a composite of three endofunctors of a module 2-category.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.EndMonoidal.Coherence
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.CocycleIff
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.CompositionReading

/-!
# The exchange with a composite of three endofunctors

Let `F` be a linear endofunctor of a module 2-category with a half-braiding. Its component at a
composite of three endofunctors splits into the components at these in two ways, one for each
bracketing, and they agree up to the square of the half-braiding at the associator.

* `FurtherProofs.EmergentFermions.overId`: a square over an identity compares its two sides.
* `FurtherProofs.EmergentFermions.reads_endPentagonator`: the pentagonator of the composition of
  endofunctors reads as coherence.
* `FurtherProofs.EmergentFermions.swapSplit_cocycle_iff`: cells at composites are coherent if and
  only if both splittings agree.
* `FurtherProofs.EmergentFermions.sharpSplit_cocycle`: both splittings of a half-braiding agree.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {R : Type u₁} [Bicategory.{w₁, v₁} R] {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- A square over an identity compares its two sides. -/
def overId (F : R ⥤ᵖ Q) {x : R} {z : Q} {e e' : z ⟶ F.obj x} (n : 𝟙 z ≫ e' ≅ e ≫ F.map (𝟙 x)) :
    e' ≅ e :=
  (λ_ e').symm ≪≫ n ≪≫ whiskerLeftIso e (F.mapId x) ≪≫ ρ_ e

/-- The image of a cell between threefold composites cancels that of its inverse. -/
theorem core_mapThree_inv (F : R ⥤ᵖ Q) {x₀ x₁ x₂ x₃ u₁ u₂ : R} {f₁ : x₀ ⟶ x₁} {f₂ : x₁ ⟶ x₂}
    {f₃ : x₂ ⟶ x₃} {g₁ : x₀ ⟶ u₁} {g₂ : u₁ ⟶ u₂} {g₃ : u₂ ⟶ x₃}
    (η : f₁ ≫ f₂ ≫ f₃ ≅ g₁ ≫ g₂ ≫ g₃) : mapThree F η.hom ≫ mapThree F η.inv = 𝟙 _ := by
  have h : F.map₂ η.hom ≫ F.map₂ η.inv = 𝟙 _ := by
    rw [← F.map₂_comp, Iso.hom_inv_id, F.map₂_id]
  simp only [mapThree, Category.assoc, whiskerLeft_hom_inv_assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% h]
  simp

/-- A 2-morphism whose inverse is read. -/
theorem core_reads_ofInverse {a b : Q} {f g f' g' : a ⟶ b} {η : f ⟶ g} {θ : g ⟶ f} {ef : f ≅ f'}
    {eg : g ≅ g'} {θ' : g' ⟶ f'} {η' : f' ⟶ g'} (h : Reads θ eg ef θ') (e : η ≫ θ = 𝟙 f)
    (e' : θ' ≫ η' = 𝟙 g') : Reads η ef eg η' := by
  unfold Reads at *
  calc
    η ≫ eg.hom = η ≫ (eg.hom ≫ θ') ≫ η' := by rw [Category.assoc, e', Category.comp_id]
    _ = (η ≫ θ) ≫ ef.hom ≫ η' := by rw [← h]; simp
    _ = ef.hom ≫ η' := by rw [e, Category.id_comp]

/-- The image of passing through two factors reads as passing through the images. -/
theorem reads_mapThree_pass (F : R ⥤ᵖ Q) {x y z : R} (q : x ⟶ y) (r : y ⟶ z) :
    Reads (mapThree F (passTensorCell q r))
      (readComp (F.mapId x) (readComp (F.mapComp q r) (F.mapId z)))
      (readComp (Iso.refl (F.map q)) (readComp (F.mapId y) (Iso.refl (F.map r))))
      (passTensorCell (F.map q) (F.map r)) := by
  have h : Reads (mapThree F (passTensorCell q r))
      (readComp (F.mapId x) (readComp (Iso.refl (F.map (q ≫ r))) (F.mapId z)))
      (readComp (Iso.refl (F.map q)) (readComp (F.mapId y) (Iso.refl (F.map r))))
      (𝟙 _ ⊗≫ (F.mapComp q r).hom ⊗≫ 𝟙 _) :=
    core_reads_ofInverse (reads_mapThree_passTensor F q r)
      (core_mapThree_inv F (passTensorCellIso q r)) (by
        calc
          _ = 𝟙 _ ⊗≫ ((F.mapComp q r).inv ≫ (F.mapComp q r).hom) ⊗≫ 𝟙 _ := by bicategory
          _ = _ := by rw [Iso.inv_hom_id]; bicategory)
  unfold Reads at h ⊢
  rw [h]
  simp only [readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom,
    passTensorCell]
  calc
    _ = 𝟙 _ ⊗≫ (F.mapId x).hom ▷ (F.map (q ≫ r) ≫ F.map (𝟙 z)) ⊗≫
          (F.map (q ≫ r) ◁ (F.mapId z).hom ≫ (F.mapComp q r).hom ▷ 𝟙 _) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- The inverse of a 2-morphism that splits a factor joins it. -/
theorem core_reads_splitInv {o₀ o₁ o₂ : Q} {a : o₀ ⟶ o₀} {H : o₀ ⟶ o₂} {b : o₂ ⟶ o₂}
    {F f : o₀ ⟶ o₁} {c : o₁ ⟶ o₁} {G g : o₁ ⟶ o₂} {η : a ≫ H ≫ b ≅ F ≫ c ≫ G} {ea : a ≅ 𝟙 o₀}
    {eb : b ≅ 𝟙 o₂} {ec : c ≅ 𝟙 o₁} {eF : F ≅ f} {eG : G ≅ g} {s : H ≅ f ≫ g}
    (h : Reads η.hom (readComp ea (readComp s eb)) (readComp eF (readComp ec eG))
      (passTensorCell f g)) :
    Reads η.inv (readComp eF (readComp ec eG)) (readComp ea (readComp (Iso.refl H) eb))
      (𝟙 (f ≫ 𝟙 o₁ ≫ g) ⊗≫ s.inv ⊗≫ 𝟙 (𝟙 o₀ ≫ H ≫ 𝟙 o₂)) := by
  have h' := Reads.inv (η' := passTensorCellIso f g) h
  unfold Reads at h' ⊢
  have e : (readComp ea (readComp (Iso.refl H) eb)).hom =
      (readComp ea (readComp s eb)).hom ≫ 𝟙 o₀ ◁ s.inv ▷ 𝟙 o₂ := by
    simp only [readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom,
      id_whiskerRight, Category.id_comp, Category.assoc, ← Bicategory.whiskerLeft_comp,
      whisker_exchange, ← comp_whiskerRight_assoc, Iso.hom_inv_id]
  rw [e, reassoc_of% h', passTensorCellIso]
  simp only [Iso.trans_inv, whiskerLeftIso_inv, Iso.symm_inv]
  exact congrArg (_ ≫ ·) (by bicategory)

/-- The comparison of the sides of a square over an identity with read legs. -/
theorem core_overId_reads (F : R ⥤ᵖ Q) {x : R} {z : Q} {e e' : z ⟶ F.obj x} {y : Q} {θ : z ⟶ z}
    {θ' : F.obj x ⟶ F.obj x} (a : θ ≅ 𝟙 z) (n : θ ≫ e' ≅ e ≫ θ') (b : θ' ≅ F.map (𝟙 x))
    {f f' f'' : z ⟶ y} {r : y ⟶ F.obj x} (s : e ≅ f ≫ r) (t : f ≅ f') (u : f' ≅ f'') :
    (overId F (whiskerRightIso a.symm e' ≪≫ n ≪≫ whiskerLeftIso e b)).hom ≫ s.hom ≫
        (t.hom ≫ u.hom) ▷ r =
      ((λ_ e').symm ≪≫ whiskerRightIso (a ≪≫ Iso.refl _).symm e' ≪≫ n ≪≫
        whiskerLeftIso e (b ≪≫ F.mapId x) ≪≫ ρ_ e).hom ≫ (s ≪≫ whiskerRightIso (t ≪≫ u) r).hom := by
  simp [overId]

end Plain

open HigherFusion.LinearModuleEnd (cellApp cellIso)
open FarTopology.Fusion.OppEnd (readLeft readRight cohThreeTwo reads_of_isTriv' core_isTriv_congr
  core_isTriv_of_eq core_trivSecond core_trivFirst core_id_comp reads_tensorLeftIso3
  reads_tensorRightIso3)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}

section Pentagon

variable (E F G H : LinearModuleEnd k A) (m : M)

/-- The trivialisation of the image of an associator. -/
theorem readLeft_endAssoc_eq :
    readLeft k A H ((LinearModuleEnd.monoidal k A).assocApp E F G) m ≪≫ H.1.mapId _ =
      trivComp (trivMap H.1.toPseudofunctor (Iso.refl (𝟙 (G.1.obj (F.1.obj (E.1.obj m))))))
        (Iso.refl (𝟙 (H.1.obj (G.1.obj (F.1.obj (E.1.obj m)))))) := by
  exact Iso.ext (core_trivSecond (Q := M)
    (core_id_comp (Q := M) (PrelaxFunctor.map₂_id _ _) _))

/-- The trivialisation of an associator at an image. -/
theorem readRight_endAssoc_eq :
    readRight k A ((LinearModuleEnd.monoidal k A).assocApp F G H) E m ≪≫ Iso.refl (𝟙 _) =
      trivComp (trivMap ((F.1.toPseudofunctor.comp G.1.toPseudofunctor).comp H.1.toPseudofunctor)
        (Iso.refl (𝟙 (E.1.obj m)))) (Iso.refl (𝟙 (H.1.obj (G.1.obj (F.1.obj (E.1.obj m)))))) := by
  exact Iso.ext (core_trivFirst (Q := M) (PrelaxFunctor.map₂_id _ _)
    (((F.1.toPseudofunctor.comp G.1.toPseudofunctor).comp H.1.toPseudofunctor).mapId (E.1.obj m))
    (Iso.refl _))

/-- The component of the pentagonator reads as coherence. -/
theorem reads_endPentagonator :
    Reads (cellApp k A ((LinearModuleEnd.monoidal k A).pentagonator.app E F G H).hom m)
      (readComp (readLeft k A H ((LinearModuleEnd.monoidal k A).assocApp E F G) m ≪≫ H.1.mapId _)
        (readComp (Iso.refl (𝟙 _))
          (readRight k A ((LinearModuleEnd.monoidal k A).assocApp F G H) E m ≪≫ Iso.refl (𝟙 _))))
      (readComp (Iso.refl (𝟙 _)) (Iso.refl (𝟙 _)))
      (cohThreeTwo (Q := M) (H.1.obj (G.1.obj (F.1.obj (E.1.obj m))))) := by
  refine reads_of_isTriv' (Q := M) _ _ _ _ _ ?_
  exact core_isTriv_congr (Q := M)
    (core_isTriv_of_eq (Q := M) (LinearModuleEnd.pentagonator_cellApp k A E F G H m))
    (congrArg₂ (fun x y => trivComp x (trivComp (Iso.refl _) y))
      (readLeft_endAssoc_eq E F G H m).symm (readRight_endAssoc_eq E F G H m).symm) rfl

end Pentagon

section Family

variable {P : LinearModuleEnd k A}
  {h : BraidFamily (LinearModuleEnd.monoidal k A).toTensorAssociator P}
  (n : FamilySquares (LinearModuleEnd.monoidal k A).toTensorAssociator h)

/-- The square of 1-morphisms `G (P m) ⟶ P (G m)` at an associator regroups three endofunctors. -/
def swapRegroup (G H K : LinearModuleEnd k A) (m : M) :
    (h ((LinearModuleEnd.monoidal k A).tensorObj G
        ((LinearModuleEnd.monoidal k A).tensorObj H K))).hom.trans.app m ≅
      (h ((LinearModuleEnd.monoidal k A).tensorObj
        ((LinearModuleEnd.monoidal k A).tensorObj G H) K)).hom.trans.app m :=
  overId (x := K.1.obj (H.1.obj (G.1.obj m))) P.1.toPseudofunctor
    (swapSquare n ((LinearModuleEnd.monoidal k A).assocApp G H K) m)

/-- **The cells at composites are coherent if and only if both ways to split the component at a
composite of three endofunctors agree.** -/
theorem swapSplit_cocycle_iff
    (R : ∀ G H, MonoidalityCell (LinearModuleEnd.monoidal k A).toTensorAssociator h G H)
    (G H K : LinearModuleEnd k A) :
    cocycleA (LinearModuleEnd.monoidal k A).pentagonator (fun g ↦ n g) R G H K =
        cocycleB (LinearModuleEnd.monoidal k A).pentagonator R G H K ↔
      ∀ m, (swapRegroup n G H K m).hom ≫
          (swapSplit (R ((LinearModuleEnd.monoidal k A).tensorObj G H) K) m).hom ≫
          (K.1.map₂ (swapSplit (R G H) m).hom ≫ (K.1.mapComp _ _).hom) ▷
            (h K).hom.trans.app (H.1.obj (G.1.obj m)) =
        (swapSplit (R G ((LinearModuleEnd.monoidal k A).tensorObj H K)) m).hom ≫
          _ ◁ (swapSplit (R H K) (G.1.obj m)).hom ≫ (α_ _ _ _).inv := by
  let E := LinearModuleEnd.monoidal k A
  refine Iff.trans ⟨fun e m ↦ congrArg (fun z ↦ cellApp k A z m) e, eq_of_cellApp⟩
    (forall_congr' fun m ↦ ?_)
  have N₁ := core_idSquarePost
    (core_readsSelf (cellIso k A (E.tensorHomIso (Iso.refl (h G)) (E.tensorIdIso H K)) m)
      (readLeft k A (E.tensorObj H K) (h G) m))
    (reads_endAssocNat_left k A (h G) H K m)
  have N₂ := core_idSquarePre
    (core_readsSelf_inv (cellIso k A (E.tensorHomIso (E.tensorIdIso G H) (Iso.refl (h K))) m)
      (readRight k A (h K) (E.tensorObj G H) m))
    (reads_endAssocNat_right k A G H (h K) m)
  have N₃ := reads_endAssocNat_middle k A G (h H) K m
  have hR₂ := core_readSplit_left (Q := M) (reads_swapSplit (R (E.tensorObj G H) K) m)
    (K.1.toPseudofunctor.map₂Iso (swapSplit (R G H) m) ≪≫ K.1.mapComp _ _)
  have R₃ := core_reads_congr (Q := M) ((reads_tensorLeftIso3 k A K (R G H) m).trans₃
      ((reads_mapThree K.1.toPseudofunctor (reads_swapSplit (R G H) m)).trans₃
        (reads_mapThree_pass K.1.toPseudofunctor _ _)))
    (congrArg₂ readComp (core_map₂Iso_refl (Q := M) (R := M) K.1.toPseudofunctor _ _)
      (congrArg (readComp _) (core_map₂Iso_refl (Q := M) (R := M) K.1.toPseudofunctor _ _)))
    (congrArg₂ readComp (congrArg (_ ≪≫ ·) (Iso.trans_refl _))
      (congrArg₂ readComp (core_map₂Iso_refl (Q := M) (R := M) K.1.toPseudofunctor _ _)
        (congrArg (_ ≪≫ ·) (Iso.trans_refl _))))
  have R₄ := core_reads_congr (Q := M) ((reads_tensorRightIso3 k A (R H K).symm G m).trans₃
      (core_reads_splitInv (Q := M) (η := cellIso k A (R H K) (G.1.obj m))
        (reads_swapSplit (R H K) (G.1.obj m)))) rfl
    (congrArg (readComp _) (congrArg (readComp · _) (Iso.trans_refl _)))
  have hB := core_reads_cocycleB (Q := M) (swapSplit (R H K) (G.1.obj m))
      (R₂ := cellIso k A (R (E.tensorObj G H) K) m)
      (N₂ := cellIso k A (whiskerRightIso
        (E.tensorHomIso (E.tensorIdIso G H).symm (Iso.refl (h K))) _ ≪≫
          E.assocNat (𝟙 G) (𝟙 H) (h K)) m)
      (π₄ := cellIso k A (E.pentagonator.app G H P K) m)
      (R₃ := cellIso k A (E.tensorRightIso3 (R G H) K) m)
      (N₃ := cellIso k A (E.assocNat (𝟙 G) (h H) (𝟙 K)) m)
      (R₄ := cellIso k A (E.tensorLeftIso3 G (R H K).symm) m)
      hR₂ N₂ (reads_endPentagonator G H P K m) R₃ N₃ R₄
  exact (core_cocycleA_iff (Q := M) (swapSplit (R H K) (G.1.obj m))
      (eg₀ := readRight k A (E.assocApp G H K) P m ≪≫ Iso.refl _)
      (π₁ := cellIso k A (E.pentagonator.app G H K P) m)
      (n₀ := cellIso k A (n (E.assocApp G H K)) m)
      (π₂ := cellIso k A (E.pentagonator.app P G H K) m)
      (R₁ := cellIso k A (R G (E.tensorObj H K)) m)
      (N₁ := cellIso k A (E.assocNat (h G) (𝟙 H) (𝟙 K) ≪≫ whiskerLeftIso _
        (E.tensorHomIso (Iso.refl (h G)) (E.tensorIdIso H K))) m)
      (π₃ := cellIso k A (E.pentagonator.app G P H K) m)
      (reads_endPentagonator G H K P m) (reads_endPentagonator P G H K m)
      (reads_swapSplit (R G (E.tensorObj H K)) m) N₁ (reads_endPentagonator G P H K m) hB).trans
    (Eq.congr_left (core_overId_reads (R := M) (Q := M) P.1.toPseudofunctor _ _ _ _ _ _).symm)

end Family

variable (X : HalfBraided (LinearModuleEnd.monoidal k A))

/-- The square of a half-braiding at an associator regroups three endofunctors. -/
abbrev sharpRegroup (G H K : LinearModuleEnd k A) (m : M) :
    sharpApp X ((LinearModuleEnd.monoidal k A).tensorObj G
        ((LinearModuleEnd.monoidal k A).tensorObj H K)) m ≅
      sharpApp X ((LinearModuleEnd.monoidal k A).tensorObj
        ((LinearModuleEnd.monoidal k A).tensorObj G H) K) m :=
  swapRegroup X.braiding.squares G H K m

/-- **Both ways to split the component at a composite of three endofunctors agree.** -/
theorem sharpSplit_cocycle (G H K : LinearModuleEnd k A) (m : M) :
    (sharpRegroup X G H K m).hom ≫
        (sharpSplit X ((LinearModuleEnd.monoidal k A).tensorObj G H) K m).hom ≫
        (K.1.map₂ (sharpSplit X G H m).hom ≫ (K.1.mapComp _ _).hom) ▷
          sharpApp X K (H.1.obj (G.1.obj m)) =
      (sharpSplit X G ((LinearModuleEnd.monoidal k A).tensorObj H K) m).hom ≫
        _ ◁ (sharpSplit X H K (G.1.obj m)).hom ≫ (α_ _ _ _).inv :=
  (swapSplit_cocycle_iff X.braiding.squares X.braiding.monoidality G H K).1
    (X.braiding.cocycle G H K) m

end FurtherProofs.EmergentFermions

end
