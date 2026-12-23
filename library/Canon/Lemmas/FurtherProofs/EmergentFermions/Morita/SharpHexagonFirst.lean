/-
The half-braidings of half-braided endofunctors respect the first hexagon.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.SharpBraidCell

/-!
# The first hexagon for half-braided endofunctors

Half-braided endofunctors of a module 2-category are half-braided module 2-functors over the
endofunctors, and these half-braidings are the braiding. Splitting the half-braiding of one of them
at the tensor product of two others therefore corresponds to the first hexagonator of the braiding.

* `FurtherProofs.EmergentFermions.sharp_hexagon₁`: the law.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- **The two sides of the first hexagon.** -/
theorem core_sharpHexagonFirst {o o₁ o₂ o₃ o₄ o₅ o₆ : Q} {p : o ⟶ o₁} {j : o₁ ⟶ o₂} {f : o₂ ⟶ o₃}
    {f' : o₃ ⟶ o₄} {g : o₂ ⟶ o₄} {q : o ⟶ o₅} {r : o₅ ⟶ o₃} {s : o₃ ⟶ o₂} {c : o ⟶ o₃}
    {y : o₁ ⟶ o₆} {w' : o₆ ⟶ o₂} {y' : o₆ ⟶ o₁} {v : o₁ ⟶ o} {x : o ⟶ o₄} {c' : o₆ ⟶ o}
    (ς : g ≅ f ≫ f') (N₁ : p ≫ j ≅ c ≫ s) (S₁ : c ≅ q ≫ r) (S₂ : j ≅ y ≫ w') (N₂ : w' ≫ g ≅ c' ≫ x)
    (S₃ : c' ≅ y' ≫ v) (N₃ : v ≫ c ≅ j ≫ f)
    {f₄ : o₃ ⟶ o₃} (hf₄ : f₄ = 𝟙 o₃) {ga : o₂ ⟶ o₂} (hga : ga = 𝟙 o₂) {gc : o₄ ⟶ o₄}
    (hgc : gc = 𝟙 o₄) {j₂ : o₅ ⟶ o₂} (hj₂ : j₂ = r ≫ s) {j₄ : o₆ ⟶ o₃} (hj₄ : j₄ = w' ≫ f)
    {j₅ : o₁ ⟶ o₄} (hj₅ : j₅ = v ≫ x)
    {hex : f ≫ f₄ ≫ f' ≅ ga ≫ g ≫ gc}
    (h_hex : hex ≍ whiskerLeftIso f (λ_ f') ≪≫ ς.symm ≪≫ (λ_ (g ≫ 𝟙 o₄) ≪≫ ρ_ g).symm)
    {ω₁ : p ≫ j ≫ ga ≅ q ≫ j₂}
    (h_ω₁ : ω₁ ≍ whiskerLeftIso p (ρ_ j) ≪≫ N₁ ≪≫ whiskerRightIso S₁ s ≪≫ α_ q r s)
    {u₁ : j₂ ≫ g ≅ j₂ ≫ g} (h_u₁ : u₁ = Iso.refl _)
    {κ : (p ≫ y) ≫ w' ≅ q ≫ j₂} (h_κ : κ ≍ (invertSquare (Bicategory.conjSquare N₁ S₁ S₂)).symm)
    {ω₂ : w' ≫ g ≫ gc ≅ y' ≫ j₅}
    (h_ω₂ : ω₂ ≍ whiskerLeftIso w' (ρ_ g) ≪≫ N₂ ≪≫ whiskerRightIso S₃ x ≪≫ α_ y' v x)
    {uab : p ≫ v ≅ p ≫ v} (h_uab : uab = Iso.refl _)
    {ω₃ : v ≫ c ≫ f₄ ≅ y ≫ j₄}
    (h_ω₃ : ω₃ ≍ whiskerLeftIso v (ρ_ c) ≪≫ N₃ ≪≫ whiskerRightIso S₂ f ≪≫ α_ y w' f)
    {nat₂ : y' ≫ j₅ ≅ j₄ ≫ f'} (h_nat₂ : nat₂ ≍ invertSquare (Bicategory.conjSquare N₂ S₃ ς))
    {uad : y ≫ y' ≅ y ≫ y'} (h_uad : uad = Iso.refl _) :
    𝟙 (p ≫ j ≫ f ≫ f₄ ≫ f') ⊗≫ p ◁ j ◁ hex.hom ⊗≫ ω₁.hom ▷ (g ≫ gc) ⊗≫ q ◁ (u₁.inv ▷ gc) ⊗≫
        κ.inv ▷ (g ≫ gc) ⊗≫ (p ≫ y) ◁ ω₂.hom ⊗≫ 𝟙 (p ≫ y ≫ y' ≫ j₅) =
      𝟙 (p ≫ j ≫ f ≫ f₄ ≫ f') ⊗≫ (p ◁ N₃.inv) ▷ (f₄ ≫ f') ⊗≫ uab.inv ▷ (c ≫ f₄ ≫ f') ⊗≫
        p ◁ (ω₃.hom ▷ f') ⊗≫ (p ≫ y) ◁ nat₂.inv ⊗≫ (p ◁ uad.inv) ▷ j₅ ⊗≫
        𝟙 (p ≫ y ≫ y' ≫ j₅) := by
  subst hf₄ hga hgc hj₂ hj₄ hj₅ h_u₁ h_uab h_uad
  obtain rfl := eq_of_heq h_hex
  obtain rfl := eq_of_heq h_ω₁
  obtain rfl := eq_of_heq h_κ
  obtain rfl := eq_of_heq h_ω₂
  obtain rfl := eq_of_heq h_ω₃
  obtain rfl := eq_of_heq h_nat₂
  simp only [invertSquare, Bicategory.conjSquare, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    Iso.refl_inv]
  calc
    _ = 𝟙 _ ⊗≫ p ◁ j ◁ ς.inv ⊗≫ (N₁.hom ≫ (S₁.hom ≫ S₁.inv) ▷ s ≫ N₁.inv) ▷ g ⊗≫
          p ◁ S₂.hom ▷ g ⊗≫ p ◁ y ◁ (N₂.hom ≫ S₃.hom ▷ x) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ p ◁ (j ◁ ς.inv ≫ S₂.hom ▷ g) ⊗≫ p ◁ y ◁ (N₂.hom ≫ S₃.hom ▷ x) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id, id_whiskerRight, Category.id_comp, Iso.hom_inv_id]
      bicategory
    _ = 𝟙 _ ⊗≫ p ◁ ((N₃.inv ≫ N₃.hom) ▷ f' ⊗≫ S₂.hom ▷ (f ≫ f')) ⊗≫
          p ◁ y ◁ (w' ◁ ς.inv ≫ N₂.hom ≫ S₃.hom ▷ x) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, whisker_exchange]
      bicategory
    _ = _ := by bicategory

/-- The image of an inverse hexagonator, read as a splitting. -/
theorem core_readsHexR {a b d : Q} {T : a ⟶ b} {t : a ⟶ b} {V v : b ⟶ d} {g : a ⟶ d}
    (r : T ≅ t) (l : V ≅ v) (ς : g ≅ t ≫ v) {κ : 𝟙 a ≫ g ≫ 𝟙 d ≅ T ≫ 𝟙 b ≫ V}
    {κ' : T ≫ 𝟙 b ≫ V ≅ 𝟙 a ≫ g ≫ 𝟙 d} (hκ : κ'.hom = κ.inv)
    (h : Reads κ.hom (readComp (Iso.refl _) (readComp ς (Iso.refl _)))
      (readComp r (readComp (Iso.refl _) l)) (passTensorCell t v)) :
    Reads κ'.hom (readComp r (readComp (Iso.refl _) l))
      (readComp (Iso.refl _) (readComp (Iso.refl _) (Iso.refl _)))
      (whiskerLeftIso t (λ_ v) ≪≫ ς.symm ≪≫ (λ_ (g ≫ 𝟙 d) ≪≫ ρ_ g).symm).hom := by
  have h₁ : κ.hom ≫ (readComp r (readComp (Iso.refl (𝟙 b)) l)).hom =
      (λ_ _).hom ≫ (ρ_ _).hom ≫ ς.hom ≫ t ◁ (λ_ v).inv := by
    rw [h]
    simp only [readComp, passTensorCell, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      Iso.refl_hom]
    bicategory
  have h₂ : (readComp r (readComp (Iso.refl (𝟙 b)) l)).hom =
      κ.inv ≫ (λ_ _).hom ≫ (ρ_ _).hom ≫ ς.hom ≫ t ◁ (λ_ v).inv := by
    rw [← h₁, Iso.inv_hom_id_assoc]
  unfold Reads
  rw [h₂, hκ]
  simp [readComp]

/-- A 2-morphism between comparisons that are identities. -/
theorem core_dropComparisons {a b c b' : Q} {f : a ⟶ b} {g : b ⟶ c} {f' : a ⟶ b'} {g' : b' ⟶ c}
    (η : f ≫ g ⟶ f' ≫ g') :
    (f ◁ 𝟙 g ≫ 𝟙 (f ≫ g)) ≫ η ≫ 𝟙 (f' ≫ g') ≫ f' ◁ 𝟙 g' = η := by
  simp

/-- The splitting of a passing at a composite, read as coherence. -/
theorem core_readsPassSplit {o p q : Q} {F f : o ⟶ p} {G g : p ⟶ q} {e : F ≅ f} {e' : G ≅ g}
    {d : F ≅ f} {d' : G ≅ g} (h : e = d) (h' : e' = d') :
    Reads ((λ_ _ ≪≫ ρ_ _) ≪≫ (readComp e (λ_ _ ≪≫ e')).symm).hom
      (readComp (Iso.refl _) (readComp (Iso.refl _) (Iso.refl _)))
      (readComp d (readComp (Iso.refl _) d')) (middleUnit f g) := by
  subst h h'
  have h : (ρ_ (f ≫ g)).hom ≫ f ◁ (λ_ g).inv = (λ_ _).inv ≫ middleUnit f g := by
    simp only [middleUnit]
    bicategory
  simp [Reads, readComp, h]

/-- A reading of two opposite sides of a square, followed by one of all sides. -/
theorem core_readsSidesFirst {a b c d : Q} {f f' f'' : a ⟶ b} {g g' : b ⟶ d} {p p' : a ⟶ c}
    {q q' q'' : c ⟶ d} {K : f ≫ g ⟶ p ≫ q} {K' : f' ≫ g ⟶ p ≫ q'} {N : f'' ≫ g' ⟶ p' ≫ q''}
    {r : f ≅ f'} {r' : f' ≅ f''} {s : g ≅ g'} {s' : p ≅ p'} {l : q ≅ q'} {l' : q' ≅ q''}
    (h : Reads K (readComp r (Iso.refl g)) (readComp (Iso.refl p) l) K')
    (h' : Reads K' (readComp r' s) (readComp s' l') N) :
    Reads K (readComp (r ≪≫ r') s) (readComp s' (l ≪≫ l')) N := by
  have h'' := h.transComp h'
  rwa [Iso.refl_trans, Iso.refl_trans] at h''

variable {R : Type u₁} [Bicategory.{w₁, v₁} R] (F : R ⥤ᵖ Q)

/-- The image of an identity square is an identity. -/
theorem core_mapSquareRefl {a b c : R} (f : a ⟶ b) (g : b ⟶ c) :
    F.mapSquare (Iso.refl (f ≫ g)) = Iso.refl (F.map f ≫ F.map g) := by
  ext
  change (F.mapComp f g).inv ≫ F.map₂ (𝟙 (f ≫ g)) ≫ (F.mapComp f g).hom = 𝟙 _
  simp

/-- The square of a composite with an identity. -/
theorem core_readsMergeSquare {x y : R} {b : x ⟶ y} {z₁ z₂ : Q} {W w' : F.obj x ⟶ z₁}
    {b' : z₁ ⟶ z₂} {W' w'' : F.obj y ⟶ z₂} {r : W ≅ w'} {r' : W' ≅ w''}
    {S : F.map b ≫ W' ≅ W ≫ b'} {N : F.map b ≫ w'' ≅ w' ≫ b'}
    (hS : S = whiskerLeftIso _ r' ≪≫ N ≪≫ whiskerRightIso r.symm _)
    {K : F.map (𝟙 x ≫ b) ≫ W' ≅ w' ≫ 𝟙 z₁ ≫ b'}
    (h : LegsComm K (sqVPaste (squareOfIso (F.mapId x) r) S) (F.mapComp (𝟙 x) b).hom (𝟙 _)) :
    Reads K.hom (readComp (F.map₂Iso (λ_ b)) r') (readComp (Iso.refl w') (λ_ b')) N.hom := by
  subst hS
  have h₁ : K.hom = _ := ((congrArg (K.hom ≫ ·) (Bicategory.whiskerLeft_id _ _)).trans
    (Category.comp_id _)).symm.trans h.symm
  unfold Reads
  rw [h₁]
  simp only [sqVPaste, squareOfIso, readComp, Iso.trans_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.symm_hom, Iso.refl_hom, PrelaxFunctor.map₂Iso_hom,
    Pseudofunctor.map₂_left_unitor]
  calc
    _ = (F.mapComp (𝟙 x) b).hom ▷ W' ⊗≫ (F.map (𝟙 x) ◁ (F.map b ◁ r'.hom ≫ N.hom ≫ r.inv ▷ b') ≫
          (F.mapId x).hom ▷ (W ≫ b')) ⊗≫ r.hom ▷ b' ⊗≫ 𝟙 _ := by bicategory
    _ = (F.mapComp (𝟙 x) b).hom ▷ W' ⊗≫ (F.mapId x).hom ▷ (F.map b ≫ W') ⊗≫ F.map b ◁ r'.hom ⊗≫
          N.hom ⊗≫ (r.inv ≫ r.hom) ▷ b' ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      bicategory
    _ = _ := by
      rw [Iso.inv_hom_id]
      bicategory

end Plain

open HigherFusion.LinearModuleEnd (cellApp cellIso)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  (L : CentreLaws (LinearModuleEnd.monoidal k A))
  (X Y Z : HalfBraided (LinearModuleEnd.monoidal k A))

/-- The image of a hexagonator of half-braided endofunctors. -/
theorem reads_sharpHexR (m : M) :
    let U := sharpHomomorphism L
    Reads (cellApp k (evalModule k A) ((U.mapComp₃ _ _ _).symm ≪≫
        U.map₂Iso (L.braided.hexagonators.hexR X Y Z).symm ≪≫ U.mapComp₃ _ _ _).hom m)
      (readComp (OppEnd.readLeft k A Z.obj (X.braiding.app Y.obj) m)
        (readComp (Iso.refl (𝟙 _)) (OppEnd.readRight k A (X.braiding.app Z.obj) Y.obj m)))
      (readComp (Iso.refl (𝟙 _)) (readComp (Iso.refl (sharpApp X (L.tensor.obj (Y, Z)).obj m))
        (Iso.refl (𝟙 _))))
      (whiskerLeftIso _ (λ_ _) ≪≫ (sharpSplit X Y.obj Z.obj m).symm ≪≫ (λ_ _ ≪≫ ρ_ _).symm).hom :=
  core_readsHexR (Q := M) _ _ _ (κ := cellIso k A (X.braiding.monoidality Y.obj Z.obj) m)
    (κ' := cellIso k (evalModule k A) (((sharpHomomorphism L).mapComp₃ _ _ _).symm ≪≫
        (sharpHomomorphism L).map₂Iso (L.braided.hexagonators.hexR X Y Z).symm ≪≫
          (sharpHomomorphism L).mapComp₃ _ _ _) m)
    (core_dropComparisons (Q := M) _)
    (reads_sharpSplit X Y.obj Z.obj m)

/-- The splitting of a passing at a composite. -/
theorem reads_passSplit_middle (T T' : LinearModuleEnd k (evalModule k A)) (m : M) :
    Reads (cellApp k (evalModule k A) (passSplit X T T').hom m)
      (readComp (OppEnd.readAssoc k (evalModule k A) (sharpObj X) T T' m)
        (readComp (Iso.refl _) (OppEnd.readAssoc k (evalModule k A) T T' (sharpObj X) m)))
      (readComp (OppEnd.readRight k (evalModule k A) (passMap X T) T' m ≪≫ Iso.refl _)
        (readComp (OppEnd.readAssoc k (evalModule k A) T (sharpObj X) T' m)
          (OppEnd.readLeft k (evalModule k A) T (passMap X T') m ≪≫ T.1.map₂Iso (Iso.refl _))))
      (middleUnit (T.1.χApp X.obj (T'.1.obj m)) (T.1.map (T'.1.χApp X.obj m))) :=
  core_readsPassSplit (Q := M) (Iso.trans_refl _).symm
    (core_padImage (Q := M) (R := M) T.1.toPseudofunctor _)

/-- The naturality of passing at the comparison of tensor products. -/
theorem reads_passNat_sharpTensor (m : M) :
    Reads (cellApp k (evalModule k A) (passNat X ((sharpTensor L).app (Y, Z))).hom m)
      (readComp (OppEnd.readLeft k (evalModule k A) (sharpObj X) ((sharpTensor L).app (Y, Z)) m ≪≫
        X.obj.1.map₂Iso (readSharpTensor L Y Z m)) (readTensorBraiding Y Z X.obj m))
      (readComp (Iso.refl _) (OppEnd.readRight k (evalModule k A) ((sharpTensor L).app (Y, Z))
        (sharpObj X) m ≪≫ readSharpTensor L Y Z (X.obj.1.obj m)))
      (invertSquare (E := M) (passedSquare Y (sharpFunctor Z) X.obj m)).hom :=
  core_readsSidesFirst (Q := M) (reads_passNat X ((sharpTensor L).app (Y, Z)) m)
    (core_readsMergeSquare (Q := M) (R := M) X.obj.1.toPseudofunctor
      (sharpHomSquare_braidApp L Y Z X.obj m)
      (core_legsSecond (E := M) (actionSquare_comp (sharpMerge L Z Y).hom
        (sharp.map (L.braidApp Z Y)).hom X.obj m) (comparisonSquare_merge L Z Y X.obj m)
          (comparisonSquare_sharpComparison (L.braidApp Z Y) X.obj m)))

/-- The naturality of the comparison of tensor products at a braiding. -/
theorem reads_sharpTensorNat_braid (m : M) :
    Reads (cellApp k (evalModule k A) (whiskerRightIso
        ((OppEnd.monoidal k (evalModule k A)).tensorHomIso (sharp.mapId X).symm
          (Iso.refl (sharp.map (L.braidApp Y Z)))) ((sharpTensor L).app (X, L.tensor.obj (Z, Y))) ≪≫
            sharpTensorNat L (𝟙 X) (L.braidApp Y Z)).hom m)
      (readComp (OppEnd.readLeft k (evalModule k A) (sharpObj X) (sharp.map (L.braidApp Y Z)) m ≪≫
          X.obj.1.map₂Iso (Iso.refl (sharpApp Y Z.obj m)))
        (readSharpTensor L X (L.tensor.obj (Z, Y)) m ≪≫ readTensorBraiding Z Y X.obj m))
      (readComp (readSharpTensor L X (L.tensor.obj (Y, Z)) m ≪≫ readTensorBraiding Y Z X.obj m)
        (OppEnd.readRight k A (Y.braiding.app Z.obj) X.obj m))
      (invertSquare (E := M) (passedSquare Z (sharpFunctor Y) X.obj m)).hom :=
  reads_sharpTensorNat_left L X (L.braidApp Y Z) m (reads_sharpBraidingCell Y Z X.obj m)

set_option maxHeartbeats 400000 in
-- The cells of both pastings are unified with their readings.
/-- **The first hexagon.** -/
theorem sharp_hexagon₁ : RespectsFirstHexagon L.braided (sharpHomomorphism L)
    (fun X ↦ sharpBraiding X) (sharpBraidCell L) := by
  intro X Y Z
  refine InducedBicategory.hom₂_ext (Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext
    fun m ↦ ?_))
  let T := sharpTensor L
  let W := L.tensor
  unfold centralHexagonA centralHexagonB
  exact OppEnd.firstHexagon_of_readings k (evalModule k A) m (T.app (X, Y)) (T.app (Y, X))
    (T.app (Y, Z)) (T.app (X, Z)) (T.app (Z, X)) (T.app (W.obj (X, Y), Z)) (T.app (X, W.obj (Y, Z)))
    (T.app (W.obj (Y, X), Z)) (T.app (Y, W.obj (X, Z))) (T.app (Y, W.obj (Z, X)))
    (T.app (W.obj (Y, Z), X)) (sharp.map (L.braidApp X Y)) (sharp.map (L.braidApp X Z))
    (passMap X (sharpObj Y)) (passMap X (sharpObj Z)) (passMap X (sharpObj (W.obj (Y, Z))))
    (passMap X ((OppEnd.monoidal k (evalModule k A)).tensorObj (sharpObj Y) (sharpObj Z)))
    _ (sharpOmega L X Y Z) (sharpBraidCell L X (W.obj (Y, Z))) _ (sharpOmega L Y Z X) _
    (sharpBraidCell L X Y) (sharpOmega L Y X Z) _ (sharpBraidCell L X Z)
    (passSplit X (sharpObj Y) (sharpObj Z))
    (readSharpTensor L X Y _) (readSharpTensor L Y X _) (readSharpTensor L Y Z m)
    (readSharpTensor L Y Z _) (readSharpTensor L X Z m) (readSharpTensor L Z X m)
    (readSharpTensor L _ Z m) (readSharpTensor L X _ m ≪≫ readTensorBraiding Y Z X.obj m)
    (readSharpTensor L _ Z m) (readSharpTensor L Y _ m ≪≫ readTensorBraiding X Z Y.obj m)
    (readSharpTensor L Y _ m ≪≫ readTensorBraiding Z X Y.obj m) (readSharpTensor L _ X m)
    (OppEnd.readLeft k A Z.obj (X.braiding.app Y.obj) m) (Iso.refl (𝟙 _))
    (OppEnd.readRight k A (X.braiding.app Z.obj) Y.obj m)
    (Iso.refl (𝟙 _)) (Iso.refl (sharpApp X (W.obj (Y, Z)).obj m)) (Iso.refl (𝟙 _))
    (Iso.refl (sharpApp X Y.obj _)) (Iso.refl (sharpApp X Z.obj m))
    (Iso.refl (sharpApp Y X.obj _)) (Iso.refl (sharpApp Z X.obj m))
    (readTensorBraiding Y Z X.obj m) (Iso.refl _)
    (whiskerLeftIso _ (λ_ _) ≪≫ (sharpSplit X Y.obj Z.obj m).symm ≪≫ (λ_ _ ≪≫ ρ_ _).symm)
    (whiskerLeftIso _ (ρ_ _) ≪≫ sharpTripleApp X Y Z m) (Iso.refl _)
    (invertSquare (E := M) (passedSquare Y (sharpFunctor Z) X.obj m)).symm
    (whiskerLeftIso _ (ρ_ _) ≪≫ sharpTripleApp Y Z X m)
    (sharpSquare Z (X.braiding.app Y.obj) m)
    (Iso.refl _) (whiskerLeftIso _ (ρ_ _) ≪≫ sharpTripleApp Y X Z m)
    (invertSquare (E := M) (passedSquare Z (sharpFunctor X) Y.obj m)) (Iso.refl _)
    (reads_sharpHexR L X Y Z m) (reads_sharpOmega_split L X Y Z m)
    (reads_sharpBraidCell L X (W.obj (Y, Z)) m rfl (Iso.trans_refl _).symm)
    (reads_passNat_sharpTensor L X Y Z m) (reads_sharpOmega_split L Y Z X m)
    (reads_sharpTensorNat_right L (L.braidApp X Y) Z m)
    (reads_sharpBraidCell L X Y _ (Iso.trans_refl _).symm (Iso.trans_refl _).symm)
    (reads_sharpOmega_split L Y X Z m) (reads_sharpTensorNat_braid L Y X Z m)
    (reads_sharpBraidCell L X Z m (Iso.trans_refl _).symm (Iso.trans_refl _).symm)
    (reads_passSplit_middle X (sharpObj Y) (sharpObj Z) m)
    (core_sharpHexagonFirst (Q := M) (sharpSplit X Y.obj Z.obj m)
      (sharpSquare Z (Y.braiding.app X.obj) m) (sharpSplit Z Y.obj X.obj m)
      (sharpSplit Z X.obj Y.obj m) (sharpSquare X (Z.braiding.app Y.obj) m)
      (sharpSplit X Z.obj Y.obj m) (sharpSquare Z (X.braiding.app Y.obj) m)
      rfl rfl rfl rfl rfl rfl HEq.rfl HEq.rfl rfl
      (heq_of_eq (congrArg (fun S ↦ (invertSquare (E := M) S).symm)
        (passedSquare_sharpFunctor Z Y X.obj m))) HEq.rfl rfl HEq.rfl
      (heq_of_eq (congrArg (invertSquare (E := M)) (passedSquare_sharpFunctor X Z Y.obj m)))
      (core_mapSquareRefl (Q := M) (R := M) Y.obj.1.toPseudofunctor _ _))

end FurtherProofs.EmergentFermions

end
