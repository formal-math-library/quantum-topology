/-
The half-braidings of half-braided endofunctors respect the second hexagon.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.PassedMergingCell
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.SharpHexagonFirst

/-!
# The second hexagon for half-braided endofunctors

Half-braided endofunctors of a module 2-category are half-braided module 2-functors over the
endofunctors, and these half-braidings are the braiding. The half-braiding of a tensor product is
composed of those of its factors, which corresponds to the second hexagonator of the braiding.

* `FurtherProofs.EmergentFermions.sharp_hexagon₂`: the law.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- **The two sides of the second hexagon.** -/
theorem core_sharpHexagonSecond {o o₁ o₂ o₃ o₄ o₅ : Q} {q : o ⟶ o₁} {r : o₁ ⟶ o₂} {s : o₂ ⟶ o₃}
    {a : o₃ ⟶ o₄} {b : o₄ ⟶ o₅} {p : o ⟶ o₅} {j : o₅ ⟶ o₃} {c : o ⟶ o₂} {d : o₂ ⟶ o₁}
    {e : o₁ ⟶ o₅} {c₂ : o₂ ⟶ o₄} {h : o₁ ⟶ o} {y : o₅ ⟶ o₄}
    (N₁ : p ≫ j ≅ c ≫ s) (S₁ : c ≅ q ≫ r) (N₂ : d ≫ e ≅ c₂ ≫ b) (S₂ : c₂ ≅ s ≫ a)
    (N₃ : r ≫ c₂ ≅ e ≫ y) (S₃ : e ≅ h ≫ p)
    {f₄ : o₄ ⟶ o₄} (hf₄ : f₄ = 𝟙 o₄) {ga : o₃ ⟶ o₃} (hga : ga = 𝟙 o₃) {gc : o₅ ⟶ o₅}
    (hgc : gc = 𝟙 o₅) {j₂ : o₁ ⟶ o₃} (hj₂ : j₂ = r ≫ s) {j₃ : o ⟶ o₄} (hj₃ : j₃ = p ≫ y)
    {gb : o₃ ⟶ o₅} (hgb : gb = a ≫ b)
    {hex : a ≫ f₄ ≫ b ≅ ga ≫ gb ≫ gc}
    (h_hex : hex ≍ whiskerLeftIso a (λ_ b) ≪≫ (λ_ ((a ≫ b) ≫ 𝟙 o₅) ≪≫ ρ_ (a ≫ b)).symm)
    {ω₁ : q ≫ j₂ ≫ ga ≅ p ≫ j}
    (h_ω₁ : ω₁ ≍ whiskerLeftIso q (ρ_ (r ≫ s)) ≪≫ (N₁ ≪≫ whiskerRightIso S₁ s ≪≫ α_ q r s).symm)
    {u₁ : j ≫ gb ≅ j ≫ gb} (h_u₁ : u₁ = Iso.refl _)
    {κ : (q ≫ r) ≫ s ≅ p ≫ j} (h_κ : κ = (N₁ ≪≫ whiskerRightIso S₁ s).symm)
    {ω₂ : s ≫ gb ≫ gc ≅ d ≫ e}
    (h_ω₂ : ω₂ ≍ whiskerLeftIso s (ρ_ (a ≫ b)) ≪≫ (N₂ ≪≫ whiskerRightIso S₂ b ≪≫ α_ s a b).symm)
    {nat₁ : h ≫ j₃ ≅ j₂ ≫ a} (h_nat₁ : nat₁ ≍ invertSquare (Bicategory.conjSquare N₃ S₃ S₂))
    {ubd : q ≫ h ≅ q ≫ h} (h_ubd : ubd = Iso.refl _)
    {ω₃ : h ≫ j₃ ≫ f₄ ≅ r ≫ c₂}
    (h_ω₃ : ω₃ ≍ whiskerLeftIso h (ρ_ (p ≫ y)) ≪≫ (N₃ ≪≫ whiskerRightIso S₃ y ≪≫ α_ h p y).symm)
    {uad : r ≫ d ≅ r ≫ d} (h_uad : uad = Iso.refl _) :
    𝟙 (q ≫ j₂ ≫ a ≫ f₄ ≫ b) ⊗≫ q ◁ j₂ ◁ hex.hom ⊗≫ ω₁.hom ▷ (gb ≫ gc) ⊗≫ p ◁ (u₁.inv ▷ gc) ⊗≫
        κ.inv ▷ (gb ≫ gc) ⊗≫ (q ≫ r) ◁ ω₂.hom ⊗≫ 𝟙 (q ≫ r ≫ d ≫ e) =
      𝟙 (q ≫ j₂ ≫ a ≫ f₄ ≫ b) ⊗≫ (q ◁ nat₁.inv) ▷ (f₄ ≫ b) ⊗≫ ubd.inv ▷ (j₃ ≫ f₄ ≫ b) ⊗≫
        q ◁ (ω₃.hom ▷ b) ⊗≫ (q ≫ r) ◁ N₂.inv ⊗≫ (q ◁ uad.inv) ▷ e ⊗≫ 𝟙 (q ≫ r ≫ d ≫ e) := by
  subst hf₄ hga hgc hj₂ hj₃ hgb h_u₁ h_ubd h_uad h_κ
  obtain rfl := eq_of_heq h_hex
  obtain rfl := eq_of_heq h_ω₁
  obtain rfl := eq_of_heq h_ω₂
  obtain rfl := eq_of_heq h_ω₃
  obtain rfl := eq_of_heq h_nat₁
  simp only [invertSquare, Bicategory.conjSquare, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerRightIso_hom, whiskerRightIso_inv, Iso.refl_inv]
  calc
    _ = 𝟙 _ ⊗≫ (S₁.inv ▷ s ≫ (N₁.inv ≫ N₁.hom) ≫ S₁.hom ▷ s) ▷ (a ≫ b) ⊗≫
          q ◁ r ◁ (S₂.inv ▷ b ≫ N₂.inv) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ q ◁ r ◁ (S₂.inv ▷ b ≫ N₂.inv) ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, Category.id_comp, ← comp_whiskerRight, Iso.inv_hom_id]
      bicategory
    _ = 𝟙 _ ⊗≫ q ◁ ((r ◁ S₂.inv ≫ N₃.hom ≫ (S₃.hom ≫ S₃.inv) ▷ y ≫ N₃.inv) ▷ b) ⊗≫
          q ◁ r ◁ N₂.inv ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id, id_whiskerRight, Category.id_comp, Iso.hom_inv_id]
      bicategory
    _ = _ := by bicategory

/-- The image of an inverse hexagonator that only rebrackets. -/
theorem core_readsHexS {a b d : Q} {T t : a ⟶ b} {J : b ⟶ b} {V v : b ⟶ d} {I : a ⟶ a}
    {I' : d ⟶ d} {G : a ⟶ d} (r : T ≅ t) (i : J ≅ 𝟙 b) (l : V ≅ v) (i₁ : I ≅ 𝟙 a) (i₂ : I' ≅ 𝟙 d)
    (e : G ≅ t ≫ v) {κ : I ≫ G ≫ I' ≅ T ≫ J ≫ V} {κ' : T ≫ J ≫ V ≅ I ≫ G ≫ I'}
    (hκ : κ'.hom = κ.inv)
    (h : Reads κ.hom (readComp i₁ (readComp e i₂)) (readComp r (readComp i l)) (middleUnit t v)) :
    Reads κ'.hom (readComp r (readComp i l)) (readComp i₁ (readComp e i₂))
      (whiskerLeftIso t (λ_ v) ≪≫ (λ_ ((t ≫ v) ≫ 𝟙 d) ≪≫ ρ_ (t ≫ v)).symm).hom := by
  have e : middleUnit t v =
      (whiskerLeftIso t (λ_ v) ≪≫ (λ_ ((t ≫ v) ≫ 𝟙 d) ≪≫ ρ_ (t ≫ v)).symm).symm.hom := by
    simp only [middleUnit, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
      Iso.trans_hom]
    bicategory
  exact (Reads.inv (h.of_eq rfl e)).of_eq hκ rfl

/-- The mate of an associativity cell with identities. -/
theorem core_cancelInv {o o₁ o₂ o₃ : Q} {q : o ⟶ o₁} {j₂ : o₁ ⟶ o₃} {p : o ⟶ o₂} {j : o₂ ⟶ o₃}
    (T : p ≫ j ≅ q ≫ j₂) :
    OppEnd.cancelInv (whiskerLeftIso p (ρ_ j) ≪≫ T) (λ_ (𝟙 o₃)) =
      (whiskerLeftIso q (ρ_ j₂) ≪≫ T.symm).hom := by
  simp only [OppEnd.cancelInv, Iso.trans_inv, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerLeftIso_inv]
  bicategory

/-- A square with one end replaced. -/
theorem core_conjSquareLeft {a b a' b' : Q} {u : a ⟶ a'} {v : b ⟶ b'} {x y : a ⟶ b} {x' : a' ⟶ b'}
    {n n' : u ≫ x' ≅ x ≫ v} {e e' : x ≅ y} (hn : n = n') (he : e = e') :
    Bicategory.conjSquare n e (Iso.refl x') = n' ≪≫ whiskerRightIso e' v := by
  subst hn he
  ext
  simp [Bicategory.conjSquare]

/-- A trivial reading before an isomorphism is dropped. -/
theorem core_dropRead {a b c : Q} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (e : f ≫ g ≅ h) :
    (readComp (Iso.refl f) (Iso.refl g) ≪≫ e).hom = e.hom := by
  simp [readComp]

end Plain

open HigherFusion.LinearModuleEnd (cellApp cellIso)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  (L : CentreLaws (LinearModuleEnd.monoidal k A))
  (X Y Z : HalfBraided (LinearModuleEnd.monoidal k A))

/-- The image of the second hexagonator. -/
theorem reads_sharpHexS (m : M) :
    let U := sharpHomomorphism L
    Reads (cellApp k (evalModule k A) ((U.mapComp₃ _ _ _).symm ≪≫
        U.map₂Iso (L.braided.hexagonators.hexS X Y Z).symm ≪≫ U.mapComp₃ _ _ _).hom m)
      (readComp (OppEnd.readRight k A (Y.braiding.app Z.obj) X.obj m)
        (readComp (readInvAssoc k A X.obj Z.obj Y.obj m)
          (OppEnd.readLeft k A Y.obj (X.braiding.app Z.obj) m)))
      (readComp (readInvAssoc k A X.obj Y.obj Z.obj m) (readComp (readTensorBraiding X Y Z.obj m)
        (readInvAssoc k A Z.obj X.obj Y.obj m)))
      (whiskerLeftIso (sharpApp Y Z.obj (X.obj.1.obj m)) (λ_ (Y.obj.1.map (sharpApp X Z.obj m))) ≪≫
        (λ_ _ ≪≫ ρ_ _).symm).hom :=
  core_readsHexS (Q := M) _ _ _ _ _ _
    (κ := cellIso k A (hexagonCell X.braiding.app Y.braiding.app Z.obj) m)
    (κ' := cellIso k (evalModule k A) (((sharpHomomorphism L).mapComp₃ _ _ _).symm ≪≫
        (sharpHomomorphism L).map₂Iso (L.braided.hexagonators.hexS X Y Z).symm ≪≫
          (sharpHomomorphism L).mapComp₃ _ _ _) m)
    (core_dropComparisons (Q := M) _)
    (reads_endHexagonCell X Y Z.obj m)

/-- The mate of the associativity cell. -/
theorem reads_sharpOmegaStar (m : M) :
    Reads (cellApp k (evalModule k A) (TensorComparison.ωStar (S := L.tensorAssociator)
        (S' := (OppEnd.monoidal k (evalModule k A)).toTensorAssociator) (sharpTensor L)
          (sharpOmega L) X Y Z).hom m)
      (readComp (OppEnd.readLeft k (evalModule k A) (sharpObj X) ((sharpTensor L).app (Y, Z)) m ≪≫
          X.obj.1.map₂Iso (readSharpTensor L Y Z m))
        (readComp (readSharpTensor L X (L.tensor.obj (Y, Z)) m ≪≫ readTensorBraiding Y Z X.obj m)
          (readInvAssoc k A X.obj Y.obj Z.obj m)))
      (readComp (OppEnd.readAssocInv k (evalModule k A) (sharpObj X) (sharpObj Y) (sharpObj Z) m)
        (readComp
          (OppEnd.readRight k (evalModule k A) ((sharpTensor L).app (X, Y)) (sharpObj Z) m ≪≫
            readSharpTensor L X Y (Z.obj.1.obj m)) (readSharpTensor L (L.tensor.obj (X, Y)) Z m)))
      ((whiskerLeftIso _ (ρ_ _) ≪≫ (sharpTripleApp X Y Z m).symm).hom ≫ (λ_ _).inv) := by
  refine (OppEnd.reads_ωStar k (evalModule k A) (S := L.tensorAssociator) (F := sharp)
    (sharpTensor L) (sharpOmega L) X Y Z m _ _ (readInvAssoc k A X.obj Y.obj Z.obj m) _ _
    (Iso.refl (𝟙 _)) _ (λ_ (𝟙 _)) (reads_sharpOmega_split L X Y Z m) ?_).of_eq rfl
    (congrArg (· ≫ _) (core_cancelInv (Q := M) (sharpTripleApp X Y Z m)))
  exact (Reads.inv (Q := M)
    (η := cellIso k A ((LinearModuleEnd.monoidal k A).assocUnitIso X.obj Y.obj Z.obj) m)
    (η' := (λ_ (𝟙 _)).symm) (reads_endAssocUnit k A X.obj Y.obj Z.obj m)).of_eq
    ((Category.id_comp _).trans (Category.comp_id _)) rfl

/-- The cell over the comparison of tensor products. -/
theorem reads_sharpLift (m : M) :
    Reads (cellApp k (evalModule k A) (sharpLift L X Y (sharpObj Z)).hom m)
      (readComp (OppEnd.readRight k (evalModule k A) ((sharpTensor L).app (X, Y)) (sharpObj Z) m ≪≫
        readSharpTensor L X Y (Z.obj.1.obj m)) (Iso.refl _))
      (readComp (OppEnd.readTensorFamily k (evalModule k A) (sharpBraiding X).app
          (sharpBraiding Y).app (sharpObj Z) m ≪≫
          readComp (X.obj.1.map₂Iso (Iso.refl (sharpApp Z Y.obj m)))
            (Iso.refl (sharpApp Z X.obj (Y.obj.1.obj m))))
        (OppEnd.readLeft k (evalModule k A) (sharpObj Z) ((sharpTensor L).app (X, Y)) m ≪≫
          Z.obj.1.map₂Iso (readSharpTensor L X Y m)))
      (sharpSquare Z (Y.braiding.app X.obj) m ≪≫
        whiskerRightIso (sharpSplit Z Y.obj X.obj m) _).hom := by
  let T := sharpObj Z
  have h₁ := readsOver_of_conjSquare (D := M) (E := M) (F := T.1.toPseudofunctor)
    (core_conjSquareLeft (Q := M) ((cellSquare_sharpCell (L.braidApp Y X) T m).trans
      (exchangeSquare_sharpFunctor Z (Y.braiding.app X.obj) m))
        (exchangeSplit_sharpFunctor Z X.obj Y.obj m))
  have h₂ := (readsOver_compCell _ _ T m (readsOver_mergeLift L X Y T m) h₁).trans
    (F := T.1.toPseudofunctor) ((readsOver_refl_iff (F := T.1.toPseudofunctor)
      (eu := λ_ _) (ep := λ_ _)).2 (Pseudofunctor.OverCell.leftUnitor_hom _))
  exact core_readsSidesFirst (Q := M) (core_readsSquare (Q := M)
    (OppEnd.readRight k (evalModule k A) ((sharpTensor L).app (X, Y)) T m)
    (OppEnd.readLeft k (evalModule k A) T ((sharpTensor L).app (X, Y)) m)
    (cellIso k (evalModule k A) (sharpLift L X Y T) m))
    (h₂.congr (F := T.1.toPseudofunctor) (core_dropRead (Q := M) _) (core_dropRead (Q := M) _)
      (congrArg (fun i ↦ (OppEnd.readTensorFamily k (evalModule k A) (sharpBraiding X).app
        (sharpBraiding Y).app T m ≪≫ i).hom)
          (readComp_map₂_refl X.obj.1.toPseudofunctor _ _).symm) (Category.comp_id _))

set_option maxHeartbeats 400000 in
-- The cells of both pastings are unified with their readings.
/-- **The second hexagon.** -/
theorem sharp_hexagon₂ : RespectsSecondHexagon L.braided (sharpHomomorphism L)
    (fun X ↦ sharpBraiding X) (sharpBraidCell L) (sharpLift L) := by
  intro X Y Z
  refine InducedBicategory.hom₂_ext (Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext
    fun m ↦ ?_))
  let T := sharpTensor L
  let W := L.tensor
  unfold centralHexagonC centralHexagonD
  exact OppEnd.secondHexagon_of_readings k (evalModule k A) m (T.app (X, Y)) (T.app (Y, Z))
    (T.app (Z, Y)) (T.app (X, Z)) (T.app (Z, X)) (T.app (W.obj (X, Y), Z)) (T.app (X, W.obj (Y, Z)))
    (T.app (X, W.obj (Z, Y))) (T.app (W.obj (X, Z), Y)) (T.app (W.obj (Z, X), Y))
    (T.app (Z, W.obj (X, Y))) (sharp.map (L.braidApp Y Z)) (sharp.map (L.braidApp X Z))
    (passMap Y (sharpObj Z)) (passMap X (sharpObj Z)) (passMap (W.obj (X, Y)) (sharpObj Z))
    (tensorFamily (sharpBraiding X).app (sharpBraiding Y).app (sharpObj Z))
    _ (TensorComparison.ωStar (S := L.tensorAssociator)
        (S' := (OppEnd.monoidal k (evalModule k A)).toTensorAssociator) T (sharpOmega L) X Y Z)
    (sharpBraidCell L (W.obj (X, Y)) Z) (sharpLift L X Y (sharpObj Z))
    (TensorComparison.ωStar (S := L.tensorAssociator)
        (S' := (OppEnd.monoidal k (evalModule k A)).toTensorAssociator) T (sharpOmega L) Z X Y) _
    (sharpBraidCell L Y Z)
    (TensorComparison.ωStar (S := L.tensorAssociator)
        (S' := (OppEnd.monoidal k (evalModule k A)).toTensorAssociator) T (sharpOmega L) X Z Y) _
    (sharpBraidCell L X Z)
    (hexagonCell (sharpBraiding X).app (sharpBraiding Y).app (sharpObj Z))
    (readSharpTensor L X Y _) (readSharpTensor L X Y m) (readSharpTensor L Y Z m)
    (readSharpTensor L Z Y m) (readSharpTensor L X Z _) (readSharpTensor L Z X _)
    (readSharpTensor L _ Z m) (readSharpTensor L X _ m ≪≫ readTensorBraiding Y Z X.obj m)
    (readSharpTensor L X _ m ≪≫ readTensorBraiding Z Y X.obj m)
    (readSharpTensor L _ Y m) (readSharpTensor L _ Y m)
    (readSharpTensor L Z _ m ≪≫ readTensorBraiding X Y Z.obj m)
    (OppEnd.readRight k A (Y.braiding.app Z.obj) X.obj m) (readInvAssoc k A X.obj Z.obj Y.obj m)
    (OppEnd.readLeft k A Y.obj (X.braiding.app Z.obj) m)
    (readInvAssoc k A X.obj Y.obj Z.obj m) (readTensorBraiding X Y Z.obj m)
    (readInvAssoc k A Z.obj X.obj Y.obj m)
    (Iso.refl (sharpApp Y Z.obj m)) (Iso.refl (sharpApp X Z.obj _))
    (Iso.refl (sharpApp Z Y.obj m)) (Iso.refl (sharpApp Z X.obj _))
    (Iso.refl (sharpApp Z (W.obj (X, Y)).obj m))
    (OppEnd.readTensorFamily k (evalModule k A) (sharpBraiding X).app
          (sharpBraiding Y).app (sharpObj Z) m ≪≫
          readComp (X.obj.1.map₂Iso (Iso.refl (sharpApp Z Y.obj m)))
            (Iso.refl (sharpApp Z X.obj (Y.obj.1.obj m))))
    (whiskerLeftIso _ (λ_ _) ≪≫ (λ_ _ ≪≫ ρ_ _).symm)
    (whiskerLeftIso _ (ρ_ _) ≪≫ (sharpTripleApp X Y Z m).symm) (Iso.refl _)
    (sharpSquare Z (Y.braiding.app X.obj) m ≪≫ whiskerRightIso (sharpSplit Z Y.obj X.obj m) _).symm
    (whiskerLeftIso _ (ρ_ _) ≪≫ (sharpTripleApp Z X Y m).symm)
    (invertSquare (E := M) (passedSquare Z (sharpFunctor Y) X.obj m)) (Iso.refl _)
    (whiskerLeftIso _ (ρ_ _) ≪≫ (sharpTripleApp X Z Y m).symm)
    (sharpSquare Y (X.braiding.app Z.obj) m) (Iso.refl _)
    (reads_sharpHexS L X Y Z m) (reads_sharpOmegaStar L X Y Z m)
    (reads_sharpBraidCell L (W.obj (X, Y)) Z m (Iso.trans_refl _).symm rfl)
    (reads_sharpLift L X Y Z m) (reads_sharpOmegaStar L Z X Y m)
    (reads_sharpTensorNat_braid L X Y Z m)
    (reads_sharpBraidCell L Y Z m (Iso.trans_refl _).symm (Iso.trans_refl _).symm)
    (reads_sharpOmegaStar L X Z Y m)
    (reads_sharpTensorNat_right L (L.braidApp X Z) Y m)
    (reads_sharpBraidCell L X Z _ (Iso.trans_refl _).symm (Iso.trans_refl _).symm)
    (OppEnd.reads_hexagonCell (sharpBraiding X).app (sharpBraiding Y).app (sharpObj Z) m
      (Iso.refl _) (Iso.refl _))
    (core_sharpHexagonSecond (Q := M) (sharpSquare Z (Y.braiding.app X.obj) m)
      (sharpSplit Z Y.obj X.obj m) (sharpSquare Y (X.braiding.app Z.obj) m)
      (sharpSplit Y X.obj Z.obj m) (sharpSquare Y (Z.braiding.app X.obj) m)
      (sharpSplit Y Z.obj X.obj m) rfl rfl rfl rfl rfl rfl HEq.rfl HEq.rfl rfl rfl HEq.rfl
      (heq_of_eq (congrArg (invertSquare (E := M)) (passedSquare_sharpFunctor Y Z X.obj m)))
      (core_mapSquareRefl (Q := M) (R := M) X.obj.1.toPseudofunctor _ _) HEq.rfl rfl)

end FurtherProofs.EmergentFermions

end
