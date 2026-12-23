/-
The comparison of Serre automorphisms under a composite of braided monoidal homomorphisms.
-/
import Canon.Lemmas.Bicategory.IdentityCalabiYauImage
import Canon.Lemmas.Bicategory.CompositeUnitSquares
import Canon.Lemmas.Bicategory.CompositeHomomorphismBHA2

/-!
# The comparison of Serre automorphisms under a composite

The comparison `TensorComparison.serreSquarePasting` of braided monoidal homomorphism data `H` is
read as a square with identity ends (`serreSquare`), pasted along their ends from seven squares of
`H`: the mate of the right unit cell, `1 ⊗ εR`, the mate of the associativity cell, the braiding
cell, the associativity cell, `1 ⊗ εev` and the right unit cell.  Each of the seven squares of a
composite `KH` is, through comparisons of the ends, that of `K` pasted with the image under `K` of
that of `H`.  So the comparison of `KH` is the image under `K` of the comparison of `H`, followed by
the comparison of `K`.

## Main results

* `serreSquarePasting_eq_loopCell`: the comparison is the 2-cell of `serreSquare`.
* `serreSquarePasting_compBraidedData`: the comparison of a composite.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃ w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace FurtherTheory.SerreComposite

section Plain

variable {D : Type u} [Bicategory.{w, v} D]

/-- A square pasted from the inverses of two squares, over plain cells. -/
theorem core_serreSqNat {P P' Q Q' R R' : D} {F : P ⟶ Q} {F' : P' ⟶ Q'} {t : P' ⟶ R}
    {c : R ⟶ P} {t' : Q' ⟶ R'} {c' : R' ⟶ Q} {G G' : R ⟶ R'} (σ : F' ≫ t' ≅ t ≫ G) (e : G ≅ G')
    (ν : G' ≫ c' ≅ c ≫ F) :
    (Iso.refl _ ≪⊗≫ whiskerLeftIso t (whiskerRightIso e c' ≪≫ ν).symm ≪⊗≫
        whiskerRightIso σ.symm c' ≪⊗≫ Iso.refl _ : (t ≫ c) ≫ F ≅ F' ≫ t' ≫ c') =
      (pasteNat (σ ≪≫ whiskerLeftIso t e) ν).symm := by
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerRight_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    Iso.refl_hom, pasteNat]
  bicategory

/-- The mate of a square of three 1-cells on each side, over plain cells. -/
theorem core_serreSqMate {a a' b b' c c' : D} {l₁ : a ⟶ a'} {r₁ : a' ⟶ a} {l₂ : b ⟶ b'}
    {r₂ : b' ⟶ b} {x : a' ⟶ c'} {y : c' ⟶ b'} {p : a ⟶ c} {q : c ⟶ b} (ε : r₁ ≫ l₁ ≅ 𝟙 a')
    (m : l₂ ≫ r₂ ≅ 𝟙 b) (ω : l₁ ≫ x ≫ y ≅ p ≫ q ≫ l₂) :
    (Iso.refl _ ≪⊗≫ whiskerRightIso ε.symm ((x ≫ y) ≫ r₂) ≪⊗≫
        whiskerLeftIso r₁ (whiskerRightIso ω r₂) ≪⊗≫ whiskerLeftIso (r₁ ≫ p ≫ q) m ≪⊗≫
        Iso.refl _ : (x ≫ y) ≫ r₂ ≅ r₁ ≫ p ≫ q) =
      (mateSquare m.symm ε (ω ≪≫ (α_ p q l₂).symm)).symm := by
  ext
  simp only [bicategoricalIsoComp, BicategoricalCoherence.refl_iso,
    BicategoricalCoherence.whiskerLeft_iso, BicategoricalCoherence.whiskerRight_iso,
    BicategoricalCoherence.right_iso, BicategoricalCoherence.assoc_iso,
    BicategoricalCoherence.assoc'_iso, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    Iso.refl_hom, mateSquare]
  bicategory

/-- The 2-cell of a square with identity ends. -/
def loopCell {a : D} {p q : a ⟶ a} (σ : p ≫ 𝟙 a ≅ 𝟙 a ≫ q) : q ≅ p :=
  (λ_ q).symm ≪≫ σ.symm ≪≫ ρ_ p

/-- A square with identity ends from its 2-cell. -/
theorem hom_eq_loopCell {a : D} {p q : a ⟶ a} (σ : p ≫ 𝟙 a ≅ 𝟙 a ≫ q) :
    σ.hom = (ρ_ p).hom ≫ (loopCell σ).inv ≫ (λ_ q).inv := by
  simp [loopCell]

/-- If a square with identity ends is, through the unit constraint of `K`, the pasting of another
with the image of a third, then its 2-cell is the composite of their 2-cells. -/
theorem core_loopComp {E : Type u₁} [Bicategory.{w₁, v₁} E] (K : E ⥤ᵖ D) {x : E} {p h : x ⟶ x}
    {p' h' q : K.obj x ⟶ K.obj x} {σ : p ≫ 𝟙 x ≅ 𝟙 x ≫ h} {τ : q ≫ 𝟙 (K.obj x) ≅ 𝟙 (K.obj x) ≫ p'}
    {σ' : p' ≫ K.map (𝟙 x) ≅ K.map (𝟙 x) ≫ h'} {υ : q ≫ 𝟙 (K.obj x) ≅ 𝟙 (K.obj x) ≫ h'}
    (c : K.map p ≅ p') (c' : K.map h ≅ h') (h₁ : LegsComm σ' (K.mapSquare σ) c.inv c'.inv)
    (h₂ : SquareComm (pasteNat τ σ') υ (λ_ (K.map (𝟙 x)) ≪≫ K.mapId x).hom
      (λ_ (K.map (𝟙 x)) ≪≫ K.mapId x).hom) :
    c' ≪≫ loopCell υ = K.map₂Iso (loopCell σ) ≪≫ c ≪≫ loopCell τ := by
  have hl : K.map₂ (λ_ h).inv = (λ_ (K.map h)).inv ≫ (K.mapId x).inv ▷ K.map h ≫
      (K.mapComp (𝟙 x) h).inv := by
    rw [← cancel_epi (K.map₂ (λ_ h).hom), ← K.map₂_comp]
    simp [Pseudofunctor.map₂_left_unitor]
  have e : (K.mapSquare σ).hom = K.map p ◁ (K.mapId x).hom ≫ (ρ_ (K.map p)).hom ≫
      K.map₂ (loopCell σ).inv ≫ (λ_ (K.map h)).inv ≫ (K.mapId x).inv ▷ K.map h := by
    simp only [Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom]
    rw [hom_eq_loopCell σ, K.map₂_comp, K.map₂_comp, hl, Pseudofunctor.map₂_right_unitor]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  have hσ : σ'.hom = p' ◁ (K.mapId x).hom ≫ (ρ_ p').hom ≫ c.inv ≫ K.map₂ (loopCell σ).inv ≫
      c'.hom ≫ (λ_ h').inv ≫ (K.mapId x).inv ▷ h' := by
    unfold LegsComm at h₁
    rw [← cancel_mono (K.map (𝟙 x) ◁ c'.inv), ← h₁, e]
    simp only [Category.assoc]
    rw [← whisker_exchange_assoc, rightUnitor_naturality_assoc, ← whisker_exchange,
      ← leftUnitor_inv_naturality_assoc, Iso.hom_inv_id_assoc]
  have hυ : (ρ_ q).hom ≫ (loopCell υ).inv ≫ (λ_ h').inv =
      (ρ_ q).hom ≫ ((loopCell τ).inv ≫ c.inv ≫ K.map₂ (loopCell σ).inv ≫ c'.hom) ≫
        (λ_ h').inv := by
    unfold SquareComm at h₂
    rw [← hom_eq_loopCell υ, ← cancel_epi (q ◁ (λ_ (K.map (𝟙 x)) ≪≫ K.mapId x).hom), h₂]
    simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      hom_eq_loopCell τ, hσ]
    calc
      _ = 𝟙 _ ⊗≫ ((loopCell τ).inv ▷ K.map (𝟙 x) ≫ p' ◁ (K.mapId x).hom) ⊗≫
          (c.inv ≫ K.map₂ (loopCell σ).inv ≫ c'.hom) ⊗≫
          ((K.mapId x).inv ≫ (K.mapId x).hom) ▷ h' ⊗≫ 𝟙 _ := by
        bicategory
      _ = _ := by
        rw [← whisker_exchange, Iso.inv_hom_id]
        bicategory
  rw [cancel_epi, cancel_mono] at hυ
  ext
  rw [Iso.trans_hom, ← cancel_mono (loopCell υ).inv, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, hυ]
  simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← K.map₂_comp_assoc, Iso.hom_inv_id, K.map₂_id, Category.id_comp]

/-- The image of a square pasted to others, one square at a time. -/
theorem mapSquare_cons {E : Type u₁} [Bicategory.{w₁, v₁} E] (K : E ⥤ᵖ D) {a a' b b' c c' : E}
    {u : a ⟶ b} {u' : a' ⟶ b'} {s : b ⟶ c} {s' : b' ⟶ c'} {x : a ⟶ a'} {y : b ⟶ b'} {z : c ⟶ c'}
    {t : K.obj b ⟶ K.obj c} {t' : K.obj b' ⟶ K.obj c'} (σ : u ≫ y ≅ x ≫ u') {τ : s ≫ z ≅ y ≫ s'}
    {τ' : t ≫ K.map z ≅ K.map y ≫ t'} {e : K.map s ≅ t} {e' : K.map s' ≅ t'}
    (h : LegsComm τ' (K.mapSquare τ) e.inv e'.inv) :
    LegsComm (sqVPaste (K.mapSquare σ) τ') (K.mapSquare (sqVPaste σ τ))
      (K.mapComp u s ≪≫ whiskerLeftIso _ e).inv (K.mapComp u' s' ≪≫ whiskerLeftIso _ e').inv := by
  have h' := ((LegsComm.refl (K.mapSquare σ)).sqVPaste h).comp (K.mapSquare_sqVPaste σ τ)
  simpa using h'

/-- The composition constraint of a composite homomorphism, one 1-cell at a time. -/
theorem mapComp_cons {A : Type u₂} [Bicategory.{w₂, v₂} A] {E : Type u₁} [Bicategory.{w₁, v₁} E]
    (H : A ⥤ᵖ E) (K : E ⥤ᵖ D) {a b c : A} (f : a ⟶ b) {g : b ⟶ c} {t : H.obj b ⟶ H.obj c}
    {t' : K.obj (H.obj b) ⟶ K.obj (H.obj c)} {e : H.map g ≅ t} {e' : K.map t ≅ t'}
    {d : (H.comp K).map g ≅ t'} (h : d = K.map₂Iso e ≪≫ e') :
    (H.comp K).mapComp f g ≪≫ whiskerLeftIso _ d =
      K.map₂Iso (H.mapComp f g ≪≫ whiskerLeftIso _ e) ≪≫
        K.mapComp (H.map f) t ≪≫ whiskerLeftIso _ e' := by
  subst h
  ext
  change (K.map₂ (H.mapComp f g).hom ≫ (K.mapComp _ _).hom) ≫ K.map (H.map f) ◁
    (K.map₂ e.hom ≫ e'.hom) = K.map₂ ((H.mapComp f g).hom ≫ H.map f ◁ e.hom) ≫
      (K.mapComp _ _).hom ≫ K.map (H.map f) ◁ e'.hom
  simp [Pseudofunctor.map₂_whisker_left]

/-- An equation between 2-cells, extended by the image of a 2-cell. -/
theorem map₂Iso_trans_trans {E : Type u₁} [Bicategory.{w₁, v₁} E] (K : E ⥤ᵖ D) {a b : E}
    {f g h : a ⟶ b} {t r q : K.obj a ⟶ K.obj b} {cL : K.map f ≅ t} {d : f ≅ g} {s : g ≅ h}
    {d' : K.map g ≅ t} {sL : t ≅ q} {c : K.map h ≅ r} {s' : r ≅ q} (hc : cL = K.map₂Iso d ≪≫ d')
    (hs : d' ≪≫ sL = K.map₂Iso s ≪≫ c ≪≫ s') :
    cL ≪≫ sL = K.map₂Iso (d ≪≫ s) ≪≫ c ≪≫ s' := by
  rw [hc, Iso.trans_assoc, hs]
  ext
  simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp, Category.assoc]

end Plain

section Tensor

variable {M : Type u} [Bicategory.{w, v} M] (S : TensorAssociator M)

/-- The tensor `1 ⊗ σ` of a square, read through the composition constraints of `1 ⊗ -`. -/
theorem tensorCompLeft_square (X : M) {Y Z Y' Z' : M} {f : Y ⟶ Z} {f' : Y' ⟶ Z'} {p : Y' ⟶ Y}
    {q : Z' ⟶ Z} (σ : f' ≫ q ≅ p ≫ f) :
    (S.tensorCompLeft X p f).symm ≪≫ S.tensorHomIso (Iso.refl (𝟙 X)) σ.symm ≪≫
        S.tensorCompLeft X f' q =
      (S.tensorNat (Iso.refl (𝟙 X ≫ 𝟙 X)) σ).symm := by
  ext
  simp only [TensorAssociator.tensorCompLeft, TensorAssociator.tensorNat,
    TensorAssociator.tensorHomIso, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Functor.mapIso_hom, Functor.mapIso_inv, PrelaxFunctor.mapFunctor_map, Category.assoc]
  have key : ((λ_ (𝟙 X)).symm.prod (Iso.refl (p ≫ f))).inv ≫
      ((Iso.refl (𝟙 X)).prod σ.symm).hom ≫
      ((λ_ (𝟙 X)).symm.prod (Iso.refl (f' ≫ q))).hom =
      ((Iso.refl (𝟙 X ≫ 𝟙 X)).prod σ).inv :=
    Prod.ext (by simp) (by simp)
  rw [Iso.symm_inv, ← key, PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp]
  simp only [Category.assoc]

/-- The tensor `σ ⊗ 1` of a square, read through the composition constraints of `- ⊗ 1`. -/
theorem tensorCompRight_square {Y Z Y' Z' : M} {f : Y ⟶ Z} {f' : Y' ⟶ Z'} {p : Y' ⟶ Y}
    {q : Z' ⟶ Z} (σ : f' ≫ q ≅ p ≫ f) (X : M) :
    (S.tensorCompRight p f X).symm ≪≫ S.tensorHomIso σ.symm (Iso.refl (𝟙 X)) ≪≫
        S.tensorCompRight f' q X =
      (S.tensorNat σ (Iso.refl (𝟙 X ≫ 𝟙 X))).symm := by
  ext
  simp only [TensorAssociator.tensorCompRight, TensorAssociator.tensorNat,
    TensorAssociator.tensorHomIso, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Functor.mapIso_hom, Functor.mapIso_inv, PrelaxFunctor.mapFunctor_map, Category.assoc]
  have key : ((Iso.refl (p ≫ f)).prod (λ_ (𝟙 X)).symm).inv ≫
      (σ.symm.prod (Iso.refl (𝟙 X))).hom ≫
      ((Iso.refl (f' ≫ q)).prod (λ_ (𝟙 X)).symm).hom =
      (σ.prod (Iso.refl (𝟙 X ≫ 𝟙 X))).inv :=
    Prod.ext (by simp) (by simp)
  rw [Iso.symm_inv, ← key, PrelaxFunctor.map₂_comp, PrelaxFunctor.map₂_comp]
  simp only [Category.assoc]

end Tensor

section Data

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {B' : Type u₂} [Bicategory.{w₂, v₂} B']
  {C : MonoidalBicategory B} {C' : MonoidalBicategory B'}
  {Br : BraidedMonoidalBicategory C.toTensorAssociator C.pentagonator C.associahedron
    C.tensorUnit C.twoUnitors}
  {Br' : BraidedMonoidalBicategory C'.toTensorAssociator C'.pentagonator C'.associahedron
    C'.tensorUnit C'.twoUnitors}
  (H : BraidedMonoidalHomomorphismData Br Br')

/-- The first square of the comparison is the mate of the right unit square. -/
theorem serreSq₁_eq (X : B) : H.serreSq₁ X = (H.toMonoidalHomomorphismData.δSquare X).symm :=
  Iso.ext (H.toMonoidalHomomorphismData.δSquare_inv X).symm

/-- The square of the comparison at `1 ⊗ f` is the tensor of the unit square with `ε`. -/
theorem serreSqLeft_eq (X : B) {Y Z : B} {Y' Z' : B'} (f : Y ⟶ Z) (f' : Y' ⟶ Z')
    (p : Y' ⟶ H.obj Y) (q : Z' ⟶ H.obj Z) (ε : f' ≫ q ≅ p ≫ H.map f) :
    H.serreSqLeft X f f' p q ε = (H.tensorSquare (H.idSquare X) ε).symm := by
  unfold BraidedMonoidalHomomorphismData.serreSqLeft MonoidalHomomorphismData.tensorSquare
  rw [tensorCompLeft_square, H.tensorNat_idSquare_left]
  exact core_serreSqNat _ _ _

/-- The third square of the comparison is the mate of the associativity square. -/
theorem serreSq₃_eq (X Y : B) : H.serreSq₃ X Y = (H.ωStarSquare X X Y).symm := by
  rw [H.ωStarSquare_eq]
  refine (core_serreSqMate _ _ _).trans ?_
  congr 2
  ext
  exact Category.assoc _ _ _

/-- The fourth square of the comparison is the braiding square tensored with an object. -/
theorem serreSq₄_eq (X Y : B) : H.serreSq₄ X Y = (H.braidLeft X X Y).symm := by
  unfold BraidedMonoidalHomomorphismData.serreSq₄
  rw [tensorCompRight_square]
  exact (core_serreSqNat _ _ _).trans (congrArg (fun σ => (pasteNat σ
    (tensorComparisonNat H.χ.hom (Br.braiding.bApp X X) (𝟙 Y))).symm)
      (H.tensorNat_idSquare_right (H.u X X) Y).symm)

/-- The fifth square of the comparison is the associativity square. -/
theorem serreSq₅_eq (X Y : B) : H.serreSq₅ X Y = (H.ωSquare X X Y).symm :=
  rfl

/-- The seventh square of the comparison is the right unit square. -/
theorem serreSq₇_eq (X : B) : H.serreSq₇ X = (H.toMonoidalHomomorphismData.δEndSquare X).symm :=
  Iso.ext (Category.assoc _ _ _).symm

/-- The comparison of Serre automorphisms as a square with identity ends: seven squares of `H`
pasted along their ends. -/
def serreSquare {X Y : B} {ev : C.tensorObj X Y ⟶ C.tensorUnit.unit}
    {evR : C.tensorUnit.unit ⟶ C.tensorObj X Y}
    {ev' : C'.tensorObj (H.obj X) (H.obj Y) ⟶ C'.tensorUnit.unit}
    {evR' : C'.tensorUnit.unit ⟶ C'.tensorObj (H.obj X) (H.obj Y)}
    (εev : ev' ≫ H.ι.hom ≅ H.χApp X Y ≫ H.map ev)
    (εR : evR' ≫ H.χApp X Y ≅ H.ι.hom ≫ H.map evR) :
    C'.serreComposite Br' evR' ev' ≫ 𝟙 (H.obj X) ≅
      𝟙 (H.obj X) ≫ H.map (C.tensorUnit.rInvApp X) ≫ H.map (C.tensorHom (𝟙 X) evR) ≫
        H.map (C.assocInvApp X X Y) ≫ H.map (C.tensorHom (Br.braiding.bApp X X) (𝟙 Y)) ≫
          H.map (C.assocApp X X Y) ≫ H.map (C.tensorHom (𝟙 X) ev) ≫
            H.map (C.tensorUnit.rApp X) :=
  sqVPaste (H.δSquare X) (sqVPaste (H.tensorSquare (H.idSquare X) εR)
    (sqVPaste (H.ωStarSquare X X Y) (sqVPaste (H.braidLeft X X Y)
      (sqVPaste (H.ωSquare X X Y) (sqVPaste (H.tensorSquare (H.idSquare X) εev)
        (H.δEndSquare X))))))

/-- The comparison of Serre automorphisms is the 2-cell of the pasted square. -/
theorem serreSquarePasting_eq_loopCell {X Y : B} {ev : C.tensorObj X Y ⟶ C.tensorUnit.unit}
    {evR : C.tensorUnit.unit ⟶ C.tensorObj X Y}
    {ev' : C'.tensorObj (H.obj X) (H.obj Y) ⟶ C'.tensorUnit.unit}
    {evR' : C'.tensorUnit.unit ⟶ C'.tensorObj (H.obj X) (H.obj Y)}
    (εev : ev' ≫ H.ι.hom ≅ H.χApp X Y ≫ H.map ev)
    (εR : evR' ≫ H.χApp X Y ≅ H.ι.hom ≫ H.map evR) :
    TensorComparison.serreSquarePasting H.χ.hom H.ι.hom H.ω H.δ H.u ev evR ev' evR' εev εR =
      (H.mapComp _ _ ≪≫ whiskerLeftIso _ (H.mapComp _ _ ≪≫ whiskerLeftIso _ (H.mapComp _ _ ≪≫
        whiskerLeftIso _ (H.mapComp _ _ ≪≫ whiskerLeftIso _ (H.mapComp _ _ ≪≫
          whiskerLeftIso _ (H.mapComp _ _)))))) ≪≫ loopCell (serreSquare H εev εR) := by
  rw [H.serreSquarePasting_eq, serreSq₁_eq, serreSqLeft_eq, serreSqLeft_eq, serreSq₃_eq,
    serreSq₄_eq, serreSq₅_eq, serreSq₇_eq]
  simp only [← sqVPaste_symm]
  ext
  simp [loopCell, serreSquare]

section Composite

variable {B'' : Type u₃} [Bicategory.{w₃, v₃} B''] {C'' : MonoidalBicategory B''}
  {Br'' : BraidedMonoidalBicategory C''.toTensorAssociator C''.pentagonator C''.associahedron
    C''.tensorUnit C''.twoUnitors}
  (K : BraidedMonoidalHomomorphismData Br' Br'')

/-- The pasted square of a composite is that of `K` pasted with the images of the squares of `H`. -/
theorem serreSquare_compBraidedData {X Y : B} {ev : C.tensorObj X Y ⟶ C.tensorUnit.unit}
    {evR : C.tensorUnit.unit ⟶ C.tensorObj X Y}
    {ev' : C'.tensorObj (H.obj X) (H.obj Y) ⟶ C'.tensorUnit.unit}
    {evR' : C'.tensorUnit.unit ⟶ C'.tensorObj (H.obj X) (H.obj Y)}
    {ev'' : C''.tensorObj (K.obj (H.obj X)) (K.obj (H.obj Y)) ⟶ C''.tensorUnit.unit}
    {evR'' : C''.tensorUnit.unit ⟶ C''.tensorObj (K.obj (H.obj X)) (K.obj (H.obj Y))}
    (εev : ev' ≫ H.ι.hom ≅ H.χApp X Y ≫ H.map ev)
    (εR : evR' ≫ H.χApp X Y ≅ H.ι.hom ≫ H.map evR)
    (εev' : ev'' ≫ K.ι.hom ≅ K.χApp (H.obj X) (H.obj Y) ≫ K.map ev')
    (εR' : evR'' ≫ K.χApp (H.obj X) (H.obj Y) ≅ K.ι.hom ≫ K.map evR') :
    SquareComm (pasteNat (serreSquare K εev' εR')
        (sqVPaste (K.mapSquare (H.δSquare X))
          (sqVPaste (K.mapSquare (H.tensorSquare (H.idSquare X) εR))
            (sqVPaste (K.mapSquare (H.ωStarSquare X X Y))
              (sqVPaste (K.mapSquare (H.braidLeft X X Y))
                (sqVPaste (K.mapSquare (H.ωSquare X X Y))
                  (sqVPaste (K.mapSquare (H.tensorSquare (H.idSquare X) εev))
                    (K.mapSquare (H.δEndSquare X)))))))))
      (serreSquare (SymBicatComp.compBraidedData H K) (pasteNat εev' (K.mapSquare εev))
        (pasteNat εR' (K.mapSquare εR)))
      (H.idEndIso K.toMonoidalHomomorphismData X).hom
      (H.idEndIso K.toMonoidalHomomorphismData X).hom := by
  unfold serreSquare
  simp only [pasteNat_sqVPaste]
  have e := H.compEndRight_eq K.toMonoidalHomomorphismData X X Y
  have h₂ := MonoidalHomomorphismData.compTensorSquare
    (H.compIdSquare K.toMonoidalHomomorphismData X) (e₂ := Iso.refl _) (e₂' := Iso.refl _)
    (SquareComm.refl (pasteNat εR' (K.mapSquare εR)))
  have h₆ := MonoidalHomomorphismData.compTensorSquare
    (H.compIdSquare K.toMonoidalHomomorphismData X) (e₂ := Iso.refl _) (e₂' := Iso.refl _)
    (SquareComm.refl (pasteNat εev' (K.mapSquare εev)))
  refine (H.compδSquare K.toMonoidalHomomorphismData X).sqVPaste (h₂.sqVPaste ?_)
  refine (e ▸ (SymBicatComp.compωStarSquare H K X X Y)).sqVPaste ?_
  refine (SymBicatComp.compBraidLeft H K X X Y).sqVPaste ?_
  refine (H.compωSquare K.toMonoidalHomomorphismData X X Y).sqVPaste ?_
  exact (e ▸ h₆).sqVPaste (H.compδEndSquare K.toMonoidalHomomorphismData X)

/-- The comparison of Serre automorphisms under a composite `KH` is the image under `K` of the
comparison under `H`, followed by the comparison under `K`. -/
theorem serreSquarePasting_compBraidedData {X Y : B} {ev : C.tensorObj X Y ⟶ C.tensorUnit.unit}
    {evR : C.tensorUnit.unit ⟶ C.tensorObj X Y}
    {ev' : C'.tensorObj (H.obj X) (H.obj Y) ⟶ C'.tensorUnit.unit}
    {evR' : C'.tensorUnit.unit ⟶ C'.tensorObj (H.obj X) (H.obj Y)}
    {ev'' : C''.tensorObj (K.obj (H.obj X)) (K.obj (H.obj Y)) ⟶ C''.tensorUnit.unit}
    {evR'' : C''.tensorUnit.unit ⟶ C''.tensorObj (K.obj (H.obj X)) (K.obj (H.obj Y))}
    (εev : ev' ≫ H.ι.hom ≅ H.χApp X Y ≫ H.map ev)
    (εR : evR' ≫ H.χApp X Y ≅ H.ι.hom ≫ H.map evR)
    (εev' : ev'' ≫ K.ι.hom ≅ K.χApp (H.obj X) (H.obj Y) ≫ K.map ev')
    (εR' : evR'' ≫ K.χApp (H.obj X) (H.obj Y) ≅ K.ι.hom ≫ K.map evR') :
    TensorComparison.serreSquarePasting (SymBicatComp.compBraidedData H K).χ.hom
        (SymBicatComp.compBraidedData H K).ι.hom (SymBicatComp.compBraidedData H K).ω
        (SymBicatComp.compBraidedData H K).δ (SymBicatComp.compBraidedData H K).u ev evR ev'' evR''
        (pasteNat εev' (K.mapSquare εev)) (pasteNat εR' (K.mapSquare εR)) =
      K.map₂Iso (TensorComparison.serreSquarePasting H.χ.hom H.ι.hom H.ω H.δ H.u ev evR ev' evR'
          εev εR) ≪≫
        TensorComparison.serreSquarePasting K.χ.hom K.ι.hom K.ω K.δ K.u ev' evR' ev'' evR''
          εev' εR' := by
  rw [serreSquarePasting_eq_loopCell H, serreSquarePasting_eq_loopCell K]
  have hK := core_loopComp K.toPseudofunctor _ _
    (mapSquare_cons K.toPseudofunctor (H.δSquare X) <|
      mapSquare_cons K.toPseudofunctor (H.tensorSquare (H.idSquare X) εR) <|
      mapSquare_cons K.toPseudofunctor (H.ωStarSquare X X Y) <|
      mapSquare_cons K.toPseudofunctor (H.braidLeft X X Y) <|
      mapSquare_cons K.toPseudofunctor (H.ωSquare X X Y) <|
      K.toPseudofunctor.mapSquare_sqVPaste (H.tensorSquare (H.idSquare X) εev) (H.δEndSquare X))
    (serreSquare_compBraidedData H K εev εR εev' εR')
  have hc := mapComp_cons H.toPseudofunctor K.toPseudofunctor (C.tensorUnit.rInvApp X) <|
    mapComp_cons H.toPseudofunctor K.toPseudofunctor (C.tensorHom (𝟙 X) evR) <|
    mapComp_cons H.toPseudofunctor K.toPseudofunctor (C.assocInvApp X X Y) <|
    mapComp_cons H.toPseudofunctor K.toPseudofunctor (C.tensorHom (Br.braiding.bApp X X) (𝟙 Y)) <|
    mapComp_cons H.toPseudofunctor K.toPseudofunctor (C.assocApp X X Y)
    (rfl : (H.toPseudofunctor.comp K.toPseudofunctor).mapComp (C.tensorHom (𝟙 X) ev)
      (C.tensorUnit.rApp X) = _)
  exact (serreSquarePasting_eq_loopCell (SymBicatComp.compBraidedData H K) _ _).trans
    (map₂Iso_trans_trans K.toPseudofunctor hc hK)

end Composite

end Data

end FurtherTheory.SerreComposite
