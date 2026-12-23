import Canon.Lemmas.Bicategory.TransformationCubes
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.TensorOver

/-!
# Tensor cells of a transformation into a composite

Let `H`, `K` and `P` be homomorphism data with a transformation `τ` from `K` to the composite of `H`
and `P`, such that the tensor comparisons and the associativity cells of `K` lie over those of `H`
along `P` (`FurtherProofs.EmergentFermions.TensorOver`). Then `τ` compares the tensor products of
`K` with those of the composite, and satisfies (MBTA1).

## Main definitions and results

* `FurtherProofs.EmergentFermions.TensorOver.tensorMod`,
  `FurtherProofs.EmergentFermions.TensorOver.tensorMod_natural`: the comparison.
* `FurtherProofs.EmergentFermions.TensorOver.assocCube`: the axiom (MBTA1).
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory TensorComparison MonoidalHomomorphismData
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {D : Type u₂} [Bicategory.{w₂, v₂} D]

/-- A cube with two faces between legs, read on its other faces. -/
theorem SquareComm.of_legsComm_sqVPaste {a b c d a' b' c' d' : D} {u : a ⟶ b} {v : b ⟶ c}
    {u₂ : a ⟶ d} {v₂ : d ⟶ c} {p : a' ⟶ b'} {q : b' ⟶ c'} {p₂ : a' ⟶ d'} {q₂ : d' ⟶ c'}
    {e : a ⟶ a'} {f : b ⟶ b'} {g : c ⟶ c'} {f₂ : d ⟶ d'} {n : u ≫ f ≅ e ≫ p} {m : v ≫ g ≅ f ≫ q}
    {n₂ : u₂ ≫ f₂ ≅ e ≫ p₂} {m₂ : v₂ ≫ g ≅ f₂ ≫ q₂} (s : u ≫ v ≅ u₂ ≫ v₂) (t : p ≫ q ≅ p₂ ≫ q₂)
    (h : LegsComm (Bicategory.sqVPaste n m) (Bicategory.sqVPaste n₂ m₂) s.hom t.hom) :
    SquareComm (pasteNat n t) (pasteNat s m₂) n₂.inv m.inv := by
  unfold LegsComm at h
  unfold SquareComm
  simp only [Bicategory.pasteNat, Bicategory.sqVPaste, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc] at h ⊢
  rw [← cancel_mono (n₂.hom ▷ q₂), ← cancel_epi (u ◁ m.hom)]
  simp only [Category.assoc, whiskerLeft_hom_inv_assoc, inv_hom_whiskerRight, Category.comp_id]
  rw [← cancel_mono (α_ _ _ _).hom, ← cancel_epi (α_ _ _ _).hom]
  simpa using h

/-- A pasting of a split square and the inverse of a square over a composite, written with the
comparison of the composite ends. -/
theorem core_face {a a₁ a₂ a₃ b b₂ b₃ c d : D} {x : a ⟶ b} {y : b ⟶ c} {t : c ⟶ d}
    {s : a ⟶ a₁} {l : a₁ ⟶ a₂} {i : a ⟶ a₂} {z : a₂ ⟶ a₃} {h : a₂ ⟶ b₂} {z' : b₂ ⟶ b₃}
    {k : a₃ ⟶ b₃} {r : b₃ ⟶ d} {kr : a₃ ⟶ d} {t' : b ⟶ b₂} {q : a₁ ⟶ b₂}
    (N : h ≫ z' ≅ z ≫ k) (S₂ : y ≫ t ≅ (t' ≫ z') ≫ r) (S₁ : x ≫ t' ≅ i ≫ h) (sp : s ≫ l ≅ i)
    (mg : l ≫ h ≅ q) (F : s ≫ q ≅ x ≫ t') (c₁ : kr ≅ k ≫ r)
    (hF : F.hom = s ◁ mg.inv ≫ (α_ _ _ _).inv ≫ sp.hom ▷ h ≫ S₁.inv) :
    (pasteNat F ((α_ _ _ _).symm ≪≫ S₂.symm)).hom =
      s ◁ (whiskerLeftIso _ c₁ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
          whiskerRightIso N.symm _ ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso mg _).inv ≫
        (α_ _ _ _).inv ≫ ((α_ _ _ _).symm ≪≫ whiskerRightIso sp _).hom ▷ kr ≫
          (sqVPaste (pasteNat S₁ N) S₂ ≪≫ whiskerLeftIso _ c₁.symm).inv := by
  simp only [pasteNat, sqVPaste, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_hom, whiskerLeftIso_hom, whiskerRightIso_inv, whiskerLeftIso_inv, hF]
  symm
  calc
    _ = 𝟙 _ ⊗≫ s ◁ mg.inv ▷ (z' ≫ r) ⊗≫ s ◁ l ◁ N.hom ▷ r ⊗≫
          ((s ≫ l ≫ z) ◁ c₁.inv ≫ ((α_ _ _ _).inv ≫ sp.hom ▷ z) ▷ kr ≫ (i ≫ z) ◁ c₁.hom) ⊗≫
          i ◁ N.inv ▷ r ⊗≫ S₁.inv ▷ (z' ≫ r) ⊗≫ x ◁ S₂.inv ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ s ◁ mg.inv ▷ (z' ≫ r) ⊗≫ s ◁ l ◁ N.hom ▷ r ⊗≫
          (((s ≫ l ≫ z) ◁ (c₁.inv ≫ c₁.hom)) ≫ ((α_ _ _ _).inv ≫ sp.hom ▷ z) ▷ (k ≫ r)) ⊗≫
          i ◁ N.inv ▷ r ⊗≫ S₁.inv ▷ (z' ≫ r) ⊗≫ x ◁ S₂.inv ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, whiskerLeft_comp, Category.assoc]
    _ = 𝟙 _ ⊗≫ s ◁ mg.inv ▷ (z' ≫ r) ⊗≫ ((s ≫ l) ◁ N.hom ≫ sp.hom ▷ (z ≫ k)) ▷ r ⊗≫
          i ◁ N.inv ▷ r ⊗≫ S₁.inv ▷ (z' ≫ r) ⊗≫ x ◁ S₂.inv ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ s ◁ mg.inv ▷ (z' ≫ r) ⊗≫ sp.hom ▷ (h ≫ z' ≫ r) ⊗≫ i ◁ (N.hom ≫ N.inv) ▷ r ⊗≫
          S₁.inv ▷ (z' ≫ r) ⊗≫ x ◁ S₂.inv ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = _ := by
      rw [Iso.hom_inv_id]; bicategory

/-- The image of a split square. -/
theorem core_mapFace (G : C ⥤ᵖ D) {a a₁ a₂ b b₂ : C} {s : a ⟶ a₁} {l : a₁ ⟶ a₂} {i : a ⟶ a₂}
    {h : a₂ ⟶ b₂} {q : a₁ ⟶ b₂} {x : a ⟶ b} {t : b ⟶ b₂} (sp : s ≫ l ≅ i) (mg : l ≫ h ≅ q)
    (S : x ≫ t ≅ i ≫ h) (F : s ≫ q ≅ x ≫ t)
    (hF : F.hom = s ◁ mg.inv ≫ (α_ _ _ _).inv ≫ sp.hom ▷ h ≫ S.inv) :
    (G.mapSquare F).hom = G.map s ◁ ((G.mapComp l h).symm ≪≫ G.map₂Iso mg).inv ≫ (α_ _ _ _).inv ≫
      ((G.mapComp s l).symm ≪≫ G.map₂Iso sp).hom ▷ G.map h ≫ (G.mapSquare S).inv := by
  have h' : (G.mapComp s (l ≫ h)).inv ≫ G.map₂ (α_ s l h).inv ≫ (G.mapComp (s ≫ l) h).hom =
      G.map s ◁ (G.mapComp l h).hom ≫ (α_ _ _ _).inv ≫ (G.mapComp s l).inv ▷ G.map h := by
    rw [← cancel_mono ((G.mapComp s l).hom ▷ G.map h ≫ (α_ _ _ _).hom)]
    simp [← G.mapComp_assoc_right_hom s l h]
  simp only [Pseudofunctor.mapSquare, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, hF, PrelaxFunctor.map₂_comp,
    Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_whisker_right, Category.assoc]
  simp [reassoc_of% h']

/-- A square with a composite end, split along the composite. -/
theorem core_composite {a b c d e : D} {s : a ⟶ b} {l : b ⟶ c} {h : c ⟶ d} {x : a ⟶ e}
    {t : e ⟶ d} (S : x ≫ t ≅ (s ≫ l) ≫ h) : ((α_ _ _ _).symm ≪≫ S.symm).hom =
      s ◁ (Iso.refl (l ≫ h)).inv ≫ (α_ _ _ _).inv ≫ (Iso.refl (s ≫ l)).hom ▷ h ≫ S.inv := by
  simp

/-- An identity square, split along a 1-cell isomorphic to the identity. -/
theorem core_identity {a b : D} (t : a ⟶ b) {i : b ⟶ b} (φ : i ≅ 𝟙 b) :
    (idNat t).hom = t ◁ (λ_ i ≪≫ φ).inv ≫ (α_ _ _ _).inv ≫ (ρ_ t).hom ▷ i ≫
      (λ_ t ≪≫ (ρ_ t).symm ≪≫ whiskerLeftIso t φ.symm).inv := by
  simp only [idNat, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_inv,
    whiskerLeft_comp, Category.assoc]
  calc
    _ = 𝟙 _ ⊗≫ t ◁ (φ.inv ≫ φ.hom) ⊗≫ 𝟙 _ := by rw [Iso.inv_hom_id]; bicategory
    _ = _ := by bicategory

end CategoryTheory.Bicategory

namespace CategoryTheory.Pseudofunctor.OverCell

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {F : A ⥤ᵖ D}

/-- A cell over an invertible cell between composites commutes with the pasted squares. -/
theorem legsComm_mapSquare {z w x y : D} {X Y Z W : A} {e : z ⟶ F.obj X} {e' : w ⟶ F.obj Y}
    {e'' : x ⟶ F.obj Z} {f : y ⟶ F.obj W} {u : z ⟶ w} {v : w ⟶ x} {u' : z ⟶ y} {v' : y ⟶ x}
    {p : X ⟶ Y} {q : Y ⟶ Z} {p' : X ⟶ W} {q' : W ⟶ Z} {n : u ≫ e' ≅ e ≫ F.map p}
    {m : v ≫ e'' ≅ e' ≫ F.map q} {n' : u' ≫ f ≅ e ≫ F.map p'} {m' : v' ≫ e'' ≅ f ≫ F.map q'}
    {t : u ≫ v ⟶ u' ≫ v'} {s : p ≫ q ≅ p' ≫ q'}
    (h : F.OverCell (F.compOver n m) (F.compOver n' m') t s.hom) :
    LegsComm (Bicategory.sqVPaste n m) (Bicategory.sqVPaste n' m') t (F.mapSquare s).hom := by
  unfold OverCell LegsComm at *
  simp only [compOver, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc] at h
  rw [← cancel_mono (e ◁ (F.mapComp p' q').inv), Category.assoc, Category.assoc, h,
    ← whiskerLeft_comp, ← whiskerLeft_comp]
  simp [mapSquare]

end CategoryTheory.Pseudofunctor.OverCell

namespace FurtherProofs.EmergentFermions.TensorOver

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  {D : Type u₃} [Bicategory.{w₃, v₃} D] {SA : TensorAssociator A} {SM : TensorAssociator M}
  {SD : TensorAssociator D} {UA : TensorUnit SA} {UM : TensorUnit SM} {UD : TensorUnit SD}
  {H : MonoidalHomomorphismData UA UM} {K : MonoidalHomomorphismData UA UD}
  {P : MonoidalHomomorphismData UM UD}
  {τ : K.toPseudofunctor ⟶ H.toPseudofunctor.comp P.toPseudofunctor} (T : TensorOver H K P τ)

/-- The comparison of the tensor products of `K` with those of the composite. -/
def tensorMod (a b : A) : TensorModCell K.χ.hom (SymBicatComp.compMonoidal H P).χ.hom τ a b :=
  (α_ _ _ _).symm ≪≫ (T.square a b).symm

/-- The comparison is natural. -/
theorem tensorMod_natural :
    TensorModNatural (χ₂ := (SymBicatComp.compMonoidal H P).χ.hom) τ T.tensorMod := by
  intro a b a' b' f g
  exact (SquareComm.associator_inv _ _ _).comp
    (SquareComm.of_legsComm_sqVPaste _ _ (T.over_χ f g).legsComm_mapSquare)

variable (e : UnitModCell K.ι.hom (SymBicatComp.compMonoidal H P).ι.hom τ)

/-- The cells of the transformation, with a unit cell. -/
def transformationData : MonoidalTransformationData K (SymBicatComp.compMonoidal H P) where
  toStrongTrans := τ
  tensorMod := T.tensorMod
  tensorMod_naturality := T.tensorMod_natural
  unitMod := e

/-- The face at the left ends, in terms of the squares over the comparisons. -/
theorem faceLeft_hom (a b c : A) :
    ((T.transformationData e).faceLeft a b c).hom =
      SD.tensorHom (SD.tensorHom (τ.app a) (τ.app b)) (τ.app c) ◁ (H.compEndLeft P a b c).inv ≫
        (α_ _ _ _).inv ≫ (P.splitLeft (τ.app a) (τ.app b) (τ.app c)).hom ▷ _ ≫
          (T.endOver (T.square a b) (P.toPseudofunctor.idOver (τ.app c))).inv :=
  core_face _ _ _ _ _ _ _ (core_mapFace SD.tensor
    (s := SD.tensorHom (τ.app a) (τ.app b) ×ₘ τ.app c)
    (l := P.χApp (H.obj a) (H.obj b) ×ₘ 𝟙 (P.obj (H.obj c)))
    (h := P.map (H.χApp a b) ×ₘ P.map (𝟙 (H.obj c))) (x := K.χApp a b ×ₘ 𝟙 (K.obj c))
    (t := τ.app (SA.tensorObj a b) ×ₘ τ.app c)
    (Iso.prod (Iso.refl _) (ρ_ (τ.app c))) (Iso.prod (Iso.refl _) (λ_ _ ≪≫ P.mapId (H.obj c)))
    (Iso.prod (T.square a b) (P.toPseudofunctor.idOver (τ.app c)))
    (Iso.prod (T.tensorMod a b) (idNat (τ.app c)))
    (Prod.ext (core_composite (T.square a b)) (core_identity (τ.app c) (P.mapId (H.obj c)))))

/-- The face at the right ends, in terms of the squares over the comparisons. -/
theorem faceRight_hom (a b c : A) :
    ((T.transformationData e).faceRight a b c).hom =
      SD.tensorHom (τ.app a) (SD.tensorHom (τ.app b) (τ.app c)) ◁ (H.compEndRight P a b c).inv ≫
        (α_ _ _ _).inv ≫ (P.splitRight (τ.app a) (τ.app b) (τ.app c)).hom ▷ _ ≫
          (T.endOver (P.toPseudofunctor.idOver (τ.app a)) (T.square b c)).inv :=
  core_face _ _ _ _ _ _ _ (core_mapFace SD.tensor
    (s := τ.app a ×ₘ SD.tensorHom (τ.app b) (τ.app c))
    (l := 𝟙 (P.obj (H.obj a)) ×ₘ P.χApp (H.obj b) (H.obj c))
    (h := P.map (𝟙 (H.obj a)) ×ₘ P.map (H.χApp b c)) (x := 𝟙 (K.obj a) ×ₘ K.χApp b c)
    (t := τ.app a ×ₘ τ.app (SA.tensorObj b c))
    (Iso.prod (ρ_ (τ.app a)) (Iso.refl _)) (Iso.prod (λ_ _ ≪≫ P.mapId (H.obj a)) (Iso.refl _))
    (Iso.prod (P.toPseudofunctor.idOver (τ.app a)) (T.square b c))
    (Iso.prod (idNat (τ.app a)) (T.tensorMod b c))
    (Prod.ext (core_identity (τ.app a) (P.mapId (H.obj a))) (core_composite (T.square b c))))

/-- **The transformation satisfies (MBTA1).** -/
theorem assocCube : (T.transformationData e).AssocCube := by
  intro a b c
  have h := SquareComm.of_legsComm_sqVPaste _ _ (T.overCell_ωSquare a b c).legsComm_mapSquare
  have h' : SquareComm
      (pasteNat (SD.assocNat (τ.app a) (τ.app b) (τ.app c)).symm
        ((SymBicatComp.compMonoidal H P).ωSquare a b c))
      (pasteNat (K.ωSquare a b c) (τ.naturality (SA.assocApp a b c)))
      ((T.transformationData e).faceLeft a b c).hom
      ((T.transformationData e).faceRight a b c).hom := by
    rw [faceLeft_hom, faceRight_hom]
    exact ((SquareComm.inv _ _ (H.compωSquare P a b c)).whiskerLeft _).comp <|
      (SquareComm.associator_inv _ _ _).comp <|
        ((conjSquare_squareComm _ _ _).whiskerRight _).comp h
  exact SquareComm.inv (K.ωSquare a b c).symm ((SymBicatComp.compMonoidal H P).ωSquare a b c).symm
    (SquareComm.transpose _ _ _ _ _ _ h')

end FurtherProofs.EmergentFermions.TensorOver
