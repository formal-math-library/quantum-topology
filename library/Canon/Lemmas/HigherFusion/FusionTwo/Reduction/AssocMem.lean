/-
The associator is compatible with tensored augmentations.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.ActionAug

/-!
# The associator between augmented objects

The pentagonator, being natural in its last variable, shows that the associator
`(c ⊗ d) ⊗ Y ⟶ c ⊗ (d ⊗ Y)` carries the augmentation of the source to that of the target.

* `HigherFusion.Reduction.Compat.reindex`: reindexing a naturality square along an isomorphism.
* `HigherFusion.Reduction.mem_assocApp`: compatibility of the associator.
-/

universe w w₁ v v₁ u u₁

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction

/-- Equal augmentations and squares. -/
theorem Compat.congr {D : Type u} [Bicategory.{w, v} D] {Y Z : D} {f : Y ⟶ Z} {tY : Y ⟶ Y}
    {tZ : Z ⟶ Z} {εY εY' : tY ⟶ 𝟙 Y}
    {εZ εZ' : tZ ⟶ 𝟙 Z} {σ σ' : f ≫ tZ ≅ tY ≫ f} (h : Compat εY εZ σ) (e₁ : εY = εY')
    (e₂ : εZ = εZ') (e₃ : σ = σ') : Compat εY' εZ' σ' := by
  subst e₁ e₂ e₃
  exact h

section Reindex

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u} [Bicategory.{w, v} D] {F G : B ⥤ᵖ D}
  (θ : Pseudofunctor.StrongTrans F G) {X : B} {b b' : X ⟶ X}

/-- A compatible naturality square reindexed along an isomorphism of endomorphisms. -/
theorem Compat.reindex (φ : b ≅ b') {εF : F.map b' ⟶ 𝟙 (F.obj X)} {εG : G.map b' ⟶ 𝟙 (G.obj X)}
    (h : Compat εF εG (transSquare θ b')) :
    Compat (F.map₂ φ.hom ≫ εF) (G.map₂ φ.hom ≫ εG) (transSquare θ b) := by
  have e : transSquare θ b =
      conjSquare (F.map₂Iso φ.symm) (G.map₂Iso φ.symm) (transSquare θ b') := by
    ext
    simp only [transSquare, conjSquare, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom]
    rw [← cancel_epi (θ.naturality b).hom, Iso.hom_inv_id]
    change 𝟙 _ = (θ.naturality b).hom ≫
      θ.app X ◁ G.map₂ φ.hom ≫ (θ.naturality b').inv ≫ F.map₂ φ.inv ▷ θ.app X
    rw [← reassoc_of% θ.naturality_naturality φ.hom, Iso.hom_inv_id_assoc, ← comp_whiskerRight,
      ← F.map₂_comp, Iso.hom_inv_id, F.map₂_id, id_whiskerRight]
  rw [e]
  exact h.conj (F.map₂Iso φ.symm) (G.map₂Iso φ.symm)

/-- The square at an identity, moved along the unit constraints, is the coherence cell. -/
theorem conjSquare_transSquare_id :
    conjSquare (F.mapId X) (G.mapId X) (transSquare θ (𝟙 X)) = ρ_ _ ≪≫ (λ_ _).symm := by
  ext
  have h := θ.naturality_id X
  simp only [conjSquare, transSquare, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  have h' : (F.mapId X).hom ▷ θ.app X = (θ.naturality (𝟙 X)).hom ≫
      θ.app X ◁ (G.mapId X).hom ≫ (ρ_ (θ.app X)).hom ≫ (λ_ (θ.app X)).inv := by
    rw [reassoc_of% h]
    simp
  rw [h', Iso.inv_hom_id_assoc, ← Bicategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
    Bicategory.whiskerLeft_id, Category.id_comp]

/-- Images commute with moving squares along isomorphisms. -/
theorem conjSquare_mapSquare {Y : B} {tX tX' : X ⟶ X} {tY tY' : Y ⟶ Y} {f : X ⟶ Y}
    (φX : tX ≅ tX') (φY : tY ≅ tY') (σ : f ≫ tY ≅ tX ≫ f) :
    conjSquare (F.map₂Iso φX) (F.map₂Iso φY) (mapSquare F σ) =
      mapSquare F (conjSquare φX φY σ) := by
  ext
  simp [conjSquare, mapSquare_hom, F.map₂_whisker_left, F.map₂_whisker_right]

end Reindex

variable {M : Type u} [Bicategory.{w, v} M] (MC : MonoidalBicategory M) {e : M} {a : e ⟶ e}
  (μ : a ≫ a ⟶ a) (η : 𝟙 e ⟶ a)

/-- Tensoring an associator on the left gives an equivalence. -/
def tensorAssocEquiv (c d Y e : M) :
    Bicategory.Equivalence (MC.tensorObj c (MC.tensorObj (MC.tensorObj d Y) e))
      (MC.tensorObj c (MC.tensorObj d (MC.tensorObj Y e))) :=
  .mkOfAdjointifyCounit
    (f := MC.tensorHom (𝟙 c) (MC.assocApp d Y e))
    (g := MC.tensorHom (𝟙 c) (MC.assocInvApp d Y e))
    ((MC.tensorIdIso c _).symm ≪≫ MC.tensorHomIso (λ_ (𝟙 c)).symm (MC.assocUnitIso d Y e) ≪≫
      (tensorator MC.tensor _ _ _ _).symm)
    (tensorator MC.tensor _ _ _ _ ≪≫
      MC.tensorHomIso (λ_ (𝟙 c)) (MC.assocCounitIso d Y e) ≪≫ MC.tensorIdIso c _)

/-- A pasting of naturality squares, inverted. -/
theorem pasteNat_symm {a₀ b₀ c₀ a₁ b₁ c₁ : M} {u₀ : a₀ ⟶ a₁} {v₀ : b₀ ⟶ b₁} {w₀ : c₀ ⟶ c₁}
    {x₁ : a₀ ⟶ b₀} {x₁' : a₁ ⟶ b₁} {x₂ : b₀ ⟶ c₀} {x₂' : b₁ ⟶ c₁}
    (n₁ : u₀ ≫ x₁' ≅ x₁ ≫ v₀) (n₂ : v₀ ≫ x₂' ≅ x₂ ≫ w₀) :
    (pasteNat n₁ n₂).inv = (α_ x₁ x₂ w₀).hom ≫ x₁ ◁ n₂.inv ≫ (α_ x₁ v₀ x₂').inv ≫
      n₁.inv ▷ x₂' ≫ (α_ u₀ x₁' x₂').hom := by
  simp [pasteNat]

/-- A tensor product of squares, inverted, is the image of the pair. -/
theorem tensorNat_symm {a₀ b₀ a₁ b₁ c₀ d₀ c₁ d₁ : M} {u₀ : a₀ ⟶ a₁} {u₁ : b₀ ⟶ b₁}
    {x₀ : a₀ ⟶ b₀} {x₁ : a₁ ⟶ b₁} {v₀ : c₀ ⟶ c₁} {v₁ : d₀ ⟶ d₁} {y₀ : c₀ ⟶ d₀} {y₁ : c₁ ⟶ d₁}
    (σ : u₀ ≫ x₁ ≅ x₀ ≫ u₁) (τ : v₀ ≫ y₁ ≅ y₀ ≫ v₁) :
    (MC.tensorNat σ τ).inv = (MC.tensor.mapComp (x₀ ×ₘ y₀) (u₁ ×ₘ v₁)).inv ≫
      MC.tensor.map₂ (σ.inv ×ₘ τ.inv) ≫ (MC.tensor.mapComp (u₀ ×ₘ v₀) (x₁ ×ₘ y₁)).hom :=
  Category.assoc _ _ _

variable (c d : M) (m : (endMonad MC.toTensorAssociator μ η).Alg)

/-- The augmentation at the far end of the pentagon. -/
abbrev farAug :
    MC.tensorHom (𝟙 c) (MC.tensorHom (𝟙 d) (MC.tensorHom (𝟙 m.obj) a)) ⟶
      𝟙 (MC.tensorObj c (MC.tensorObj d (MC.tensorObj m.obj e))) :=
  MC.tensor.map₂ (f := 𝟙 c ×ₘ MC.tensorHom (𝟙 d) (MC.tensorHom (𝟙 m.obj) a))
      (g := 𝟙 (c, MC.tensorObj d (MC.tensorObj m.obj e)))
      (𝟙 (𝟙 c) ×ₘ rightAug MC.toTensorAssociator μ η d m) ≫
    (MC.tensor.mapId (c, MC.tensorObj d (MC.tensorObj m.obj e))).hom

/-- The augmentation at the near end of the pentagon. -/
abbrev nearAug :
    MC.tensorHom (MC.tensorHom (MC.tensorHom (𝟙 c) (𝟙 d)) (𝟙 m.obj)) a ⟶
      𝟙 (MC.tensorObj (MC.tensorObj (MC.tensorObj c d) m.obj) e) :=
  (tensorLeftAssoc MC.tensor).map₂
      (f := (MC.tensorHom (𝟙 c) (𝟙 d) ×ₘ 𝟙 m.obj) ×ₘ a) (g := tripleEnd a (MC.tensorObj c d) m.obj)
      (((MC.tensor.mapId (c, d)).hom ×ₘ 𝟙 (𝟙 m.obj)) ×ₘ 𝟙 a) ≫
    leftAug MC.toTensorAssociator μ η (MC.tensorObj c d) m

/-- The short side of the pentagon is compatible. -/
theorem compat_shortSide :
    Compat (nearAug MC μ η c d m) (farAug MC μ η c d m)
      (pasteSquare (MC.assocNat (MC.tensorHom (𝟙 c) (𝟙 d)) (𝟙 m.obj) a).symm
        (MC.assocNat (𝟙 c) (𝟙 d) (MC.tensorHom (𝟙 m.obj) a)).symm) := by
  let φ : ((MC.tensorHom (𝟙 c) (𝟙 d) ×ₘ 𝟙 m.obj) ×ₘ a) ≅
      tripleEnd a (MC.tensorObj c d) m.obj :=
    Iso.prod (Iso.prod (MC.tensor.mapId (c, d)) (Iso.refl _)) (Iso.refl _)
  have h₁ := (compat_assocSquare MC.toTensorAssociator μ η (MC.tensorObj c d) m).reindex
    MC.associator.hom φ
  have h₂ := compat_naturality MC.associator.hom (X := ((c, d), MC.tensorObj m.obj e))
    (b := (𝟙 c ×ₘ 𝟙 d) ×ₘ MC.tensorHom (𝟙 m.obj) a) ((𝟙 (𝟙 c) ×ₘ 𝟙 (𝟙 d)) ×ₘ m.aug)
  have merge : ∀ {A A' : M × M} {x y z : A ⟶ A'} (p : x ⟶ y) (q : y ⟶ z) {W : _} (r : _ ⟶ W),
      MC.tensor.map₂ p ≫ MC.tensor.map₂ q ≫ r = MC.tensor.map₂ (p ≫ q) ≫ r :=
    fun p q _ r => (MC.tensor.map₂_comp_assoc p q r).symm
  have hmid : (tensorRightAssoc MC.tensor).map₂ φ.hom ≫
      rightAug MC.toTensorAssociator μ η (MC.tensorObj c d) m =
      (tensorLeftAssoc MC.tensor).map₂ (f := (𝟙 c ×ₘ 𝟙 d) ×ₘ MC.tensorHom (𝟙 m.obj) a)
        (g := 𝟙 ((c, d), MC.tensorObj m.obj e)) ((𝟙 (𝟙 c) ×ₘ 𝟙 (𝟙 d)) ×ₘ m.aug) ≫
        ((tensorLeftAssoc MC.tensor).mapId ((c, d), MC.tensorObj m.obj e)).hom := by
    refine (merge _ _ _).trans (Eq.trans ?_ (merge _ _ _).symm)
    refine congrArg (· ≫ _) (congrArg MC.tensor.map₂ (Prod.ext ?_ ?_))
    · exact (Category.comp_id _).trans
        ((congrArg (· ≫ _) (MC.tensor.map₂_id _)).trans (Category.id_comp _)).symm
    · exact ((congrArg (· ≫ _) (MC.tensor.map₂_id _)).trans (Category.id_comp _)).trans
        (Category.comp_id _).symm
  have hfar : farAug MC μ η c d m =
      (tensorRightAssoc MC.tensor).map₂ (f := (𝟙 c ×ₘ 𝟙 d) ×ₘ MC.tensorHom (𝟙 m.obj) a)
        (g := 𝟙 ((c, d), MC.tensorObj m.obj e)) ((𝟙 (𝟙 c) ×ₘ 𝟙 (𝟙 d)) ×ₘ m.aug) ≫
        ((tensorRightAssoc MC.tensor).mapId ((c, d), MC.tensorObj m.obj e)).hom := by
    have e' : ((tensorRightAssoc MC.tensor).mapId ((c, d), MC.tensorObj m.obj e)).hom =
        MC.tensor.map₂ (f := 𝟙 c ×ₘ MC.tensor.map (𝟙 d ×ₘ 𝟙 (MC.tensorObj m.obj e)))
          (g := 𝟙 (c, MC.tensorObj d (MC.tensorObj m.obj e)))
          (𝟙 (𝟙 c) ×ₘ (MC.tensor.mapId (d, MC.tensorObj m.obj e)).hom) ≫
        (MC.tensor.mapId (c, MC.tensorObj d (MC.tensorObj m.obj e))).hom := by
      refine (Iso.inv_comp_eq_id _).mp ?_ |>.symm
      rw [rightAssoc_mapId]
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((merge _ _ _).trans ?_)).trans
        (MC.tensor.mapId _).inv_hom_id)
      refine (congrArg (· ≫ _) ((congrArg MC.tensor.map₂ ?_).trans (MC.tensor.map₂_id _))).trans
        (Category.id_comp _)
      exact Prod.ext (Category.id_comp _) (Iso.inv_hom_id _)
    rw [e']
    refine Eq.trans ?_ (merge _ _ _).symm
    refine congrArg (· ≫ _) (congrArg MC.tensor.map₂ ?_)
    exact Prod.ext (Category.comp_id _).symm rfl
  rw [hfar]
  exact h₁.comp (hmid ▸ h₂)

/-- The associator `(c ⊗ d) ⊗ Y ⟶ c ⊗ (d ⊗ Y)` is compatible. -/
theorem mem_assocApp :
    (endMonad MC.toTensorAssociator μ η).Mem
      (tensorAlg MC.toTensorAssociator μ η (MC.tensorObj c d) m)
      (tensorAlg MC.toTensorAssociator μ η c (tensorAlg MC.toTensorAssociator μ η d m))
      (MC.assocApp c d m.obj) := by
  let S := MC.toTensorAssociator
  let m₁ := mapSquare MC.tensor
    (tX := (MC.tensorHom (MC.tensorHom (𝟙 c) (𝟙 d)) (𝟙 m.obj) ×ₘ a :
      (MC.tensorObj (MC.tensorObj c d) m.obj, e) ⟶ _))
    (tY := (MC.tensorHom (𝟙 c) (MC.tensorHom (𝟙 d) (𝟙 m.obj)) ×ₘ a :
      (MC.tensorObj c (MC.tensorObj d m.obj), e) ⟶ _))
    (F := (MC.assocApp c d m.obj ×ₘ 𝟙 e :
      (MC.tensorObj (MC.tensorObj c d) m.obj, e) ⟶ (MC.tensorObj c (MC.tensorObj d m.obj), e)))
    (Iso.prod (MC.assocNat (𝟙 c) (𝟙 d) (𝟙 m.obj)).symm (idNat a).symm)
  let m₂ := (MC.assocNat (𝟙 c) (MC.tensorHom (𝟙 d) (𝟙 m.obj)) a).symm
  let m₃ := mapSquare MC.tensor
    (tX := (𝟙 c ×ₘ MC.tensorHom (MC.tensorHom (𝟙 d) (𝟙 m.obj)) a :
      (c, MC.tensorObj (MC.tensorObj d m.obj) e) ⟶ _))
    (tY := (𝟙 c ×ₘ MC.tensorHom (𝟙 d) (MC.tensorHom (𝟙 m.obj) a) :
      (c, MC.tensorObj d (MC.tensorObj m.obj e)) ⟶ _))
    (F := (𝟙 c ×ₘ MC.assocApp d m.obj e :
      (c, MC.tensorObj (MC.tensorObj d m.obj) e) ⟶ (c, MC.tensorObj d (MC.tensorObj m.obj e))))
    (Iso.prod (idSquare (𝟙 c)) (assocSquare S a d m.obj))
  have h₃ : Compat (MC.tensor.map₂
      (f := 𝟙 c ×ₘ MC.tensorHom (MC.tensorHom (𝟙 d) (𝟙 m.obj)) a)
      (g := 𝟙 (c, MC.tensorObj (MC.tensorObj d m.obj) e))
      (𝟙 (𝟙 c) ×ₘ leftAug S μ η d m) ≫ (MC.tensor.mapId _).hom) (farAug MC μ η c d m) m₃ :=
    Compat.map MC.tensor
      (εX := (𝟙 (𝟙 c) ×ₘ leftAug S μ η d m :
        (𝟙 c ×ₘ MC.tensorHom (MC.tensorHom (𝟙 d) (𝟙 m.obj)) a :
          (c, MC.tensorObj (MC.tensorObj d m.obj) e) ⟶ _) ⟶ 𝟙 _))
      (εY := (𝟙 (𝟙 c) ×ₘ rightAug S μ η d m :
        (𝟙 c ×ₘ MC.tensorHom (𝟙 d) (MC.tensorHom (𝟙 m.obj) a) :
          (c, MC.tensorObj d (MC.tensorObj m.obj e)) ⟶ _) ⟶ 𝟙 _))
      (Prod.ext (compat_id (εX := 𝟙 (𝟙 c))) (compat_assocSquare S μ η d m))
  let φ : ((𝟙 c ×ₘ MC.tensorHom (𝟙 d) (𝟙 m.obj)) ×ₘ a) ≅
      tripleEnd a c (MC.tensorObj d m.obj) :=
    Iso.prod (Iso.prod (Iso.refl _) (MC.tensor.mapId (d, m.obj))) (Iso.refl _)
  have h₂ := (compat_assocSquare S μ η c (tensorAlg S μ η d m)).reindex MC.associator.hom φ
  have hright : (tensorRightAssoc MC.tensor).map₂ φ.hom ≫
      rightAug S μ η c (tensorAlg S μ η d m) = MC.tensor.map₂
      (f := 𝟙 c ×ₘ MC.tensorHom (MC.tensorHom (𝟙 d) (𝟙 m.obj)) a)
      (g := 𝟙 (c, MC.tensorObj (MC.tensorObj d m.obj) e))
      (𝟙 (𝟙 c) ×ₘ leftAug S μ η d m) ≫ (MC.tensor.mapId _).hom := by
    refine (MC.tensor.map₂_comp_assoc _ _ _).symm.trans ?_
    refine congrArg (· ≫ _) (congrArg MC.tensor.map₂ ?_)
    refine Prod.ext (Category.id_comp _) ?_
    refine (MC.tensor.map₂_comp_assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) ((congrArg MC.tensor.map₂ ?_).trans (MC.tensor.map₂_id _))).trans
      (Category.id_comp _)
    exact Prod.ext (Iso.hom_inv_id _) (Category.id_comp _)
  have hπ : IsNatural (pasteSquare m₁ (pasteSquare m₂ m₃))
      (pasteSquare (MC.assocNat (MC.tensorHom (𝟙 c) (𝟙 d)) (𝟙 m.obj) a).symm
        (MC.assocNat (𝟙 c) (𝟙 d) (MC.tensorHom (𝟙 m.obj) a)).symm)
      (MC.pentagonator.app c d m.obj e).hom := by
    have h := MC.pentagonator.naturality (𝟙 c) (𝟙 d) (𝟙 m.obj) a
    have eT : (pasteSquare (MC.assocNat (MC.tensorHom (𝟙 c) (𝟙 d)) (𝟙 m.obj) a).symm
        (MC.assocNat (𝟙 c) (𝟙 d) (MC.tensorHom (𝟙 m.obj) a)).symm).hom =
        (MC.pentagonTargetNat (𝟙 c) (𝟙 d) (𝟙 m.obj) a).inv := (pasteNat_symm _ _).symm
    have eS : (pasteSquare m₁ (pasteSquare m₂ m₃)).hom =
        (MC.pentagonSourceNat (𝟙 c) (𝟙 d) (𝟙 m.obj) a).inv := by
      have e₁ : m₁.hom = (MC.tensorNat (MC.assocNat (𝟙 c) (𝟙 d) (𝟙 m.obj)) (idNat a)).inv :=
        (tensorNat_symm MC (MC.assocNat (𝟙 c) (𝟙 d) (𝟙 m.obj)) (idNat a)).symm
      have e₃ : m₃.hom = (MC.tensorNat (idNat (𝟙 c)) (MC.assocNat (𝟙 d) (𝟙 m.obj) a)).inv :=
        (tensorNat_symm MC (idNat (𝟙 c)) (MC.assocNat (𝟙 d) (𝟙 m.obj) a)).symm
      refine Eq.trans ?_ (pasteNat_symm _ _).symm
      rw [← e₁, pasteNat_symm _ _, ← e₃]
      rfl
    unfold IsNatural
    rw [eS, eT]
    exact (Iso.eq_inv_comp _).mpr ((Category.assoc _ _ _).symm.trans
      ((Iso.comp_inv_eq _).mpr h.symm))
  have hlong := (compat_shortSide MC μ η c d m).of_iso _ hπ
  have h' := hlong.of_iso _ (isNatural_associator m₁ m₂ m₃)
  have hcut := Compat.cancel_right (tensorAssocEquiv MC c d m.obj e) h' h₃
  have h₁ := Compat.cancel_right (assocEquiv S c (MC.tensorObj d m.obj) e) hcut (hright ▸ h₂)
  have hc := h₁.conj
    (MC.tensor.map₂Iso (g := 𝟙 (MC.tensorObj (MC.tensorObj c d) m.obj) ×ₘ a)
      (Iso.prod ((tensorLeftAssoc MC.tensor).mapId ((c, d), m.obj)) (Iso.refl a)))
    (MC.tensor.map₂Iso (g := 𝟙 (MC.tensorObj c (MC.tensorObj d m.obj)) ×ₘ a)
      (Iso.prod ((tensorRightAssoc MC.tensor).mapId ((c, d), m.obj)) (Iso.refl a)))
  have eX : (MC.tensor.map₂Iso (g := 𝟙 (MC.tensorObj (MC.tensorObj c d) m.obj) ×ₘ a)
      (Iso.prod ((tensorLeftAssoc MC.tensor).mapId ((c, d), m.obj)) (Iso.refl a))).inv ≫
      nearAug MC μ η c d m = (tensorAlg S μ η (MC.tensorObj c d) m).aug := by
    refine (MC.tensor.map₂_comp_assoc _ _ _).symm.trans ?_
    refine congrArg (· ≫ _) (congrArg MC.tensor.map₂ ?_)
    refine Prod.ext ?_ (Category.id_comp _)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.comp_id _))
    refine (MC.tensor.map₂_comp _ _).symm.trans ((congrArg MC.tensor.map₂ ?_).trans
      (MC.tensor.map₂_id _))
    exact Prod.ext (Iso.inv_hom_id _) (Category.id_comp _)
  have eY : (MC.tensor.map₂Iso (g := 𝟙 (MC.tensorObj c (MC.tensorObj d m.obj)) ×ₘ a)
      (Iso.prod ((tensorRightAssoc MC.tensor).mapId ((c, d), m.obj)) (Iso.refl a))).inv ≫
      (tensorLeftAssoc MC.tensor).map₂ φ.hom ≫ leftAug S μ η c (tensorAlg S μ η d m) =
        (tensorAlg S μ η c (tensorAlg S μ η d m)).aug := by
    refine (MC.tensor.map₂_comp_assoc _ _ _).symm.trans ?_
    refine congrArg (· ≫ _) (congrArg MC.tensor.map₂ ?_)
    refine Prod.ext ?_ (Category.id_comp _)
    refine (congrArg (· ≫ _) (rightAssoc_mapId (X := ((c, d), m.obj)) MC.tensor)).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.comp_id _))
    refine (MC.tensor.map₂_comp _ _).symm.trans ((congrArg MC.tensor.map₂ ?_).trans
      (MC.tensor.map₂_id _))
    exact Prod.ext (Category.id_comp _) (Iso.inv_hom_id _)
  have eS : conjSquare
      (MC.tensor.map₂Iso (g := 𝟙 (MC.tensorObj (MC.tensorObj c d) m.obj) ×ₘ a)
        (Iso.prod ((tensorLeftAssoc MC.tensor).mapId ((c, d), m.obj)) (Iso.refl a)))
      (MC.tensor.map₂Iso (g := 𝟙 (MC.tensorObj c (MC.tensorObj d m.obj)) ×ₘ a)
        (Iso.prod ((tensorRightAssoc MC.tensor).mapId ((c, d), m.obj)) (Iso.refl a))) m₁ =
      (endMonad S μ η).t.naturality (MC.assocApp c d m.obj) := by
    refine (conjSquare_mapSquare _ _ _).trans (congrArg (mapSquare MC.tensor)
      (Iso.ext (Prod.ext ?_ ?_)))
    · exact congrArg Iso.hom
        (conjSquare_transSquare_id MC.associator.hom (X := ((c, d), m.obj)))
    · change 𝟙 e ◁ 𝟙 a ≫ ((λ_ a).hom ≫ (ρ_ a).inv) ≫ 𝟙 a ▷ 𝟙 e = (λ_ a).hom ≫ (ρ_ a).inv
      simp
  exact hc.congr eX eY eS

end HigherFusion.Reduction
