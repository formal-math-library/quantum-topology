import Canon.Lemmas.Bicategory.SquareCalculus
import Canon.Lemmas.HigherFusion.FusionTwo.Module.ActionSquares
import Canon.Lemmas.HigherFusion.FusionTwo.Module.WhiskerNaturality
import Canon.Lemmas.HigherFusion.FusionTwo.Module.WhiskerPrisms

/-!
# The equations of whiskered module transformations

A module transformation whiskered by a module 2-functor on either side, with the comparisons
`postComparison` and `preComparison`, satisfies the two equations of a module transformation.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄

open CategoryTheory Bicategory SymBicatComp
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.ModuleTwoFunctor

open ActionData

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {P : Type u₄} [Bicategory.{w₄, v₄} P]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {D : ModuleTwoCategory MC P}

/-- The comparison of an image, read backwards. -/
theorem postComparison_symm {F F' : ModuleTwoFunctor A B} (θ : Transformation F F')
    (G : ModuleTwoFunctor B D) (c : C) (m : M) :
    (postComparison θ G c m).symm =
      pasteNat (G.χNat (𝟙 c) (θ.trans.app m))
        (G.toPseudofunctor.mapSquare (θ.comparison c m).symm) := by
  ext
  dsimp only [compχApp, postComparison, Iso.symm]
  simp only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, PrelaxFunctor.map₂Iso_inv,
    pasteNat, Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Category.assoc]

/-- The comparison of a restriction, read backwards. -/
theorem preComparison_symm (F : ModuleTwoFunctor A B) {G G' : ModuleTwoFunctor B D}
    (θ : Transformation G G') (c : C) (m : M) :
    (preComparison F θ c m).symm =
      pasteNat (θ.comparison c (F.obj m)).symm (θ.trans.naturality (F.χApp c m)).symm := by
  ext
  dsimp only [compχApp, preComparison, Iso.symm]
  simp only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, pasteNat, Iso.trans_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]

/-- The squares of `χ` at identities of a tensor and at the tensor of identities differ by the
comparison of the tensor. -/
theorem χNat_tensorId_leg (G : ModuleTwoFunctor B D) (a b : C) {y y' : N} (x : y ⟶ y') :
    (whiskerRightIso (D.actHomIso (MC.tensorIdIso a b).symm (Iso.refl (G.map x))) _ ≪≫
        pasteNat (G.χNat (MC.tensorHom (𝟙 a) (𝟙 b)) x)
          (G.toPseudofunctor.mapSquare (B.assocNat (𝟙 a) (𝟙 b) x))).hom =
      (pasteNat (G.χNat (𝟙 (MC.tensorObj a b)) x)
          (G.toPseudofunctor.mapSquare (B.assocIdNat a b x))).hom := by
  have h : (D.actHomIso (MC.tensorIdIso a b).symm (Iso.refl (G.map x))).hom ▷
        G.χApp (MC.tensorObj a b) y' ≫ (G.χNat (MC.tensorHom (𝟙 a) (𝟙 b)) x).hom =
      (G.χNat (𝟙 (MC.tensorObj a b)) x).hom ≫ G.χApp (MC.tensorObj a b) y ◁
        G.map₂ (B.actHomIso (MC.tensorIdIso a b).symm (Iso.refl x)).hom := by
    have e := G.χ.naturality_naturality
      (show (𝟙 (MC.tensorObj a b) ×ₘ x : (MC.tensorObj a b, y) ⟶ (MC.tensorObj a b, y')) ⟶
        MC.tensorHom (𝟙 a) (𝟙 b) ×ₘ x from (MC.tensorIdIso a b).symm.hom ×ₘ 𝟙 x)
    refine Eq.trans ?_ e
    refine congrArg (fun t => t ▷ _ ≫ _) ?_
    exact congrArg D.act.map₂ (Prod.ext rfl (G.map₂_id x).symm)
  simp only [pasteNat, assocIdNat, Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom]
  calc
    _ = 𝟙 _ ⊗≫ ((D.actHomIso (MC.tensorIdIso a b).symm (Iso.refl (G.map x))).hom ▷
            G.χApp (MC.tensorObj a b) y' ≫ (G.χNat (MC.tensorHom (𝟙 a) (𝟙 b)) x).hom) ▷
            G.map (B.assocApp a b y') ⊗≫
          G.χApp (MC.tensorObj a b) y ◁ ((G.mapComp _ _).inv ≫
            G.map₂ (B.assocNat (𝟙 a) (𝟙 b) x).hom ≫ (G.mapComp _ _).hom) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by
      rw [h, PrelaxFunctor.map₂_comp, G.toPseudofunctor.map₂_whisker_right]
      simp [bicategoricalComp]

/-- Merging two 1-morphisms under an identity is natural between squares under identities. -/
theorem isoNat_merge (D : ModuleTwoCategory MC P) (a : C) {x y z x' y' z' : P} {u : x ⟶ x'}
    {v : y ⟶ y'} {w : z ⟶ z'} {q₁ : x ⟶ y} {q₁' : x' ⟶ y'} {q₂ : y ⟶ z} {q₂' : y' ⟶ z'}
    (τ₁ : u ≫ q₁' ≅ q₁ ≫ v) (τ₂ : v ≫ q₂' ≅ q₂ ≫ w) :
    aux2_IsoNat (pasteNat (D.actNat (idNat (𝟙 a)) τ₁) (D.actNat (idNat (𝟙 a)) τ₂))
      (D.actNat (idNat (𝟙 a)) (pasteNat τ₁ τ₂))
      (D.actComp (𝟙 a) (𝟙 a) q₁ q₂ ≪≫ D.actHomIso (λ_ (𝟙 a)) (Iso.refl _)).hom
      (D.actComp (𝟙 a) (𝟙 a) q₁' q₂' ≪≫ D.actHomIso (λ_ (𝟙 a)) (Iso.refl _)).hom :=
  aux2_comp (aux2_inv (e := D.act.mapComp _ _) (e' := D.act.mapComp _ _)
      (actComp_natural D.toActionData _ _ _ _))
    (actNat_natural D.toActionData (aux2_inv (e := (λ_ _).symm) (e' := (λ_ _).symm)
      (aux2_unitor _)) (aux2_id _))

/-- The cell `ω` of a composite of module 2-functors is natural at the comparisons of an
image. -/
theorem compω_post {F F' : ModuleTwoFunctor A B} (θ : Transformation F F')
    (G : ModuleTwoFunctor B D) (a b : C) (m : M) :
    aux2_IsoNat
      (pasteNat (postComparison θ G (MC.tensorObj a b) m).symm
        (G.toPseudofunctor.mapSquare (θ.trans.naturality (A.assocApp a b m))).symm)
      (pasteNat (D.assocIdNat a b (G.map (θ.trans.app m)))
        (pasteNat (D.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (postComparison θ G b m)).symm
          (postComparison θ G a (A.actObj b m)).symm))
      (compω F G a b m).hom (compω F' G a b m).hom := by
  let K := G.toPseudofunctor
  have hF := isoNat_of_assocPrism (F.ω a b m) (F'.ω a b m)
    (θ.trans.naturality (A.assocApp a b m)) (θ.comparison (MC.tensorObj a b) m)
    (θ.comparison a (A.actObj b m))
    (B.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (θ.comparison b m))
    (B.assocIdNat a b (θ.trans.app m)) (θ.assoc_axiom a b m)
  have hω := isoNat_changeLeg
    (D.actHomIso (MC.tensorIdIso a b).symm (Iso.refl (G.map (θ.trans.app m))))
    (G.ω_naturality (𝟙 a) (𝟙 b) (θ.trans.app m) : aux2_IsoNat _ _ (G.ω a b (F.obj m)).hom
      (G.ω a b (F'.obj m)).hom)
  have mc3 := fun {a b c d a' b' c' d' : N} {u : a ⟶ a'} {v : b ⟶ b'} {w : c ⟶ c'}
      {z : d ⟶ d'} {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ d} {x₁' : a' ⟶ b'} {x₂' : b' ⟶ c'}
      {x₃' : c' ⟶ d'} (n₁ : u ≫ x₁' ≅ x₁ ≫ v) (n₂ : v ≫ x₂' ≅ x₂ ≫ w)
      (n₃ : w ≫ x₃' ≅ x₃ ≫ z) =>
    (aux2_comp (aux2_mapComp K n₁ (pasteNat n₂ n₃))
      (aux2_whiskerLeft _ (aux2_mapComp K n₂ n₃)) :
      aux2_IsoNat _ _ (K.mapComp₃ x₁ x₂ x₃).hom (K.mapComp₃ x₁' x₂' x₃').hom)
  have eS : (B.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (θ.comparison b m)).symm =
      B.actNat (idNat (𝟙 a)) (θ.comparison b m).symm := by
    rw [idNat_id_eq_refl]
    ext
    simp [actNat, actHomIso]
  have eS' : (D.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (postComparison θ G b m)).symm =
      D.actNat (idNat (𝟙 a)) (postComparison θ G b m).symm := by
    rw [idNat_id_eq_refl]
    ext
    simp [actNat, actHomIso]
  rw [eS] at hF
  rw [eS', postComparison_symm, postComparison_symm, postComparison_symm]
  refine aux2_comp (aux2_assoc _ _ _) ?_
  refine aux2_comp (aux2_whiskerLeft _ (aux2_comp
    (aux2_congr (n₀ := pasteNat (K.mapSquare (θ.comparison (MC.tensorObj a b) m).symm)
        (K.mapSquare (θ.trans.naturality (A.assocApp a b m)).symm))
      (by
        rw [Pseudofunctor.mapSquare_symm, Pseudofunctor.mapSquare_symm]) rfl
            (aux2_inv (aux2_mapComp K _ _)))
    (aux2_comp (aux2_map₂ K hF) (mc3 _ _ _)))) ?_
  refine aux2_comp (aux2_inv (aux2_assoc _ _ _)) ?_
  refine aux2_comp (aux2_whiskerRight _
    (aux2_congr (χNat_tensorId_leg G a b (θ.trans.app m)) (pasteNat_changeLeg _ _ _) hω)) ?_
  refine aux2_comp (aux2_assoc _ _ _) ?_
  refine aux2_whiskerLeft _ (aux2_comp (aux2_assoc _ _ _) ?_)
  refine aux2_comp (aux2_whiskerLeft _ (aux2_comp (aux2_inv (aux2_assoc _ _ _)) (aux2_comp
    (aux2_whiskerRight _ (aux2_inv (e := G.χNat (𝟙 a) (F.χApp b m))
      (e' := G.χNat (𝟙 a) (F'.χApp b m)) (χNat_move G (𝟙 a) (θ.comparison b m).symm)))
    (aux2_assoc _ _ _)))) ?_
  refine aux2_comp (aux2_inv (aux2_assoc _ _ _)) (aux2_whiskerRight _ ?_)
  exact isoNat_merge D a _ _

/-- The comparison of a transformation followed by a module 2-functor satisfies the equation of a
module transformation at `(a, b, m)`, stated for the components and squares of the image
transformation. -/
theorem postComparison_assoc_axiom {F F' : ModuleTwoFunctor A B} (θ : Transformation F F')
    (G : ModuleTwoFunctor B D) (a b : C) (m : M) :
    compχApp F G (MC.tensorObj a b) m ◁
        (G.toPseudofunctor.mapSquare (θ.trans.naturality (A.assocApp a b m))).inv ⊗≫
      (compω F G a b m).hom ▷ G.map (θ.trans.app (A.actObj a (A.actObj b m))) ⊗≫
      (D.assocApp a b (G.obj (F.obj m)) ≫ D.actHom (𝟙 a) (compχApp F G b m)) ◁
        (postComparison θ G a (A.actObj b m)).hom ⊗≫
      D.assocApp a b (G.obj (F.obj m)) ◁
        (D.actComp (𝟙 a) (𝟙 a) (compχApp F G b m) (G.map (θ.trans.app (A.actObj b m))) ≪≫
            D.actHomIso (Iso.refl (𝟙 a ≫ 𝟙 a)) (postComparison θ G b m) ≪≫
            (D.actComp (𝟙 a) (𝟙 a) (D.actHom (𝟙 b) (G.map (θ.trans.app m)))
              (compχApp F' G b m)).symm).hom ▷ compχApp F' G a (A.actObj b m) =
    𝟙 _ ⊗≫
      (postComparison θ G (MC.tensorObj a b) m).hom ▷ G.map (F'.map (A.assocApp a b m)) ⊗≫
      D.actHom (𝟙 (MC.tensorObj a b)) (G.map (θ.trans.app m)) ◁ (compω F' G a b m).hom ⊗≫
      ((D.actHomIso (MC.tensorIdIso a b).symm (Iso.refl (G.map (θ.trans.app m)))).hom ▷
            D.assocApp a b (G.obj (F'.obj m)) ≫
          (D.assocNat (𝟙 a) (𝟙 b) (G.map (θ.trans.app m))).hom) ▷
        (D.actHom (𝟙 a) (compχApp F' G b m) ≫ compχApp F' G a (A.actObj b m)) ⊗≫ 𝟙 _ :=
  assocPrism_of_isoNat (compω F G a b m) (compω F' G a b m)
    (G.toPseudofunctor.mapSquare (θ.trans.naturality (A.assocApp a b m)))
    (postComparison θ G (MC.tensorObj a b) m) (postComparison θ G a (A.actObj b m))
    (D.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (postComparison θ G b m))
    (D.assocIdNat a b (G.map (θ.trans.app m))) (compω_post θ G a b m)

/-- The comparison of a transformation followed by a module 2-functor satisfies the equation of a
module transformation at `m`, stated for the components and squares of the image transformation. -/
theorem postComparison_unit_axiom {F F' : ModuleTwoFunctor A B} (θ : Transformation F F')
    (G : ModuleTwoFunctor B D) (m : M) :
    (compγ F G m).hom ▷ G.map (θ.trans.app m) ⊗≫
      compχApp F G MC.tensorUnit.unit m ◁
        (G.toPseudofunctor.mapSquare (θ.trans.naturality (A.unitApp m))).hom ⊗≫
      (postComparison θ G MC.tensorUnit.unit m).hom ▷ G.map (F'.map (A.unitApp m)) =
    (D.unitNat (G.map (θ.trans.app m))).inv ⊗≫
      D.actHom (𝟙 MC.tensorUnit.unit) (G.map (θ.trans.app m)) ◁ (compγ F' G m).hom ⊗≫ 𝟙 _ := by
  let K := G.toPseudofunctor
  have hF := isoNat_of_unitPrism (F.γ m) (F'.γ m) (θ.trans.naturality (A.unitApp m))
    (θ.comparison MC.tensorUnit.unit m) (B.unitNat (θ.trans.app m)) (θ.unit_axiom m)
  refine unitPrism_of_isoNat (compγ F G m) (compγ F' G m)
    (K.mapSquare (θ.trans.naturality (A.unitApp m))) (postComparison θ G MC.tensorUnit.unit m)
    (D.unitNat (G.map (θ.trans.app m))) ?_
  rw [postComparison_symm, ← Pseudofunctor.mapSquare_symm]
  exact aux2_comp (G.γ_naturality (θ.trans.app m) : aux2_IsoNat _ _ _ _) (aux2_comp
    (aux2_whiskerLeft _ (aux2_comp (aux2_map₂ K hF) (aux2_mapComp K _ _)))
    (aux2_inv (aux2_assoc _ _ _)))

/-- The cell `ω` of a composite of module 2-functors is natural at the comparisons of a
restriction. -/
theorem compω_pre (F : ModuleTwoFunctor A B) {G G' : ModuleTwoFunctor B D}
    (θ : Transformation G G') (a b : C) (m : M) :
    aux2_IsoNat
      (pasteNat (preComparison F θ (MC.tensorObj a b) m).symm
        (θ.trans.naturality (F.map (A.assocApp a b m))).symm)
      (pasteNat (D.assocIdNat a b (θ.trans.app (F.obj m)))
        (pasteNat (D.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (preComparison F θ b m)).symm
          (preComparison F θ a (A.actObj b m)).symm))
      (compω F G a b m).hom (compω F G' a b m).hom := by
  have hθ := isoNat_of_assocPrism (G.ω a b (F.obj m)) (G'.ω a b (F.obj m))
    (θ.trans.naturality (B.assocApp a b (F.obj m)))
    (θ.comparison (MC.tensorObj a b) (F.obj m)) (θ.comparison a (B.actObj b (F.obj m)))
    (D.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (θ.comparison b (F.obj m)))
    (D.assocIdNat a b (θ.trans.app (F.obj m))) (θ.assoc_axiom a b (F.obj m))
  have eS : ∀ {y y' z z' : P} {q : y ⟶ y'} {q' : z ⟶ z'} {g : y ⟶ z} {g' : y' ⟶ z'}
      (n : g ≫ q' ≅ q ≫ g'),
      (D.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) n).symm = D.actNat (idNat (𝟙 a)) n.symm := fun n => by
    rw [idNat_id_eq_refl]
    ext
    simp [actNat, actHomIso]
  rw [eS] at hθ
  rw [eS, preComparison_symm, preComparison_symm, preComparison_symm]
  refine aux2_comp (aux2_assoc _ _ _) ?_
  refine aux2_comp (aux2_whiskerLeft _ (aux2_comp
    (aux2_inv (isoNat_mapComp_symm θ.trans _ _))
    (aux2_comp (isoNat_map₂_symm θ.trans (F.ω a b m).hom)
      (aux2_comp (isoNat_mapComp_symm θ.trans _ _)
        (aux2_whiskerLeft _ (isoNat_mapComp_symm θ.trans _ _)))))) ?_
  refine aux2_comp (aux2_inv (aux2_assoc _ _ _)) ?_
  refine aux2_comp (aux2_whiskerRight _ hθ) ?_
  refine aux2_comp (aux2_assoc _ _ _) ?_
  refine aux2_whiskerLeft _ (aux2_comp (aux2_assoc _ _ _) ?_)
  refine aux2_comp (aux2_whiskerLeft _ (aux2_comp (aux2_inv (aux2_assoc _ _ _)) (aux2_comp
    (aux2_whiskerRight _ (SquareComm.transpose _ _ _ _
      (θ.comparison a (B.actObj b (F.obj m))).symm (θ.comparison a (F.obj (A.actObj b m))).symm
      (aux2_inv (θ.comparison_naturality (𝟙 a) (F.χApp b m)))))
    (aux2_assoc _ _ _)))) ?_
  refine aux2_comp (aux2_inv (aux2_assoc _ _ _)) (aux2_whiskerRight _ ?_)
  exact aux2_congr (n₀ := pasteNat (D.actNat (idNat (𝟙 a)) (θ.comparison b (F.obj m)).symm)
      (D.actNat (idNat (𝟙 a)) (θ.trans.naturality (F.χApp b m)).symm))
    (by rw [← eS (θ.trans.naturality (F.χApp b m)), idNat_id_eq_refl]) rfl (isoNat_merge D a _ _)

/-- The comparison of a module 2-functor followed by a transformation satisfies the equation of a
module transformation at `(a, b, m)`, stated for the components and squares of the restricted
transformation. -/
theorem preComparison_assoc_axiom (F : ModuleTwoFunctor A B) {G G' : ModuleTwoFunctor B D}
    (θ : Transformation G G') (a b : C) (m : M) :
    compχApp F G (MC.tensorObj a b) m ◁ (θ.trans.naturality (F.map (A.assocApp a b m))).inv ⊗≫
      (compω F G a b m).hom ▷ θ.trans.app (F.obj (A.actObj a (A.actObj b m))) ⊗≫
      (D.assocApp a b (G.obj (F.obj m)) ≫ D.actHom (𝟙 a) (compχApp F G b m)) ◁
        (preComparison F θ a (A.actObj b m)).hom ⊗≫
      D.assocApp a b (G.obj (F.obj m)) ◁
        (D.actComp (𝟙 a) (𝟙 a) (compχApp F G b m) (θ.trans.app (F.obj (A.actObj b m))) ≪≫
            D.actHomIso (Iso.refl (𝟙 a ≫ 𝟙 a)) (preComparison F θ b m) ≪≫
            (D.actComp (𝟙 a) (𝟙 a) (D.actHom (𝟙 b) (θ.trans.app (F.obj m)))
              (compχApp F G' b m)).symm).hom ▷ compχApp F G' a (A.actObj b m) =
    𝟙 _ ⊗≫
      (preComparison F θ (MC.tensorObj a b) m).hom ▷ G'.map (F.map (A.assocApp a b m)) ⊗≫
      D.actHom (𝟙 (MC.tensorObj a b)) (θ.trans.app (F.obj m)) ◁ (compω F G' a b m).hom ⊗≫
      ((D.actHomIso (MC.tensorIdIso a b).symm (Iso.refl (θ.trans.app (F.obj m)))).hom ▷
            D.assocApp a b (G'.obj (F.obj m)) ≫
          (D.assocNat (𝟙 a) (𝟙 b) (θ.trans.app (F.obj m))).hom) ▷
        (D.actHom (𝟙 a) (compχApp F G' b m) ≫ compχApp F G' a (A.actObj b m)) ⊗≫ 𝟙 _ :=
  assocPrism_of_isoNat (compω F G a b m) (compω F G' a b m)
    (θ.trans.naturality (F.map (A.assocApp a b m)))
    (preComparison F θ (MC.tensorObj a b) m) (preComparison F θ a (A.actObj b m))
    (D.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (preComparison F θ b m))
    (D.assocIdNat a b (θ.trans.app (F.obj m))) (compω_pre F θ a b m)

/-- The comparison of a module 2-functor followed by a transformation satisfies the equation of a
module transformation at `m`, stated for the components and squares of the restricted
transformation. -/
theorem preComparison_unit_axiom (F : ModuleTwoFunctor A B) {G G' : ModuleTwoFunctor B D}
    (θ : Transformation G G') (m : M) :
    (compγ F G m).hom ▷ θ.trans.app (F.obj m) ⊗≫
      compχApp F G MC.tensorUnit.unit m ◁ (θ.trans.naturality (F.map (A.unitApp m))).hom ⊗≫
      (preComparison F θ MC.tensorUnit.unit m).hom ▷ G'.map (F.map (A.unitApp m)) =
    (D.unitNat (θ.trans.app (F.obj m))).inv ⊗≫
      D.actHom (𝟙 MC.tensorUnit.unit) (θ.trans.app (F.obj m)) ◁ (compγ F G' m).hom ⊗≫ 𝟙 _ := by
  have hθ := isoNat_of_unitPrism (G.γ (F.obj m)) (G'.γ (F.obj m))
    (θ.trans.naturality (B.unitApp (F.obj m))) (θ.comparison MC.tensorUnit.unit (F.obj m))
    (D.unitNat (θ.trans.app (F.obj m))) (θ.unit_axiom (F.obj m))
  refine unitPrism_of_isoNat (compγ F G m) (compγ F G' m)
    (θ.trans.naturality (F.map (A.unitApp m))) (preComparison F θ MC.tensorUnit.unit m)
    (D.unitNat (θ.trans.app (F.obj m))) ?_
  rw [preComparison_symm]
  exact aux2_comp hθ (aux2_comp
    (aux2_whiskerLeft _ (aux2_comp (isoNat_map₂_symm θ.trans (F.γ m).hom)
      (isoNat_mapComp_symm θ.trans _ _)))
    (aux2_inv (aux2_assoc _ _ _)))

end HigherFusion.ModuleTwoFunctor
