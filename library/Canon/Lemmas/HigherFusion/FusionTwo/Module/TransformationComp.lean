import Canon.HigherFusion.FusionTwo.ModuleCells
import Canon.Lemmas.HigherFusion.FusionTwo.Module.ActionSquares
import Canon.Lemmas.HigherFusion.FusionTwo.Module.TransformationCores

/-!
# Composites of module transformations

The comparison cell of a composite of two module transformations and that of an identity
satisfy the modification law and the two equations of a module transformation. The equations are
stated for a transformation `t` and a comparison `cmp` bound by `let`, which is the form in which
the fields of a composite transformation state them.

## Main results

* `HigherFusion.ModuleTwoFunctor.Transformation.compComparison_naturality`,
  `compComparison_assoc_axiom`, `compComparison_unit_axiom`: the obligations of a composite.
* `HigherFusion.ModuleTwoFunctor.idComparison_naturality`: the modification law of the identity.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.ModuleTwoFunctor

open ModuleTwoFunctorData ActionData

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N}

/-- The comparison of a composite is the pasting of the two comparisons followed by merging. -/
theorem Transformation.compComparison_hom {F G H : ModuleTwoFunctor A B} (θ : Transformation F G)
    (φ : Transformation G H) (c : C) (m : M) :
    (θ.compComparison φ c m).hom = (pasteNat (θ.comparison c m) (φ.comparison c m)).hom ≫
      (B.mergeRight c (θ.trans.app m) (φ.trans.app m)).hom ▷ H.χApp c m := by
  simp [Transformation.compComparison, pasteNat, mergeRight]

/-- The composite comparison is a modification. -/
theorem Transformation.compComparison_naturality {F G H : ModuleTwoFunctor A B}
    (θ : Transformation F G) (φ : Transformation G H) {c c' : C} {m m' : M} (f : c ⟶ c')
    (x : m ⟶ m') :
    B.actHom f (F.map x) ◁ (θ.compComparison φ c' m').hom ≫
        (pasteNat (B.actNat (idNat f) ((θ.trans ≫ φ.trans).naturality x)) (H.χNat f x)).hom =
      (pasteNat (F.χNat f x) ((θ.trans ≫ φ.trans).naturality (A.actHom f x))).hom ≫
        (θ.compComparison φ c m).hom ▷ H.map (A.actHom f x) := by
  have hθ : SquareComm (pasteNat (F.χNat f x) (θ.trans.naturality (A.actHom f x)))
      (pasteNat (B.actNat (idNat f) (θ.trans.naturality x)) (G.χNat f x))
      (θ.comparison c m).hom (θ.comparison c' m').hom := θ.comparison_naturality f x
  have hφ : SquareComm (pasteNat (G.χNat f x) (φ.trans.naturality (A.actHom f x)))
      (pasteNat (B.actNat (idNat f) (φ.trans.naturality x)) (H.χNat f x))
      (φ.comparison c m).hom (φ.comparison c' m').hom := φ.comparison_naturality f x
  have h := (SquareComm.associator_inv (F.χNat f x) (θ.trans.naturality (A.actHom f x))
      (φ.trans.naturality (A.actHom f x))).comp <|
    (hθ.whiskerRight _).comp <| (SquareComm.associator_hom _ _ _).comp <|
    (hφ.whiskerLeft _).comp <| (SquareComm.associator_inv _ _ _).comp <|
    (B.mergeRight_squareComm f (θ.trans.naturality x) (φ.trans.naturality x)).whiskerRight _
  unfold SquareComm at h
  rw [naturality_comp_eq_pasteNat, naturality_comp_eq_pasteNat]
  simp only [Transformation.compComparison_hom]
  simpa [pasteNat, mergeRight] using h

/-- The comparison of the identity transformation is a modification. -/
theorem idComparison_naturality (F : ModuleTwoFunctor A B) {c c' : C} {m m' : M} (f : c ⟶ c')
    (x : m ⟶ m') :
    B.actHom f (F.map x) ◁ (idComparison F c' m').hom ≫
        (pasteNat (B.actNat (idNat f) ((𝟙 F.toPseudofunctor : _ ⟶ _).naturality x))
          (F.χNat f x)).hom =
      (pasteNat (F.χNat f x) ((𝟙 F.toPseudofunctor : _ ⟶ _).naturality (A.actHom f x))).hom ≫
        (idComparison F c m).hom ▷ F.map (A.actHom f x) := by
  have h := (SquareComm.rightUnitor_hom (F.χNat f x)).comp <|
    (SquareComm.leftUnitor_inv (F.χNat f x)).comp <|
    (SquareComm.inv _ _ (SquareComm.mapId_hom B.act
      ((f ×ₘ F.map x) : (c, F.obj m) ⟶ (c', F.obj m')))).whiskerRight (F.χNat f x)
  unfold SquareComm at h
  rw [naturality_id_eq_idNat', naturality_id_eq_idNat']
  exact h

/-- The composite comparison satisfies the associativity equation of a module transformation,
stated for the composite transformation with that comparison. -/
theorem Transformation.compComparison_assoc_axiom {F G H : ModuleTwoFunctor A B}
    (θ : Transformation F G) (φ : Transformation G H) (a b : C) (m : M) :
    let t : F.toPseudofunctor ⟶ H.toPseudofunctor := θ.trans ≫ φ.trans
    let cmp : ∀ (c : C) (m : M),
        F.χApp c m ≫ t.app (A.actObj c m) ≅ B.actHom (𝟙 c) (t.app m) ≫ H.χApp c m :=
      θ.compComparison φ
    F.χApp (MC.tensorObj a b) m ◁ (t.naturality (A.assocApp a b m)).inv ⊗≫
      (F.ω a b m).hom ▷ t.app (A.actObj a (A.actObj b m)) ⊗≫
      (B.assocApp a b (F.obj m) ≫ B.actHom (𝟙 a) (F.χApp b m)) ◁
        (cmp a (A.actObj b m)).hom ⊗≫
      B.assocApp a b (F.obj m) ◁
        (B.actComp (𝟙 a) (𝟙 a) (F.χApp b m) (t.app (A.actObj b m)) ≪≫
            B.actHomIso (Iso.refl (𝟙 a ≫ 𝟙 a)) (cmp b m) ≪≫
            (B.actComp (𝟙 a) (𝟙 a) (B.actHom (𝟙 b) (t.app m))
              (H.χApp b m)).symm).hom ▷ H.χApp a (A.actObj b m) =
    𝟙 _ ⊗≫
      (cmp (MC.tensorObj a b) m).hom ▷ H.map (A.assocApp a b m) ⊗≫
      B.actHom (𝟙 (MC.tensorObj a b)) (t.app m) ◁ (H.ω a b m).hom ⊗≫
      ((B.actHomIso (MC.tensorIdIso a b).symm (Iso.refl (t.app m))).hom ▷
            B.assocApp a b (H.obj m) ≫
          (B.assocNat (𝟙 a) (𝟙 b) (t.app m)).hom) ▷
        (B.actHom (𝟙 a) (H.χApp b m) ≫ H.χApp a (A.actObj b m)) ⊗≫ 𝟙 _ := by
  intro t cmp
  let S := B.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (θ.comparison b m)
  let S' := B.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (φ.comparison b m)
  let S'' := B.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (θ.compComparison φ b m)
  let mp := B.mergeRight (MC.tensorObj a b) (θ.trans.app m) (φ.trans.app m)
  let mq := B.mergeRight₂ a b (θ.trans.app m) (φ.trans.app m)
  let mr := B.mergeRight a (θ.trans.app (A.actObj b m)) (φ.trans.app (A.actObj b m))
  have hS : SquareComm (pasteNat S S') S'' mq.hom mr.hom := by
    have h₁ := B.mergeRight_squareComm (𝟙 a) (θ.comparison b m) (φ.comparison b m)
    rw [idNat_id_eq_refl] at h₁
    have h₀ : SquareComm (pasteNat (θ.comparison b m) (φ.comparison b m))
        (θ.compComparison φ b m) (B.mergeRight b (θ.trans.app m) (φ.trans.app m)).hom
        (Iso.refl (θ.trans.app (A.actObj b m) ≫ φ.trans.app (A.actObj b m))).hom := by
      simp [SquareComm, Transformation.compComparison_hom]
    have h₂ := B.actNat_squareComm (Iso.refl (𝟙 a ≫ 𝟙 a))
      (B.mergeRight b (θ.trans.app m) (φ.trans.app m)) (Iso.refl _) h₀
    have e : (B.actHomIso (Iso.refl (𝟙 a))
        (Iso.refl (θ.trans.app (A.actObj b m) ≫ φ.trans.app (A.actObj b m)))).hom = 𝟙 _ :=
      B.act.map₂_id _
    rw [e] at h₂
    have h₃ := h₁.comp h₂
    rw [Category.comp_id] at h₃
    exact h₃
  have hS' : S''.hom = B.actHom (𝟙 a) (F.χApp b m) ◁ mr.inv ≫ (pasteNat S S').hom ≫
      mq.hom ▷ B.actHom (𝟙 a) (H.χApp b m) := by
    unfold SquareComm at hS
    rw [← hS, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
  have hR : (B.assocIdNat a b (θ.trans.app m ≫ φ.trans.app m)).hom =
      mp.inv ▷ B.assocApp a b (H.obj m) ≫
        (sqVPaste (B.assocIdNat a b (θ.trans.app m)) (B.assocIdNat a b (φ.trans.app m))).hom ≫
          B.assocApp a b (F.obj m) ◁ mq.hom := by
    rw [← B.assocIdNat_comp, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
      Category.id_comp]
  have h := core_assocPrism_comp (F.ω a b m) (G.ω a b m) (H.ω a b m)
    (θ.trans.naturality (A.assocApp a b m)) (θ.comparison (MC.tensorObj a b) m)
    (θ.comparison a (A.actObj b m)) S (B.assocIdNat a b (θ.trans.app m))
    (φ.trans.naturality (A.assocApp a b m)) (φ.comparison (MC.tensorObj a b) m)
    (φ.comparison a (A.actObj b m)) S' (B.assocIdNat a b (φ.trans.app m))
    (θ.assoc_axiom a b m) (φ.assoc_axiom a b m) mp mq mr
  rw [← hS', ← hR] at h
  have hN : (t.naturality (A.assocApp a b m)).inv = (pasteNat (θ.trans.naturality
      (A.assocApp a b m)) (φ.trans.naturality (A.assocApp a b m))).inv :=
    congrArg Iso.inv (naturality_comp_eq_pasteNat θ.trans φ.trans (A.assocApp a b m))
  rw [hN]
  simp only [cmp, Transformation.compComparison_hom]
  refine Eq.trans ?_ (h.trans ?_) <;> · simp only [t, Pseudofunctor.StrongTrans.comp_app]; rfl

/-- The composite comparison satisfies the unit equation of a module transformation, stated for
the composite transformation with that comparison. -/
theorem Transformation.compComparison_unit_axiom {F G H : ModuleTwoFunctor A B}
    (θ : Transformation F G) (φ : Transformation G H) (m : M) :
    let t : F.toPseudofunctor ⟶ H.toPseudofunctor := θ.trans ≫ φ.trans
    let cmp : ∀ (c : C) (m : M),
        F.χApp c m ≫ t.app (A.actObj c m) ≅ B.actHom (𝟙 c) (t.app m) ≫ H.χApp c m :=
      θ.compComparison φ
    (F.γ m).hom ▷ t.app m ⊗≫
      F.χApp MC.tensorUnit.unit m ◁ (t.naturality (A.unitApp m)).hom ⊗≫
      (cmp MC.tensorUnit.unit m).hom ▷ H.map (A.unitApp m) =
    (B.unitNat (t.app m)).inv ⊗≫
      B.actHom (𝟙 MC.tensorUnit.unit) (t.app m) ◁ (H.γ m).hom ⊗≫ 𝟙 _ := by
  intro t cmp
  let mp := B.mergeRight MC.tensorUnit.unit (θ.trans.app m) (φ.trans.app m)
  have hU : (sqVPaste (B.unitNat (θ.trans.app m)) (B.unitNat (φ.trans.app m))).inv ≫
      mp.hom ▷ B.unitApp (H.obj m) = (B.unitNat (θ.trans.app m ≫ φ.trans.app m)).inv := by
    rw [Iso.inv_comp_eq, ← cancel_mono (B.unitNat (θ.trans.app m ≫ φ.trans.app m)).hom,
      B.unitNat_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h := core_unitPrism_comp (F.γ m) (G.γ m) (H.γ m)
    (θ.trans.naturality (A.unitApp m)) (θ.comparison MC.tensorUnit.unit m)
    (B.unitNat (θ.trans.app m))
    (φ.trans.naturality (A.unitApp m)) (φ.comparison MC.tensorUnit.unit m)
    (B.unitNat (φ.trans.app m)) (θ.unit_axiom m) (φ.unit_axiom m) mp
  rw [hU] at h
  have hN : (t.naturality (A.unitApp m)).hom = (pasteNat (θ.trans.naturality
      (A.unitApp m)) (φ.trans.naturality (A.unitApp m))).hom :=
    congrArg Iso.hom (naturality_comp_eq_pasteNat θ.trans φ.trans (A.unitApp m))
  rw [hN]
  simp only [cmp, Transformation.compComparison_hom]
  refine Eq.trans ?_ (h.trans ?_) <;> · simp only [t, Pseudofunctor.StrongTrans.comp_app]; rfl

/-- The comparison of the identity satisfies the associativity equation of a module
transformation. -/
theorem idComparison_assoc_axiom (F : ModuleTwoFunctor A B) (a b : C) (m : M) :
    let t : F.toPseudofunctor ⟶ F.toPseudofunctor := 𝟙 _
    let cmp : ∀ (c : C) (m : M),
        F.χApp c m ≫ t.app (A.actObj c m) ≅ B.actHom (𝟙 c) (t.app m) ≫ F.χApp c m :=
      idComparison F
    F.χApp (MC.tensorObj a b) m ◁ (t.naturality (A.assocApp a b m)).inv ⊗≫
      (F.ω a b m).hom ▷ t.app (A.actObj a (A.actObj b m)) ⊗≫
      (B.assocApp a b (F.obj m) ≫ B.actHom (𝟙 a) (F.χApp b m)) ◁
        (cmp a (A.actObj b m)).hom ⊗≫
      B.assocApp a b (F.obj m) ◁
        (B.actComp (𝟙 a) (𝟙 a) (F.χApp b m) (t.app (A.actObj b m)) ≪≫
            B.actHomIso (Iso.refl (𝟙 a ≫ 𝟙 a)) (cmp b m) ≪≫
            (B.actComp (𝟙 a) (𝟙 a) (B.actHom (𝟙 b) (t.app m))
              (F.χApp b m)).symm).hom ▷ F.χApp a (A.actObj b m) =
    𝟙 _ ⊗≫
      (cmp (MC.tensorObj a b) m).hom ▷ F.map (A.assocApp a b m) ⊗≫
      B.actHom (𝟙 (MC.tensorObj a b)) (t.app m) ◁ (F.ω a b m).hom ⊗≫
      ((B.actHomIso (MC.tensorIdIso a b).symm (Iso.refl (t.app m))).hom ▷
            B.assocApp a b (F.obj m) ≫
          (B.assocNat (𝟙 a) (𝟙 b) (t.app m)).hom) ▷
        (B.actHom (𝟙 a) (F.χApp b m) ≫ F.χApp a (A.actObj b m)) ⊗≫ 𝟙 _ := by
  intro t cmp
  let χ' : ((a, B.actObj b (F.obj m)) : C × N) ⟶ (a, F.obj (A.actObj b m)) := 𝟙 a ×ₘ F.χApp b m
  have hS : SquareComm (idNat (B.act.map χ'))
      (B.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (idComparison F b m))
      (B.mergeId₂ a b (F.obj m)).inv (B.actIdIso a (F.obj (A.actObj b m))).inv := by
    have h₁ := SquareComm.inv _ _ (SquareComm.mapId_hom B.act χ')
    have h₀ : SquareComm (idNat (F.χApp b m)) (idComparison F b m)
        (B.actIdIso b (F.obj m)).symm.hom (Iso.refl (𝟙 (F.obj (A.actObj b m)))).hom := by
      simp [SquareComm, idComparison, idNat]
    have h₂ := B.actNat_squareComm (Iso.refl (𝟙 a ≫ 𝟙 a))
      (B.actIdIso b (F.obj m)).symm (Iso.refl _) h₀
    have e : B.act.mapSquare (idNat χ') =
        B.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (idNat (F.χApp b m)) := by
      rw [← idNat_id_eq_refl a]
      rfl
    rw [e] at h₁
    have e' : (B.actHomIso (Iso.refl (𝟙 a)) (Iso.refl (𝟙 (F.obj (A.actObj b m))))).hom = 𝟙 _ :=
      B.act.map₂_id _
    rw [e'] at h₂
    exact Eq.mp (congrArg (fun t => SquareComm (idNat (B.act.map χ'))
      (B.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (idComparison F b m)) (B.mergeId₂ a b (F.obj m)).inv t)
      (Category.comp_id _)) (h₁.comp h₂)
  have hS' : (B.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (idComparison F b m)).hom =
      B.actHom (𝟙 a) (F.χApp b m) ◁ (B.actIdIso a (F.obj (A.actObj b m))).hom ≫
        (idNat (B.actHom (𝟙 a) (F.χApp b m))).hom ≫
        (B.mergeId₂ a b (F.obj m)).inv ▷ B.actHom (𝟙 a) (F.χApp b m) := by
    unfold SquareComm at hS
    erw [← hS]
    erw [← whiskerLeft_comp_assoc]
    rw [Iso.hom_inv_id, whiskerLeft_id]
    exact (Category.id_comp _).symm
  have h := core_assocPrism_id (F.ω a b m) (B.actIdIso (MC.tensorObj a b) (F.obj m))
    (B.mergeId₂ a b (F.obj m)) (B.actIdIso a (F.obj (A.actObj b m)))
  rw [← hS', ← B.assocIdNat_id] at h
  have hN : (t.naturality (A.assocApp a b m)).inv = (idNat (F.map (A.assocApp a b m))).inv :=
    congrArg Iso.inv (naturality_id_eq_idNat' F.toPseudofunctor (A.assocApp a b m))
  rw [hN]
  simp only [idNat, Iso.trans_hom, Iso.symm_hom] at h
  simp only [idNat, cmp, idComparison, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    Category.assoc] at h ⊢
  exact h

/-- The comparison of the identity satisfies the unit equation of a module transformation. -/
theorem idComparison_unit_axiom (F : ModuleTwoFunctor A B) (m : M) :
    let t : F.toPseudofunctor ⟶ F.toPseudofunctor := 𝟙 _
    let cmp : ∀ (c : C) (m : M),
        F.χApp c m ≫ t.app (A.actObj c m) ≅ B.actHom (𝟙 c) (t.app m) ≫ F.χApp c m :=
      idComparison F
    (F.γ m).hom ▷ t.app m ⊗≫
      F.χApp MC.tensorUnit.unit m ◁ (t.naturality (A.unitApp m)).hom ⊗≫
      (cmp MC.tensorUnit.unit m).hom ▷ F.map (A.unitApp m) =
    (B.unitNat (t.app m)).inv ⊗≫
      B.actHom (𝟙 MC.tensorUnit.unit) (t.app m) ◁ (F.γ m).hom ⊗≫ 𝟙 _ := by
  intro t cmp
  have hU : (ρ_ (B.unitApp (F.obj m))).hom ≫ (λ_ (B.unitApp (F.obj m))).inv ≫
      (B.actIdIso MC.tensorUnit.unit (F.obj m)).inv ▷ B.unitApp (F.obj m) =
        (B.unitNat (𝟙 (F.obj m))).inv := by
    rw [← cancel_mono (B.unitNat (𝟙 (F.obj m))).hom, Iso.inv_hom_id, B.unitNat_id]
    simp
  have h := core_unitPrism_id (F.γ m) (B.actIdIso MC.tensorUnit.unit (F.obj m))
  rw [hU] at h
  have hN : (t.naturality (A.unitApp m)).hom = (idNat (F.map (A.unitApp m))).hom :=
    congrArg Iso.hom (naturality_id_eq_idNat' F.toPseudofunctor (A.unitApp m))
  rw [hN]
  simp only [idNat, cmp, idComparison, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    Category.assoc] at h ⊢
  exact h

end HigherFusion.ModuleTwoFunctor
