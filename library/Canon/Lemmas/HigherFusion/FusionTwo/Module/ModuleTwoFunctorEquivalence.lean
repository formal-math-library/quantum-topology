import Canon.HigherFusion.FusionTwo.ModuleBicategory
import Canon.Lemmas.Bicategory.PointwiseEquivalence
import Canon.Lemmas.HigherFusion.FusionTwo.Module.PrismCancel
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.SplitModuleTransformation

/-!
# Module transformations with equivalences as components

A module transformation whose components are equivalences is an equivalence in the 2-category of
module 2-functors: the inverse transformation has exactly one comparison for which the unit is a
module modification, and this comparison satisfies the equations of a module transformation.

* `HigherFusion.ModuleTwoFunctor.isEquivalence_of_app`: the criterion.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.ModuleTwoFunctor

open ModuleTwoFunctorData ActionData

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {F G : ModuleTwoFunctor A B}

/-- The image of an invertible 2-morphism under the action of an identity. -/
abbrev act₁Iso (c : C) {m m' : N} {x y : m ⟶ m'} (e : x ≅ y) :
    B.actHom (𝟙 c) x ≅ B.actHom (𝟙 c) y :=
  B.actHomIso (Iso.refl (𝟙 c)) e

/-- An equivalence of the module gives one after acting by an identity. -/
theorem isEquivalence_actHom_id (c : C) {m m' : N} {x : m ⟶ m'}
    (hx : Bicategory.IsEquivalence x) : Bicategory.IsEquivalence (B.actHom (𝟙 c) x) := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := hx
  exact Bicategory.IsEquivalence.map' B.act (f := (𝟙 c ×ₘ x : (c, m) ⟶ (c, m')))
    ⟨𝟙 c ×ₘ g, ⟨Iso.prod (λ_ (𝟙 c)).symm η⟩, ⟨Iso.prod (λ_ (𝟙 c)) ε⟩⟩

variable (θ : F ⟶ G) (ψ : G.toPseudofunctor ⟶ F.toPseudofunctor)
  (η : 𝟙 F.toPseudofunctor ≅ θ.trans ≫ ψ)

/-- The components of the unit. -/
abbrev unitIso (m : M) : 𝟙 (F.obj m) ≅ θ.trans.app m ≫ ψ.app m :=
  Reduction.modAppIso η m

/-- The comparison of the composite for which the unit is a module modification. -/
abbrev targetIso (c : C) (m : M) :
    F.χApp c m ≫ θ.trans.app (A.actObj c m) ≫ ψ.app (A.actObj c m) ≅
      B.actHom (𝟙 c) (θ.trans.app m ≫ ψ.app m) ≫ F.χApp c m :=
  whiskerLeftIso (F.χApp c m) (unitIso θ ψ η (A.actObj c m)).symm ≪≫ idComparison F c m ≪≫
    whiskerRightIso (act₁Iso (B := B) c (unitIso θ ψ η m)) (F.χApp c m)

variable {ψ η} in
/-- The inverse transformation has a comparison whose pasting with that of `θ` is the target. -/
theorem exists_comparison (h : ∀ m, Bicategory.IsEquivalence (θ.trans.app m)) (c : C) (m : M) :
    ∃ κ : G.χApp c m ≫ ψ.app (A.actObj c m) ≅ B.actHom (𝟙 c) (ψ.app m) ≫ F.χApp c m,
      pasteNat (θ.comparison c m) κ ≪≫
          whiskerRightIso (B.mergeRight c (θ.trans.app m) (ψ.app m)) (F.χApp c m) =
        targetIso θ ψ η c m := by
  obtain ⟨g, ⟨u⟩, ⟨v⟩⟩ := isEquivalence_actHom_id (B := B) c (h m)
  let e := Bicategory.Equivalence.mkOfAdjointifyCounit u v
  let T := ((α_ _ _ _).symm ≪≫ whiskerRightIso (θ.comparison c m) (ψ.app (A.actObj c m)) ≪≫
    α_ _ _ _).symm ≪≫ targetIso θ ψ η c m ≪≫
      (whiskerRightIso (B.mergeRight c (θ.trans.app m) (ψ.app m)) (F.χApp c m)).symm ≪≫ α_ _ _ _
  let P := e.precompEquivalence (F.obj (A.actObj c m))
  let κ := P.fullyFaithfulFunctor.preimageIso T
  have hκ : P.functor.map κ.hom = T.hom := P.fullyFaithfulFunctor.map_preimage T.hom
  refine ⟨κ, Iso.ext ?_⟩
  have hκ' : B.actHom (𝟙 c) (θ.trans.app m) ◁ κ.hom = T.hom := hκ
  simp [pasteNat, T] at hκ' ⊢
  simp [hκ']

variable {ψ η} {κ : ∀ (c : C) (m : M),
    G.χApp c m ≫ ψ.app (A.actObj c m) ≅ B.actHom (𝟙 c) (ψ.app m) ≫ F.χApp c m}
  (hκ : ∀ c m, pasteNat (θ.comparison c m) (κ c m) ≪≫
    whiskerRightIso (B.mergeRight c (θ.trans.app m) (ψ.app m)) (F.χApp c m) =
      targetIso θ ψ η c m)

/-- The modification law of the unit. -/
theorem unit_squareComm {m m' : M} (x : m ⟶ m') :
    SquareComm ((𝟙 F.toPseudofunctor : _ ⟶ _).naturality x) ((θ.trans ≫ ψ).naturality x)
      (unitIso θ ψ η m).hom (unitIso θ ψ η m').hom :=
  η.hom.as.naturality x

include hκ in
/-- The comparison whiskered by `1 ▷ θ`. -/
theorem whiskerLeft_comparison (c : C) (m : M) :
    B.actHom (𝟙 c) (θ.trans.app m) ◁ (κ c m).hom =
      (α_ _ _ _).inv ≫ (θ.comparison c m).inv ▷ ψ.app (A.actObj c m) ≫ (α_ _ _ _).hom ≫
        (targetIso θ ψ η c m).hom ≫
        (B.mergeRight c (θ.trans.app m) (ψ.app m)).inv ▷ F.χApp c m ≫ (α_ _ _ _).hom := by
  rw [← hκ c m]
  simp [pasteNat]

include hκ in
/-- The comparison of the inverse is a modification. -/
theorem comparison_naturality_of_unit (h : ∀ m, Bicategory.IsEquivalence (θ.trans.app m))
    {c c' : C} {m m' : M} (f : c ⟶ c') (x : m ⟶ m') :
    B.actHom f (G.map x) ◁ (κ c' m').hom ≫
        (pasteNat (B.actNat (idNat f) (ψ.naturality x)) (F.χNat f x)).hom =
      (pasteNat (G.χNat f x) (ψ.naturality (A.actHom f x))).hom ≫
        (κ c m).hom ▷ F.map (A.actHom f x) := by
  have hid : SquareComm _ _ (idComparison F c m).hom (idComparison F c' m').hom :=
    idComparison_naturality F f x
  have h₁ := (SquareComm.inv (whiskerLeftIso (F.χApp c m) (unitIso θ ψ η (A.actObj c m)))
      (whiskerLeftIso (F.χApp c' m') (unitIso θ ψ η (A.actObj c' m')))
      ((unit_squareComm θ (η := η) (A.actHom f x)).whiskerLeft (F.χNat f x))).comp <|
    hid.comp <|
      (B.actNat_squareComm₂ (idNat f) (unit_squareComm θ (η := η) x)).whiskerRight (F.χNat f x)
  have total : SquareComm
      (pasteNat (F.χNat f x)
        (pasteNat (θ.trans.naturality (A.actHom f x)) (ψ.naturality (A.actHom f x))))
      (pasteNat (B.actNat (idNat f) (pasteNat (θ.trans.naturality x) (ψ.naturality x)))
        (F.χNat f x))
      (targetIso θ ψ η c m).hom (targetIso θ ψ η c' m').hom := by
    rw [naturality_comp_eq_pasteNat, naturality_comp_eq_pasteNat] at h₁
    simp [targetIso, act₁Iso, actHomIso] at h₁ ⊢
    exact h₁
  have hθ : SquareComm (pasteNat (F.χNat f x) (θ.trans.naturality (A.actHom f x)))
      (pasteNat (B.actNat (idNat f) (θ.trans.naturality x)) (G.χNat f x))
      (θ.comparison c m).hom (θ.comparison c' m').hom := θ.comparison_naturality f x
  have h₂ := (SquareComm.associator_inv (B.actNat (idNat f) (θ.trans.naturality x)) (G.χNat f x)
      (ψ.naturality (A.actHom f x))).comp <|
    ((SquareComm.inv (θ.comparison c m) (θ.comparison c' m') hθ).whiskerRight _).comp <|
    (SquareComm.associator_hom _ _ _).comp <| total.comp <|
    (((B.mergeRight_squareComm f (θ.trans.naturality x) (ψ.naturality x)).inv _ _).whiskerRight
      (F.χNat f x)).comp <| SquareComm.associator_hom _ _ _
  rw [← whiskerLeft_comparison θ hκ c m, ← whiskerLeft_comparison θ hκ c' m'] at h₂
  exact SquareComm.of_isEquivalence_whiskerLeft (isEquivalence_actHom_id (B := B) c (h m)) _ h₂

include hκ in
/-- The comparison of the inverse satisfies the associativity equation. -/
theorem assoc_axiom_of_unit (h : ∀ m, Bicategory.IsEquivalence (θ.trans.app m))
    (a b : C) (m : M) :
    G.χApp (MC.tensorObj a b) m ◁ (ψ.naturality (A.assocApp a b m)).inv ⊗≫
      (G.ω a b m).hom ▷ ψ.app (A.actObj a (A.actObj b m)) ⊗≫
      (B.assocApp a b (G.obj m) ≫ B.actHom (𝟙 a) (G.χApp b m)) ◁
        (κ a (A.actObj b m)).hom ⊗≫
      B.assocApp a b (G.obj m) ◁
        (B.actComp (𝟙 a) (𝟙 a) (G.χApp b m) (ψ.app (A.actObj b m)) ≪≫
            B.actHomIso (Iso.refl (𝟙 a ≫ 𝟙 a)) (κ b m) ≪≫
            (B.actComp (𝟙 a) (𝟙 a) (B.actHom (𝟙 b) (ψ.app m))
              (F.χApp b m)).symm).hom ▷ F.χApp a (A.actObj b m) =
    𝟙 _ ⊗≫
      (κ (MC.tensorObj a b) m).hom ▷ F.map (A.assocApp a b m) ⊗≫
      B.actHom (𝟙 (MC.tensorObj a b)) (ψ.app m) ◁ (F.ω a b m).hom ⊗≫
      ((B.actHomIso (MC.tensorIdIso a b).symm (Iso.refl (ψ.app m))).hom ▷
            B.assocApp a b (F.obj m) ≫
          (B.assocNat (𝟙 a) (𝟙 b) (ψ.app m)).hom) ▷
        (B.actHom (𝟙 a) (F.χApp b m) ≫ F.χApp a (A.actObj b m)) ⊗≫ 𝟙 _ := by
  let ι := Iso.refl (𝟙 a ≫ 𝟙 a)
  let t := θ.trans ≫ ψ
  have hcmp : ∀ (c : C) (m : M), SquareComm (targetIso θ ψ η c m) (idComparison F c m)
      (act₁Iso (B := B) c (unitIso θ ψ η m)).inv (unitIso θ ψ η (A.actObj c m)).inv := by
    intro c m
    simp [SquareComm, targetIso]
  have hu : ∀ {n n' : M} (y : n ⟶ n'), SquareComm (t.naturality y)
      ((𝟙 F.toPseudofunctor : _ ⟶ _).naturality y)
      (unitIso θ ψ η n).inv (unitIso θ ψ η n').inv :=
    fun y => SquareComm.inv _ _ (unit_squareComm θ (η := η) y)
  have key := core_prism_transfer (F.ω a b m) (F.ω a b m)
    (t.naturality (A.assocApp a b m)) (targetIso θ ψ η (MC.tensorObj a b) m)
    (targetIso θ ψ η a (A.actObj b m)) (B.actNat ι (targetIso θ ψ η b m))
    (B.assocIdNat a b (θ.trans.app m ≫ ψ.app m))
    ((𝟙 F.toPseudofunctor : _ ⟶ _).naturality (A.assocApp a b m))
    (idComparison F (MC.tensorObj a b) m) (idComparison F a (A.actObj b m))
    (B.actNat ι (idComparison F b m)) (B.assocIdNat a b (𝟙 (F.obj m)))
    (idComparison_assoc_axiom F a b m) (hu (A.assocApp a b m)) (hcmp _ m) (hcmp a _)
    (B.actNat_squareComm₂ ι (hcmp b m)) (B.assocIdNat_legsComm a b (unitIso θ ψ η m).inv)
  replace key := (cancel_mono (whiskerLeftIso (B.assocApp a b (F.obj m)) (whiskerRightIso
    (whiskerRightIso (act₁Iso (B := B) a (act₁Iso (B := B) b (unitIso θ ψ η m)).symm)
      (B.actHom (𝟙 a) (F.χApp b m))) (F.χApp a (A.actObj b m)))).hom).1 key
  let S := B.actNat ι (θ.comparison b m)
  let S' := B.actNat ι (κ b m)
  let S'' := B.actNat ι (targetIso θ ψ η b m)
  let mp := B.mergeRight (MC.tensorObj a b) (θ.trans.app m) (ψ.app m)
  let mq := B.mergeRight₂ a b (θ.trans.app m) (ψ.app m)
  let mr := B.mergeRight a (θ.trans.app (A.actObj b m)) (ψ.app (A.actObj b m))
  have hT : ∀ c n, (targetIso θ ψ η c n).hom = (pasteNat (θ.comparison c n) (κ c n)).hom ≫
      (B.mergeRight c (θ.trans.app n) (ψ.app n)).hom ▷ F.χApp c n := fun c n => by
    rw [← hκ c n]; rfl
  have hS : SquareComm (pasteNat S S') S'' mq.hom mr.hom := by
    have h₁ := B.mergeRight_squareComm (𝟙 a) (θ.comparison b m) (κ b m)
    rw [idNat_id_eq_refl] at h₁
    have h₀ : SquareComm (pasteNat (θ.comparison b m) (κ b m))
        (targetIso θ ψ η b m) (B.mergeRight b (θ.trans.app m) (ψ.app m)).hom
        (Iso.refl (θ.trans.app (A.actObj b m) ≫ ψ.app (A.actObj b m))).hom := by
      simp only [SquareComm, Iso.refl_hom, Bicategory.whiskerLeft_id, Category.id_comp]
      exact hT b m
    have h₂ := B.actNat_squareComm ι (B.mergeRight b (θ.trans.app m) (ψ.app m)) (Iso.refl _) h₀
    have e : (B.actHomIso (Iso.refl (𝟙 a))
        (Iso.refl (θ.trans.app (A.actObj b m) ≫ ψ.app (A.actObj b m)))).hom = 𝟙 _ :=
      B.act.map₂_id _
    rw [e] at h₂
    have h₃ := h₁.comp h₂
    rw [Category.comp_id] at h₃
    exact h₃
  have hS' : S''.hom = B.actHom (𝟙 a) (F.χApp b m) ◁ mr.inv ≫ (pasteNat S S').hom ≫
      mq.hom ▷ B.actHom (𝟙 a) (F.χApp b m) := by
    unfold SquareComm at hS
    rw [← hS, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
  have hR : (B.assocIdNat a b (θ.trans.app m ≫ ψ.app m)).hom =
      mp.inv ▷ B.assocApp a b (F.obj m) ≫
        (sqVPaste (B.assocIdNat a b (θ.trans.app m)) (B.assocIdNat a b (ψ.app m))).hom ≫
          B.assocApp a b (F.obj m) ◁ mq.hom := by
    rw [← B.assocIdNat_comp, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
      Category.id_comp]
  have hN : (t.naturality (A.assocApp a b m)).inv = (pasteNat (θ.trans.naturality
      (A.assocApp a b m)) (ψ.naturality (A.assocApp a b m))).inv :=
    congrArg Iso.inv (naturality_comp_eq_pasteNat θ.trans ψ (A.assocApp a b m))
  rw [hN, hT, hT, hR] at key
  erw [hS'] at key
  exact core_assocPrism_cancel (isEquivalence_actHom_id (B := B) _ (h m)) (F.ω a b m) (G.ω a b m)
    (F.ω a b m) (θ.trans.naturality (A.assocApp a b m)) (θ.comparison (MC.tensorObj a b) m)
    (θ.comparison a (A.actObj b m)) S (B.assocIdNat a b (θ.trans.app m))
    (ψ.naturality (A.assocApp a b m)) (κ (MC.tensorObj a b) m) (κ a (A.actObj b m)) S'
    (B.assocIdNat a b (ψ.app m)) (θ.assoc_axiom a b m) mp mq mr key

include hκ in
/-- The comparison of the inverse satisfies the unit equation. -/
theorem unit_axiom_of_unit (h : ∀ m, Bicategory.IsEquivalence (θ.trans.app m)) (m : M) :
    (G.γ m).hom ▷ ψ.app m ⊗≫
      G.χApp MC.tensorUnit.unit m ◁ (ψ.naturality (A.unitApp m)).hom ⊗≫
      (κ MC.tensorUnit.unit m).hom ▷ F.map (A.unitApp m) =
    (B.unitNat (ψ.app m)).inv ⊗≫
      B.actHom (𝟙 MC.tensorUnit.unit) (ψ.app m) ◁ (F.γ m).hom ⊗≫ 𝟙 _ := by
  let U := MC.tensorUnit.unit
  let t := θ.trans ≫ ψ
  have hcmp : SquareComm (targetIso θ ψ η U m) (idComparison F U m)
      (act₁Iso (B := B) U (unitIso θ ψ η m)).inv (unitIso θ ψ η (A.actObj U m)).inv := by
    simp [SquareComm, targetIso]
  have key := core_unitPrism_transfer (F.γ m) (F.γ m)
    (t.naturality (A.unitApp m)) (targetIso θ ψ η U m) (B.unitNat (θ.trans.app m ≫ ψ.app m))
    ((𝟙 F.toPseudofunctor : _ ⟶ _).naturality (A.unitApp m)) (idComparison F U m)
    (B.unitNat (𝟙 (F.obj m))) (idComparison_unit_axiom F m)
    (SquareComm.inv _ _ (unit_squareComm θ (η := η) (A.unitApp m))) hcmp
    (B.unit.hom.naturality_naturality (unitIso θ ψ η m).inv)
  replace key := (cancel_mono (whiskerRightIso (whiskerRightIso
    (act₁Iso (B := B) U (unitIso θ ψ η m)).symm (F.χApp U m)) (F.map (A.unitApp m))).hom).1 key
  let mp := B.mergeRight U (θ.trans.app m) (ψ.app m)
  have hT : (targetIso θ ψ η U m).hom = (pasteNat (θ.comparison U m) (κ U m)).hom ≫
      mp.hom ▷ F.χApp U m := by
    rw [← hκ U m]; rfl
  have hU : (sqVPaste (B.unitNat (θ.trans.app m)) (B.unitNat (ψ.app m))).inv ≫
      mp.hom ▷ B.unitApp (F.obj m) = (B.unitNat (θ.trans.app m ≫ ψ.app m)).inv := by
    rw [Iso.inv_comp_eq, ← cancel_mono (B.unitNat (θ.trans.app m ≫ ψ.app m)).hom,
      B.unitNat_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hN : (t.naturality (A.unitApp m)).hom = (pasteNat (θ.trans.naturality
      (A.unitApp m)) (ψ.naturality (A.unitApp m))).hom :=
    congrArg Iso.hom (naturality_comp_eq_pasteNat θ.trans ψ (A.unitApp m))
  rw [hN, hT, ← hU] at key
  exact core_unitPrism_cancel (isEquivalence_actHom_id (B := B) _ (h m)) (F.γ m) (G.γ m) (F.γ m)
    (θ.trans.naturality (A.unitApp m)) (θ.comparison U m) (B.unitNat (θ.trans.app m))
    (ψ.naturality (A.unitApp m)) (κ U m) (B.unitNat (ψ.app m)) (θ.unit_axiom m) mp key

/-- A module transformation with equivalences as components has a right inverse with
equivalences as components. -/
theorem exists_rightInverse (h : ∀ m, Bicategory.IsEquivalence (θ.trans.app m)) :
    ∃ φ : G ⟶ F, Nonempty (𝟙 F ≅ θ ≫ φ) ∧
      ∀ m, Bicategory.IsEquivalence (φ.trans.app m) := by
  obtain ⟨ψ, ⟨η⟩, ⟨ε⟩⟩ := Pseudofunctor.StrongTrans.isEquivalence_of_app θ.trans h
  choose κ hκ using exists_comparison θ (η := η) h
  let φ : G ⟶ F :=
    { trans := ψ
      comparison := κ
      comparison_naturality := comparison_naturality_of_unit θ hκ h
      assoc_axiom := assoc_axiom_of_unit θ hκ h
      unit_axiom := unit_axiom_of_unit θ hκ h }
  refine ⟨φ, ⟨isoMk η fun c m => ?_⟩, fun m => ⟨θ.trans.app m,
    ⟨(Reduction.modAppIso ε m).symm⟩, ⟨(Reduction.modAppIso η m).symm⟩⟩⟩
  have e : ((θ ≫ φ).comparison c m).hom = (targetIso θ ψ η c m).hom :=
    (Transformation.compComparison_hom θ φ c m).trans (congrArg Iso.hom (hκ c m))
  rw [e]
  exact ((whiskerLeftIso (F.χApp c m) (unitIso θ ψ η (A.actObj c m))).hom_inv_id_assoc _).trans rfl

/-- A module transformation whose components are equivalences is an equivalence. -/
theorem isEquivalence_of_app (θ : F ⟶ G) (h : ∀ m, Bicategory.IsEquivalence (θ.trans.app m)) :
    Bicategory.IsEquivalence θ := by
  obtain ⟨φ, ⟨u⟩, hφ⟩ := exists_rightInverse θ h
  obtain ⟨θ', ⟨v⟩, -⟩ := exists_rightInverse φ hφ
  refine ⟨φ, ⟨u⟩, ⟨whiskerLeftIso φ ?_ ≪≫ v.symm⟩⟩
  exact (ρ_ θ).symm ≪≫ whiskerLeftIso θ v ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso u.symm θ' ≪≫
    λ_ θ'

end HigherFusion.ModuleTwoFunctor
