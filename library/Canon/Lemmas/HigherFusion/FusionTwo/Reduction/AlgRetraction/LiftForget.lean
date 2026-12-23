/-
Module transformations with compatible components lift along the forgetful module 2-functor.
-/
import Canon.HigherFusion.FusionTwo.ModuleBicategory
import Canon.Lemmas.HigherFusion.FusionTwo.Module.WhiskerAxioms
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.ForgetModule

/-!
# Lifting along the forgetful module 2-functor

Composing with `forgetModule` changes the comparisons of a module 2-functor `F` into augmented
objects by unitors only. So a module transformation between two such composites whose components
are compatible is a module transformation of augmented objects, and module modifications lift
with it.

## Main definitions

* `HigherFusion.Reduction.liftForget`: the lifted module transformation.
* `HigherFusion.Reduction.liftForgetModification`: the lifted module modification.
-/

universe w v u w₂ v₂ u₂

open CategoryTheory Bicategory SymBicatComp
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction

open ModuleTwoFunctor ActionData

section Core

variable {B : Type*} [Bicategory B]

/-- A square followed by the unitor square of an identity differs from it by unitors. -/
theorem core_forget_square {p p' q q' : B} {u : p ⟶ p'} {x' : p' ⟶ q'} {x : p ⟶ q} {v : q ⟶ q'}
    (n : u ≫ x' ≅ x ≫ v) :
    u ◁ (λ_ x').inv ≫ (pasteNat (ρ_ u ≪≫ (λ_ u).symm) n).hom = n.hom ≫ (λ_ x).inv ▷ v := by
  simp [pasteNat]

/-- The pasting behind `ω` followed by forgetting, over plain cells. -/
theorem core_forget_ω {P Q R S T : B} {χ₁ : P ⟶ S} {A' : S ⟶ T} {l : P ⟶ Q} {X X' : Q ⟶ R}
    {Y : R ⟶ T} {I₀ : Q ⟶ Q} (ω : χ₁ ≫ A' ≅ l ≫ X ≫ Y) (ε : I₀ ≅ 𝟙 Q) (mg : I₀ ≫ X ≅ X')
    (s : X ⟶ X') (h : mg.hom = ε.hom ▷ X ≫ (λ_ X).hom ≫ s) :
    (λ_ χ₁).inv ▷ A' ≫ (α_ _ _ _ ≪≫ whiskerLeftIso (𝟙 P) ω ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (λ_ l ≪≫ (ρ_ l).symm ≪≫ whiskerLeftIso l (ε.symm ≪≫ (ρ_ I₀).symm))
          (X ≫ Y) ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso l (α_ _ _ _ ≪≫ whiskerLeftIso I₀ ((α_ _ _ _).symm ≪≫
          whiskerRightIso (ρ_ X ≪≫ (λ_ X).symm).symm Y ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
            whiskerRightIso mg (𝟙 R ≫ Y))).hom =
      ω.hom ≫ l ◁ (s ▷ Y ≫ X' ◁ (λ_ Y).inv) := by
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, h]
  calc _ = 𝟙 _ ⊗≫ ω.hom ⊗≫ l ◁ (ε.inv ≫ ε.hom) ▷ (X ≫ Y) ⊗≫
        l ◁ (s ▷ (𝟙 R ≫ Y)) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- A comparison moved along isomorphisms differs from it by them. -/
theorem core_forget_comparison {p p' q q' : B} {x x₀ : p ⟶ q} {v : q ⟶ q'} {u : p ⟶ p'}
    {y y₀ : p' ⟶ q'} (e : x₀ ≅ x) (e' : y₀ ≅ y) (n : x₀ ≫ v ≅ u ≫ y₀) :
    u ◁ e'.inv ≫ n.inv =
      (whiskerRightIso e.symm v ≪≫ n ≪≫ whiskerLeftIso u e').symm.hom ≫ e.inv ▷ v := by
  simp

/-- Natural 2-cells cancel on the right. -/
theorem isoNat_cancel {p p' q q' : B} {u : p ⟶ p'} {v : q ⟶ q'} {x y z : p ⟶ q}
    {x' y' z' : p' ⟶ q'} {n : u ≫ x' ≅ x ≫ v} {m : u ≫ y' ≅ y ≫ v} {k : u ≫ z' ≅ z ≫ v}
    {d : x ⟶ y} {d' : x' ⟶ y'} (r : y ≅ z) (r' : y' ≅ z')
    (h : aux2_IsoNat n k (d ≫ r.hom) (d' ≫ r'.hom)) (hr : aux2_IsoNat m k r.hom r'.hom) :
    aux2_IsoNat n m d d' := by
  simpa using aux2_comp h (aux2_inv hr)

/-- Natural 2-cells transport along equalities of the 2-cells. -/
theorem isoNat_of_eq {p p' q q' : B} {u : p ⟶ p'} {v : q ⟶ q'} {x y : p ⟶ q} {x' y' : p' ⟶ q'}
    {n : u ≫ x' ≅ x ≫ v} {m : u ≫ y' ≅ y ≫ v} {d d₁ : x ⟶ y} {d' d₁' : x' ⟶ y'} (e : d = d₁)
    (e' : d' = d₁') (h : aux2_IsoNat n m d d') : aux2_IsoNat n m d₁ d₁' :=
  e ▸ e' ▸ h

/-- The condition of a modification moves with comparisons moved along isomorphisms. -/
theorem core_forget_mem {p p' q q' : B} {x x₀ : p ⟶ q} {v v₁ : q ⟶ q'} {u u₁ : p ⟶ p'}
    {y y₀ : p' ⟶ q'} (e : x₀ ≅ x) (e' : y₀ ≅ y) (n : x₀ ≫ v ≅ u ≫ y₀)
    (n₁ : x₀ ≫ v₁ ≅ u₁ ≫ y₀) (g : v ⟶ v₁) (s : u ⟶ u₁)
    (h : x₀ ◁ g ≫ n₁.hom = n.hom ≫ s ▷ y₀) :
    x ◁ g ≫ (whiskerRightIso e.symm v₁ ≪≫ n₁ ≪≫ whiskerLeftIso u₁ e').hom =
      (whiskerRightIso e.symm v ≪≫ n ≪≫ whiskerLeftIso u e').hom ≫ s ▷ y := by
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc,
    whisker_exchange_assoc, Iso.symm_hom, reassoc_of% h, whisker_exchange]

end Core

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M} {e : M} {a : e ⟶ e}
  {μ : a ≫ a ⟶ a} {η : 𝟙 e ⟶ a} {N : Type u₂} [Bicategory.{w₂, v₂} N]
  {A : ModuleTwoCategory MC N}

variable (μ η) in
/-- The forgetful pseudofunctor maps a square to itself. -/
theorem forgetAlg_mapSquare {p p' q q' : (endMonad MC.toTensorAssociator μ η).Alg} {u : p ⟶ p'}
    {x' : p' ⟶ q'} {x : p ⟶ q} {v : q ⟶ q'} (n : u ≫ x' ≅ x ≫ v) :
    (forgetAlg MC μ η).mapSquare n = TransMonad.isoVal n :=
  Iso.ext ((Category.id_comp _).trans (Category.comp_id _))

/-- Merging with an identity, backwards. -/
theorem merge_id_left (D : ModuleTwoCategory MC N) (b : M) {m m' : N} (x : m ⟶ m') :
    (D.actComp (𝟙 b) (𝟙 b) (𝟙 m) x ≪≫ D.actHomIso (λ_ (𝟙 b)) (Iso.refl _)).hom =
      (D.actIdIso b m).hom ▷ D.actHom (𝟙 b) x ≫ (λ_ _).hom ≫
        D.act.map₂ (f := 𝟙 b ×ₘ x) (g := 𝟙 b ×ₘ (𝟙 m ≫ x)) (𝟙 (𝟙 b) ×ₘ (λ_ x).inv) := by
  rw [← Category.assoc, ← id_unit_merge D b x]
  simp only [ActionData.actHomIso, Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Category.assoc,
    ← PrelaxFunctor.map₂_comp]
  refine congrArg (fun t => _ ≫ D.act.map₂ t) (Prod.ext (Category.comp_id _).symm ?_)
  exact ((Iso.hom_inv_id _).symm)

section Cells

variable (F : ModuleTwoFunctor A (algModule MC μ η))

/-- The squares of `χ` followed by forgetting differ by unitors. -/
theorem isoNat_forget_χNat {c c' : M} {m m' : N} (f : c ⟶ c') (x : m ⟶ m') :
    aux2_IsoNat (TransMonad.isoVal (F.χNat f x)) ((F.comp (forgetModule MC μ η)).χNat f x)
      (λ_ (F.χApp c m).1).inv (λ_ (F.χApp c' m').1).inv := by
  refine Eq.trans ?_ (core_forget_square (TransMonad.isoVal (F.χNat f x)))
  exact congrArg (fun n => _ ≫ (pasteNat _ n).hom) (forgetAlg_mapSquare μ η (F.χNat f x))

/-- The cell `γ` followed by forgetting differs by unitors. -/
theorem forget_γ (m : N) :
    (compγ F (forgetModule MC μ η) m).hom =
      (TransMonad.isoVal (F.γ m)).hom ≫
        (λ_ (F.χApp MC.tensorUnit.unit m).1).inv ▷ (F.map (A.unitApp m)).1 := by
  have h : ∀ {p q r : M} {u : p ⟶ r} {x : p ⟶ q} {y : q ⟶ r} (γ : u ⟶ x ≫ y),
      (λ_ u).inv ≫ 𝟙 p ◁ (γ ≫ 𝟙 _) ≫ (α_ (𝟙 p) x y).inv = γ ≫ (λ_ x).inv ▷ y := by
    intros
    simp
  exact h _

/-- The cell `ω` followed by forgetting differs by unitors. -/
theorem forget_ω (b c : M) (m : N) :
    (λ_ (F.χApp (MC.tensorObj b c) m).1).inv ▷ (F.map (A.assocApp b c m)).1 ≫
        (compω F (forgetModule MC μ η) b c m).hom =
      (TransMonad.isoVal (F.ω b c m)).hom ≫ MC.assocApp b c (F.obj m).obj ◁
        (MC.tensor.map₂ (f := 𝟙 b ×ₘ (F.χApp c m).1)
            (g := 𝟙 b ×ₘ (𝟙 _ ≫ (F.χApp c m).1)) (𝟙 (𝟙 b) ×ₘ (λ_ (F.χApp c m).1).inv) ▷
              (F.χApp b (A.actObj c m)).1 ≫
          MC.tensorHom (𝟙 b) (𝟙 _ ≫ (F.χApp c m).1) ◁
            (λ_ (F.χApp b (A.actObj c m)).1).inv) := by
  let G' := forgetModule MC μ η
  have e : (G'.mapComp (F.χApp (MC.tensorObj b c) m) (F.map (A.assocApp b c m))).symm ≪≫
      G'.map₂Iso (F.ω b c m) ≪≫ G'.toPseudofunctor.mapComp₃ _ _ _ =
      TransMonad.isoVal (F.ω b c m) := by
    refine Iso.ext ?_
    change 𝟙 _ ≫ (F.ω b c m).hom ≫ 𝟙 _ ≫ _ ◁ 𝟙 _ = (F.ω b c m).hom
    rw [Bicategory.whiskerLeft_id]
    exact (Category.id_comp _).trans ((congrArg (_ ≫ ·) (Category.id_comp _)).trans
      (Category.comp_id _))
  unfold compω
  rw [e]
  exact core_forget_ω (TransMonad.isoVal (F.ω b c m))
    ((ModuleTwoCategory.regular MC).actIdIso b _) _ _
    (merge_id_left (ModuleTwoCategory.regular MC) b (F.χApp c m).1)

end Cells

variable {F G : ModuleTwoFunctor A (algModule MC μ η)}
  (θ : F.comp (forgetModule MC μ η) ⟶ G.comp (forgetModule MC μ η))

/-- The comparison without the unitors. -/
def liftComparisonVal (c : M) (m : N) :
    (F.χApp c m).1 ≫ θ.trans.app (A.actObj c m) ≅
      MC.tensorHom (𝟙 c) (θ.trans.app m) ≫ (G.χApp c m).1 :=
  whiskerRightIso (λ_ (F.χApp c m).1).symm _ ≪≫ θ.comparison c m ≪≫
    whiskerLeftIso _ (λ_ (G.χApp c m).1)

/-- It differs from the comparison by unitors. -/
theorem isoNat_liftComparisonVal (c : M) (m : N) :
    aux2_IsoNat (liftComparisonVal θ c m).symm (θ.comparison c m).symm
      (λ_ (F.χApp c m).1).inv (λ_ (G.χApp c m).1).inv := by
  exact core_forget_comparison (λ_ (F.χApp c m).1) (λ_ (G.χApp c m).1) (θ.comparison c m)

variable (hθ : ∀ m : N, (endMonad MC.toTensorAssociator μ η).Mem (F.obj m) (G.obj m)
  (θ.trans.app m))

/-- The lifted transformation of the underlying pseudofunctors. -/
def liftForgetTrans : F.toPseudofunctor ⟶ G.toPseudofunctor where
  app m := ⟨θ.trans.app m, hθ m⟩
  naturality x := TransMonad.isoMk (θ.trans.naturality x)
  naturality_naturality η := θ.trans.naturality_naturality η
  naturality_id m := by
    refine Eq.trans ?_ ((θ.trans.naturality_id m).trans ?_)
    · exact congrArg (fun t => _ ≫ _ ◁ t) (Category.comp_id (G.mapId m).hom).symm
    · exact congrArg (fun t => t ▷ _ ≫ _) (Category.comp_id (F.mapId m).hom)
  naturality_comp f g := by
    refine Eq.trans ?_ ((θ.trans.naturality_comp f g).trans ?_)
    · exact congrArg (fun t => _ ≫ _ ◁ t) (Category.comp_id (G.mapComp f g).hom).symm
    · exact congrArg (fun t => t ▷ _ ≫ _) (Category.comp_id (F.mapComp f g).hom)

/-- The comparison of the lift. -/
def liftComparison (c : M) (m : N) :
    F.χApp c m ≫ (liftForgetTrans θ hθ).app (A.actObj c m) ≅
      (algModule MC μ η).actHom (𝟙 c) ((liftForgetTrans θ hθ).app m) ≫ G.χApp c m :=
  TransMonad.isoMk (liftComparisonVal θ c m)

-- The equations are compared with those in `M` cell by cell.
set_option maxHeartbeats 1000000 in
/-- A module transformation with compatible components between the composites with forgetting,
as one of augmented objects. -/
def liftForget : F ⟶ G where
  trans := liftForgetTrans θ hθ
  comparison := liftComparison θ hθ
  comparison_naturality {c c' m m'} f x := by
    have hF := isoNat_forget_χNat F f x
    have hG := isoNat_forget_χNat G f x
    have h := θ.comparison_naturality f x
    exact aux2_comp
      (aux2_whiskerRight (θ.trans.naturality (A.actHom f x)) hF) (aux2_comp
      (h : aux2_IsoNat _ _ _ _)
      (aux2_whiskerLeft ((ModuleTwoCategory.regular MC).actNat (idNat f) (θ.trans.naturality x))
        (aux2_inv (e := (λ_ _).symm) (e' := (λ_ _).symm) hG)))
  assoc_axiom b c m := by
    refine assocPrism_of_isoNat (F.ω b c m) (G.ω b c m)
      ((liftForgetTrans θ hθ).naturality (A.assocApp b c m))
      (liftComparison θ hθ (MC.tensorObj b c) m)
      (liftComparison θ hθ b (A.actObj c m))
      ((algModule MC μ η).actNat (Iso.refl (𝟙 b ≫ 𝟙 b))
        (liftComparison θ hθ c m))
      ((algModule MC μ η).assocIdNat b c ((liftForgetTrans θ hθ).app m)) ?_
    let R := ModuleTwoCategory.regular MC
    have hθ' := isoNat_of_assocPrism (compω F (forgetModule MC μ η) b c m)
      (compω G (forgetModule MC μ η) b c m) (θ.trans.naturality (A.assocApp b c m))
      (θ.comparison (MC.tensorObj b c) m) (θ.comparison b (A.actObj c m))
      (R.actNat (Iso.refl (𝟙 b ≫ 𝟙 b)) (θ.comparison c m))
      (R.assocIdNat b c (θ.trans.app m)) (θ.assoc_axiom b c m)
    have h₁ := aux2_comp (aux2_whiskerRight (θ.trans.naturality (A.assocApp b c m)).symm
      (isoNat_liftComparisonVal θ (MC.tensorObj b c) m)) hθ'
    have h₁' := isoNat_of_eq (B := M) (forget_ω F b c m) (forget_ω G b c m) h₁
    have eS : ∀ {y y' z z' : M} {q : y ⟶ y'} {q' : z ⟶ z'} {g : y ⟶ z} {g' : y' ⟶ z'}
        (n : g ≫ q' ≅ q ≫ g'),
        (R.actNat (Iso.refl (𝟙 b ≫ 𝟙 b)) n).symm = R.actNat (idNat (𝟙 b)) n.symm := fun n => by
      rw [idNat_id_eq_refl]
      ext
      simp [ActionData.actNat, ActionData.actHomIso]
    have hS : aux2_IsoNat (R.actNat (Iso.refl (𝟙 b ≫ 𝟙 b)) (liftComparisonVal θ c m)).symm
        (R.actNat (Iso.refl (𝟙 b ≫ 𝟙 b)) (θ.comparison c m)).symm
        (R.act.map₂Iso (Iso.prod (Iso.refl (𝟙 b)) (λ_ (F.χApp c m).1).symm)).hom
        (R.act.map₂Iso (Iso.prod (Iso.refl (𝟙 b)) (λ_ (G.χApp c m).1).symm)).hom := by
      exact aux2_congr (congrArg Iso.hom (eS (liftComparisonVal θ c m)).symm)
        (congrArg Iso.hom (eS (θ.comparison c m)).symm)
        (actNat_natural R.toActionData (aux2_id _) (isoNat_liftComparisonVal θ c m))
    have hr := aux2_whiskerLeft (R.assocIdNat b c (θ.trans.app m)) (aux2_comp
      (aux2_whiskerRight (liftComparisonVal θ b (A.actObj c m)).symm hS)
      (aux2_whiskerLeft (R.actNat (Iso.refl (𝟙 b ≫ 𝟙 b)) (θ.comparison c m)).symm
        (isoNat_liftComparisonVal θ b (A.actObj c m))))
    have h₂ := isoNat_cancel (B := M) (whiskerLeftIso (MC.assocApp b c (F.obj m).obj)
        (whiskerRightIso (R.act.map₂Iso (Iso.prod (Iso.refl (𝟙 b)) (λ_ (F.χApp c m).1).symm)) _
          ≪≫ whiskerLeftIso _ (λ_ (F.χApp b (A.actObj c m)).1).symm))
      (whiskerLeftIso (MC.assocApp b c (G.obj m).obj)
        (whiskerRightIso (R.act.map₂Iso (Iso.prod (Iso.refl (𝟙 b)) (λ_ (G.χApp c m).1).symm)) _
          ≪≫ whiskerLeftIso _ (λ_ (G.χApp b (A.actObj c m)).1).symm)) h₁' hr
    exact h₂
  unit_axiom m := by
    refine unitPrism_of_isoNat (F.γ m) (G.γ m)
      ((liftForgetTrans θ hθ).naturality (A.unitApp m))
      (liftComparison θ hθ MC.tensorUnit.unit m)
      ((algModule MC μ η).unitNat ((liftForgetTrans θ hθ).app m)) ?_
    have hθ' := isoNat_of_unitPrism (compγ F (forgetModule MC μ η) m)
      (compγ G (forgetModule MC μ η) m) (θ.trans.naturality (A.unitApp m))
      (θ.comparison MC.tensorUnit.unit m)
      ((ModuleTwoCategory.regular MC).unitNat (θ.trans.app m)) (θ.unit_axiom m)
    rw [forget_γ F m, forget_γ G m] at hθ'
    have h₂ := isoNat_cancel (B := M) (whiskerRightIso (λ_ (F.χApp MC.tensorUnit.unit m).1).symm _)
      (whiskerRightIso (λ_ (G.χApp MC.tensorUnit.unit m).1).symm _) hθ'
      (aux2_whiskerRight (θ.trans.naturality (A.unitApp m)).symm
        (isoNat_liftComparisonVal θ MC.tensorUnit.unit m))
    exact h₂

/-- The components of the lift. -/
theorem liftForget_app (m : N) : ((liftForget θ hθ).trans.app m).1 = θ.trans.app m :=
  rfl

variable {θ} {θ' : F.comp (forgetModule MC μ η) ⟶ G.comp (forgetModule MC μ η)}
  {hθ' : ∀ m : N, (endMonad MC.toTensorAssociator μ η).Mem (F.obj m) (G.obj m) (θ'.trans.app m)}

/-- A module modification between the composites with forgetting lifts. -/
def liftForgetModification (Γ : θ ⟶ θ') : liftForget θ hθ ⟶ liftForget θ' hθ' :=
  ⟨Pseudofunctor.StrongTrans.Hom.of
      { app := fun m => Γ.1.as.app m
        naturality := fun x => Γ.1.as.naturality x },
    fun c m => by
      change (F.χApp c m).1 ◁ Γ.1.as.app (A.actObj c m) ≫ (liftComparisonVal θ' c m).hom =
        (liftComparisonVal θ c m).hom ≫
          MC.tensor.map₂ (f := 𝟙 c ×ₘ θ.trans.app m) (g := 𝟙 c ×ₘ θ'.trans.app m)
            (𝟙 (𝟙 c) ×ₘ Γ.1.as.app m) ▷ (G.χApp c m).1
      exact core_forget_mem (λ_ (F.χApp c m).1) (λ_ (G.χApp c m).1) (θ.comparison c m)
        (θ'.comparison c m) _ _ (Γ.2 c m)⟩

end HigherFusion.Reduction
