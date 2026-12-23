/-
The associativity equation of a free module 2-functor.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.ModificationSquares
import Canon.Lemmas.HigherFusion.FusionTwo.RegularEnd.FreeFunctor.Cells
import Canon.Lemmas.HigherFusion.FusionTwo.RegularEnd.FreeFunctor.Cores

/-!
# The associativity equation of a free module 2-functor

The associahedron says that two pastings of pentagonators differ by 2-cells between their legs;
so the pastings of the inverse squares differ by the same cells, which is the equation.

* `HigherFusion.ModuleTwoCategory.freeAssocAxiom`: the equation.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.ModuleTwoCategory

open ActionData ModuleTwoFunctorData

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M) (x : M)

/-- The associativity squares at identities on a 1-cell and on its inverse are inverse. -/
theorem isInverseSquare_assocIdNat (a b : C) {m n : M} {l : m ⟶ n} {r : n ⟶ m}
    (η : 𝟙 m ≅ l ≫ r) :
    IsInverseSquare ((A.actBy (MC.tensorObj a b)).mapUnitIso η)
      ((A.actBy a).mapUnitIso ((A.actBy b).mapUnitIso η))
      (A.assocIdNat a b l).symm (A.assocIdNat a b r).symm := by
  let U := A.assocApp a b m
  let e₁ := A.actHomIso (Iso.refl (𝟙 (MC.tensorObj a b))) η
  let e₂ := A.actHomIso (Iso.refl (𝟙 a)) (A.actHomIso (Iso.refl (𝟙 b)) η)
  have h₀ : LegsComm (λ_ U ≪≫ (ρ_ U).symm) (A.assocIdNat a b (𝟙 m))
      (A.actIdIso (MC.tensorObj a b) m).inv (A.mergeId₂ a b m).inv := by
    unfold LegsComm
    rw [A.assocIdNat_id]
    simp [U]
  have h₁ : LegsComm (A.assocIdNat a b (𝟙 m)) (A.assocIdNat a b (l ≫ r)) e₁.hom e₂.hom :=
    A.assocIdNat_legsComm a b η.hom
  have h₂ : LegsComm (sqVPaste (A.assocIdNat a b l) (A.assocIdNat a b r))
      (A.assocIdNat a b (l ≫ r))
      (A.mergeRight (MC.tensorObj a b) l r).hom (A.mergeRight₂ a b l r).hom :=
    A.assocIdNat_comp a b l r
  have h := SquareComm.of_legsComm (h₀.comp (h₁.comp (h₂.inv _ _)))
  rw [sqVPaste_symm] at h
  have eL : ((A.actBy (MC.tensorObj a b)).mapUnitIso η).hom =
      (A.actIdIso (MC.tensorObj a b) m).inv ≫ e₁.hom ≫
        (A.mergeRight (MC.tensorObj a b) l r).inv :=
    A.actBy_mapUnitIso_hom _ η
  have eR : ((A.actBy a).mapUnitIso ((A.actBy b).mapUnitIso η)).hom =
      (A.mergeId₂ a b m).inv ≫ e₂.hom ≫ (A.mergeRight₂ a b l r).inv := by
    let g₁ : A.actHom (𝟙 b) (𝟙 m) ≅ A.actHom (𝟙 b) (l ≫ r) := A.actHomIso (Iso.refl (𝟙 b)) η
    let D {y z : A.actObj b m ⟶ A.actObj b m} (t : y ⟶ z) :
        A.actHom (𝟙 a) y ⟶ A.actHom (𝟙 a) z :=
      A.act.map₂ (f := 𝟙 a ×ₘ y) (g := 𝟙 a ×ₘ z) (𝟙 (𝟙 a) ×ₘ t)
    have hD : ∀ {y z w : A.actObj b m ⟶ A.actObj b m} (t : y ⟶ z) (t' : z ⟶ w),
        D (t ≫ t') = D t ≫ D t' := fun t t' => by simp [D, ← PrelaxFunctor.map₂_comp]
    rw [actBy_mapUnitIso_hom, actBy_mapUnitIso_hom]
    change (A.act.mapId (a, A.actObj b m)).inv ≫
        D ((A.actIdIso b m).inv ≫ g₁.hom ≫ (A.mergeRight b l r).inv) ≫
          (A.mergeRight a (A.actHom (𝟙 b) l) (A.actHom (𝟙 b) r)).inv =
      ((A.act.mapId (a, A.actObj b m)).inv ≫ D (A.actIdIso b m).inv) ≫ D g₁.hom ≫
        (A.mergeRight₂ a b l r).inv
    rw [hD, hD]
    simp [mergeRight₂, D, actHomIso]
  unfold IsInverseSquare
  rw [eL, eR]
  exact h

/-- Changing the right leg of a square changes the left leg of its inverse square. -/
theorem _root_.CategoryTheory.Bicategory.IsInverseSquare.changeLeg {B : Type*} [Bicategory B]
    {a b p q : B} {u : a ⟶ p} {x' : p ⟶ q} {y₀ : a ⟶ b} {v v₂ : b ⟶ q} {y : b ⟶ a} {y' : q ⟶ p}
    {η : 𝟙 a ≅ y₀ ≫ y} {η' : 𝟙 p ≅ x' ≫ y'} {n : u ≫ x' ≅ y₀ ≫ v} {Z : v ≫ y' ≅ y ≫ u}
    (h : IsInverseSquare η η' n Z) (ι : v ≅ v₂) :
    IsInverseSquare η η' (n ≪≫ whiskerLeftIso y₀ ι) (whiskerRightIso ι.symm y' ≪≫ Z) := by
  unfold IsInverseSquare SquareComm at h ⊢
  rw [← h]
  simp [pasteNat]

/-- The action on three 1-morphisms under an identity is the image of the square. -/
theorem actBy_mapSquare_merge (a : C) {m₀ m₁ m₂ m₃ m₁' : M} {g₁ : m₀ ⟶ m₁} {g₂ : m₁ ⟶ m₂}
    {g₃ : m₂ ⟶ m₃} {g₁' : m₀ ⟶ m₁'} {g₂' : m₁' ⟶ m₃} (π : g₁ ≫ g₂ ≫ g₃ ≅ g₁' ≫ g₂') :
    A.actHom (𝟙 a) g₁ ◁ ((A.actBy a).mapComp g₂ g₃).inv ≫ ((A.actBy a).mapSquare π).hom =
      (A.actIso3 (whiskerLeftIso (𝟙 a) (λ_ (𝟙 a))) π).hom := by
  have hc : ((A.actBy a).mapComp g₂ g₃).inv = (A.mergeRight a g₂ g₃).hom :=
    congrArg Iso.hom (A.actBy_mapComp a g₂ g₃)
  let ζ : ((𝟙 a ≫ 𝟙 a) ×ₘ (g₂ ≫ g₃) : (a, m₁) ⟶ (a, m₃)) ⟶ (𝟙 a ×ₘ (g₂ ≫ g₃)) :=
    (λ_ (𝟙 a)).hom ×ₘ 𝟙 (g₂ ≫ g₃)
  have hw : A.actHom (𝟙 a) g₁ ◁ A.act.map₂ ζ ≫
      (A.act.mapComp (𝟙 a ×ₘ g₁) (𝟙 a ×ₘ (g₂ ≫ g₃))).inv =
      (A.act.mapComp (𝟙 a ×ₘ g₁) ((𝟙 a ≫ 𝟙 a) ×ₘ (g₂ ≫ g₃))).inv ≫
        A.act.map₂ ((𝟙 a ×ₘ g₁ : (a, m₀) ⟶ (a, m₁)) ◁ ζ) := by
    simp [A.act.map₂_whisker_left]
  rw [actBy_mapSquare, hc]
  simp only [mergeRight, actNat, actIso3, actComp, actHomIso, Iso.trans_hom, Iso.symm_hom,
    PrelaxFunctor.map₂Iso_hom, whiskerLeftIso_hom]
  erw [Bicategory.whiskerLeft_comp, Category.assoc]
  change _ ≫ A.actHom (𝟙 a) g₁ ◁ A.act.map₂ ζ ≫
    (A.act.mapComp (𝟙 a ×ₘ g₁) (𝟙 a ×ₘ (g₂ ≫ g₃))).inv ≫ _ = _
  erw [reassoc_of% hw, ← PrelaxFunctor.map₂_comp_assoc]
  have h : (idNat (𝟙 a)).hom = 𝟙 (𝟙 a ≫ 𝟙 a) := congrArg Iso.hom (idNat_id_eq_refl a)
  simp [ζ, h]
  rfl

/-- The free pseudofunctor on three composable 1-morphisms and two. -/
theorem free_mapComp₃_map₂ {c₀ c₁ c₂ c₃ c₁' : C} (f₁ : c₀ ⟶ c₁) (f₂ : c₁ ⟶ c₂) (f₃ : c₂ ⟶ c₃)
    (f₁' : c₀ ⟶ c₁') (f₂' : c₁' ⟶ c₃) (π : f₁ ≫ f₂ ≫ f₃ ≅ f₁' ≫ f₂') :
    ((A.freePseudofunctor x).mapComp₃ f₁ f₂ f₃).inv ≫ (A.freePseudofunctor x).map₂ π.hom ≫
        ((A.freePseudofunctor x).mapComp f₁' f₂').hom =
      (A.actIso3 π (whiskerLeftIso (𝟙 x) (λ_ (𝟙 x)))).hom := by
  have hc : ∀ {c c' c'' : C} (f : c ⟶ c') (g : c' ⟶ c''),
      ((A.freePseudofunctor x).mapComp f g).inv =
        (A.act.mapComp (f ×ₘ 𝟙 x) (g ×ₘ 𝟙 x)).inv ≫
          A.act.map₂ (f := (f ≫ g) ×ₘ (𝟙 x ≫ 𝟙 x)) (g := (f ≫ g) ×ₘ 𝟙 x)
            (𝟙 (f ≫ g) ×ₘ (λ_ (𝟙 x)).hom) := fun _ _ => rfl
  let u : (c₀, x) ⟶ (c₁, x) := f₁ ×ₘ 𝟙 x
  let ζ : ((f₂ ≫ f₃) ×ₘ (𝟙 x ≫ 𝟙 x) : (c₁, x) ⟶ (c₃, x)) ⟶ (f₂ ≫ f₃) ×ₘ 𝟙 x :=
    𝟙 (f₂ ≫ f₃) ×ₘ (λ_ (𝟙 x)).hom
  have hw : A.act.map u ◁ A.act.map₂ ζ ≫ (A.act.mapComp u ((f₂ ≫ f₃) ×ₘ 𝟙 x)).inv =
      (A.act.mapComp u ((f₂ ≫ f₃) ×ₘ (𝟙 x ≫ 𝟙 x))).inv ≫ A.act.map₂ (u ◁ ζ) := by
    simp [A.act.map₂_whisker_left]
  simp only [Pseudofunctor.mapComp₃, Iso.trans_inv, whiskerLeftIso_inv, hc,
    freePseudofunctor_mapComp, freePseudofunctor_map₂]
  change (A.act.map u ◁ ((A.act.mapComp (f₂ ×ₘ 𝟙 x) (f₃ ×ₘ 𝟙 x)).inv ≫ A.act.map₂ ζ) ≫
      (A.act.mapComp u ((f₂ ≫ f₃) ×ₘ 𝟙 x)).inv ≫
        A.act.map₂ (f := (f₁ ≫ f₂ ≫ f₃) ×ₘ (𝟙 x ≫ 𝟙 x)) (g := (f₁ ≫ f₂ ≫ f₃) ×ₘ 𝟙 x)
          (𝟙 (f₁ ≫ f₂ ≫ f₃) ×ₘ (λ_ (𝟙 x)).hom)) ≫
      A.act.map₂ (f := (f₁ ≫ f₂ ≫ f₃) ×ₘ 𝟙 x) (g := (f₁' ≫ f₂') ×ₘ 𝟙 x) (π.hom ×ₘ 𝟙 (𝟙 x)) ≫
      A.act.map₂ (f := (f₁' ≫ f₂') ×ₘ 𝟙 x) (g := (f₁' ≫ f₂') ×ₘ (𝟙 x ≫ 𝟙 x))
        (𝟙 (f₁' ≫ f₂') ×ₘ (λ_ (𝟙 x)).inv) ≫
      (A.act.mapComp (f₁' ×ₘ 𝟙 x) (f₂' ×ₘ 𝟙 x)).hom =
    A.act.map u ◁ (A.act.mapComp (f₂ ×ₘ 𝟙 x) (f₃ ×ₘ 𝟙 x)).inv ≫
      (A.act.mapComp u ((f₂ ≫ f₃) ×ₘ (𝟙 x ≫ 𝟙 x))).inv ≫
      A.act.map₂ (f := (f₁ ≫ f₂ ≫ f₃) ×ₘ (𝟙 x ≫ 𝟙 x ≫ 𝟙 x))
        (g := (f₁' ≫ f₂') ×ₘ (𝟙 x ≫ 𝟙 x)) (π.hom ×ₘ 𝟙 x ◁ (λ_ (𝟙 x)).hom) ≫
      (A.act.mapComp (f₁' ×ₘ 𝟙 x) (f₂' ×ₘ 𝟙 x)).hom
  rw [Bicategory.whiskerLeft_comp]
  simp only [Category.assoc]
  erw [reassoc_of% hw, ← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc,
    ← PrelaxFunctor.map₂_comp_assoc]
  simp [u, ζ, unitors_equal]

/-- The associativity equation. -/
theorem freeAssocAxiom : (A.freeData x).AssocAxiom (A.freeω x) := by
  intro a b c d
  let F := A.freePseudofunctor x
  let bc := MC.tensorObj b c
  let cd := MC.tensorObj c d
  let ab := MC.tensorObj a b
  let T := A.actBy a
  let αcd := A.assocApp c d x
  let χcd := A.assoc.inv.app ((c, d), x)
  let ι₀ := A.actHomIso (Iso.refl (MC.assocApp a b c)) (A.actIdIso d x)
  let n₀ := A.assocNat (MC.assocApp a b c) (𝟙 d) (𝟙 x) ≪≫ whiskerLeftIso _ ι₀
  let N := (A.assocIdNat a b αcd).symm
  let N₄ := A.assocNat (𝟙 a) (MC.assocApp b c d) (𝟙 x)
  let P := T.mapSquare (A.pentagonator b c d x)
  let e := T.mapComp (A.assocApp b cd x) (A.actHom (𝟙 b) αcd)
  let f := T.mapComp (A.actHom (𝟙 b) χcd) (A.assoc.inv.app ((b, cd), x))
  let σ := (A.actIso3 (MC.pentagonator.app a b c d) (whiskerLeftIso (𝟙 x) (λ_ (𝟙 x)))).hom
  let τ := (A.pentagonator a b c (A.actObj d x)).hom
  have hl : LegsComm
      (sqVPaste n₀ (sqVPaste (A.pentagonator a bc d x) (conjSquare (pasteNat N₄ P) (Iso.refl _)
        (whiskerLeftIso _ e ≪≫ (α_ _ _ _).symm))))
      (sqVPaste (A.pentagonator ab c d x) (pasteNat (A.pentagonator a b cd x) N)) σ τ := by
    refine core_associahedron_legsComm _ _ N _ N₄ P e n₀ σ τ ?_
    have hN : N.hom = (A.assocNat (𝟙 a) (𝟙 b) αcd).inv ≫
        (A.actHomIso (MC.tensorIdIso a b) (Iso.refl αcd)).hom ▷
          A.assocApp a b (A.actObj c (A.actObj d x)) := by
      simp [N, assocIdNat, actHomIso]
    have hP : A.actHom (𝟙 a) (A.actHom (MC.assocApp b c d) (𝟙 x)) ◁ e.inv ≫ P.hom =
        (A.actIso3 (whiskerLeftIso (𝟙 a) (λ_ (𝟙 a))) (A.pentagonator b c d x)).hom :=
      A.actBy_mapSquare_merge a (A.pentagonator b c d x)
    have h := A.associahedron a b c d x
    rw [hN]
    erw [hP]
    exact h
  have h₀ : IsInverseSquare (A.assocUnit (MC.tensorObj (MC.tensorObj a b) c) d x)
      (A.assocUnit (MC.tensorObj a bc) d x) n₀
      (whiskerRightIso ι₀.symm _ ≪≫
        A.assoc.inv.naturality ((MC.assocApp a b c ×ₘ 𝟙 d) ×ₘ 𝟙 x)) :=
    IsInverseSquare.changeLeg (A.isInverseSquare_assocNat _ _ _) ι₀
  have h₂ := IsInverseSquare.paste (A.freeωSquare_spec x a b cd)
    (A.isInverseSquare_assocIdNat a b (A.assocUnit c d x))
  have h₄ := (IsInverseSquare.paste (A.isInverseSquare_assocNat (𝟙 a) (MC.assocApp b c d) (𝟙 x))
    ((A.freeωSquare_spec x b c d).map T)).conj (Iso.refl _)
      (whiskerLeftIso _ e ≪≫ (α_ _ _ _).symm) (Iso.refl _)
      (whiskerRightIso f _ ≪≫ α_ _ _ _) (ξ := A.targetUnit x a bc d)
      (ξ' := pasteUnit (A.targetUnit x a b cd) (T.mapUnitIso ((A.actBy b).mapUnitIso
        (A.assocUnit c d x))))
      (by simp; rfl) (pasteUnit_map_pasteUnit T _ _ _)
  have hback := IsInverseSquare.legs (A.isEquivalence_assocApp _ d x)
    (h₀.vPaste ((A.freeωSquare_spec x a bc d).vPaste h₄))
    ((A.freeωSquare_spec x ab c d).vPaste h₂) hl
  have h := core_freeAssocAxiom _ _ _ _ ι₀ _ _ _ f σ τ hback
  have hι : (A.actHomIso (Iso.refl (MC.assocApp a b c)) (F.mapId d)).hom = ι₀.hom :=
    congrArg (fun t => (A.actHomIso (Iso.refl (MC.assocApp a b c)) t).hom)
      (Iso.ext (A.freePseudofunctor_mapId x d) : F.mapId d = A.actIdIso d x)
  have hE : (T.mapSquare (A.freeωSquare x b c d)).inv ≫
      A.actHom (𝟙 a) (A.assocApp b c (A.actObj d x)) ◁ f.hom =
      (A.actIso3 (whiskerLeftIso (𝟙 a) (λ_ (𝟙 a))) (A.freeωSquare x b c d)).inv := by
    have h := A.actBy_mapSquare_merge a (A.freeωSquare x b c d)
    exact congrArg Iso.inv (Iso.ext h : whiskerLeftIso (A.actHom (𝟙 a) (A.assocApp b c (A.actObj d x)))
      f.symm ≪≫ T.mapSquare (A.freeωSquare x b c d) =
        A.actIso3 (whiskerLeftIso (𝟙 a) (λ_ (𝟙 a))) (A.freeωSquare x b c d))
  have hσ := A.free_mapComp₃_map₂ x (MC.tensorHom (MC.assocApp a b c) (𝟙 d))
    (MC.assocApp a bc d) (MC.tensorHom (𝟙 a) (MC.assocApp b c d))
    (MC.assocApp ab c d) (MC.assocApp a b cd) (MC.pentagonator.app a b c d)
  have hN : (A.assocIdNat a b χcd).hom = (A.actHomIso (MC.tensorIdIso a b).symm
      (Iso.refl χcd)).hom ▷ A.assocApp a b _ ≫ (A.assocNat (𝟙 a) (𝟙 b) χcd).hom := rfl
  erw [hE] at h
  simp only [actIso3, Iso.trans_inv, Category.assoc] at h
  rw [← hι] at h
  simp only [σ, τ, ← hσ] at h
  exact h

end HigherFusion.ModuleTwoCategory
