/-
The unit equation of a free module 2-functor.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.RegularEnd.FreeFunctor.Assoc

/-!
# The unit equation of a free module 2-functor

The unit prism of an action at `(a, I, c, x)` says that the pasting of a pentagonator with a left
triangle differs by 2-cells between legs from a square of the associativity; so do the inverse
squares, which is the equation.

* `HigherFusion.ModuleTwoCategory.freeUnitAxiom`: the equation.
-/

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace CategoryTheory.Bicategory.IsInverseSquare

variable {B : Type u} [Bicategory.{w, v} B]

/-- A square followed by a triangle, and the inverse square preceded by the inverse triangle. -/
theorem trianglePaste {a b c p q : B} {u : a ⟶ p} {r : p ⟶ q} {g₁ : a ⟶ b} {i : b ⟶ q}
    {g₂ : b ⟶ c} {vB : c ⟶ q} {g₁' : b ⟶ a} {r' : q ⟶ p} {g₂' : c ⟶ b}
    {η : 𝟙 a ≅ g₁ ≫ g₁'} {η' : 𝟙 p ≅ r ≫ r'} {ζ : 𝟙 b ≅ g₂ ≫ g₂'}
    {N : u ≫ r ≅ g₁ ≫ i} {Z : i ≫ r' ≅ g₁' ≫ u} {t : i ≅ g₂ ≫ vB} {t' : vB ≅ g₂' ≫ i}
    (h : IsInverseSquare η η' N Z)
    (h' : IsInverseSquare ζ (λ_ (𝟙 q)).symm (ρ_ i ≪≫ t) (ρ_ vB ≪≫ t')) :
    IsInverseSquare (pasteUnit η ζ) η' (N ≪≫ whiskerLeftIso g₁ t ≪≫ (α_ g₁ g₂ vB).symm)
      (whiskerRightIso t' r' ≪≫ α_ g₂' i r' ≪≫ whiskerLeftIso g₂' Z ≪≫ (α_ g₂' g₁' u).symm) := by
  have h₁ := (h.paste h').conj (Iso.refl _) (ρ_ r) (Iso.refl _) (λ_ r')
    (ξ := pasteUnit η ζ) (ξ' := η') (by simp)
    (by
      simp only [pasteUnit, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
      bicategory)
  have e₁ : conjSquare (pasteNat N (ρ_ i ≪≫ t)) (Iso.refl _) (ρ_ r) =
      N ≪≫ whiskerLeftIso g₁ t ≪≫ (α_ g₁ g₂ vB).symm := by
    ext
    simp only [conjSquare, pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Iso.refl_hom]
    bicategory
  have e₂ : conjSquare (pasteNat (ρ_ vB ≪≫ t') Z) (Iso.refl _) (λ_ r') =
      whiskerRightIso t' r' ≪≫ α_ g₂' i r' ≪≫ whiskerLeftIso g₂' Z ≪≫ (α_ g₂' g₁' u).symm := by
    ext
    simp only [conjSquare, pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Iso.refl_hom]
    bicategory
  rw [e₁, e₂] at h₁
  exact h₁

/-- Pseudofunctors carry triangles and their inverses to such. -/
theorem mapTriangle {D : Type u₁} [Bicategory.{w₁, v₁} D] (T : D ⥤ᵖ B) {b c q : D} {i : b ⟶ q}
    {g₂ : b ⟶ c} {vB : c ⟶ q} {g₂' : c ⟶ b} {ζ : 𝟙 b ≅ g₂ ≫ g₂'} {t : i ≅ g₂ ≫ vB}
    {t' : vB ≅ g₂' ≫ i}
    (h : IsInverseSquare ζ (λ_ (𝟙 q)).symm (ρ_ i ≪≫ t) (ρ_ vB ≪≫ t')) :
    IsInverseSquare (T.mapUnitIso ζ) (λ_ (𝟙 (T.obj q))).symm
      (ρ_ (T.map i) ≪≫ T.map₂Iso t ≪≫ T.mapComp g₂ vB)
      (ρ_ (T.map vB) ≪≫ T.map₂Iso t' ≪≫ T.mapComp g₂' i) := by
  have hunit : (T.mapUnitIso (λ_ (𝟙 q)).symm).hom ≫ (T.mapId q).hom ▷ T.map (𝟙 q) ≫
      𝟙 (T.obj q) ◁ (T.mapId q).hom = (λ_ (𝟙 (T.obj q))).inv := by
    rw [← cancel_mono (λ_ (𝟙 (T.obj q))).hom, Iso.inv_hom_id]
    have e : T.map₂ (λ_ (𝟙 q)).inv ≫ (T.mapComp (𝟙 q) (𝟙 q)).hom ≫
        (T.mapId q).hom ▷ T.map (𝟙 q) = (λ_ (T.map (𝟙 q))).inv := by
      rw [← cancel_mono (λ_ (T.map (𝟙 q))).hom, Iso.inv_hom_id, Category.assoc, Category.assoc,
        ← T.map₂_left_unitor, ← T.map₂_comp, Iso.inv_hom_id, T.map₂_id]
    simp only [Pseudofunctor.mapUnitIso, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
      Category.assoc]
    rw [reassoc_of% e]
    simp
  have key : ∀ {b c : D} {i : b ⟶ q} {g : b ⟶ c} {v : c ⟶ q} (t : i ≅ g ≫ v),
      conjSquare (T.mapSquare (ρ_ i ≪≫ t)) (Iso.refl (T.map g)) (T.mapId q) =
        ρ_ (T.map i) ≪≫ T.map₂Iso t ≪≫ T.mapComp g v := by
    intro b c i g v t
    ext
    simp only [conjSquare, Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom,
      PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp, T.map₂_right_unitor,
      whiskerLeftIso_hom, whiskerRightIso_hom, Iso.refl_hom, Category.assoc]
    simp
  have h₁ := (h.map T).conj (Iso.refl _) (T.mapId q) (Iso.refl _) (T.mapId q)
    (ξ := T.mapUnitIso ζ) (ξ' := (λ_ (𝟙 (T.obj q))).symm) (by simp) hunit
  rw [key t, key t'] at h₁
  exact h₁

end CategoryTheory.Bicategory.IsInverseSquare

namespace HigherFusion

variable {B : Type u} [Bicategory.{w, v} B]

/-- A unit prism as a commuting pair of 2-cells between the legs of two squares. -/
theorem core_unitPrism_legsComm {o₁ o₂ o₃ o₅ q p₁ p₂ : B} {uA : o₁ ⟶ o₂} {uB : o₂ ⟶ o₃}
    {u₀ : o₁ ⟶ o₃} {l : o₁ ⟶ p₁} {g₁ : o₂ ⟶ o₅} {g₂ : o₅ ⟶ p₂} {i : o₅ ⟶ q} {vA : p₁ ⟶ p₂}
    {vB : p₂ ⟶ q} {v₀ : p₁ ⟶ q} {k : o₃ ⟶ q}
    (π : uA ≫ g₁ ≫ g₂ ≅ l ≫ vA) (N : uB ≫ k ≅ g₁ ≫ i) (t : i ≅ g₂ ≫ vB)
    (n₀ : u₀ ≫ k ≅ l ≫ v₀) (σ : uA ≫ uB ⟶ u₀) (τ : vA ≫ vB ⟶ v₀)
    (h : (uA ≫ g₁) ◁ t.hom ⊗≫ π.hom ▷ vB ⊗≫ l ◁ τ =
      𝟙 _ ⊗≫ uA ◁ N.inv ⊗≫ σ ▷ k ⊗≫ n₀.hom ⊗≫ 𝟙 _) :
    LegsComm (sqVPaste π (N ≪≫ whiskerLeftIso g₁ t ≪≫ (α_ g₁ g₂ vB).symm)) n₀ σ τ := by
  simp only [LegsComm, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom]
  symm
  calc
    _ = 𝟙 _ ⊗≫ uA ◁ N.hom ⊗≫ ((uA ≫ g₁) ◁ t.hom ⊗≫ π.hom ▷ vB ⊗≫ l ◁ τ) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ uA ◁ (N.hom ≫ N.inv) ⊗≫ σ ▷ k ⊗≫ n₀.hom ⊗≫ 𝟙 _ := by
      rw [h]; bicategory
    _ = _ := by
      rw [Iso.hom_inv_id]; bicategory

/-- The unit equation of the free module 2-functor from the legs of the inverse squares. -/
theorem core_freeUnitAxiom {o₁ o₂ o₃ o₅ q p₁ p₂ : B} {uA : o₁ ⟶ o₂} {uB : o₂ ⟶ o₃}
    {u₀ : o₁ ⟶ o₃} {vA : p₁ ⟶ p₂} {vB : p₂ ⟶ q} {v₀ v₀' : p₁ ⟶ q} {y : p₁ ⟶ o₁}
    {g₂' : p₂ ⟶ o₅} {g₁' : o₅ ⟶ o₂} {i : o₅ ⟶ q} {k' : q ⟶ o₃}
    (Z : vA ≫ g₂' ≫ g₁' ≅ y ≫ uA) (Zχ : i ≫ k' ≅ g₁' ≫ uB) (t' : vB ≅ g₂' ≫ i)
    (Zχ₀ : v₀' ≫ k' ≅ y ≫ u₀) (ι₀ : v₀' ≅ v₀) (σ : uA ≫ uB ⟶ u₀) (τ : vA ≫ vB ⟶ v₀)
    (h : LegsComm
      (sqVPaste Z (whiskerRightIso t' k' ≪≫ α_ g₂' i k' ≪≫ whiskerLeftIso g₂' Zχ ≪≫
        (α_ g₂' g₁' uB).symm))
      (whiskerRightIso ι₀.symm k' ≪≫ Zχ₀) τ σ) :
    Z.inv ▷ uB ⊗≫ (vA ≫ g₂') ◁ Zχ.inv ⊗≫ vA ◁ t'.inv ▷ k' ⊗≫ τ ▷ k' =
      𝟙 _ ⊗≫ y ◁ σ ⊗≫ (Zχ₀.inv ≫ ι₀.hom ▷ k') := by
  let L := sqVPaste Z (whiskerRightIso t' k' ≪≫ α_ g₂' i k' ≪≫ whiskerLeftIso g₂' Zχ ≪≫
    (α_ g₂' g₁' uB).symm)
  let R := whiskerRightIso ι₀.symm k' ≪≫ Zχ₀
  have e : L.inv ≫ τ ▷ k' = y ◁ σ ≫ R.inv := by
    rw [← cancel_mono R.hom, Category.assoc]
    unfold LegsComm at h
    rw [h]
    simp [L, R]
  calc
    _ = 𝟙 _ ⊗≫ (L.inv ≫ τ ▷ k') := by
      simp only [L, sqVPaste, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv,
        whiskerLeftIso_inv]
      bicategory
    _ = _ := by
      rw [e]
      simp only [R, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv]
      bicategory

namespace ModuleTwoCategory

open ActionData ModuleTwoFunctorData

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M) (x : M)

/-- The action of an object on a triangle, against the action on its two edges. -/
theorem actBy_triangle_inv (a : C) {m n o : M} {i : m ⟶ o} {g : m ⟶ n} {v : n ⟶ o}
    (t : i ≅ g ≫ v) :
    ((A.actBy a).map₂Iso t ≪≫ (A.actBy a).mapComp g v).inv =
      (A.actComp (𝟙 a) (𝟙 a) g v ≪≫ A.actHomIso (λ_ (𝟙 a)) t.symm).hom := by
  have hc : ((A.actBy a).mapComp g v).inv = (A.mergeRight a g v).hom :=
    congrArg Iso.hom (A.actBy_mapComp a g v)
  rw [Iso.trans_inv, hc]
  change (A.mergeRight a g v).hom ≫
    A.act.map₂ (f := 𝟙 a ×ₘ (g ≫ v)) (g := 𝟙 a ×ₘ i) (𝟙 (𝟙 a) ×ₘ t.inv) = _
  simp [mergeRight, actHomIso]
  rw [← PrelaxFunctor.map₂_comp]
  simp

/-- The free pseudofunctor on two composable 1-morphisms. -/
theorem free_mapComp_inv_map₂ {c₀ c₁ c₂ : C} (f₁ : c₀ ⟶ c₁) (f₂ : c₁ ⟶ c₂) {g : c₀ ⟶ c₂}
    (π : f₁ ≫ f₂ ≅ g) :
    ((A.freePseudofunctor x).mapComp f₁ f₂).inv ≫ (A.freePseudofunctor x).map₂ π.hom =
      (A.actComp f₁ f₂ (𝟙 x) (𝟙 x) ≪≫ A.actHomIso π (λ_ (𝟙 x))).hom := by
  change ((A.act.mapComp (f₁ ×ₘ 𝟙 x) (f₂ ×ₘ 𝟙 x)).inv ≫
      A.act.map₂ (f := (f₁ ≫ f₂) ×ₘ (𝟙 x ≫ 𝟙 x)) (g := (f₁ ≫ f₂) ×ₘ 𝟙 x)
        (𝟙 (f₁ ≫ f₂) ×ₘ (λ_ (𝟙 x)).hom)) ≫
      A.act.map₂ (f := (f₁ ≫ f₂) ×ₘ 𝟙 x) (g := g ×ₘ 𝟙 x) (π.hom ×ₘ 𝟙 (𝟙 x)) = _
  simp [actComp, actHomIso]
  rw [← PrelaxFunctor.map₂_comp]
  simp

/-- The unit equation. -/
theorem freeUnitAxiom : (A.freeData x).UnitAxiom (A.freeω x) (A.freeγ x) := by
  intro a c
  let I := MC.tensorUnit.unit
  let T := A.actBy a
  let ι₀ := A.actHomIso (Iso.refl (MC.tensorUnit.rApp a)) (A.actIdIso c x)
  let n₀ := A.assocNat (MC.tensorUnit.rApp a) (𝟙 c) (𝟙 x) ≪≫ whiskerLeftIso _ ι₀
  let t := T.map₂Iso (A.lambda c x) ≪≫ T.mapComp (A.assocApp I c x) (A.unitApp (A.actObj c x))
  let t' := T.map₂Iso (A.freeγ x c) ≪≫ T.mapComp (A.assoc.inv.app ((I, c), x))
    (A.actHom (MC.tensorUnit.lApp c) (𝟙 x))
  let σ := (A.actComp (MC.assocApp a I c) (MC.tensorHom (𝟙 a) (MC.tensorUnit.lApp c)) (𝟙 x) (𝟙 x) ≪≫
    A.actHomIso (MC.twoUnitors.middleApp a c) (λ_ (𝟙 x))).hom
  let τ := (A.mu a (A.actObj c x)).inv
  have ht : t.hom = (A.actComp (𝟙 a) (𝟙 a) (A.assocApp I c x) (A.unitApp (A.actObj c x)) ≪≫
      A.actHomIso (λ_ (𝟙 a)) (A.lambda c x).symm).inv :=
    congrArg Iso.inv (Iso.ext (A.actBy_triangle_inv a (A.lambda c x)) : t.symm = _)
  have hl : LegsComm
      (sqVPaste (A.pentagonator a I c x) (A.assocNat (𝟙 a) (MC.tensorUnit.lApp c) (𝟙 x) ≪≫
        whiskerLeftIso _ t ≪≫ (α_ _ _ _).symm)) n₀ σ τ := by
    refine core_unitPrism_legsComm _ _ t n₀ σ τ ?_
    rw [ht]
    refine (A.unitPrism₂ a c x).trans ?_
    simp only [n₀, ι₀, σ, Iso.trans_hom, whiskerLeftIso_hom]
    bicategory
  have h₀ : IsInverseSquare (A.assocUnit (MC.tensorObj a I) c x) (A.assocUnit a c x) n₀
      (whiskerRightIso ι₀.symm _ ≪≫
        A.assoc.inv.naturality ((MC.tensorUnit.rApp a ×ₘ 𝟙 c) ×ₘ 𝟙 x)) :=
    IsInverseSquare.changeLeg (A.isInverseSquare_assocNat _ _ _) ι₀
  have hγ : IsInverseSquare (A.assocUnit I c x) (λ_ (𝟙 (A.actObj c x))).symm
      (ρ_ _ ≪≫ A.lambda c x) (ρ_ (A.unitApp (A.actObj c x)) ≪≫ A.freeγ x c) := by
    have e : ρ_ (A.unitApp (A.actObj c x)) ≪≫ A.freeγ x c = A.freeγSquare x c := by
      ext
      exact Iso.hom_inv_id_assoc _ _
    exact Eq.mpr (congrArg (IsInverseSquare _ _ _) e) (A.freeγSquare_spec x c)
  have h₄ := IsInverseSquare.trianglePaste
    (A.isInverseSquare_assocNat (𝟙 a) (MC.tensorUnit.lApp c) (𝟙 x)) (hγ.mapTriangle T)
  have hback := IsInverseSquare.legs (A.isEquivalence_assocApp _ c x)
    ((A.freeωSquare_spec x a I c).vPaste h₄) h₀ hl
  have h := core_freeUnitAxiom _ _ t' _ ι₀ σ τ hback
  rw [show t'.inv = _ from A.actBy_triangle_inv a (A.freeγ x c)] at h
  have hσ := A.free_mapComp_inv_map₂ x (MC.assocApp a I c)
    (MC.tensorHom (𝟙 a) (MC.tensorUnit.lApp c)) (MC.twoUnitors.middleApp a c)
  have hι : (A.actHomIso (Iso.refl (MC.tensorUnit.rApp a))
      ((A.freePseudofunctor x).mapId c)).hom = ι₀.hom :=
    congrArg (fun t => (A.actHomIso (Iso.refl (MC.tensorUnit.rApp a)) t).hom)
      (Iso.ext (A.freePseudofunctor_mapId x c) :
        (A.freePseudofunctor x).mapId c = A.actIdIso c x)
  rw [← hι] at h
  simp only [σ, τ, ← hσ] at h
  exact h

end ModuleTwoCategory

end HigherFusion
