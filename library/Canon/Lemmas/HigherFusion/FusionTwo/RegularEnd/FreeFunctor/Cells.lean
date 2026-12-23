/-
The cells of a free module 2-functor and their modification laws.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Module.ActionSquares
import Canon.Lemmas.HigherFusion.FusionTwo.RegularEnd.FreeFunctor.Basic

/-!
# The cells of a free module 2-functor

The cells `ω` and `γ` of `c ↦ c ▷ x` are the pentagonator and the left triangle of the module
with the associativity 1-morphisms inverted.

* `HigherFusion.ModuleTwoCategory.freeω`, `HigherFusion.ModuleTwoCategory.freeγ`: the cells.
* `HigherFusion.ModuleTwoCategory.freeω_naturality`,
  `HigherFusion.ModuleTwoCategory.freeγ_naturality`: they are modifications.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.ModuleTwoCategory

open ActionData

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M) (x : M)

/-- The action by an object, as a pseudofunctor. -/
abbrev actBy (a : C) : M ⥤ᵖ M := (Prod.sectR a M).toPseudofunctor.comp A.act

/-- The unit of the associativity equivalence at a triple. -/
abbrev assocUnit (a b : C) (m : M) :
    𝟙 (A.actObj (MC.tensorObj a b) m) ≅ A.assocApp a b m ≫ A.assoc.inv.app ((a, b), m) :=
  Reduction.modAppIso A.assoc.unit ((a, b), m)

/-- The associativity 1-morphisms are equivalences. -/
theorem isEquivalence_assocApp (a b : C) (m : M) :
    Bicategory.IsEquivalence (A.assocApp a b m) :=
  ⟨_, ⟨A.assocUnit a b m⟩, ⟨Reduction.modAppIso A.assoc.counit ((a, b), m)⟩⟩

/-- Composites under the action by an object. -/
theorem actBy_mapComp (a : C) {m m' m'' : M} (y : m ⟶ m') (z : m' ⟶ m'') :
    ((A.actBy a).mapComp y z).symm = A.mergeRight a y z := by
  ext
  change (A.act.mapComp (𝟙 a ×ₘ y) (𝟙 a ×ₘ z)).inv ≫
      A.act.map₂ ((ρ_ (𝟙 a)).hom ×ₘ 𝟙 (y ≫ z)) = _
  simp [mergeRight, actComp, actHomIso, unitors_equal]

/-- The 2-morphisms under the action by an object. -/
theorem actBy_map₂ (a : C) {m m' : M} {y z : m ⟶ m'} (e : y ⟶ z) :
    (A.actBy a).map₂ e = A.act.map₂ (f := 𝟙 a ×ₘ y) (g := 𝟙 a ×ₘ z) (𝟙 (𝟙 a) ×ₘ e) := rfl

/-- Acting by an object on a square. -/
theorem actBy_mapSquare (a : C) {m m' n n' : M} {q : m ⟶ m'} {q' : n ⟶ n'} {g : m ⟶ n}
    {g' : m' ⟶ n'} (τ : q ≫ g' ≅ g ≫ q') :
    (A.actBy a).mapSquare τ = A.actNat (idNat (𝟙 a)) τ := by
  ext
  have h₁ := congrArg Iso.hom (A.actBy_mapComp a q g')
  have h₂ := congrArg Iso.inv (A.actBy_mapComp a g q')
  change ((A.actBy a).mapComp q g').inv ≫ (A.actBy a).map₂ τ.hom ≫
    ((A.actBy a).mapComp g q').hom = _
  simp only [Iso.symm_hom, Iso.symm_inv] at h₁ h₂
  rw [h₁, h₂, actBy_map₂]
  change (A.mergeRight a q g').hom ≫ A.act.map₂ (f := 𝟙 a ×ₘ (q ≫ g')) (g := 𝟙 a ×ₘ (g ≫ q'))
      (𝟙 (𝟙 a) ×ₘ τ.hom) ≫ (A.mergeRight a g q').inv = _
  simp [actNat, mergeRight, actComp, actHomIso, idNat, unitors_equal]
  rw [← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc]
  simp

/-- The square of the associativity at a triple of 1-morphisms and its inverse are inverse. -/
theorem isInverseSquare_assocNat {a b a' b' : C} {m m' : M} (f : a ⟶ a') (g : b ⟶ b')
    (y : m ⟶ m') :
    SquareComm (idNat (A.actHom (MC.tensorHom f g) y))
      (pasteNat (A.assocNat f g y) (A.assoc.inv.naturality ((f ×ₘ g) ×ₘ y)))
      (A.assocUnit a b m).hom (A.assocUnit a' b' m').hom := by
  have h : SquareComm _ _ (A.assocUnit a b m).hom (A.assocUnit a' b' m').hom :=
    A.assoc.unit.hom.as.naturality ((f ×ₘ g) ×ₘ y)
  rw [naturality_id_eq_idNat', naturality_comp_eq_pasteNat] at h
  exact h

/-- The unit of the two associativities `a ▷ α` after `α` on the target of the pentagonator. -/
abbrev targetUnit (a b c : C) :=
  pasteUnit (A.assocUnit a (MC.tensorObj b c) x) ((A.actBy a).mapUnitIso (A.assocUnit b c x))

/-- The pentagonator with the associativity 1-morphisms inverted. -/
def freeωSquare (a b c : C) :=
  (IsInverseSquare.exists_of_isEquivalence (A.isEquivalence_assocApp (MC.tensorObj a b) c x)
    (A.assocUnit (MC.tensorObj a b) c x) (A.targetUnit x a b c)
    (A.pentagonator a b c x)).choose

/-- Its defining property. -/
theorem freeωSquare_spec (a b c : C) :
    IsInverseSquare (A.assocUnit (MC.tensorObj a b) c x) (A.targetUnit x a b c)
      (A.pentagonator a b c x) (A.freeωSquare x a b c) :=
  (IsInverseSquare.exists_of_isEquivalence (A.isEquivalence_assocApp (MC.tensorObj a b) c x)
    (A.assocUnit (MC.tensorObj a b) c x) (A.targetUnit x a b c)
    (A.pentagonator a b c x)).choose_spec

/-- The cell `ω` of the free module 2-functor. -/
def freeω (a b c : C) : (A.freeData x).AssocCell a b c := (A.freeωSquare x a b c).symm

/-- The left triangle with the associativity 1-morphism inverted. -/
def freeγSquare (c : C) :=
  (IsInverseSquare.exists_of_isEquivalence (A.isEquivalence_assocApp MC.tensorUnit.unit c x)
    (A.assocUnit MC.tensorUnit.unit c x) (λ_ (𝟙 (A.actObj c x))).symm
    (ρ_ _ ≪≫ A.lambda c x)).choose

/-- Its defining property. -/
theorem freeγSquare_spec (c : C) :
    IsInverseSquare (A.assocUnit MC.tensorUnit.unit c x) (λ_ (𝟙 (A.actObj c x))).symm
      (ρ_ _ ≪≫ A.lambda c x) (A.freeγSquare x c) :=
  (IsInverseSquare.exists_of_isEquivalence (A.isEquivalence_assocApp MC.tensorUnit.unit c x)
    (A.assocUnit MC.tensorUnit.unit c x) (λ_ (𝟙 (A.actObj c x))).symm
    (ρ_ _ ≪≫ A.lambda c x)).choose_spec

/-- The cell `γ` of the free module 2-functor. -/
def freeγ (c : C) : (A.freeData x).UnitCell c :=
  (ρ_ (A.unitApp (A.actObj c x))).symm ≪≫ A.freeγSquare x c

/-- The unit acted on by an object. -/
theorem actBy_mapUnitIso_hom (a : C) {m n : M} {l : m ⟶ n} {r : n ⟶ m} (η : 𝟙 m ≅ l ≫ r) :
    ((A.actBy a).mapUnitIso η).hom = (A.act.mapId (a, m)).inv ≫
      A.act.map₂ (f := 𝟙 a ×ₘ 𝟙 m) (g := 𝟙 a ×ₘ (l ≫ r)) (𝟙 (𝟙 a) ×ₘ η.hom) ≫
        (A.mergeRight a l r).inv := by
  have hc : ((A.actBy a).mapComp l r).hom = (A.mergeRight a l r).inv :=
    congrArg Iso.inv (A.actBy_mapComp a l r)
  have hi : ((A.actBy a).mapId m).inv = (A.act.mapId (a, m)).inv := by
    change (A.act.mapId (a, m)).inv ≫ A.act.map₂ (𝟙 (𝟙 a ×ₘ 𝟙 m)) = _
    erw [A.act.map₂_id]
    exact Category.comp_id _
  simp only [Pseudofunctor.mapUnitIso, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom]
  rw [hc, hi, actBy_map₂]
  rfl

/-- The unit of an action by an identity commutes with the squares at `(f, ·)`. -/
theorem actNat_unit_squareComm {a a' : C} {m m' n n' : M} (f : a ⟶ a') {q : m ⟶ m'}
    {q' : n ⟶ n'} {l : m ⟶ n} {r : n ⟶ m} {l' : m' ⟶ n'} {r' : n' ⟶ m'}
    {N : q ≫ l' ≅ l ≫ q'} {Nr : q' ≫ r' ≅ r ≫ q} (η : 𝟙 m ≅ l ≫ r) (η' : 𝟙 m' ≅ l' ≫ r')
    (h : SquareComm (idNat q) (pasteNat N Nr) η.hom η'.hom) :
    SquareComm (idNat (A.actHom f q))
      (pasteNat (A.actNat (idNat f) N) (A.actNat (idNat f) Nr))
      ((A.actBy a).mapUnitIso η).hom ((A.actBy a').mapUnitIso η').hom := by
  have h₀ := (SquareComm.inv _ _ (SquareComm.mapId_hom A.act
    ((f ×ₘ q) : (a, m) ⟶ (a', m')))).comp ((A.actNat_squareComm₂ (idNat f) h).comp
      (SquareComm.inv _ _ (A.mergeRight_squareComm f N Nr)))
  rw [actBy_mapUnitIso_hom, actBy_mapUnitIso_hom]
  exact h₀

/-- A square under the free pseudofunctor. -/
theorem free_mapSquare {c c' d d' : C} {p : c ⟶ c'} {p' : d ⟶ d'} {g : c ⟶ d} {g' : c' ⟶ d'}
    (σ : p ≫ g' ≅ g ≫ p') :
    (A.freePseudofunctor x).mapSquare σ = A.actNat σ (idNat (𝟙 x)) := by
  have h : (idNat (𝟙 x)).hom = 𝟙 (𝟙 x ≫ 𝟙 x) := congrArg Iso.hom (idNat_id_eq_refl x)
  have hinv : ((A.freePseudofunctor x).mapComp p g').inv =
      (A.act.mapComp (p ×ₘ 𝟙 x) (g' ×ₘ 𝟙 x)).inv ≫
        A.act.map₂ (f := (p ≫ g') ×ₘ (𝟙 x ≫ 𝟙 x)) (g := (p ≫ g') ×ₘ 𝟙 x)
          (𝟙 (p ≫ g') ×ₘ (λ_ (𝟙 x)).hom) := rfl
  ext
  change ((A.freePseudofunctor x).mapComp p g').inv ≫ (A.freePseudofunctor x).map₂ σ.hom ≫
    ((A.freePseudofunctor x).mapComp g p').hom = _
  rw [hinv, freePseudofunctor_mapComp, freePseudofunctor_map₂]
  change ((A.act.mapComp (p ×ₘ 𝟙 x) (g' ×ₘ 𝟙 x)).inv ≫
        A.act.map₂ (f := (p ≫ g') ×ₘ (𝟙 x ≫ 𝟙 x)) (g := (p ≫ g') ×ₘ 𝟙 x)
          (𝟙 (p ≫ g') ×ₘ (λ_ (𝟙 x)).hom)) ≫
      A.act.map₂ (f := (p ≫ g') ×ₘ 𝟙 x) (g := (g ≫ p') ×ₘ 𝟙 x) (σ.hom ×ₘ 𝟙 (𝟙 x)) ≫
      A.act.map₂ (f := (g ≫ p') ×ₘ 𝟙 x) (g := (g ≫ p') ×ₘ (𝟙 x ≫ 𝟙 x))
          (𝟙 (g ≫ p') ×ₘ (λ_ (𝟙 x)).inv) ≫ (A.act.mapComp (g ×ₘ 𝟙 x) (p' ×ₘ 𝟙 x)).hom = _
  simp [actNat, actComp, actHomIso, h]
  rw [← PrelaxFunctor.map₂_comp_assoc, ← PrelaxFunctor.map₂_comp_assoc]
  simp

/-- `ω` is a modification. -/
theorem freeω_naturality {a b c a' b' c' : C} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    A.actHom (MC.tensorHom f g) (A.actHom h (𝟙 x)) ◁ (A.freeω x a' b' c').hom ≫
        (pasteNat (A.assocNat f g (A.actHom h (𝟙 x)))
          (pasteNat (A.actNat (idNat f) ((A.freeData x).χNat g h))
            ((A.freeData x).χNat f (MC.tensorHom g h)))).hom =
      (pasteNat ((A.freeData x).χNat (MC.tensorHom f g) h)
          ((A.freePseudofunctor x).mapSquare (MC.assocNat f g h))).hom ≫
        (A.freeω x a b c).hom ▷ (A.freePseudofunctor x).map
          (MC.tensorHom f (MC.tensorHom g h)) := by
  let ι := idNat f
  have hp : SquareComm (A.pentagonSourceNat f g h (𝟙 x)) (A.pentagonTargetNat f g h (𝟙 x))
      (A.pentagonator a b c x).hom (A.pentagonator a' b' c' x).hom :=
    A.pentagonator_naturality f g h (𝟙 x)
  have hinner := A.actNat_unit_squareComm f _ _ (A.isInverseSquare_assocNat g h (𝟙 x))
  have houter := A.isInverseSquare_assocNat f (MC.tensorHom g h) (𝟙 x)
  have htarget : SquareComm _ _ (A.targetUnit x a b c).hom (A.targetUnit x a' b' c').hom :=
    IsInverseSquare.pasteUnit_squareComm houter hinner
  have hZ := IsInverseSquare.cube (A.isEquivalence_assocApp (MC.tensorObj a b) c x)
    (A.freeωSquare_spec x a b c) (A.freeωSquare_spec x a' b' c')
    (A.isInverseSquare_assocNat (MC.tensorHom f g) h (𝟙 x)) htarget hp
  have hω := SquareComm.inv _ _ hZ
  rw [← free_mapSquare] at hω
  exact hω

/-- `γ` is a modification. -/
theorem freeγ_naturality {c c' : C} (f : c ⟶ c') :
    A.actHom (𝟙 MC.tensorUnit.unit) ((A.freePseudofunctor x).map f) ◁ (A.freeγ x c').hom ≫
        (pasteNat ((A.freeData x).χNat (𝟙 MC.tensorUnit.unit) f)
          ((A.freePseudofunctor x).mapSquare ((regular MC).unitNat f))).hom =
      (A.unitNat ((A.freePseudofunctor x).map f)).hom ≫
        (A.freeγ x c).hom ▷ (A.freePseudofunctor x).map f := by
  let U := MC.tensorUnit.unit
  let q := A.actHom f (𝟙 x)
  have hl : SquareComm (A.actNat (MC.tensorUnit.lNat f) (idNat (𝟙 x)))
      (pasteNat (A.assocNat (𝟙 U) f (𝟙 x)) (A.unitNat q))
      (A.lambda c x).hom (A.lambda c' x).hom := A.lambda_naturality f (𝟙 x)
  have hn := (SquareComm.rightUnitor_hom (A.actNat (MC.tensorUnit.lNat f) (idNat (𝟙 x)))).comp hl
  have hZ := IsInverseSquare.cube (A.isEquivalence_assocApp U c x)
    (A.freeγSquare_spec x c) (A.freeγSquare_spec x c')
    (A.isInverseSquare_assocNat (𝟙 U) f (𝟙 x)) (SquareComm.leftUnitor_inv (idNat q)) hn
  have hγ := (SquareComm.inv _ _ (SquareComm.rightUnitor_hom (A.unitNat q))).comp hZ
  rw [free_mapSquare]
  exact hγ

end HigherFusion.ModuleTwoCategory
