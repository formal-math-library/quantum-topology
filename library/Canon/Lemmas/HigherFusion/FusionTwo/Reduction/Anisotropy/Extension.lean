/-
Module modifications from their component at a generator.
-/
import Canon.HigherFusion.FusionTwo.ModuleBicategory
import Canon.Lemmas.CategoryTheory.Bicategory.PointFamily.Transformation
import Canon.Lemmas.HigherFusion.FusionTwo.Module.EvaluationUnit
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.ModificationAt

/-!
# Module modifications and their component at a generator

Let every object of a module 2-category `A` be a retract of `R ▷ J` and let every 1-morphism
from `R ▷ J` to some `c ▷ J` be a retract of some `f ▷ h`.  A 2-morphism between the components
at `J` of two module transformations that commutes with the squares at the endomorphisms of `J`
extends to exactly one module modification.

* `HigherFusion.ModuleTwoFunctor.exists_modification_of_generator`: existence.
* `HigherFusion.ModuleTwoFunctor.modification_ext_of_generator`: uniqueness.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace CategoryTheory.Bicategory

/-- Whiskering with the point of a retraction is injective. -/
theorem whiskerLeft_injective_of_retract {B : Type u₁} [Bicategory.{w₁, v₁} B] {a b : B}
    {u : a ⟶ b} {v : b ⟶ a} (e : Retract (𝟙 b) (v ≫ u)) {c : B} {p q : b ⟶ c} {x y : p ⟶ q}
    (h : u ◁ x = u ◁ y) : x = y := by
  have key (z : p ⟶ q) :
      z = (λ_ p).inv ≫ e.i ▷ p ⊗≫ v ◁ (u ◁ z) ⊗≫ e.r ▷ q ≫ (λ_ q).hom := by
    symm
    calc _ = (λ_ p).inv ≫ (e.i ▷ p ≫ (v ≫ u) ◁ z) ≫ e.r ▷ q ≫ (λ_ q).hom := by bicategory
      _ = (λ_ p).inv ≫ 𝟙 b ◁ z ≫ (e.i ≫ e.r) ▷ q ≫ (λ_ q).hom := by
        rw [← whisker_exchange]; bicategory
      _ = _ := by rw [e.retract]; simp
  rw [key x, h, ← key y]

end CategoryTheory.Bicategory

namespace HigherFusion.ModuleTwoFunctor

open ModuleTwoFunctorData ActionData

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {F G : ModuleTwoFunctor A B}
  {θ φ : F ⟶ G} {J : M} {R : C}

/-- The image under the action of a retraction. -/
def actRetract (B : ModuleTwoCategory MC N) (c : C) {p q : N} {u : p ⟶ q} {v : q ⟶ p}
    (e : Retract (𝟙 q) (v ≫ u)) :
    Retract (𝟙 (B.actObj c q)) (B.actHom (𝟙 c) v ≫ B.actHom (𝟙 c) u) where
  i := (B.actIdIso c q).inv ≫ B.act.map₂ (f := 𝟙 c ×ₘ 𝟙 q) (g := (𝟙 c ≫ 𝟙 c) ×ₘ (v ≫ u))
    ((λ_ (𝟙 c)).inv ×ₘ e.i) ≫ (B.actComp _ _ _ _).inv
  r := (B.actComp _ _ _ _).hom ≫ B.act.map₂ (f := (𝟙 c ≫ 𝟙 c) ×ₘ (v ≫ u)) (g := 𝟙 c ×ₘ 𝟙 q)
    ((λ_ (𝟙 c)).hom ×ₘ e.r) ≫ (B.actIdIso c q).hom
  retract := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← PrelaxFunctor.map₂_comp_assoc]
    rw [show (((λ_ (𝟙 c)).inv ×ₘ e.i) ≫ ((λ_ (𝟙 c)).hom ×ₘ e.r) :
      (𝟙 c ×ₘ 𝟙 q : (c, q) ⟶ (c, q)) ⟶ 𝟙 c ×ₘ 𝟙 q) = 𝟙 _ from
      Prod.ext (Iso.inv_hom_id _) e.retract]
    erw [B.act.map₂_id]
    simp

/-- The image of the retraction of a point. -/
def mapRetract (F : ModuleTwoFunctor A B) {m : M} {p : M} (r : PointRetraction p m) :
    Retract (𝟙 (F.obj m)) (F.map r.back ≫ F.map r.point) where
  i := (F.mapId m).inv ≫ F.map₂ r.sec ≫ (F.mapComp _ _).hom
  r := (F.mapComp _ _).inv ≫ F.map₂ r.ret ≫ (F.mapId m).hom
  retract := by
    simp [← PrelaxFunctor.map₂_comp_assoc, r.sec_ret]

/-- A module modification at `(a, R ▷ J)` moves to every object. -/
theorem IsModificationAt.of_point {g : ∀ m, θ.trans.app m ⟶ φ.trans.app m}
    (hg : ∀ {m m' : M} (x : m ⟶ m'), SquareComm (θ.trans.naturality x) (φ.trans.naturality x)
      (g m) (g m'))
    {a : C} {p m : M} (h : IsModificationAt θ φ g a p) (r : PointRetraction p m) :
    IsModificationAt θ φ g a m :=
  whiskerLeft_injective_of_retract (actRetract B a (mapRetract F r))
    (SquareComm.cube (θ.comparison_naturality (𝟙 a) r.point)
      (φ.comparison_naturality (𝟙 a) r.point) (hg (A.actHom (𝟙 a) r.point))
      (B.actNat_squareComm₂ (idNat (𝟙 a)) (hg r.point)) h)

/-- Forced values at translates commute with the squares at actions of 1-morphisms whose own
squares commute. -/
theorem squareComm_actHom_of_squareComm {c c' : C} {p q : M} (f : c ⟶ c') (x : p ⟶ q)
    {σp : θ.trans.app p ⟶ φ.trans.app p} {σq : θ.trans.app q ⟶ φ.trans.app q}
    (hx : SquareComm (θ.trans.naturality x) (φ.trans.naturality x) σp σq)
    {s : θ.trans.app (A.actObj c p) ⟶ φ.trans.app (A.actObj c p)}
    {t : θ.trans.app (A.actObj c' q) ⟶ φ.trans.app (A.actObj c' q)}
    (hs : F.χApp c p ◁ s ≫ (φ.comparison c p).hom =
      (θ.comparison c p).hom ≫ B.act.map₂ (f := 𝟙 c ×ₘ θ.trans.app p)
        (g := 𝟙 c ×ₘ φ.trans.app p) (𝟙 (𝟙 c) ×ₘ σp) ▷ G.χApp c p)
    (ht : F.χApp c' q ◁ t ≫ (φ.comparison c' q).hom =
      (θ.comparison c' q).hom ≫ B.act.map₂ (f := 𝟙 c' ×ₘ θ.trans.app q)
        (g := 𝟙 c' ×ₘ φ.trans.app q) (𝟙 (𝟙 c') ×ₘ σq) ▷ G.χApp c' q) :
    SquareComm (θ.trans.naturality (A.actHom f x)) (φ.trans.naturality (A.actHom f x)) s t :=
  (F.isEquivalence_χApp c p).whiskerLeft_injective
    (SquareComm.cube_middle (θ.comparison_naturality f x) (φ.comparison_naturality f x)
      (B.actNat_squareComm₂ (idNat f) hx) hs ht)

variable (r : ∀ m, PointRetraction (A.actObj R J) m)

include r in
/-- Module modifications that agree at the generator are equal. -/
theorem modification_ext_of_generator {Γ Δ : θ ⟶ φ} (h : Γ.1.as.app J = Δ.1.as.app J) :
    Γ = Δ := by
  have hp : Γ.1.as.app (A.actObj R J) = Δ.1.as.app (A.actObj R J) := by
    refine (F.isEquivalence_χApp R J).whiskerLeft_injective
      ((cancel_mono (φ.comparison R J).hom).1 ?_)
    rw [Γ.2 R J, Δ.2 R J, h]
  refine Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext fun m => ?_)
  refine PointTrans.hom_ext_point (r m) ((cancel_mono (φ.trans.naturality (r m).point).hom).1 ?_)
  rw [Γ.1.as.naturality, Δ.1.as.naturality, hp]

variable (hR : ∀ (c : C) (g : A.actObj R J ⟶ A.actObj c J),
  ∃ (f : R ⟶ c) (h : J ⟶ J), Nonempty (Retract g (A.actHom f h)))

include r hR in
/-- **A 2-morphism at the generator commuting with its endomorphisms extends to a module
modification.** -/
theorem exists_modification_of_generator (σ : θ.trans.app J ⟶ φ.trans.app J)
    (hσ : ∀ h : J ⟶ J, SquareComm (θ.trans.naturality h) (φ.trans.naturality h) σ σ) :
    ∃ Γ : θ ⟶ φ, Γ.1.as.app J = σ := by
  choose z hz using fun c : C => (F.isEquivalence_χApp c J).exists_whiskerLeft_eq
    (((θ.comparison c J).hom ≫
      B.act.map₂ (f := 𝟙 c ×ₘ θ.trans.app J) (g := 𝟙 c ×ₘ φ.trans.app J) (𝟙 (𝟙 c) ×ₘ σ) ▷
        G.χApp c J) ≫ (φ.comparison c J).inv)
  have hz' (c : C) := (Iso.eq_comp_inv _).1 (hz c)
  have hfree (c : C) (g : A.actObj R J ⟶ A.actObj c J) :
      SquareComm (θ.trans.naturality g) (φ.trans.naturality g) (z R) (z c) := by
    obtain ⟨f, h, ⟨e⟩⟩ := hR c g
    exact Pseudofunctor.StrongTrans.squareComm_of_retract _ _ e.i e.r e.retract
      (squareComm_actHom_of_squareComm f h (hσ h) (hz' R) (hz' c))
  let Γ := Pseudofunctor.StrongTrans.modificationOfPoint (θ := θ.trans) (θ' := φ.trans) r (z R)
    (hfree R)
  have hfreeApp (c : C) : Γ.app (A.actObj c J) = z c := by
    refine PointTrans.hom_ext_point (r _) ((cancel_mono (φ.trans.naturality (r _).point).hom).1 ?_)
    exact (Pseudofunctor.StrongTrans.whiskerLeft_modificationOfPoint_app r (z R) (hfree R) _).trans
      (hfree c _).symm
  have hJ : Γ.app J = σ := by
    have hu : IsEquivalence (A.unitApp J) :=
      ⟨A.unit.inv.app J, ⟨Reduction.modAppIso A.unit.unit J⟩,
        ⟨Reduction.modAppIso A.unit.counit J⟩⟩
    refine (hu.map' F.toPseudofunctor).whiskerLeft_injective ?_
    have h₁ := Γ.naturality (A.unitApp J)
    have h₂ := natAt_unitApp (hz' MC.tensorUnit.unit)
    rw [hfreeApp] at h₁
    exact (cancel_mono _).1 (h₁.trans h₂.symm)
  have hnat {m m' : M} (x : m ⟶ m') :
      SquareComm (θ.trans.naturality x) (φ.trans.naturality x) (Γ.app m) (Γ.app m') :=
    Γ.naturality x
  have h₀ (c : C) : IsModificationAt θ φ Γ.app c J := by
    change F.χApp c J ◁ Γ.app _ ≫ _ = _
    rw [hfreeApp, hJ]
    exact hz' c
  exact ⟨⟨⟨Γ⟩, fun a m => IsModificationAt.of_point hnat
    (IsModificationAt.assoc hnat (h₀ _) (h₀ R)) (r m)⟩, hJ⟩

end HigherFusion.ModuleTwoFunctor

end
