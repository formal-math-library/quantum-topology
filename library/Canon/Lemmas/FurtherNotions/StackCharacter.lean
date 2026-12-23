import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundleLine
import Canon.Lemmas.ClassicalLanglands.FrameRank
import Canon.Lemmas.FurtherNotions.StackTensor
import Mathlib.CategoryTheory.SingleObj

/-!
# Line bundles of characters

Let `G` be a group. The trivial torsors of the constant group `G` over the schemes over `B` form a
category, in which an arrow is a map of schemes with an element of `G`; it is a prestack, to which
the classifying stack of `G` belongs. A character `χ` of `G` with values in the units of the
functions on `B` gives a line bundle on it: the structure sheaf, on which `G` acts through `χ`.

## Main definitions

* `FurtherNotions.StackCharacter.torsors`: the prestack of trivial torsors.
* `FurtherNotions.StackCharacter.character`: the line bundle of a character.

## Main results

* `FurtherNotions.StackCharacter.nonempty_iso_iff`: different characters give different line bundles.
-/

noncomputable section

universe u v w

open CategoryTheory AlgebraicGeometry StackModule FurtherNotions.StackTensor
open ClassicalLanglands.CurveBridge (tensorMap_app_tmul)

namespace FurtherNotions.StackCharacter

open Scheme.Modules hiding pullback

section Scheme

variable {X Y : Scheme.{u}}

/-- Multiplication by a function. -/
def smulHom (M : X.Modules) (r : Γ(X, ⊤)) : M ⟶ M :=
  homOfSections (fun W => DistribSMul.toAddMonoidHom _ (resRing (le_top : W ≤ ⊤) r))
    (fun h x => by
      refine Eq.trans ?_ (res_smul h _ x).symm
      exact congrArg (· • M.res h x) (resRing_resRing le_top h r).symm)
    fun W r' x => smul_comm _ _ _

theorem smulHom_app (M : X.Modules) (r : Γ(X, ⊤)) {W : X.Opens} (x : Γ(M, W)) :
    (smulHom M r).app W x = resRing (le_top : W ≤ ⊤) r • x :=
  rfl

theorem smulHom_one (M : X.Modules) : smulHom M 1 = 𝟙 M :=
  hom_ext _ _ fun W => by
    ext x
    refine (smulHom_app M 1 x).trans ?_
    rw [map_one, one_smul]
    rfl

theorem smulHom_mul (M : X.Modules) (r s : Γ(X, ⊤)) :
    smulHom M (r * s) = smulHom M s ≫ smulHom M r :=
  hom_ext _ _ fun W => by
    ext x
    refine (smulHom_app M (r * s) x).trans ?_
    rw [map_mul, mul_smul]
    rfl

/-- Functions can be taken out of the inverse image of the structure sheaf. -/
@[reassoc]
theorem map_smulHom_unitPullback (g : X ⟶ Y) (r : Γ(Y, ⊤)) :
    (Scheme.Modules.pullback g).map (smulHom (structureModule Y) r) ≫ unitPullback g =
      unitPullback g ≫ smulHom (structureModule X) (g.appTop r) :=
  pullback_sec_hom_ext fun U x => by
    refine (pullback_map_comp_pullbackSec g _ _ x).trans ((unitPullback_pullbackSec g _).trans ?_)
    refine Eq.trans ?_ (congrArg ((smulHom _ _).app _) (unitPullback_pullbackSec g x)).symm
    refine (map_mul (g.app U).hom (resRing (le_top : U ≤ ⊤) r) x).trans ?_
    exact congrArg (· * (g.app U).hom x)
      (ConcreteCategory.congr_hom (g.naturality (homOfLE (le_top : U ≤ ⊤)).op) r)

end Scheme

variable (B : Scheme.{u}) (G : Type v) [Group G]

/-- The prestack of trivial torsors of the constant group `G` over the schemes over `B`, with an
element of `G` for each arrow. -/
abbrev torsors : Over B × SingleObj G ⥤ Over B :=
  CategoryTheory.Prod.fst _ _

variable {B G}

/-- The function on the base of a torsor by which an element of `G` acts. -/
def scalar (χ : G →* Γ(B, ⊤)ˣ) (X : Over B) (g : G) : Γ(X.left, ⊤) :=
  X.hom.appTop (χ g : Γ(B, ⊤))

theorem scalar_one (χ : G →* Γ(B, ⊤)ˣ) (X : Over B) : scalar χ X 1 = 1 := by
  rw [scalar, map_one, Units.val_one, map_one]

theorem scalar_mul (χ : G →* Γ(B, ⊤)ˣ) (X : Over B) (g h : G) :
    scalar χ X (g * h) = scalar χ X g * scalar χ X h := by
  rw [scalar, map_mul, Units.val_mul, map_mul]
  rfl

theorem appTop_scalar (χ : G →* Γ(B, ⊤)ˣ) {X X' : Over B} (φ : X ⟶ X') (g : G) :
    φ.left.appTop (scalar χ X' g) = scalar χ X g := by
  rw [scalar, scalar, ← Over.w φ, Scheme.Hom.comp_appTop]
  rfl

theorem isIso_smulHom_scalar (χ : G →* Γ(B, ⊤)ˣ) (X : Over B) (M : X.left.Modules) (g : G) :
    IsIso (smulHom M (scalar χ X g)) :=
  ⟨smulHom M (scalar χ X g⁻¹), by rw [← smulHom_mul, ← scalar_mul, inv_mul_cancel, scalar_one,
    smulHom_one], by rw [← smulHom_mul, ← scalar_mul, mul_inv_cancel, scalar_one, smulHom_one]⟩

/-- The line bundle of a character. -/
def character (χ : G →* Γ(B, ⊤)ˣ) : StackModule (torsors B G) where
  obj y := structureModule y.1.left
  map {a _} f := unitPullback f.1.left ≫ smulHom _ (scalar χ a.1 f.2)
  isIso_map {a b} f := by
    have := isIso_unitPullback f.1.left
    have := isIso_smulHom_scalar χ a.1 (structureModule a.1.left) f.2
    infer_instance
  map_comp {a b c} f g := by
    have h := (unit (torsors B G)).map_comp f g
    have hs : scalar χ a.1 (f ≫ g).2 = f.1.left.appTop (scalar χ b.1 g.2) * scalar χ a.1 f.2 := by
      rw [appTop_scalar]
      exact scalar_mul χ a.1 g.2 f.2
    rw [hs, mul_comm, smulHom_mul, Functor.map_comp, Category.assoc]
    refine (congrArg ((Scheme.Modules.pullback f.1.left).map (unitPullback g.1.left) ≫ ·)
      (map_smulHom_unitPullback_assoc f.1.left (scalar χ b.1 g.2) _)).trans ?_
    exact (congrArg (· ≫ smulHom _ _ ≫ smulHom _ (scalar χ a.1 f.2)) h).trans (by
      simp only [Category.assoc]
      rfl)

variable (χ ψ : G →* Γ(B, ⊤)ˣ)

/-- An arrow restricts a function and multiplies it by the value of the character. -/
theorem character_map_pullbackSec {a b : Over B × SingleObj G} (f : a ⟶ b) {U : b.1.left.Opens}
    (r : Γ(structureModule b.1.left, U)) :
    ((character χ).map f).app (f.1.left ⁻¹ᵁ U) (pullbackSec f.1.left _ U r) =
      resRing (le_top : f.1.left ⁻¹ᵁ U ≤ ⊤) (scalar χ a.1 f.2) •
        (show Γ(structureModule a.1.left, f.1.left ⁻¹ᵁ U) from
          f.1.left.app U (show Γ(b.1.left, U) from r)) :=
  congrArg ((smulHom _ (scalar χ a.1 f.2)).app _) (unitPullback_pullbackSec f.1.left r)

/-- The line bundle of a product of characters is the tensor product. -/
def characterTensor : (character χ).tensor (character ψ) ≅ character (χ * ψ) :=
  isoMk (fun y => tensorUnitIso (structureModule y.1.left)) fun {a b} f => by
    refine pullback_tensor_hom_ext fun U r s => ?_
    refine (pullback_map_comp_pullbackSec _ _ _ _).trans ?_
    refine (congrArg (fun z => ((character (χ * ψ)).map f).app _ (pullbackSec f.1.left _ U z))
      (tensorUnitHom_tmul r s)).trans ?_
    refine (character_map_pullbackSec (χ * ψ) f _).trans ?_
    refine Eq.trans ?_ (congrArg ((tensorUnitHom (structureModule a.1.left)).app _)
      (tensor_map_pullbackSec (character χ) (character ψ) f r s)).symm
    refine Eq.trans ?_ (tensorUnitHom_tmul _ _).symm
    have h : scalar (χ * ψ) a.1 f.2 = scalar χ a.1 f.2 * scalar ψ a.1 f.2 := by
      rw [scalar, MonoidHom.mul_apply, Units.val_mul, map_mul]
      rfl
    refine Eq.trans ?_ (congrArg₂ (fun u v : Γ(a.1.left, f.1.left ⁻¹ᵁ U) => u * v)
      (character_map_pullbackSec χ f r) (character_map_pullbackSec ψ f s)).symm
    rw [h]
    let r' : Γ(b.1.left, U) := r
    let s' : Γ(b.1.left, U) := s
    change resRing _ _ * f.1.left.app U (r' * s') =
      (resRing _ _ * f.1.left.app U r') * (resRing _ _ * f.1.left.app U s')
    rw [map_mul, map_mul]
    exact mul_mul_mul_comm (G := Γ(a.1.left, f.1.left ⁻¹ᵁ U)) _ _ _ _

variable (B G) in
/-- The line bundle of the trivial character is the structure sheaf. -/
def characterOne : character (1 : G →* Γ(B, ⊤)ˣ) ≅ unit (torsors B G) :=
  isoMk (fun y => Iso.refl _) fun {a b} f => by
    have h : (character (1 : G →* Γ(B, ⊤)ˣ)).map f = unitPullback f.1.left := by
      refine (congrArg (unitPullback f.1.left ≫ smulHom _ ·) ?_).trans
        ((congrArg (unitPullback f.1.left ≫ ·) (smulHom_one _)).trans (Category.comp_id _))
      rw [scalar, MonoidHom.one_apply, Units.val_one, map_one]
    refine (congrArg (· ≫ unitPullback f.1.left) (CategoryTheory.Functor.map_id _ _)).trans ?_
    exact (Category.id_comp _).trans (h.symm.trans (Category.comp_id _).symm)

variable (B G) in
/-- The trivial torsor over `B`. -/
abbrev trivialTorsor : Over B × SingleObj G :=
  (Over.mk (𝟙 B), SingleObj.star G)

variable (B) in
/-- The automorphism of the trivial torsor over `B` given by an element of the group. -/
abbrev act (g : G) : trivialTorsor B G ⟶ trivialTorsor B G :=
  (𝟙 _, g)

/-- On the trivial torsor over `B` an element of the group multiplies functions by the value of the
character. -/
theorem character_map_act (g : G) (r : Γ(B, ⊤)) :
    ((character χ).map (act B g)).app ⊤ (pullbackSec (𝟙 B) (structureModule B) ⊤ r) =
      (show Γ(structureModule B, ⊤) from (χ g : Γ(B, ⊤)) * r) := by
  refine (character_map_pullbackSec χ (act B g) (U := ⊤) r).trans ?_
  refine congrArg₂ (fun a b : Γ(B, ⊤) => a * b) ?_ (congr($(Scheme.Hom.id_appTop (X := B)) r))
  refine (congr($(B.presheaf.map_id (Opposite.op ⊤)) (scalar χ (Over.mk (𝟙 B)) g))).trans ?_
  exact congr($(Scheme.Hom.id_appTop (X := B)) (χ g : Γ(B, ⊤)))

variable {χ ψ} in
/-- **Different characters have different line bundles.** -/
theorem eq_of_iso (α : character χ ≅ character ψ) : χ = ψ := by
  let t := trivialTorsor B G
  let u : Γ(B, ⊤) := (α.hom.app t).app ⊤ (1 : Γ(B, ⊤))
  let v : Γ(B, ⊤) := (α.inv.app t).app ⊤ (1 : Γ(B, ⊤))
  have hv : u * v = 1 := by
    have h : (α.inv.app t).app ⊤ ((α.hom.app t).app ⊤ (1 : Γ(B, ⊤))) = (1 : Γ(B, ⊤)) :=
      congr(($(α.hom_inv_id).app t).app ⊤ (1 : Γ(B, ⊤)))
    refine Eq.trans ?_ h
    refine Eq.trans ?_ (congrArg ((α.inv.app t).app ⊤) (mul_one u))
    exact ((α.inv.app t).app_smul u (1 : Γ(B, ⊤))).symm
  refine MonoidHom.ext fun g => Units.ext ?_
  have h : (ψ g : Γ(B, ⊤)) * u = (χ g : Γ(B, ⊤)) * u :=
    (character_map_act ψ g u).symm.trans
      ((naturality_pullbackSec α.hom (act B g) (U := ⊤) (1 : Γ(B, ⊤))).trans
        ((congrArg ((α.hom.app t).app ⊤) (character_map_act χ g 1)).trans
          ((α.hom.app t).app_smul (χ g : Γ(B, ⊤)) (1 : Γ(B, ⊤)))))
  have h' := congrArg (· * v) h
  simp only [mul_assoc, hv, mul_one] at h'
  exact h'.symm

theorem nonempty_iso_iff : Nonempty (character χ ≅ character ψ) ↔ χ = ψ :=
  ⟨fun ⟨α⟩ => eq_of_iso α, fun h => h ▸ ⟨Iso.refl _⟩⟩

/-- The module of a character is a line bundle. -/
theorem isLineBundle_character : (character χ).IsLineBundle where
  isLocallyFree _ :=
    isLocallyFreeOfRank_of_frames fun _ => ⟨⊤, _, trivial, isFrame_structureModule ⊤⟩

variable {H : Type w} [Group H]

variable (B) in
/-- The map of prestacks of trivial torsors given by a homomorphism. -/
abbrev torsorMap (φ : H →* G) : Over B × SingleObj H ⥤ Over B × SingleObj G :=
  (𝟭 _).prod (SingleObj.mapHom _ _ φ)

/-- The inverse image along a homomorphism is the line bundle of the composite. -/
theorem pullbackAlong_character (φ : H →* G) :
    (character χ).pullbackAlong (torsorMap B φ) (π' := torsors B H) rfl = character (χ.comp φ) :=
  rfl

end FurtherNotions.StackCharacter
