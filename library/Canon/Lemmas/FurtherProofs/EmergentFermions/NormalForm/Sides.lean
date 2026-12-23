import Canon.Lemmas.Bicategory.HomomorphismSides
import Canon.Lemmas.Bicategory.OverNatural
import Canon.Lemmas.FurtherProofs.EmergentFermions.NormalForm.Pentagon

/-!
# Signs of the associativity cells

Let `Λ` be an endomorphism of the tensor product of the delooping of a fermion. The two sides of its
associativity cells, for associators `a'` before and `a` after `Λ`, pass the fermions of the three
variables with the sums of the signs of `Λ` and of the associators.

## Main results

* `FurtherProofs.EmergentFermions.FermionDelooping.sideLeft_first`, `sideLeft_second`,
  `sideLeft_third`: the signs of the side with `a'`.
* `FurtherProofs.EmergentFermions.FermionDelooping.sideRight_first`, `sideRight_second`,
  `sideRight_third`: the signs of the side with `a`.
-/

universe w v u

open CategoryTheory MonoidalCategory
open Bicategory.TensorComparison
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions.FermionDelooping

open StepDelooping

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M} {K : Type w}
  [Group K] {c : CentralInvolution K}

section Endomorphism

variable {Λ : ((Pseudofunctor.id (FermionDelooping F c)).prod
    (Pseudofunctor.id (FermionDelooping F c))).comp (tensor (F.steps c)) ⟶
      (tensor (F.steps c)).comp (Pseudofunctor.id _)}
  {l₁ l₂ : K → K → ZMod 2} {x y : FermionDelooping F c}

variable (Λ) in
/-- The square of an endomorphism of the tensor product at two 1-morphisms. -/
abbrev pairNat (f : x ⟶ x) (g : y ⟶ y) :
    (tensor (F.steps c)).map (f ×ₘ g) ≫ Λ.app (x, y) ≅
      Λ.app (x, y) ≫ (tensor (F.steps c)).map (f ×ₘ g) :=
  Λ.naturality (f ×ₘ g)

theorem TensorSigns.first' (h : TensorSigns Λ l₁ l₂) {f : x ⟶ x} {g : y ⟶ y}
    (p : Hom.obj f ⟶ F.line 1) (q : Hom.obj g ⟶ 𝟙_ M) :
    SquarePasses (Z := F.line 1) (sign (l₁ x.elt y.elt)) ((p ⊗ₘ q) ≫ (ρ_ (F.line 1)).hom)
      ((p ⊗ₘ q) ≫ (ρ_ (F.line 1)).hom) (pairNat Λ f g) :=
  SquarePasses.map₂ Λ (f := f ×ₘ g) (f' := loop F x ×ₘ 𝟙 y) (h.first x y) (p ×ₘ q)

theorem TensorSigns.second' (h : TensorSigns Λ l₁ l₂) {f : x ⟶ x} {g : y ⟶ y}
    (p : Hom.obj f ⟶ 𝟙_ M) (q : Hom.obj g ⟶ F.line 1) :
    SquarePasses (Z := F.line 1) (sign (l₂ x.elt y.elt)) ((p ⊗ₘ q) ≫ (λ_ (F.line 1)).hom)
      ((p ⊗ₘ q) ≫ (λ_ (F.line 1)).hom) (pairNat Λ f g) :=
  SquarePasses.map₂ Λ (f := f ×ₘ g) (f' := 𝟙 x ×ₘ loop F y) (h.second x y) (p ×ₘ q)

variable (Λ x y) in
theorem pair_one :
    SquarePasses (Z := 𝟙_ M) 1 (λ_ (𝟙_ M)).hom (λ_ (𝟙_ M)).hom (pairNat Λ (𝟙 x) (𝟙 y)) := by
  refine (SquarePasses.naturality_id Λ (x, y)).congr rfl ?_ (Category.comp_id (obj := M) _)
  change (𝟙 (𝟙_ M) ⊗ₘ 𝟙 (𝟙_ M)) ≫ (λ_ (𝟙_ M)).hom = _
  simp

end Endomorphism

variable (a a' : Bicategory.Equivalence (Bicategory.tensorLeftAssoc (tensor (F.steps c)))
    (Bicategory.tensorRightAssoc (tensor (F.steps c)))) {κ₁ κ₂ κ₃ : K → K → K → ZMod 2}
  (Λ : ((Pseudofunctor.id (FermionDelooping F c)).prod
    (Pseudofunctor.id (FermionDelooping F c))).comp (tensor (F.steps c)) ⟶
      (tensor (F.steps c)).comp (Pseudofunctor.id _)) {l₁ l₂ : K → K → ZMod 2}

/-- The square of the first side of the associativity cells. -/
abbrev leftNat {x y z : FermionDelooping F c} (f : x ⟶ x) (g : y ⟶ y) (h : z ⟶ z) :=
  (assocSideLeft (S := withAssociator a') (S' := withAssociator a) Λ).naturality ((f ×ₘ g) ×ₘ h)

/-- The square of the second side of the associativity cells. -/
abbrev rightNat {x y z : FermionDelooping F c} (f : x ⟶ x) (g : y ⟶ y) (h : z ⟶ z) :=
  (assocSideRight (S := withAssociator a') (S' := withAssociator a) Λ).naturality ((f ×ₘ g) ×ₘ h)

variable {a a' Λ} (hΛ : TensorSigns Λ l₁ l₂)
include hΛ

section Left

variable (h : AssociatorSigns a' κ₁ κ₂ κ₃) (x y z : FermionDelooping F c)
include h

theorem sideLeft_first : SquarePasses (Z := F.line 1)
    (sign (l₁ x.elt y.elt + (l₁ (x.elt * y.elt) z.elt + κ₁ x.elt y.elt z.elt)))
    (⊗𝟙 : (F.line 1 ⊗ 𝟙_ M) ⊗ 𝟙_ M ≅ F.line 1).hom (⊗𝟙 : F.line 1 ⊗ (𝟙_ M ⊗ 𝟙_ M) ≅ F.line 1).hom
    (leftNat a a' Λ (loop F x) (𝟙 y) (𝟙 z)) := by
  have h₁ := tensor_one a (hΛ.first' (f := loop F x) (g := 𝟙 y) (𝟙 (F.line 1)) (𝟙 (𝟙_ M))) z
  have h₂ := hΛ.first' (f := (withAssociator a).tensorHom (loop F x) (𝟙 y)) (g := 𝟙 z)
    (ρ_ (F.line 1)).hom (𝟙 (𝟙_ M))
  have h₃ := h.first' (f := loop F x) (g := 𝟙 y) (k := 𝟙 z) (𝟙 (F.line 1)) (𝟙 (𝟙_ M)) (𝟙 (𝟙_ M))
  rw [← Pseudofunctor.id_mapSquare ((withAssociator a').assocNat _ _ _)] at h₃
  refine (h₁.pasteNat (h₂.pasteNat h₃ (by monoidal)) (by monoidal)).congr ?_ (by monoidal)
    (by monoidal)
  rw [sign_add, sign_add]
  rfl

theorem sideLeft_second : SquarePasses (Z := F.line 1)
    (sign (l₂ x.elt y.elt + (l₁ (x.elt * y.elt) z.elt + κ₂ x.elt y.elt z.elt)))
    (⊗𝟙 : (𝟙_ M ⊗ F.line 1) ⊗ 𝟙_ M ≅ F.line 1).hom (⊗𝟙 : 𝟙_ M ⊗ (F.line 1 ⊗ 𝟙_ M) ≅ F.line 1).hom
    (leftNat a a' Λ (𝟙 x) (loop F y) (𝟙 z)) := by
  have h₁ := tensor_one a (hΛ.second' (f := 𝟙 x) (g := loop F y) (𝟙 (𝟙_ M)) (𝟙 (F.line 1))) z
  have h₂ := hΛ.first' (f := (withAssociator a).tensorHom (𝟙 x) (loop F y)) (g := 𝟙 z)
    (λ_ (F.line 1)).hom (𝟙 (𝟙_ M))
  have h₃ := h.second' (f := 𝟙 x) (g := loop F y) (k := 𝟙 z) (𝟙 (𝟙_ M)) (𝟙 (F.line 1)) (𝟙 (𝟙_ M))
  rw [← Pseudofunctor.id_mapSquare ((withAssociator a').assocNat _ _ _)] at h₃
  refine (h₁.pasteNat (h₂.pasteNat h₃ (by monoidal)) (by monoidal)).congr ?_ (by monoidal)
    (by monoidal)
  rw [sign_add, sign_add]
  rfl

theorem sideLeft_third (hc : c.elt ≠ 1) : SquarePasses (Z := F.line 1)
    (sign (l₂ (x.elt * y.elt) z.elt + κ₃ x.elt y.elt z.elt))
    (⊗𝟙 : (𝟙_ M ⊗ 𝟙_ M) ⊗ F.line 1 ≅ F.line 1).hom (⊗𝟙 : 𝟙_ M ⊗ (𝟙_ M ⊗ F.line 1) ≅ F.line 1).hom
    (leftNat a a' Λ (𝟙 x) (𝟙 y) (loop F z)) := by
  have h₁ := ((pair_one Λ x y).tensorNat a (SquarePasses.idNat (loop F z))
    (braiding_inv hc _ rfl)).comp (λ_ (F.line 1)).hom
  have h₂ := hΛ.second' (f := (withAssociator a).tensorHom (𝟙 x) (𝟙 y)) (g := loop F z)
    (λ_ (𝟙_ M)).hom (𝟙 (F.line 1))
  have h₃ := h.third' (f := 𝟙 x) (g := 𝟙 y) (k := loop F z) (𝟙 (𝟙_ M)) (𝟙 (𝟙_ M)) (𝟙 (F.line 1))
  rw [← Pseudofunctor.id_mapSquare ((withAssociator a').assocNat _ _ _)] at h₃
  refine (h₁.pasteNat (h₂.pasteNat h₃ (by monoidal)) (by monoidal)).congr ?_ (by monoidal)
    (by monoidal)
  rw [sign_add, one_mul, one_mul, one_mul]
  rfl

end Left

variable (h : AssociatorSigns a κ₁ κ₂ κ₃) (x y z : FermionDelooping F c)
include h

theorem sideRight_first : SquarePasses (Z := F.line 1)
    (sign (κ₁ x.elt y.elt z.elt + l₁ x.elt (y.elt * z.elt)))
    (⊗𝟙 : (F.line 1 ⊗ 𝟙_ M) ⊗ 𝟙_ M ≅ F.line 1).hom (⊗𝟙 : F.line 1 ⊗ (𝟙_ M ⊗ 𝟙_ M) ≅ F.line 1).hom
    (rightNat a a' Λ (loop F x) (𝟙 y) (𝟙 z)) := by
  have h₁ := h.first' (f := loop F x) (g := 𝟙 y) (k := 𝟙 z) (𝟙 (F.line 1)) (𝟙 (𝟙_ M)) (𝟙 (𝟙_ M))
  have h₂ := ((SquarePasses.idNat (loop F x)).tensorNat a (pair_one Λ y z)
    (braiding_unit_inv _)).comp (ρ_ (F.line 1)).hom
  have h₃ := hΛ.first' (f := loop F x) (g := (withAssociator a).tensorHom (𝟙 y) (𝟙 z))
    (𝟙 (F.line 1)) (λ_ (𝟙_ M)).hom
  refine (h₁.pasteNat (h₂.pasteNat h₃ (by monoidal)) (by monoidal)).congr ?_ (by monoidal)
    (by monoidal)
  rw [sign_add, one_mul, one_mul, one_mul]
  rfl

theorem sideRight_second : SquarePasses (Z := F.line 1)
    (sign (κ₂ x.elt y.elt z.elt + (l₁ y.elt z.elt + l₂ x.elt (y.elt * z.elt))))
    (⊗𝟙 : (𝟙_ M ⊗ F.line 1) ⊗ 𝟙_ M ≅ F.line 1).hom (⊗𝟙 : 𝟙_ M ⊗ (F.line 1 ⊗ 𝟙_ M) ≅ F.line 1).hom
    (rightNat a a' Λ (𝟙 x) (loop F y) (𝟙 z)) := by
  have h₁ := h.second' (f := 𝟙 x) (g := loop F y) (k := 𝟙 z) (𝟙 (𝟙_ M)) (𝟙 (F.line 1)) (𝟙 (𝟙_ M))
  have h₂ := one_tensor a (hΛ.first' (f := loop F y) (g := 𝟙 z) (𝟙 (F.line 1)) (𝟙 (𝟙_ M))) x
  have h₃ := hΛ.second' (f := 𝟙 x) (g := (withAssociator a).tensorHom (loop F y) (𝟙 z))
    (𝟙 (𝟙_ M)) (ρ_ (F.line 1)).hom
  refine (h₁.pasteNat (h₂.pasteNat h₃ (by monoidal)) (by monoidal)).congr ?_ (by monoidal)
    (by monoidal)
  rw [sign_add, sign_add]
  rfl

theorem sideRight_third : SquarePasses (Z := F.line 1)
    (sign (κ₃ x.elt y.elt z.elt + (l₂ y.elt z.elt + l₂ x.elt (y.elt * z.elt))))
    (⊗𝟙 : (𝟙_ M ⊗ 𝟙_ M) ⊗ F.line 1 ≅ F.line 1).hom (⊗𝟙 : 𝟙_ M ⊗ (𝟙_ M ⊗ F.line 1) ≅ F.line 1).hom
    (rightNat a a' Λ (𝟙 x) (𝟙 y) (loop F z)) := by
  have h₁ := h.third' (f := 𝟙 x) (g := 𝟙 y) (k := loop F z) (𝟙 (𝟙_ M)) (𝟙 (𝟙_ M)) (𝟙 (F.line 1))
  have h₂ := one_tensor a (hΛ.second' (f := 𝟙 y) (g := loop F z) (𝟙 (𝟙_ M)) (𝟙 (F.line 1))) x
  have h₃ := hΛ.second' (f := 𝟙 x) (g := (withAssociator a).tensorHom (𝟙 y) (loop F z))
    (𝟙 (𝟙_ M)) (λ_ (F.line 1)).hom
  refine (h₁.pasteNat (h₂.pasteNat h₃ (by monoidal)) (by monoidal)).congr ?_ (by monoidal)
    (by monoidal)
  rw [sign_add, sign_add]
  rfl

end FurtherProofs.EmergentFermions.FermionDelooping
