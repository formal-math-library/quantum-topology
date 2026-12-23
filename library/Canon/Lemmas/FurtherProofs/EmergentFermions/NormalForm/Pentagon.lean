import Canon.Lemmas.FurtherProofs.EmergentFermions.NormalForm.Signs

/-!
# The pentagon of the signs of an associator

A pentagonator relates the signs of an associator at the fermions of its three variables, since both
sides of the pentagon pass the fermion of every variable with the same sign.

## Main results

* `FurtherProofs.EmergentFermions.FermionDelooping.AssociatorSigns.pentagon`: the four relations.
-/

universe w v u

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]

theorem braiding_unit_inv (X : M) : (β_ X (𝟙_ M)).inv = (1 : ℂ) • (β_ (𝟙_ M) X).hom := by
  rw [one_smul, braiding_inv_tensorUnit_right, braiding_tensorUnit_left]

theorem unit_braiding_inv (X : M) : (β_ (𝟙_ M) X).inv = (1 : ℂ) • (β_ X (𝟙_ M)).hom := by
  rw [one_smul, braiding_inv_tensorUnit_left, braiding_tensorUnit_right]

variable [MonoidalPreadditive M] [MonoidalLinear ℂ M]

namespace FermionDelooping

open StepDelooping

variable {F : FermionLines M} {K : Type w} [Group K] {c : CentralInvolution K}
  {a : Bicategory.Equivalence (Bicategory.tensorLeftAssoc (tensor (F.steps c)))
    (Bicategory.tensorRightAssoc (tensor (F.steps c)))} {κ₁ κ₂ κ₃ : K → K → K → ZMod 2}
  {x y z t : FermionDelooping F c}

/-- The fermion passes a 1-morphism between objects of the same element in both ways. -/
theorem braiding_inv (hc : c.elt ≠ 1) (b : x ⟶ y) (hxy : x.elt = y.elt) :
    (β_ (Hom.obj b) (F.line 1)).inv = (1 : ℂ) • (β_ (F.line 1) (Hom.obj b)).hom := by
  rw [one_smul]
  obtain hb | ⟨e, he, h⟩ := Hom.isStep b
  · exact (isZero_tensor_right _ hb).eq_of_src _ _
  · obtain rfl | rfl := bit_cases e
    · rw [← cancel_epi (β_ (Hom.obj b) (F.line 1)).hom, Iso.hom_inv_id, he, sign_zero, one_smul]
    · rw [c.shift_one, ← hxy] at h
      exact absurd (mul_eq_right.1 h.symm) hc

section Tensor

variable {s : ℂ} {f : x ⟶ x} {g : y ⟶ y} {b : x ⟶ y} {u : Hom.obj f ⟶ F.line 1}
    {v : Hom.obj g ⟶ F.line 1} {n : f ≫ b ≅ b ≫ g}

variable (a) in
theorem tensor_one (hn : SquarePasses s u v n) (t : FermionDelooping F c) :
    SquarePasses s ((u ⊗ₘ 𝟙 (𝟙_ M)) ≫ (ρ_ (F.line 1)).hom) ((v ⊗ₘ 𝟙 (𝟙_ M)) ≫ (ρ_ (F.line 1)).hom)
      ((withAssociator a).tensorNat n (Bicategory.idNat (𝟙 t))) :=
  ((hn.tensorNat a (SquarePasses.idNat (𝟙 t)) (braiding_unit_inv _)).comp
    (ρ_ (F.line 1)).hom).congr (by simp) rfl rfl

variable (a) in
theorem one_tensor (hn : SquarePasses s u v n) (t : FermionDelooping F c) :
    SquarePasses s ((𝟙 (𝟙_ M) ⊗ₘ u) ≫ (λ_ (F.line 1)).hom) ((𝟙 (𝟙_ M) ⊗ₘ v) ≫ (λ_ (F.line 1)).hom)
      ((withAssociator a).tensorNat (Bicategory.idNat (𝟙 t)) n) :=
  (((SquarePasses.idNat (𝟙 t)).tensorNat a hn (unit_braiding_inv _)).comp
    (λ_ (F.line 1)).hom).congr (by simp) rfl rfl

variable (a x y z) in
theorem assoc_one :
    SquarePasses (Z := 𝟙_ M) 1 (⊗𝟙 : (𝟙_ M ⊗ 𝟙_ M) ⊗ 𝟙_ M ≅ 𝟙_ M).hom
      (⊗𝟙 : 𝟙_ M ⊗ (𝟙_ M ⊗ 𝟙_ M) ≅ 𝟙_ M).hom ((withAssociator a).assocNat (𝟙 x) (𝟙 y) (𝟙 z)) := by
  refine (SquarePasses.naturality_id a.hom ((x, y), z)).congr rfl ?_ ?_
  · change ((λ_ (𝟙_ M)).hom ⊗ₘ 𝟙 (𝟙_ M)) ≫ (λ_ (𝟙_ M)).hom = _
    monoidal
  · change (𝟙 (𝟙_ M) ⊗ₘ (𝟙 (𝟙_ M) ⊗ₘ 𝟙 (𝟙_ M))) ≫ (𝟙 (𝟙_ M) ⊗ₘ (λ_ (𝟙_ M)).hom) ≫
      (λ_ (𝟙_ M)).hom = _
    monoidal

end Tensor

variable (h : AssociatorSigns a κ₁ κ₂ κ₃)

section

include h

theorem AssociatorSigns.first' {f : x ⟶ x} {g : y ⟶ y} {k : z ⟶ z} (p : Hom.obj f ⟶ F.line 1)
    (q : Hom.obj g ⟶ 𝟙_ M) (r : Hom.obj k ⟶ 𝟙_ M) :
    SquarePasses (Z := F.line 1) (sign (κ₁ x.elt y.elt z.elt))
      (((p ⊗ₘ q) ⊗ₘ r) ≫ (⊗𝟙 : (F.line 1 ⊗ 𝟙_ M) ⊗ 𝟙_ M ≅ F.line 1).hom)
      ((p ⊗ₘ (q ⊗ₘ r)) ≫ (⊗𝟙 : F.line 1 ⊗ (𝟙_ M ⊗ 𝟙_ M) ≅ F.line 1).hom)
      ((withAssociator a).assocNat f g k) := by
  refine SquarePasses.congr (SquarePasses.map₂ a.hom (f := (f ×ₘ g) ×ₘ k)
    (f' := (loop F x ×ₘ 𝟙 y) ×ₘ 𝟙 z) (h.first x y z) ((p ×ₘ q) ×ₘ r)) rfl ?_ ?_
  · change _ ≫ ((ρ_ (F.line 1)).hom ⊗ₘ 𝟙 (𝟙_ M)) ≫ (ρ_ (F.line 1)).hom = _
    refine congrArg (_ ≫ ·) ?_
    monoidal
  · change _ ≫ (𝟙 (F.line 1) ⊗ₘ (λ_ (𝟙_ M)).hom) ≫ (ρ_ (F.line 1)).hom = _
    refine congrArg (_ ≫ ·) ?_
    monoidal

theorem AssociatorSigns.second' {f : x ⟶ x} {g : y ⟶ y} {k : z ⟶ z} (p : Hom.obj f ⟶ 𝟙_ M)
    (q : Hom.obj g ⟶ F.line 1) (r : Hom.obj k ⟶ 𝟙_ M) :
    SquarePasses (Z := F.line 1) (sign (κ₂ x.elt y.elt z.elt))
      (((p ⊗ₘ q) ⊗ₘ r) ≫ (⊗𝟙 : (𝟙_ M ⊗ F.line 1) ⊗ 𝟙_ M ≅ F.line 1).hom)
      ((p ⊗ₘ (q ⊗ₘ r)) ≫ (⊗𝟙 : 𝟙_ M ⊗ (F.line 1 ⊗ 𝟙_ M) ≅ F.line 1).hom)
      ((withAssociator a).assocNat f g k) := by
  refine SquarePasses.congr (SquarePasses.map₂ a.hom (f := (f ×ₘ g) ×ₘ k)
    (f' := (𝟙 x ×ₘ loop F y) ×ₘ 𝟙 z) (h.second x y z) ((p ×ₘ q) ×ₘ r)) rfl ?_ ?_
  · change _ ≫ ((λ_ (F.line 1)).hom ⊗ₘ 𝟙 (𝟙_ M)) ≫ (ρ_ (F.line 1)).hom = _
    refine congrArg (_ ≫ ·) ?_
    monoidal
  · change _ ≫ (𝟙 (𝟙_ M) ⊗ₘ (ρ_ (F.line 1)).hom) ≫ (λ_ (F.line 1)).hom = _
    refine congrArg (_ ≫ ·) ?_
    monoidal

theorem AssociatorSigns.third' {f : x ⟶ x} {g : y ⟶ y} {k : z ⟶ z} (p : Hom.obj f ⟶ 𝟙_ M)
    (q : Hom.obj g ⟶ 𝟙_ M) (r : Hom.obj k ⟶ F.line 1) :
    SquarePasses (Z := F.line 1) (sign (κ₃ x.elt y.elt z.elt))
      (((p ⊗ₘ q) ⊗ₘ r) ≫ (⊗𝟙 : (𝟙_ M ⊗ 𝟙_ M) ⊗ F.line 1 ≅ F.line 1).hom)
      ((p ⊗ₘ (q ⊗ₘ r)) ≫ (⊗𝟙 : 𝟙_ M ⊗ (𝟙_ M ⊗ F.line 1) ≅ F.line 1).hom)
      ((withAssociator a).assocNat f g k) := by
  refine SquarePasses.congr (SquarePasses.map₂ a.hom (f := (f ×ₘ g) ×ₘ k)
    (f' := (𝟙 x ×ₘ 𝟙 y) ×ₘ loop F z) (h.third x y z) ((p ×ₘ q) ×ₘ r)) rfl ?_ ?_
  · change _ ≫ ((λ_ (𝟙_ M)).hom ⊗ₘ 𝟙 (F.line 1)) ≫ (λ_ (F.line 1)).hom = _
    refine congrArg (_ ≫ ·) ?_
    monoidal
  · change _ ≫ (𝟙 (𝟙_ M) ⊗ₘ (λ_ (F.line 1)).hom) ≫ (λ_ (F.line 1)).hom = _
    refine congrArg (_ ≫ ·) ?_
    monoidal

end

/-- The scalars of the two sides of the pentagon agree. -/
theorem pentagon_unique [TensorCat.IsFusion ℂ M] (π : Bicategory.Pentagonator (withAssociator a))
    {f : x ⟶ x} {g : y ⟶ y} {k : z ⟶ z} {l : t ⟶ t} {s s' : ℂ}
    {u u' : Hom.obj ((withAssociator a).tensorHom ((withAssociator a).tensorHom
      ((withAssociator a).tensorHom f g) k) l) ⟶ F.line 1}
    {v v' : Hom.obj ((withAssociator a).tensorHom f ((withAssociator a).tensorHom g
      ((withAssociator a).tensorHom k l))) ⟶ F.line 1}
    (e : Hom.obj ((withAssociator a).tensorHom ((withAssociator a).tensorHom
      ((withAssociator a).tensorHom f g) k) l) ≅ F.line 1)
    (hs : SquarePasses s u v ((withAssociator a).pentagonSourceNat f g k l))
    (hs' : SquarePasses s' u' v' ((withAssociator a).pentagonTargetNat f g k l)) 
    (hu : u = e.hom) (hu' : u' = e.hom) (hv : v = v') : s = s' := by
  subst hu hu' hv
  have := TensorCat.IsFusion.simple_unit ℂ M
  have hA (p q r : FermionDelooping F c) :=
    isInvertible_obj (FurtherNotions.UnitUnique.isEquivalence_assocApp (S := withAssociator a) p q r)
  exact Passes.unique (hs.conj (π.app x y z t) (π.naturality f g k l)) hs' fun hz =>
    TensorCat.not_isInvertible_of_isZero hz (id_nonzero _)
      (F.isInvertible.tensor ((hA _ _ _).tensor (hA _ _ _)))

variable [TensorCat.IsFusion ℂ M] (π : Bicategory.Pentagonator (withAssociator a))

include h π

theorem AssociatorSigns.pentagon_first (x y z t : FermionDelooping F c) :
    κ₁ x.elt y.elt z.elt + κ₁ x.elt (y.elt * z.elt) t.elt =
      κ₁ (x.elt * y.elt) z.elt t.elt + κ₁ x.elt y.elt (z.elt * t.elt) := by
  have h₁ := tensor_one a (h.first' (f := loop F x) (g := 𝟙 y) (k := 𝟙 z) (𝟙 (F.line 1))
    (𝟙 (𝟙_ M)) (𝟙 (𝟙_ M))) t
  have h₂ := h.first' (f := loop F x) (g := (withAssociator a).tensorHom (𝟙 y) (𝟙 z)) (k := 𝟙 t)
    (𝟙 (F.line 1)) (λ_ (𝟙_ M)).hom (𝟙 (𝟙_ M))
  have h₃ := ((SquarePasses.idNat (loop F x)).tensorNat a (assoc_one a y z t)
    (braiding_unit_inv _)).comp (ρ_ (F.line 1)).hom
  have h₄ := h.first' (f := (withAssociator a).tensorHom (loop F x) (𝟙 y)) (g := 𝟙 z) (k := 𝟙 t)
    (ρ_ (F.line 1)).hom (𝟙 (𝟙_ M)) (𝟙 (𝟙_ M))
  have h₅ := h.first' (f := loop F x) (g := 𝟙 y) (k := (withAssociator a).tensorHom (𝟙 z) (𝟙 t))
    (𝟙 (F.line 1)) (𝟙 (𝟙_ M)) (λ_ (𝟙_ M)).hom
  have e := pentagon_unique π (f := loop F x) (g := 𝟙 y) (k := 𝟙 z) (l := 𝟙 t)
    (⊗𝟙 : ((F.line 1 ⊗ 𝟙_ M) ⊗ 𝟙_ M) ⊗ 𝟙_ M ≅ F.line 1)
    (h₁.pasteNat (h₂.pasteNat h₃ (by monoidal)) (by monoidal)) (h₄.pasteNat h₅ (by monoidal)) (by monoidal)
    (by monoidal) (by monoidal)
  rw [mul_one, mul_one, mul_one, ← sign_add, ← sign_add] at e
  exact sign_injective e

theorem AssociatorSigns.pentagon_second (x y z t : FermionDelooping F c) :
    κ₂ x.elt y.elt z.elt + κ₂ x.elt (y.elt * z.elt) t.elt + κ₁ y.elt z.elt t.elt =
      κ₁ (x.elt * y.elt) z.elt t.elt + κ₂ x.elt y.elt (z.elt * t.elt) := by
  have h₁ := tensor_one a (h.second' (f := 𝟙 x) (g := loop F y) (k := 𝟙 z) (𝟙 (𝟙_ M))
    (𝟙 (F.line 1)) (𝟙 (𝟙_ M))) t
  have h₂ := h.second' (f := 𝟙 x) (g := (withAssociator a).tensorHom (loop F y) (𝟙 z)) (k := 𝟙 t)
    (𝟙 (𝟙_ M)) (ρ_ (F.line 1)).hom (𝟙 (𝟙_ M))
  have h₃ := one_tensor a (h.first' (f := loop F y) (g := 𝟙 z) (k := 𝟙 t) (𝟙 (F.line 1))
    (𝟙 (𝟙_ M)) (𝟙 (𝟙_ M))) x
  have h₄ := h.first' (f := (withAssociator a).tensorHom (𝟙 x) (loop F y)) (g := 𝟙 z) (k := 𝟙 t)
    (λ_ (F.line 1)).hom (𝟙 (𝟙_ M)) (𝟙 (𝟙_ M))
  have h₅ := h.second' (f := 𝟙 x) (g := loop F y) (k := (withAssociator a).tensorHom (𝟙 z) (𝟙 t))
    (𝟙 (𝟙_ M)) (𝟙 (F.line 1)) (λ_ (𝟙_ M)).hom
  have e := pentagon_unique π (f := 𝟙 x) (g := loop F y) (k := 𝟙 z) (l := 𝟙 t)
    (⊗𝟙 : ((𝟙_ M ⊗ F.line 1) ⊗ 𝟙_ M) ⊗ 𝟙_ M ≅ F.line 1)
    (h₁.pasteNat (h₂.pasteNat h₃ (by monoidal)) (by monoidal)) (h₄.pasteNat h₅ (by monoidal)) (by monoidal)
    (by monoidal) (by monoidal)
  rw [← mul_assoc, ← sign_add, ← sign_add, ← sign_add] at e
  exact sign_injective e

theorem AssociatorSigns.pentagon_third (x y z t : FermionDelooping F c) :
    κ₃ x.elt y.elt z.elt + κ₂ x.elt (y.elt * z.elt) t.elt + κ₂ y.elt z.elt t.elt =
      κ₂ (x.elt * y.elt) z.elt t.elt + κ₃ x.elt y.elt (z.elt * t.elt) := by
  have h₁ := tensor_one a (h.third' (f := 𝟙 x) (g := 𝟙 y) (k := loop F z) (𝟙 (𝟙_ M))
    (𝟙 (𝟙_ M)) (𝟙 (F.line 1))) t
  have h₂ := h.second' (f := 𝟙 x) (g := (withAssociator a).tensorHom (𝟙 y) (loop F z)) (k := 𝟙 t)
    (𝟙 (𝟙_ M)) (λ_ (F.line 1)).hom (𝟙 (𝟙_ M))
  have h₃ := one_tensor a (h.second' (f := 𝟙 y) (g := loop F z) (k := 𝟙 t) (𝟙 (𝟙_ M))
    (𝟙 (F.line 1)) (𝟙 (𝟙_ M))) x
  have h₄ := h.second' (f := (withAssociator a).tensorHom (𝟙 x) (𝟙 y)) (g := loop F z) (k := 𝟙 t)
    (λ_ (𝟙_ M)).hom (𝟙 (F.line 1)) (𝟙 (𝟙_ M))
  have h₅ := h.third' (f := 𝟙 x) (g := 𝟙 y) (k := (withAssociator a).tensorHom (loop F z) (𝟙 t))
    (𝟙 (𝟙_ M)) (𝟙 (𝟙_ M)) (ρ_ (F.line 1)).hom
  have e := pentagon_unique π (f := 𝟙 x) (g := 𝟙 y) (k := loop F z) (l := 𝟙 t)
    (⊗𝟙 : ((𝟙_ M ⊗ 𝟙_ M) ⊗ F.line 1) ⊗ 𝟙_ M ≅ F.line 1)
    (h₁.pasteNat (h₂.pasteNat h₃ (by monoidal)) (by monoidal)) (h₄.pasteNat h₅ (by monoidal)) (by monoidal)
    (by monoidal) (by monoidal)
  rw [← mul_assoc, ← sign_add, ← sign_add, ← sign_add] at e
  exact sign_injective e

theorem AssociatorSigns.pentagon_fourth (hc : c.elt ≠ 1) (x y z t : FermionDelooping F c) :
    κ₃ x.elt (y.elt * z.elt) t.elt + κ₃ y.elt z.elt t.elt =
      κ₃ (x.elt * y.elt) z.elt t.elt + κ₃ x.elt y.elt (z.elt * t.elt) := by
  have h₁ := ((assoc_one a x y z).tensorNat a (SquarePasses.idNat (loop F t))
    (braiding_inv hc _ (mul_assoc x.elt y.elt z.elt))).comp (λ_ (F.line 1)).hom
  have h₂ := h.third' (f := 𝟙 x) (g := (withAssociator a).tensorHom (𝟙 y) (𝟙 z)) (k := loop F t)
    (𝟙 (𝟙_ M)) (λ_ (𝟙_ M)).hom (𝟙 (F.line 1))
  have h₃ := one_tensor a (h.third' (f := 𝟙 y) (g := 𝟙 z) (k := loop F t) (𝟙 (𝟙_ M))
    (𝟙 (𝟙_ M)) (𝟙 (F.line 1))) x
  have h₄ := h.third' (f := (withAssociator a).tensorHom (𝟙 x) (𝟙 y)) (g := 𝟙 z) (k := loop F t)
    (λ_ (𝟙_ M)).hom (𝟙 (𝟙_ M)) (𝟙 (F.line 1))
  have h₅ := h.third' (f := 𝟙 x) (g := 𝟙 y) (k := (withAssociator a).tensorHom (𝟙 z) (loop F t))
    (𝟙 (𝟙_ M)) (𝟙 (𝟙_ M)) (λ_ (F.line 1)).hom
  have e := pentagon_unique π (f := 𝟙 x) (g := 𝟙 y) (k := 𝟙 z) (l := loop F t)
    (⊗𝟙 : ((𝟙_ M ⊗ 𝟙_ M) ⊗ 𝟙_ M) ⊗ F.line 1 ≅ F.line 1)
    (h₁.pasteNat (h₂.pasteNat h₃ (by monoidal)) (by monoidal)) (h₄.pasteNat h₅ (by monoidal)) (by monoidal)
    (by monoidal) (by monoidal)
  rw [one_mul, one_mul, one_mul, ← sign_add, ← sign_add] at e
  exact sign_injective e

/-- **A pentagonator relates the signs of an associator.** -/
theorem AssociatorSigns.pentagon (hc : c.elt ≠ 1) (x y z t : K) :
    κ₁ x y z + κ₁ x (y * z) t = κ₁ (x * y) z t + κ₁ x y (z * t) ∧
      κ₂ x y z + κ₂ x (y * z) t + κ₁ y z t = κ₁ (x * y) z t + κ₂ x y (z * t) ∧
      κ₃ x y z + κ₂ x (y * z) t + κ₂ y z t = κ₂ (x * y) z t + κ₃ x y (z * t) ∧
      κ₃ x (y * z) t + κ₃ y z t = κ₃ (x * y) z t + κ₃ x y (z * t) :=
  ⟨h.pentagon_first π ⟨x⟩ ⟨y⟩ ⟨z⟩ ⟨t⟩, h.pentagon_second π ⟨x⟩ ⟨y⟩ ⟨z⟩ ⟨t⟩,
    h.pentagon_third π ⟨x⟩ ⟨y⟩ ⟨z⟩ ⟨t⟩, h.pentagon_fourth π hc ⟨x⟩ ⟨y⟩ ⟨z⟩ ⟨t⟩⟩

end FermionDelooping

end FurtherProofs.EmergentFermions
