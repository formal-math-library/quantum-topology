/-
Abstract crystals of a root datum in the two forms.
-/
import Canon.Crystal.Tensor
import Canon.Other.Proofs.QuantumGroup.Crystal.Abstract

/-!
# Abstract crystals over a root datum

`Canon.Crystal R B` is a crystal on the set `B` over a root datum `R`; `AbstractCrystal α h B` is a
crystal for arbitrary simple roots `α` and pairings `h` with the simple coroots.  The first is the
second for the simple roots and coroots of `R`: the two structures consist of the same maps, and
they ask for the same axioms.  Isomorphisms, the crystals induced on subsets and tensor products
agree as well.

## Main definitions

* `Published2.Links.Crystals.crystalEquiv R B`: the two kinds of crystals on `B` correspond.
* `Published2.Links.Crystals.crystalIsoEquiv C₁ C₂`: the two kinds of isomorphisms correspond.

## Main statements

* `Published2.Links.Crystals.crystalEquiv_restrict`: the two crystals induced on a subset agree.
* `Published2.Links.Crystals.crystalEquiv_tensor`: the two tensor products agree.
-/

namespace Published2.Links.Crystals

variable {I X : Type*} {D : Canon.CartanDatum I} [AddCommGroup X] (R : Canon.RootDatum D X)

/-- The pairings of the weights with the simple coroots of a root datum, as additive maps. -/
def corootHom (i : I) : X →+ ℤ :=
  (R.coroot i).toAddMonoidHom

/-- In the integers with `-∞` adjoined, `x` is `y` less one exactly when `y` is `x` and one. -/
private theorem eq_add_neg_one_iff (x y : WithBot ℤ) :
    x = y + ((-1 : ℤ) : WithBot ℤ) ↔ x + 1 = y := by
  have h₁ : ((-1 : ℤ) : WithBot ℤ) + 1 = 0 := rfl
  have h₂ : 1 + ((-1 : ℤ) : WithBot ℤ) = 0 := rfl
  constructor
  · rintro rfl
    rw [add_assoc, h₁, add_zero]
  · rintro rfl
    rw [add_assoc, h₂, add_zero]

/-- The crystals on a set `B` over a root datum `R` are the abstract crystals on `B` for the simple
roots of `R` and the pairings with its simple coroots.  The bijection changes none of the maps `wt`,
`ε_i`, `φ_i`, `ẽ_i` and `f̃_i` of a crystal. -/
def crystalEquiv (B : Type*) :
    Canon.Crystal R B ≃ AbstractCrystal R.root (corootHom R) B where
  toFun C :=
    { wt := C.wt
      ε := C.eps
      φ := C.phi
      e := C.e
      f := C.f
      φ_eq_ε_add := C.phi_eq
      wt_of_e := fun _ _ _ h => C.wt_e h
      ε_of_e := fun _ _ _ h => (eq_add_neg_one_iff _ _).1 (C.eps_e h)
      φ_of_e := fun _ _ _ h => C.phi_e h
      wt_of_f := fun _ _ _ h => C.wt_f h
      ε_of_f := fun _ _ _ h => C.eps_f h
      φ_of_f := fun _ _ _ h => (eq_add_neg_one_iff _ _).1 (C.phi_f h)
      f_eq_some_iff := C.f_eq_some_iff
      e_eq_none_of_φ := fun _ _ h => C.e_of_phi_eq_bot h
      f_eq_none_of_φ := fun _ _ h => C.f_of_phi_eq_bot h }
  invFun C :=
    { wt := C.wt
      eps := C.ε
      phi := C.φ
      e := C.e
      f := C.f
      phi_eq := C.φ_eq_ε_add
      wt_e := fun i b b' h => C.wt_of_e i b b' h
      eps_e := fun i b b' h => (eq_add_neg_one_iff _ _).2 (C.ε_of_e i b b' h)
      phi_e := fun i b b' h => C.φ_of_e i b b' h
      wt_f := fun i b b' h => C.wt_of_f i b b' h
      eps_f := fun i b b' h => C.ε_of_f i b b' h
      phi_f := fun i b b' h => (eq_add_neg_one_iff _ _).2 (C.φ_of_f i b b' h)
      f_eq_some_iff := C.f_eq_some_iff
      e_of_phi_eq_bot := fun i b h => C.e_eq_none_of_φ i b h
      f_of_phi_eq_bot := fun i b h => C.f_eq_none_of_φ i b h }
  left_inv _ := rfl
  right_inv _ := rfl

section

variable {R} {B B₁ B₂ : Type*} (C : Canon.Crystal R B)

/-- The two forms of a crystal have the same weights. -/
@[simp]
theorem crystalEquiv_wt : (crystalEquiv R B C).wt = C.wt := rfl

/-- The two forms of a crystal have the same maps `ε_i`. -/
@[simp]
theorem crystalEquiv_ε : (crystalEquiv R B C).ε = C.eps := rfl

/-- The two forms of a crystal have the same maps `φ_i`. -/
@[simp]
theorem crystalEquiv_φ : (crystalEquiv R B C).φ = C.phi := rfl

/-- The two forms of a crystal have the same operators `ẽ_i`. -/
@[simp]
theorem crystalEquiv_e : (crystalEquiv R B C).e = C.e := rfl

/-- The two forms of a crystal have the same operators `f̃_i`. -/
@[simp]
theorem crystalEquiv_f : (crystalEquiv R B C).f = C.f := rfl

/-- The crystal induced on a subset is the same in the two forms. -/
theorem crystalEquiv_restrict (s : Set B) :
    crystalEquiv R s (C.restrict s) = (crystalEquiv R B C).restrict s :=
  rfl

/-- The tensor product of two crystals is the same in the two forms. -/
theorem crystalEquiv_tensor (C₁ : Canon.Crystal R B₁) (C₂ : Canon.Crystal R B₂) :
    crystalEquiv R (B₁ × B₂) (C₁.tensor C₂) =
      (crystalEquiv R B₁ C₁).tensor (crystalEquiv R B₂ C₂) :=
  rfl

/-- The isomorphisms between two crystals over a root datum are the bijections that are isomorphisms
of the corresponding abstract crystals. -/
def crystalIsoEquiv (C₁ : Canon.Crystal R B₁) (C₂ : Canon.Crystal R B₂) :
    C₁.Iso C₂ ≃
      {ψ : B₁ ≃ B₂ // AbstractCrystal.IsIso (crystalEquiv R B₁ C₁) (crystalEquiv R B₂ C₂) ψ} where
  toFun ψ := ⟨ψ.toEquiv, ψ.wt_apply, ψ.eps_apply, ψ.phi_apply, ψ.e_apply, ψ.f_apply⟩
  invFun ψ := ⟨ψ.1, ψ.2.1, ψ.2.2.1, ψ.2.2.2.1, ψ.2.2.2.2.1, ψ.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The two forms of an isomorphism of crystals have the same bijection of the underlying sets. -/
@[simp]
theorem coe_crystalIsoEquiv (C₁ : Canon.Crystal R B₁) (C₂ : Canon.Crystal R B₂) (ψ : C₁.Iso C₂) :
    (crystalIsoEquiv C₁ C₂ ψ : B₁ ≃ B₂) = ψ.toEquiv :=
  rfl

end

end Published2.Links.Crystals
