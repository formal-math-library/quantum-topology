/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.RegularFunction

/-!
# Quotients of functions that are units

Two functions on a scheme that differ by a unit near each point differ by a unit, if one of them is
regular.

## Main results

* `AlgebraicGeometry.Scheme.IsRegularFunction.exists_units_of_cover`
-/

universe u

open CategoryTheory TopologicalSpace Opposite
open scoped nonZeroDivisors

namespace AlgebraicGeometry.Scheme

variable {X Z : Scheme.{u}} {φ ψ : Γ(X, ⊤)}

namespace IsRegularFunction

/-- A regular function can be cancelled. -/
theorem mul_left_cancel (h : IsRegularFunction φ) {U : X.Opens} {r s : Γ(X, U)}
    (e : X.presheaf.map (homOfLE le_top).op φ * r = X.presheaf.map (homOfLE le_top).op φ * s) :
    r = s := by
  refine TopCat.Presheaf.section_ext X.sheaf U r s fun x hx => ?_
  have h1 := congrArg (X.presheaf.germ U x hx) e
  rw [map_mul, map_mul, TopCat.Presheaf.germ_res_apply] at h1
  exact sub_eq_zero.1 (mem_nonZeroDivisors_iff_left.1 (h x) _
    ((mul_sub _ _ _).trans (sub_eq_zero.2 h1)))

/-- A regular function can be cancelled from global functions. -/
theorem eq_of_mul_eq (h : IsRegularFunction φ) {r s : Γ(X, ⊤)} (e : r * φ = s * φ) : r = s := by
  have h1 : X.presheaf.map (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op φ = φ :=
    ConcreteCategory.congr_hom (X.presheaf.map_id (op ⊤)) φ
  refine h.mul_left_cancel ?_
  rw [h1, mul_comm, e, mul_comm]

end IsRegularFunction

/-- **Functions that differ locally by a unit differ by a unit**, if one of them is regular. -/
theorem IsRegularFunction.exists_units (hψ : IsRegularFunction ψ)
    (h : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (u : Γ(X, U)ˣ),
      X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op φ =
        u * X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ψ) :
    ∃ u : Γ(X, ⊤)ˣ, φ = u * ψ := by
  choose U hU u hu using h
  have hres {V W : X.Opens} (i : W ≤ V) (s : Γ(X, ⊤)) :
      X.presheaf.map (homOfLE i).op (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s) =
        X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s :=
    ConcreteCategory.congr_hom (X.presheaf.map_comp (homOfLE (le_top : V ≤ ⊤)).op
      (homOfLE i).op).symm s
  obtain ⟨r, hr, -⟩ := X.sheaf.existsUnique_gluing' U ⊤ (fun x => homOfLE le_top)
    (fun x _ => Opens.mem_iSup.2 ⟨x, hU x⟩) (fun x => (u x).val) fun x y =>
      hψ.mul_left_cancel (by
        have hx := congrArg (X.presheaf.map (homOfLE (inf_le_left : U x ⊓ U y ≤ U x)).op) (hu x)
        have hy := congrArg (X.presheaf.map (homOfLE (inf_le_right : U x ⊓ U y ≤ U y)).op) (hu y)
        rw [map_mul, hres, hres] at hx hy
        exact (mul_comm _ _).trans (hx.symm.trans (hy.trans (mul_comm _ _))))
  replace hr : ∀ x, X.presheaf.map (homOfLE (le_top : U x ≤ ⊤)).op r = u x := hr
  obtain ⟨v, rfl⟩ : IsUnit r := X.toRingedSpace.isUnit_of_isUnit_germ ⊤ r fun x _ => by
    have h1 := (u x).isUnit.map (X.presheaf.germ (U x) x (hU x)).hom
    rw [← hr x] at h1
    exact (TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE le_top) x (hU x) r) ▸ h1
  refine ⟨v, X.sheaf.eq_of_locally_eq' U ⊤ (fun x => homOfLE le_top)
    (fun x _ => Opens.mem_iSup.2 ⟨x, hU x⟩) _ _ fun x => ?_⟩
  refine (hu x).trans (Eq.trans ?_ (map_mul (X.presheaf.map _).hom _ _).symm)
  exact congrArg (· * _) (hr x).symm

/-- The same for an open cover by schemes. -/
theorem IsRegularFunction.exists_units_of_cover (hψ : IsRegularFunction ψ)
    (h : ∀ x : X, ∃ (T : Scheme.{u}) (j : T ⟶ X) (_ : IsOpenImmersion j) (_ : x ∈ Set.range j)
      (u : Γ(T, ⊤)ˣ), j.appTop φ = u * j.appTop ψ) : ∃ u : Γ(X, ⊤)ˣ, φ = u * ψ := by
  refine hψ.exists_units fun x => ?_
  obtain ⟨T, j, hj, ⟨t, rfl⟩, u, hu⟩ := h x
  refine ⟨j ''ᵁ ⊤, ⟨t, trivial, rfl⟩, Units.map (j.appIso ⊤).inv.hom.toMonoidHom u, ?_⟩
  have key (s : Γ(X, ⊤)) : X.presheaf.map (homOfLE (le_top : j ''ᵁ ⊤ ≤ ⊤)).op s =
      (j.appIso ⊤).inv (j.appTop s) := by
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    exact (ConcreteCategory.congr_hom (j.appLE_appIso_inv (U := ⊤) (V := ⊤) le_top) s).symm
  rw [key, key, hu, map_mul]
  rfl

end AlgebraicGeometry.Scheme
