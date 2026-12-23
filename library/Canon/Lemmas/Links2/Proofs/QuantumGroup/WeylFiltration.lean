/-
Dual Weyl filtrations at a value of the parameter in the two parts of the library.
-/
import Canon.Bridge.Proofs.Algebra.SubmoduleTransport
import Canon.Lemmas.Links2.Proofs.QuantumGroup.WeylModule
import Canon.Other.Proofs.QuantumGroup.Tilting
import Canon.Tilting.Basic

/-!
# Dual Weyl filtrations at a value of the parameter

For every Cartan datum and every unit `ζ` of a field of characteristic zero the specialised Lusztig
form is the restricted quantum group at `ζ`, by `Published2.Links.QuantumGroup.specialisation`. A
module has a dual Weyl filtration over the one exactly when it has one over the other.

## Main statements

* `Published2.Links.QuantumGroup.hasDualWeylFiltration_iff`
-/

noncomputable section

namespace Published2.Links.QuantumGroup

open _root_.QuantumGroup
open Canon (LusztigSpecialisation)
open Submodule (transportEquiv)

variable {I : Type*} (D : Canon.CartanDatum I) {k : Type*} [Field k] [CharZero k] (ζ : kˣ)
  {V : Type*} [AddCommGroup V] [Module k V]
  [Module (RestrictedUq (RootDatum.rootLattice (cartanDatum D)) k ζ) V]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice (cartanDatum D)) k ζ) V]
  [Module (LusztigSpecialisation D ζ) V] [IsScalarTower k (LusztigSpecialisation D ζ) V]
  (h : ∀ (u : RestrictedUq (RootDatum.rootLattice (cartanDatum D)) k ζ) (v : V),
    specialisation D ζ u • v = u • v)

include h

/-- A subquotient is the dual of a Weyl module of the restricted quantum group exactly when it is
the contragredient of the Weyl module of the proofs. -/
theorem nonempty_dualWeylModule_iff
    (N M : Submodule (RestrictedUq (RootDatum.rootLattice (cartanDatum D)) k ζ) V) (n : I → ℕ) :
    Nonempty ((M ⧸ N.submoduleOf M)
        ≃ₗ[RestrictedUq (RootDatum.rootLattice (cartanDatum D)) k ζ]
          Tilting.DualWeylModule (cartanDatum D) k ζ fun i => (n i : ℤ)) ↔
      Canon.IsContragredientOf k (LusztigSpecialisation D ζ)
        (transportEquiv (specialisation D ζ) h M ⧸
          (transportEquiv (specialisation D ζ) h N).submoduleOf
            (transportEquiv (specialisation D ζ) h M))
        (LusztigSpecialisation.WeylModule D ζ n) := by
  obtain ⟨e, he⟩ := Submodule.exists_transportQuotientEquiv _ h N M
  let w := weylModule D n ζ
  constructor
  · rintro ⟨f⟩
    refine ⟨e.symm.trans ((f.restrictScalars k).trans w.dualMap), fun a' x v => ?_⟩
    obtain ⟨a, rfl⟩ := (specialisation D ζ).surjective a'
    obtain ⟨y, rfl⟩ := e.surjective x
    let φ : Tilting.DualWeylModule (cartanDatum D) k ζ (fun i => (n i : ℤ)) →
      Module.Dual k (Tilting.WeylModule (cartanDatum D) k ζ fun i => (n i : ℤ)) := id
    rw [← he, ← specialisation_antipode]
    change φ (f (e.symm (e (a • y)))) (w v) =
      φ (f (e.symm (e y))) (w (specialisation D ζ (HopfAlgebra.antipode k a) • v))
    rw [e.symm_apply_apply, e.symm_apply_apply, map_smul f, weylModule_smul]
    rfl
  · rintro ⟨g, hg⟩
    let f : (M ⧸ N.submoduleOf M) ≃ₗ[k]
        Tilting.DualWeylModule (cartanDatum D) k ζ fun i => (n i : ℤ) :=
      e.trans (g.trans w.symm.dualMap)
    refine ⟨{ f.toAddEquiv with map_smul' := fun a x => ?_ }⟩
    refine LinearMap.ext fun v => ?_
    change g (e (a • x)) (w.symm v) = g (e x) (w.symm (HopfAlgebra.antipode k a • v))
    rw [he, hg, ← specialisation_antipode]
    refine congrArg (g (e x)) (w.injective ?_)
    rw [weylModule_smul, w.apply_symm_apply, w.apply_symm_apply]

/-- **Dual Weyl filtrations.** A module has a dual Weyl filtration over the restricted quantum group
exactly when it has one over the specialised Lusztig form. -/
theorem hasDualWeylFiltration_iff :
    Tilting.HasDualWeylFiltration (cartanDatum D) k ζ V ↔
      LusztigSpecialisation.HasDualWeylFiltration D ζ V := by
  let T := transportEquiv (specialisation D ζ) (V := V) h
  constructor
  · rintro ⟨m, F, h0, hm, hle, hstep⟩
    refine ⟨m, fun j => T (F j), (congrArg T h0).trans T.map_bot, (congrArg T hm).trans T.map_top,
      fun j => ⟨T.monotone (hle j), ?_⟩⟩
    obtain ⟨⟨x, hx⟩, hiso⟩ := hstep j
    obtain ⟨n, rfl⟩ : ∃ n : I → ℕ, (fun i => (n i : ℤ)) = x :=
      ⟨fun i => (x i).toNat, funext fun i => Int.toNat_of_nonneg (hx i)⟩
    exact ⟨n, (nonempty_dualWeylModule_iff D ζ h _ _ n).1 hiso⟩
  · rintro ⟨m, S, h0, hm, hstep⟩
    obtain ⟨F, rfl⟩ : ∃ F, (fun j => T (F j)) = S :=
      ⟨fun j => T.symm (S j), funext fun j => T.apply_symm_apply _⟩
    refine ⟨m, F, (map_eq_bot_iff T).1 h0, (map_eq_top_iff T).1 hm,
      fun j => T.le_iff_le.1 (hstep j).1, fun j => ?_⟩
    obtain ⟨n, hn⟩ := (hstep j).2
    exact ⟨⟨_, fun i => Int.natCast_nonneg (n i)⟩, (nonempty_dualWeylModule_iff D ζ h _ _ n).2 hn⟩

end Published2.Links.QuantumGroup
