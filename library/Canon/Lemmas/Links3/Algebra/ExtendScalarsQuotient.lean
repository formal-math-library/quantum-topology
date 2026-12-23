import Canon.Lemmas.Algebra.ExtendScalars
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Extension of scalars to a quotient ring

If the ring homomorphism `π : A → B` is onto with the kernel `I`, then the extension of scalars
`B ⊗ M` of an `A`-module `M` is the quotient `M / I M`.

## Main results

* `Published3.ExtendScalars.mk_surjective`: every element has the form `1 ⊗ m`.
* `Published3.ExtendScalars.mk_eq_zero_iff`: the element `1 ⊗ m` is zero exactly if `m` is in `I M`.
-/

universe u

namespace Published3.ExtendScalars

variable {A B : Type u} [Ring A] [Ring B] {π : A →+* B} (hπ : Function.Surjective π)
  {M : Type*} [AddCommGroup M] [Module A M]

include hπ

/-- Every element of `B ⊗ M` has the form `1 ⊗ m`. -/
theorem mk_surjective : Function.Surjective (ExtendScalars.mk π (M := M)) := fun x => by
  induction x using ExtendScalars.induction_on with
  | h0 => exact ⟨0, map_zero _⟩
  | hmk b m =>
    obtain ⟨a, rfl⟩ := hπ b
    exact ⟨a • m, ExtendScalars.mk_smul π a m⟩
  | hadd x y hx hy =>
    obtain ⟨m, rfl⟩ := hx
    obtain ⟨n, rfl⟩ := hy
    exact ⟨m + n, map_add _ _ _⟩

/-- The element `1 ⊗ m` is zero exactly if `m` is in `I M`. -/
theorem mk_eq_zero_iff {m : M} :
    ExtendScalars.mk π m = 0 ↔ m ∈ RingHom.ker π • (⊤ : Submodule A M) := by
  constructor
  · intro h
    let e := π.quotientKerEquivOfSurjective hπ
    let := Module.compHom (M ⧸ RingHom.ker π • (⊤ : Submodule A M))
      (e.symm : B →+* A ⧸ RingHom.ker π)
    have h1 := ExtendScalars.lift_mk π
      (Submodule.mkQ (RingHom.ker π • (⊤ : Submodule A M))).toAddMonoidHom
      (fun a m => by
        change _ = e.symm (π a) • Submodule.Quotient.mk m
        rw [RingHom.quotientKerEquivOfSurjective_symm_apply]
        rfl) m
    rw [h, map_zero] at h1
    exact (Submodule.Quotient.mk_eq_zero _).1 h1.symm
  · intro h
    induction h using Submodule.smul_induction_on' with
    | smul a ha m _ => rw [ExtendScalars.mk_smul, RingHom.mem_ker.1 ha, zero_smul]
    | add x _ y _ hx hy => rw [map_add, hx, hy, add_zero]

end Published3.ExtendScalars
