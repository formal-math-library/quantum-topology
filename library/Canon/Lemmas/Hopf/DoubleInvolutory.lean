/-
The Drinfeld double of an involutory Hopf algebra: involutivity, dimension, semisimplicity, and
the simple modules pulled back along a surjective algebra map.
-/
import Canon.Hopf.Integral
import Canon.Hopf.DrinfeldDoubleHopfAlgebra
import Canon.Lemmas.Hopf.GroupDouble
import Canon.Lemmas.Hopf.Maschke
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# The double of an involutory Hopf algebra

Let `H` be a finite-dimensional Hopf algebra over a field `k`.

* `Hopf.DrinfeldDouble.finrank_eq_sq`: `dim D(H) = (dim H) ^ 2`.
* `Hopf.DrinfeldDouble.isInvolutory`: if `S² = id` on `H`, then the same holds on `D(H)`.
* `Hopf.DrinfeldDouble.isSemisimpleRing_of_isInvolutory`: if moreover `dim H ≠ 0` in `k`, the
  double is semisimple.

A fact about dimensions of simple modules is added.

* `IsSimpleModule.finrank_dvd_of_surjective`: a divisibility for the simple modules of an algebra
  holds for the simple modules of its quotients.
-/

namespace Hopf.DrinfeldDouble

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The Drinfeld double has the dimension of `H* ⊗ H`, the square of the dimension of `H`. -/
theorem finrank_eq_sq :
    Module.finrank k (DrinfeldDouble k H) = Module.finrank k H ^ 2 := by
  have h1 : Module.finrank k (DrinfeldDouble k H) =
      Module.finrank k (Dual k H) * Module.finrank k H :=
    Module.finrank_tensorProduct
  rw [h1, (Dual.linearEquiv k H).finrank_eq, Subspace.dual_finrank_eq, sq]

/-- The Drinfeld double of an involutory Hopf algebra is involutory. -/
theorem isInvolutory (hS : IsInvolutory k H) : IsInvolutory k (DrinfeldDouble k H) :=
  antipode_antipode_of_involutory k H hS

/-- The Drinfeld double of an involutory Hopf algebra whose dimension is not zero in the field is
a semisimple ring. -/
theorem isSemisimpleRing_of_isInvolutory (hS : IsInvolutory k H)
    (hd : (Module.finrank k H : k) ≠ 0) : IsSemisimpleRing (DrinfeldDouble k H) := by
  refine Hopf.isSemisimpleRing_of_involutive (k := k) (isInvolutory k H hS) ?_
  rw [finrank_eq_sq, Nat.cast_pow]
  exact pow_ne_zero 2 hd

end Hopf.DrinfeldDouble

namespace IsSimpleModule

universe u v v' w

variable {k : Type u} {D : Type v} {A : Type v'} [Field k] [Ring D] [Ring A] [Algebra k D]
  [Algebra k A]

/-- If `φ : D → A` is a surjective algebra map and the dimensions of the simple `D`-modules in a
universe divide a number `n`, then so do those of the simple `A`-modules in that universe: the
latter are simple over `D`, with the same vector space structure. -/
theorem finrank_dvd_of_surjective (φ : D →ₐ[k] A) (hφ : Function.Surjective φ) {n : ℕ}
    (h : ∀ (V : Type w) [AddCommGroup V] [Module k V] [Module D V] [IsScalarTower k D V],
      IsSimpleModule D V → Module.finrank k V ∣ n)
    (V : Type w) [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
    (hV : IsSimpleModule A V) : Module.finrank k V ∣ n := by
  let : Module D V := Module.compHom V φ.toRingHom
  have hsmul : ∀ (d : D) (x : V), d • x = φ d • x := fun d x => rfl
  have : IsScalarTower k D V := ⟨fun c d x => by rw [hsmul, hsmul, map_smul, smul_assoc]⟩
  have : RingHomSurjective φ.toRingHom := ⟨hφ⟩
  let e : V →ₛₗ[φ.toRingHom] V :=
    { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact h V ((LinearMap.isSimpleModule_iff_of_bijective e Function.bijective_id).2 hV)

end IsSimpleModule
