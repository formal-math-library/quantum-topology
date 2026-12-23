/-
Finite-dimensional representations of a simple Lie algebra.
-/
import Canon.Lemmas.Lie.ReductiveDecomposition
import Mathlib.Algebra.Lie.Basis.Basic
import Mathlib.Algebra.Lie.CartanCriterion

/-!
# Finite-dimensional representations

Stable subspaces of a finite-dimensional representation of a simple Lie algebra have stable
complements, so a surjective map of representations is surjective on invariants.

## Main results

* `LieHom.exists_isCompl_stable`: complete reducibility.
* `LieHom.exists_invariant`: invariants lift along surjective maps.
* `LieAlgebra.Basis.exists_nat_of_highest`: the weights of highest weight vectors.
-/

open LieAlgebra Module

attribute [local instance 100] LieRing.ofAssociativeRing

section Reducible

variable {k g W : Type*} [Field k] [CharZero k] [LieRing g] [LieAlgebra k g]
  [FiniteDimensional k g] [IsSimple k g] [AddCommGroup W] [Module k W]

/-- **Complete reducibility.** A stable subspace has a stable complement. -/
theorem LieHom.exists_isCompl_stable [FiniteDimensional k W] (R : g →ₗ⁅k⁆ Module.End k W)
    {U : Submodule k W} (hU : ∀ x, ∀ w ∈ U, R x w ∈ U) :
    ∃ U', IsCompl U U' ∧ ∀ x, ∀ w ∈ U', R x w ∈ U' := by
  let _ : LieRingModule g W := LieRingModule.compLieHom W R
  let _ : LieModule k g W := LieModule.compLieHom W R
  obtain ⟨U', h⟩ := IsKilling.exists_isCompl_lieSubmodule k g
    ({ U with lie_mem := fun {x w} hw => hU x w hw } : LieSubmodule k g W)
  exact ⟨U', LieSubmodule.isCompl_toSubmodule.2 h, fun x w hw => U'.lie_mem (x := x) hw⟩

/-- **Invariants lift** along a surjective map of representations. -/
theorem LieHom.exists_invariant {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {R : g →ₗ⁅k⁆ Module.End k W} {S : g →ₗ⁅k⁆ Module.End k V} {F : V →ₗ[k] W}
    (hF : Function.Surjective F) (h : ∀ x v, F (S x v) = R x (F v)) {w : W}
    (hw : ∀ x, R x w = 0) : ∃ v, F v = w ∧ ∀ x, S x v = 0 := by
  obtain ⟨C, hC, hst⟩ := S.exists_isCompl_stable (U := LinearMap.ker F) fun x v hv => by
    rw [LinearMap.mem_ker, h, LinearMap.mem_ker.1 hv, map_zero]
  obtain ⟨u, rfl⟩ := hF w
  obtain ⟨v, hv, c, hc, rfl⟩ := Submodule.mem_sup.1 (hC.sup_eq_top.ge (Submodule.mem_top (x := u)))
  rw [map_add, LinearMap.mem_ker.1 hv, zero_add] at hw ⊢
  exact ⟨c, rfl, fun x => Submodule.disjoint_def.1 hC.disjoint _
    (by rw [LinearMap.mem_ker, h, hw]) (hst x c hc)⟩

end Reducible

/-- The value of a coroot at a vector killed by its raising generator is a natural number `n`, and
the power `n + 1` of the lowering generator kills the vector. -/
theorem LieAlgebra.Basis.exists_nat_of_highest {ι k g W : Type*} [Finite ι] [Field k] [CharZero k]
    [LieRing g] [LieAlgebra k g] {H : LieSubalgebra k g} (c : Basis ι H) [AddCommGroup W]
    [Module k W] [FiniteDimensional k W] (R : g →ₗ⁅k⁆ Module.End k W) {w : W} (hw : w ≠ 0) {a : k}
    {i : ι} (he : R (c.e i) w = 0) (hh : R (c.h i) w = a • w) :
    ∃ n : ℕ, a = n ∧ (R (c.f i) ^ (n + 1)) w = 0 := by
  let _ : LieRingModule g W := LieRingModule.compLieHom W R
  let _ : LieModule k g W := LieModule.compLieHom W R
  have P : (c.sl2 i).HasPrimitiveVectorWith w a := ⟨hw, hh, he⟩
  obtain ⟨n, hn⟩ := P.exists_nat
  exact ⟨n, hn, P.pow_toEnd_f_eq_zero_of_eq_nat hn⟩
