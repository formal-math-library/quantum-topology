/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Algebra/Lie/Basis/Base.lean
  Copyright (c) 2026 Oliver Nash. Authors: Oliver Nash
-/
import Canon.Lemmas.Lie.Sp4Chevalley
import Canon.Lemmas.Lie.SplitModels
import Mathlib.Algebra.Lie.Basis.Base
import Mathlib.Algebra.Lie.CartanCriterion

/-!
# The simple roots of `sp₄`

The symplectic Lie algebra `sp₄` of rational matrices with the Cartan subalgebra
`LieAlgebra.Sp4Chevalley.cartan` of its diagonal matrices: a semisimple Lie algebra of rank two,
of type `B₂ = C₂`, with a splitting Cartan subalgebra, the base of its root system given by the
Chevalley generators of `Canon.Lemmas.Lie.Sp4Chevalley`, and the root spaces of the generators.

## Main definitions and results

* `LieAlgebra.Sp4Chevalley.isCartanSubalgebra`, `LieAlgebra.Sp4Chevalley.isTriangularizable`: the
  diagonal matrices are a splitting Cartan subalgebra.
* `LieAlgebra.Sp4Chevalley.simpleRoot`: the simple roots `α_0` (short) and `α_1` (long), the
  weights of `e_0` and `e_1`; they are the support of the base `basis.base`.
* `LieAlgebra.Sp4Chevalley.e_mem_rootSpace`, `LieAlgebra.Sp4Chevalley.f_mem_rootSpace`: `e_i` is
  a root vector of `α_i` and `f_i` one of `-α_i`.
-/

namespace LieAlgebra.Sp4Chevalley

open LieSubalgebra LieModule

attribute [local instance] LieRing.ofAssociativeRing

/-- The diagonal matrices are a Cartan subalgebra of `sp₄`. -/
instance isCartanSubalgebra : cartan.IsCartanSubalgebra := basis.isCartanSubalgebra

/-- The members of the Cartan subalgebra of `sp₄` are diagonal matrices. -/
theorem apply_eq_zero_of_mem_cartan {x : LieAlgebra.Symplectic.sp (Fin 2) ℚ} (hx : x ∈ cartan)
    (i j : Fin 2 ⊕ Fin 2) (hij : i ≠ j) : x.1 i j = 0 := by
  have h1 : cartan.toSubmodule = Submodule.span ℚ (Set.range basis.h) := basis.coe_cartan_eq_span
  rw [← LieSubalgebra.mem_toSubmodule, h1] at hx
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨k, rfl⟩ := hv
    fin_cases k <;> exact spFour_apply_of_ne _ _ i j hij
  | zero => rfl
  | add v w _ _ hv hw =>
    change v.1 i j + w.1 i j = 0
    rw [hv, hw, add_zero]
  | smul c v _ hv =>
    change c • v.1 i j = 0
    rw [hv, smul_zero]

/-- The Cartan subalgebra of diagonal matrices of `sp₄` is splitting. -/
instance isTriangularizable :
    IsTriangularizable ℚ cartan (LieAlgebra.Symplectic.sp (Fin 2) ℚ) :=
  LieSubalgebra.isTriangularizable_of_diag_of_le (LieAlgebra.Symplectic.sp (Fin 2) ℚ) cartan
    fun _ hx i j hij => apply_eq_zero_of_mem_cartan hx i j hij

/-- The root vector `e_i` lies in the root space of the simple root `α_i`. -/
theorem e_mem_rootSpace (i : Fin 2) : e i ∈ rootSpace cartan (basis.baseSupp i) := by
  have h : basis.e i ∈ rootSpace cartan (basis.baseSupp i) :=
    (mem_genWeightSpace _ _ _).mpr fun ⟨z, hz⟩ ↦ ⟨1, by simp⟩
  exact h

/-- The root vector `f_i` lies in the root space of `-α_i`. -/
theorem f_mem_rootSpace (i : Fin 2) : f i ∈ rootSpace cartan (-basis.baseSupp i) := by
  have h : basis.f i ∈ rootSpace cartan (-basis.baseSupp i) :=
    (mem_genWeightSpace _ _ _).mpr fun ⟨z, hz⟩ ↦ ⟨1, by simp [← eq_neg_iff_add_eq_zero]⟩
  exact h

/-- The simple roots of `sp₄` for the base of its Chevalley generators: `α_0` (short) and `α_1`
(long), the weights of `e_0` and `e_1` for the diagonal matrices. -/
noncomputable def simpleRoot (i : Fin 2) : cartan.root := basis.baseSupportEquiv i

/-- The simple roots are the members of the base. -/
theorem simpleRoot_mem_support (i : Fin 2) : simpleRoot i ∈ basis.base.support :=
  (basis.baseSupportEquiv i).2

/-- The two simple roots are distinct. -/
theorem simpleRoot_injective : Function.Injective simpleRoot := fun _ _ h =>
  basis.baseSupportEquiv.injective (Subtype.ext h)

/-- The simple root `α_i` is the weight of `e_i`. -/
theorem coe_simpleRoot (i : Fin 2) : ((simpleRoot i).1 : cartan → ℚ) = basis.baseSupp i := rfl

/-- The base consists of the two simple roots. -/
theorem range_simpleRoot : Set.range simpleRoot = (basis.base.support : Set cartan.root) := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact simpleRoot_mem_support i
  · intro hx
    obtain ⟨i, hi⟩ := basis.baseSupportEquiv.surjective ⟨x, hx⟩
    exact ⟨i, congrArg Subtype.val hi⟩

/-- The root vectors `f_i` are not zero. -/
theorem f_ne_zero (i : Fin 2) : f i ≠ 0 := (basis.sl2 i).f_ne_zero

/-- `[e_0, [f_0, f_1]] = 2 f_1` in `sp₄`: the root vector `[f_0, f_1]` of `-(α_0 + α_1)` is not
zero. -/
theorem lie_e_lie_f_f : ⁅e 0, ⁅f 0, f 1⁆⁆ = (2 : ℚ) • f 1 := by
  simp [e, f, spFour_lie, smul_spFour]

end LieAlgebra.Sp4Chevalley
