/-
The supertrace of an operator that is diagonal on the weight spaces of a Cartan subspace.
-/
import Canon.Lemmas.LieSuper.Kac.WeightPairing
import Mathlib.Algebra.DirectSum.LinearMap

/-!
# The Killing form on a Cartan subspace

For a Cartan subspace `H` of a finite-dimensional Lie superalgebra `g`, the supertrace of an
operator that acts on every weight space of `H` by a scalar is the sum of these scalars weighted
by the superdimensions of the weight spaces.  For the product of the adjoint actions of two
elements of `H` this is the formula `str (ad x ad y) = ∑ (sdim g^α) α(x) α(y)` for the Killing
form.

## Main statements

* `LieSuper.trace_restrict_parityOperator`: the trace of the parity operator on a graded
  subspace is the superdimension of the subspace.
* `LieSuperalgebraB.IsCartanSubspace.supertrace_eq_sum`: the supertrace of an operator that is
  a scalar on each weight space.
* `LieSuperalgebraB.IsCartanSubspace.supertrace_bracket_comp_bracket`: the Killing form on the
  Cartan subspace.
* `LieSuperalgebraB.IsCartanSubspace.smul_weightForm_eq_sum`: the Killing identity for linear
  forms on `H` when the Killing form is `c B`: `c (μ, ν) = ∑ (sdim g^α) (μ, α) (ν, α)`.
-/

open Module

namespace LieSuper

variable {k : Type*} {V : Type*} [Field k] [AddCommGroup V] [Module k V]
  (part : ZMod 2 → Submodule k V) (hc : IsCompl (part 0) (part 1))

/-- The parity operator preserves a graded subspace. -/
theorem mapsTo_parityOperator {W : Submodule k V} (hW : W ≤ (W ⊓ part 0) ⊔ (W ⊓ part 1)) :
    Set.MapsTo (parityOperator part hc) W W := by
  intro v hv
  obtain ⟨v₀, hv₀, v₁, hv₁, rfl⟩ := Submodule.mem_sup.mp (hW hv)
  rw [map_add, parityOperator_apply_of_mem_zero part hc hv₀.2,
    parityOperator_apply_of_mem_one part hc hv₁.2]
  exact W.add_mem hv₀.1 (W.neg_mem hv₁.1)

/-- The trace of the parity operator on a graded subspace is the superdimension of the subspace:
the dimension of its even part minus the dimension of its odd part. -/
theorem trace_restrict_parityOperator [FiniteDimensional k V] {W : Submodule k V}
    (hW : W ≤ (W ⊓ part 0) ⊔ (W ⊓ part 1)) :
    LinearMap.trace k W ((parityOperator part hc).restrict (mapsTo_parityOperator part hc hW)) =
      (finrank k ↥(W ⊓ part 0) : k) - finrank k ↥(W ⊓ part 1) := by
  have hind : iSupIndep fun i : ZMod 2 => W ⊓ part i :=
    (iSupIndep_pair (by decide : (0 : ZMod 2) ≠ 1) (by decide)).mpr
      (hc.disjoint.mono inf_le_right inf_le_right)
  have hf : ∀ i : ZMod 2, Set.MapsTo (parityOperator part hc) ↑(W ⊓ part i) ↑(W ⊓ part i) := by
    intro i v hv
    rw [parityOperator_apply_of_mem part hc hv.2]
    exact Submodule.smul_mem _ _ hv
  have hp : W = ⨆ i ∈ (Finset.univ : Finset (ZMod 2)), W ⊓ part i := by
    refine le_antisymm (hW.trans (sup_le ?_ ?_)) (iSup₂_le fun i _ => inf_le_left)
    · exact le_biSup (fun i : ZMod 2 => W ⊓ part i) (Finset.mem_univ 0)
    · exact le_biSup (fun i : ZMod 2 => W ⊓ part i) (Finset.mem_univ 1)
  have key := LinearMap.trace_eq_sum_trace_restrict_of_eq_biSup (R := k) (M := V)
    (N := fun i : ZMod 2 => W ⊓ part i) Finset.univ (hind.comp Subtype.val_injective) hf W hp
    (mapsTo_parityOperator part hc hW)
  have hscal : ∀ i : ZMod 2, LinearMap.trace k ↥(W ⊓ part i)
      ((parityOperator part hc).restrict (hf i)) = (-1 : k) ^ i.val * finrank k ↥(W ⊓ part i) := by
    intro i
    have h1 : (parityOperator part hc).restrict (hf i) =
        (-1 : k) ^ i.val • (LinearMap.id : ↥(W ⊓ part i) →ₗ[k] ↥(W ⊓ part i)) := by
      ext v
      change parityOperator part hc (v : V) = (-1 : k) ^ i.val • (v : V)
      exact parityOperator_apply_of_mem part hc v.2.2
    rw [h1, map_smul, LinearMap.trace_id, smul_eq_mul]
  have h01 : ∀ x : ZMod 2, x ≠ 0 ∧ x ≠ 1 → LinearMap.trace k ↥(W ⊓ part x)
      ((parityOperator part hc).restrict (hf x)) = 0 := by
    intro x hx
    rcases zmod_two_cases x with rfl | rfl
    · exact absurd rfl hx.1
    · exact absurd rfl hx.2
  rw [key, Fintype.sum_eq_add (0 : ZMod 2) 1 (by decide) h01, hscal, hscal, ZMod.val_zero,
    ZMod.val_one, pow_zero, pow_one, one_mul, neg_one_mul, sub_eq_add_neg]

end LieSuper

namespace LieSuperalgebraB

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {g : LieSuperalgebraB K L} {H : Submodule K L}

/-- The supertrace of an operator that acts on every weight space of a Cartan subspace by a
scalar is the sum of these scalars multiplied by the superdimensions of the weight spaces. -/
theorem IsCartanSubspace.supertrace_eq_sum [FiniteDimensional K L] (hH : g.IsCartanSubspace H)
    {T : Module.End K L} {c : Module.Dual K H → K}
    (hT : ∀ α : Module.Dual K H, ∀ v ∈ g.weightSpace H α, T v = c α • v) :
    g.supertrace T = ∑ α ∈ (finite_setOf_weightSpace_ne_bot g H).toFinset,
      ((finrank K ↥(g.weightSpace H α ⊓ g.part 0) : K) -
        finrank K ↥(g.weightSpace H α ⊓ g.part 1)) * c α := by
  classical
  have hint : DirectSum.IsInternal (g.weightSpace H) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_weightSpace g H)
      hH.iSup_weightSpace
  have hgr := fun α => weightSpace_le_inf_part_sup_inf_part hH.le_part_zero (g := g) α
  have hP := fun α => LieSuper.mapsTo_parityOperator g.part g.isCompl (hgr α)
  have hf : ∀ α : Module.Dual K H, Set.MapsTo (g.parityOperator * T)
      (g.weightSpace H α) (g.weightSpace H α) := by
    intro α v hv
    rw [Module.End.mul_apply, hT α v hv, map_smul]
    exact Submodule.smul_mem _ _ (hP α hv)
  rw [LieSuper.supertrace_apply,
    LinearMap.trace_eq_sum_trace_restrict' hint (finite_setOf_weightSpace_ne_bot g H) hf]
  refine Finset.sum_congr rfl fun α _ => ?_
  have h1 : (g.parityOperator * T).restrict (hf α) =
      c α • g.parityOperator.restrict (hP α) := by
    ext v
    change g.parityOperator (T (v : L)) = c α • g.parityOperator (v : L)
    rw [hT α v v.2, map_smul]
  rw [h1, map_smul, LieSuper.trace_restrict_parityOperator g.part g.isCompl (hgr α), smul_eq_mul,
    mul_comm]

/-- **The Killing form on a Cartan subspace**: for `x`, `y` in a Cartan subspace `H`,
`str (ad x ad y) = ∑ (sdim g^α) α(x) α(y)`, the sum over the weights `α` of `H`, where the
superdimension of a weight space is the dimension of its even part minus the dimension of its
odd part. -/
theorem IsCartanSubspace.supertrace_bracket_comp_bracket [FiniteDimensional K L]
    (hH : g.IsCartanSubspace H) (x y : H) :
    g.supertrace (g.bracket (x : L) ∘ₗ g.bracket (y : L)) =
      ∑ α ∈ (finite_setOf_weightSpace_ne_bot g H).toFinset,
        ((finrank K ↥(g.weightSpace H α ⊓ g.part 0) : K) -
          finrank K ↥(g.weightSpace H α ⊓ g.part 1)) * (α x * α y) :=
  hH.supertrace_eq_sum fun α v hv => by
    rw [LinearMap.comp_apply, hv y, map_smul, hv x, smul_smul, mul_comm]

/-- **The Killing identity for linear forms.**  If the Killing form is `c B`, then for linear
forms `μ`, `ν` on a Cartan subspace `c (μ, ν) = ∑ (sdim g^α) (μ, α) (ν, α)`, the sum over the
weights `α`, where the superdimension of a weight space is the dimension of its even part minus
the dimension of its odd part. -/
theorem IsCartanSubspace.smul_weightForm_eq_sum [FiniteDimensional K L]
    {B : LinearMap.BilinForm K L} (hH : g.IsCartanSubspace H) (h : g.IsMetrized B) {c : K}
    (hκ : ∀ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = c * B x y)
    (μ ν : Module.Dual K H) :
    c * weightForm B H μ ν = ∑ α ∈ (finite_setOf_weightSpace_ne_bot g H).toFinset,
      ((finrank K ↥(g.weightSpace H α ⊓ g.part 0) : K) -
        finrank K ↥(g.weightSpace H α ⊓ g.part 1)) *
          (weightForm B H μ α * weightForm B H ν α) := by
  rw [hH.weightForm_eq_form h μ ν, ← hκ, hH.supertrace_bracket_comp_bracket]
  rfl

end LieSuperalgebraB
