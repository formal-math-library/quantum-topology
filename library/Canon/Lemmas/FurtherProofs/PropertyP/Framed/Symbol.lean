/-
The deformation operator of the equation of anti-self-duality as an operator of Dirac type.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Basic
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.DiracSymbol

/-!
# The symbol of the deformation operator

The values of a one-form in dimension four, and those of a pair of a function and a self-dual
two-form, are four quaternions.  On these the deformation operator is
`a ↦ ∑ k, σ k (e k a) + B a` with a symbol `σ` of Dirac type and a part `B` of order zero which
depends on the connection and on the structure functions of the frame.

## Main definitions

* `FurtherProofs.PropertyP.FormSpace`: four quaternions with the Euclidean norm.
* `FurtherProofs.PropertyP.deformationSymbol k`: the symbol `σ k`.
* `FurtherProofs.PropertyP.deformationPotential he A x`: the part of order zero at `x`.

## Main results

* `FurtherProofs.PropertyP.isDiracSymbol_deformationSymbol`: the symbol is of Dirac type.
* `FurtherProofs.PropertyP.toLp_deformation`: the operator in terms of its symbol.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- The values of one-forms, and of pairs of a function and a self-dual two-form, in dimension
four. -/
abbrev FormSpace : Type := PiLp 2 fun _ : Fin 4 => ℍ[ℝ]

/-- The symbol of the deformation operator `a ↦ (-d^* a, d^+ a)` at the covector dual to the `k`-th
field: the contraction with the field, which is the symbol of `-d^*`, and the self-dual part of the
exterior product with the covector. -/
def deformationSymbol (k : Fin 4) : FormSpace →L[ℝ] FormSpace :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => WithLp.toLp 2 (Fin.cons (a k) fun i =>
        selfDual (fun j l => (if k = j then a l else 0) - if k = l then a j else 0) i)
      map_add' := fun a b => by
        ext i : 1
        refine Fin.cases ?_ (fun i => ?_) i
        · rfl
        · simp only [selfDual, Fin.cons_succ, PiLp.add_apply]
          split_ifs <;> abel
      map_smul' := fun c a => by
        ext i : 1
        refine Fin.cases ?_ (fun i => ?_) i
        · rfl
        · simp only [selfDual, Fin.cons_succ, PiLp.smul_apply, RingHom.id_apply, smul_add, smul_sub]
          split_ifs <;> simp }

theorem deformationSymbol_apply_zero (k : Fin 4) (a : FormSpace) :
    deformationSymbol k a 0 = a k := rfl

theorem deformationSymbol_apply_succ (k : Fin 4) (a : FormSpace) (i : Fin 3) :
    deformationSymbol k a i.succ =
      selfDual (fun j l => (if k = j then a l else 0) - if k = l then a j else 0) i := rfl

private theorem inner_add_inner_deformationSymbol (i j : Fin 4) (p q : FormSpace) :
    ⟪deformationSymbol i p, deformationSymbol j q⟫ +
      ⟪deformationSymbol j p, deformationSymbol i q⟫ = if i = j then 2 * ⟪p, q⟫ else 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_succ, deformationSymbol_apply_zero,
    deformationSymbol_apply_succ, selfDual]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- **The symbol of the deformation operator is of Dirac type.** -/
theorem isDiracSymbol_deformationSymbol : IsDiracSymbol deformationSymbol where
  inner_add_inner := inner_add_inner_deformationSymbol
  surjective i := LinearMap.surjective_of_injective (f := (deformationSymbol i).toLinearMap)
    ((injective_iff_map_eq_zero (deformationSymbol i)).2 fun p hp => by
      have h := inner_add_inner_deformationSymbol i i p p
      rw [hp, if_pos rfl, inner_zero_left, add_zero] at h
      exact inner_self_eq_zero.1 ((mul_eq_zero.1 h.symm).resolve_left two_ne_zero))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x}

/-- The part of order zero of the deformation operator at the point `x`.  The first component
belongs to `-d^*`, so the divergences of the fields of the frame have the sign plus. -/
def deformationPotential (he : IsLocalFrameOn I E ∞ e univ) (A : Fin 4 → M → ℍ[ℝ]) (x : M) :
    FormSpace →L[ℝ] FormSpace :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => WithLp.toLp 2 (Fin.cons
        (∑ k, (frameDivergence he k x • a k + ⁅A k x, a k⁆)) fun i =>
          selfDual (fun j l => ⁅A j x, a l⁆ - ⁅A l x, a j⁆ -
            ∑ k, structureFunction he j l k x • a k) i)
      map_add' := fun a b => by
        ext i : 1
        refine Fin.cases ?_ (fun i => ?_) i
        · simp only [Fin.cons_zero, PiLp.add_apply, smul_add, Ring.lie_def, mul_add, add_mul,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => by abel
        · simp only [selfDual, Fin.cons_succ, PiLp.add_apply, smul_add, Ring.lie_def, mul_add,
            add_mul, Finset.sum_add_distrib]
          abel
      map_smul' := fun c a => by
        ext i : 1
        refine Fin.cases ?_ (fun i => ?_) i
        · simp only [Fin.cons_zero, PiLp.smul_apply, RingHom.id_apply, Ring.lie_def,
            mul_smul_comm, smul_mul_assoc, Finset.smul_sum, smul_add, smul_sub]
          exact Finset.sum_congr rfl fun k _ => by rw [smul_comm]
        · simp only [selfDual, Fin.cons_succ, PiLp.smul_apply, RingHom.id_apply, Ring.lie_def,
            mul_smul_comm, smul_mul_assoc, smul_add, smul_sub, Finset.smul_sum, smul_comm c] }

theorem deformationPotential_apply_zero (he : IsLocalFrameOn I E ∞ e univ) (A : Fin 4 → M → ℍ[ℝ])
    (x : M) (a : FormSpace) : deformationPotential he A x a 0 =
      ∑ k, (frameDivergence he k x • a k + ⁅A k x, a k⁆) := rfl

theorem deformationPotential_apply_succ (he : IsLocalFrameOn I E ∞ e univ) (A : Fin 4 → M → ℍ[ℝ])
    (x : M) (a : FormSpace) (i : Fin 3) : deformationPotential he A x a i.succ =
      selfDual (fun j l => ⁅A j x, a l⁆ - ⁅A l x, a j⁆ -
        ∑ k, structureFunction he j l k x • a k) i := rfl

/-- **The deformation operator in terms of its symbol.** -/
theorem toLp_deformation (he : IsLocalFrameOn I E ∞ e univ) (A a : Fin 4 → M → ℍ[ℝ]) (x : M) :
    WithLp.toLp 2 (fun i => deformation he A a i x) =
      ∑ k, deformationSymbol k (WithLp.toLp 2 fun i => frameDeriv e k (a i) x) +
        deformationPotential he A x (WithLp.toLp 2 fun i => a i x) := by
  ext i : 1
  rw [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply]
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [deformationSymbol_apply_zero, deformationPotential_apply_zero, deformation,
      Fin.cons_zero, covDivergence, ← Finset.sum_add_distrib, add_assoc]
  · simp only [deformationSymbol_apply_succ, deformationPotential_apply_succ, deformation,
      Fin.cons_succ, selfDual, covExtDeriv, extDeriv, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    abel

end FurtherProofs.PropertyP
