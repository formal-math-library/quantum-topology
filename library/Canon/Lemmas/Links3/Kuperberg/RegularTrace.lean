/-
The traces of the left multiplications in a Hopf algebra and in its dual.
-/
import Canon.Lemmas.Hopf.Integral
import Canon.Lemmas.Hopf.Maschke
import Canon.Lemmas.Kuperberg.Duality
import Canon.Lemmas.Kuperberg.GroupAlgebraCount

/-!
# The regular traces of a Hopf algebra

Let `H` be a finite-dimensional Hopf algebra over a field. The trace of the left multiplication is a
linear form on `H`; the same form of the dual algebra is an element of `H`.

## Main results

* `Published3.traceMul_eq`, `Published3.dualTraceMul_eq`: for an involutory `H` they are the trace
  functional and the trace element of `H`, which are integrals.
* `Published3.traceMul_groupAlgebra`, `Published3.dualTraceMul_groupAlgebra`: for the group algebra
  of a finite group they are the coefficient of the unit, times the order, and the sum of the group.
* `Published3.codeValue_smul_coeffOne`: Kuperberg's contraction with these traces counts
  solutions of equations in the group.
-/

namespace Published3

open Kuperberg

section General

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]

/-- For an involutory Hopf algebra the trace of the left multiplication is the trace functional. -/
theorem traceMul_eq (hS : Hopf.IsInvolutory k H) :
    LinearMap.trace k H ∘ₗ LinearMap.mul k H = Hopf.traceFunctional k H := by
  ext x
  rw [Hopf.traceFunctional_apply, Hopf.antipode_comp_antipode_of_involutive hS]
  rfl

variable [FiniteDimensional k H]

/-- For an involutory Hopf algebra the trace of the left multiplication in the dual is the trace
element. -/
theorem dualTraceMul_eq (hS : Hopf.IsInvolutory k H) :
    (Module.evalEquiv k H).symm ((LinearMap.trace k (WithConv (H →ₗ[k] k)) ∘ₗ
      LinearMap.mul k (WithConv (H →ₗ[k] k))) ∘ₗ
        (WithConv.linearEquiv k (H →ₗ[k] k)).symm.toLinearMap) = Hopf.traceElement k H := by
  refine Hopf.eq_of_forall_dual_apply_eq (k := k) fun φ => ?_
  rw [Module.apply_evalEquiv_symm_apply, Hopf.apply_traceElement,
    Hopf.antipode_comp_antipode_of_involutive hS, LinearMap.comp_id,
    ← LinearMap.trace_transpose' (Hopf.evalLeft φ)]
  change LinearMap.trace k (WithConv (H →ₗ[k] k)) (LinearMap.mulLeft k (WithConv.toConv φ)) = _
  rw [← LinearMap.trace_conj' _ (WithConv.linearEquiv k (H →ₗ[k] k))]
  congr 1
  ext ψ a
  change (WithConv.toConv φ * WithConv.toConv ψ).ofConv a = ψ (Hopf.evalLeft φ a)
  rw [Hopf.evalLeft_apply]
  change LinearMap.mul' k k (TensorProduct.map φ ψ (Coalgebra.comul a)) = _
  induction (Coalgebra.comul a : TensorProduct k H H) using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp [hx, hy]

end General

section GroupAlgebra

variable {k G : Type*} [Field k] [Group G] [Fintype G] [DecidableEq G]

omit [Group G] in
/-- The trace of an endomorphism of the free vector space on a finite set. -/
theorem trace_eq_sum_coeff (f : MonoidAlgebra k G →ₗ[k] MonoidAlgebra k G) :
    LinearMap.trace k _ f = ∑ g, (f (MonoidAlgebra.single g 1)).coeff g := by
  rw [LinearMap.trace_eq_matrix_trace k (MonoidAlgebra.basis G k), Matrix.trace]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  simp
  rfl

/-- The trace of the left multiplication in a group algebra. -/
theorem traceMul_groupAlgebra :
    LinearMap.trace k (MonoidAlgebra k G) ∘ₗ LinearMap.mul k (MonoidAlgebra k G) =
      (Fintype.card G : k) • Hopf.coeffOne k G := by
  refine (MonoidAlgebra.basis G k).ext fun g => ?_
  change LinearMap.trace k _ (LinearMap.mul k _ _) = _
  rw [trace_eq_sum_coeff]
  by_cases hg : g = 1
  · simp [hg, Hopf.coeffOne_apply, MonoidAlgebra.coeff_single]
  · simp [hg, Hopf.coeffOne_apply, MonoidAlgebra.coeff_single]

/-- The trace of the left multiplication in the algebra of functions on a finite group. -/
theorem dualTraceMul_groupAlgebra :
    (Module.evalEquiv k (MonoidAlgebra k G)).symm
      ((LinearMap.trace k (WithConv (MonoidAlgebra k G →ₗ[k] k)) ∘ₗ
        LinearMap.mul k (WithConv (MonoidAlgebra k G →ₗ[k] k))) ∘ₗ
          (WithConv.linearEquiv k (MonoidAlgebra k G →ₗ[k] k)).symm.toLinearMap) =
      Hopf.groupSum k G := by
  have hS : Hopf.IsInvolutory k (MonoidAlgebra k G) := Hopf.isInvolutory_groupAlgebra
  rw [dualTraceMul_eq hS]
  refine Hopf.eq_of_forall_dual_apply_eq (k := k) fun φ => ?_
  rw [Hopf.apply_traceElement, Hopf.antipode_comp_antipode_of_involutive hS,
    LinearMap.comp_id, trace_eq_sum_coeff, Hopf.groupSum, map_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp [Hopf.evalLeft_apply, MonoidAlgebra.coeff_single]

/-- **Kuperberg's contraction for a group algebra.**  With the sum of the group on the lower circles
and `|G|` times the coefficient of the unit on the upper circles it is a power of the order of the
group, times the number of families of group elements, one for each lower circle, for which every
upper circle reads the unit. -/
theorem codeValue_smul_coeffOne {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X]
    [DecidableEq X] {m n : ℕ} (b : Module.Basis ι k (MonoidAlgebra k G)) (lower : Fin m → List X)
    (upper : Fin n → List X) (ε : X → ℤˣ) (idx : X → Fin m)
    (hidx : ∀ i x, x ∈ lower i ↔ idx x = i) (hl : (List.ofFn lower).flatten.Nodup)
    (hu : (List.ofFn upper).flatten.Nodup) (hu' : ∀ x, ∃ j, x ∈ upper j) :
    IsValue.codeValue b (Hopf.groupSum k G) ((Fintype.card G : k) • Hopf.coeffOne k G)
        (List.ofFn lower) (List.ofFn upper) ε =
      (Fintype.card G : k) ^ n * (Finset.univ.filter fun u : Fin m → G =>
        ∀ j, ((upper j).map fun x => u (idx x) ^ (ε x : ℤ)).prod = 1).card := by
  have hl' : ∀ x, (List.ofFn lower).flatten.count x = 1 := fun x => List.count_eq_one_of_mem hl
    (List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨idx x, rfl⟩, (hidx _ x).2 rfl⟩)
  have hu1 : ∀ x, (List.ofFn upper).flatten.count x = 1 := fun x => by
    obtain ⟨j, hj⟩ := hu' x
    exact List.count_eq_one_of_mem hu (List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨j, rfl⟩, hj⟩)
  have h1 := codeValue_smul (MonoidAlgebra.basis G k) (1 : k) (Fintype.card G : k)
    (Hopf.groupSum k G) (Hopf.coeffOne k G) (List.ofFn lower) (List.ofFn upper) ε
  rw [one_smul, one_pow, one_mul, List.length_ofFn,
    codeValue_groupAlgebra_eq_card_solutions lower (List.ofFn upper) ε idx hidx] at h1
  rw [codeValue_eq_of_basis b (MonoidAlgebra.basis G k) _ _ _ _ _ hl' hu1, h1]
  simp [List.mem_ofFn]

end GroupAlgebra

end Published3
