import Canon.Lemmas.Lie.TrigonometricRMatrix.Series.Formula
import Canon.Lemmas.Lie.TrigonometricRMatrix.Series.Tensor
import Canon.Lemmas.Lie.SimpleInvariantForm
import Canon.Lemmas.Lie.TrigonometricRMatrix.TripleChain

/-!
# The solutions of triples

The powers of the step of a triple follow the chains of roots and vanish beyond the dimension. So
the operator of the tensor of a triple is the kernel of the family of the triple, and when this
family satisfies the loop equations the tensor is a nondegenerate trigonometric solution.

## Main results

* `LieAlgebra.BelavinDrinfeld.tripleStep_pow_apply_root`: the powers on a root of `Δ₁`.
* `LieAlgebra.BelavinDrinfeld.IsLoopCayley.trigonometricRMatrix_solution`: the solution.
-/

noncomputable section

open Module LieModule TensorProduct
open LieAlgebra.IsKilling

namespace LieAlgebra.BelavinDrinfeld

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra] {b : (rootSystem H).Base} {θ : H.root}
  {hθ : ∀ β : H.root, b.height β ≤ b.height θ}
  {B : LinearMap.BilinForm ℂ g}
  {T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ)} {e : Dual ℂ H → g}
  {ϑ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source ≃ₗ⁅ℂ⁆
    rootSubalgebra (extendedSimpleRoot b θ hθ) T.target} {E F : Option b.support → g}
  (hθ) (he : IsNormalisedRootVectors B H e)
  (hEF : ∀ o, E o ∈ rootSpace H (extendedSimpleRoot b θ hθ o) ∧
    F o ∈ rootSpace H (-extendedSimpleRoot b θ hθ o) ∧ B (E o) (F o) = 1)
  (hϑ : IsTripleIsomorphism T E F ϑ) (hB_symm : B.IsSymm) (hB_inv : B.lieInvariant g)

include hθ he hEF hϑ hB_symm hB_inv

/-- The iterates along coefficients that stay on the first set are injective. -/
theorem tripleStep_pow_apply_ne_zero {k : ℕ} {c : Option b.support → ℤ} {n : ℤ}
    (hc : ∀ i < k, ∀ o ∉ T.source, (T.pushCoeff^[i] c) o = 0) (hsum : ∑ o, c o = n) (hn : 0 < n)
    {x : g} (hx : x ∈ rootSpace H (labelSum b θ c : H → ℂ)) (hx0 : x ≠ 0) :
    (tripleStep T e ϑ n ^ k) x ≠ 0 := by
  induction k generalizing c x with
  | zero => exact hx0
  | succ k ih =>
    have hc0 : ∀ o ∉ T.source, c o = 0 := hc 0 (Nat.succ_pos k)
    obtain ⟨h, hstep, hmem⟩ :=
      tripleStep_apply_sourced hθ he hEF hϑ hB_symm hB_inv hc0 hsum hn hx
    rw [pow_succ, Module.End.mul_apply]
    refine ih (c := T.pushCoeff c) (fun i hi ↦ hc (i + 1) (by omega))
      ((T.sum_pushCoeff_eq hc0).trans hsum) hmem fun h0 ↦ hx0 ?_
    have : (⟨x, h⟩ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source) = 0 :=
      ϑ.toLinearEquiv.map_eq_zero_iff.mp (Subtype.ext (hstep ▸ h0))
    exact congrArg Subtype.val this

open Classical in
/-- The powers of the step on a root of `Δ₁` of the degree follow its chain. -/
theorem tripleStep_pow_apply_root {n : ℤ} {β : H.root} (hβ : β ∈ sourceRootsOfDegree T n) (k : ℕ) :
    (tripleStep T e ϑ n ^ k) (e ((rootSystem H).root β)) =
      if IsSourceChain T k ((rootSystem H).root β) then iterateOn ϑ k (e ((rootSystem H).root β))
      else 0 := by
  obtain ⟨c, hnn, hc, hsum, hls, hn, -⟩ := exists_coeff_of_mem_sourceRootsOfDegree hθ hβ
  have hx : e ((rootSystem H).root β) ∈ rootSpace H (labelSum b θ c : H → ℂ) := by
    rw [hls]; exact (he β).1
  have hiff : IsSourceChain T k ((rootSystem H).root β) ↔ _ :=
    forall_mapsPow_iff hθ hEF hϑ hc hnn hls k
  split_ifs with h
  · exact (tripleStep_pow_apply hθ he hEF hϑ hB_symm hB_inv (hiff.1 h) hsum hn hx).1
  · exact tripleStep_pow_apply_eq_zero hθ he hEF hϑ hB_symm hB_inv (mt hiff.2 h) hsum hn hx

/-- The chains are no longer than the dimension. -/
theorem le_finrank_of_isSourceChain (k : ℕ) (β : H.root)
    (h : IsSourceChain T k ((rootSystem H).root β)) : k ≤ finrank ℂ g := by
  by_contra hk
  obtain ⟨x, hx, ⟨-, d, hd⟩⟩ := h 0 (by omega)
  obtain rfl : (rootSystem H).root β = x := hx
  have hβ : β ∈ sourceRootsOfDegree T (sourceDegree T d) :=
    (mem_sourceRootsOfDegree_iff T).mpr ⟨d, hd, rfl⟩
  obtain ⟨c, hnn, hc, hsum, hls, hn, -⟩ := exists_coeff_of_mem_sourceRootsOfDegree hθ hβ
  refine tripleStep_pow_apply_ne_zero hθ he hEF hϑ hB_symm hB_inv
    ((forall_mapsPow_iff hθ hEF hϑ hc hnn hls k).1 h) hsum hn
    (x := e ((rootSystem H).root β)) (by rw [hls]; exact (he β).1)
    (fun h0 ↦ zero_ne_one (α := ℂ) (by rw [← (he β).2, h0, map_zero, LinearMap.zero_apply])) ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hk)
  rw [pow_add, tripleStep_pow_finrank hθ he hEF hϑ hB_symm hB_inv, zero_mul, LinearMap.zero_apply]

/-- The tensor of a triple whose family satisfies the loop equations is a nondegenerate
trigonometric solution. -/
theorem IsLoopCayley.trigonometricRMatrix_solution (hB : B.Nondegenerate) {r₀ : H ⊗[ℂ] H}
    (hF : IsLoopCayley B (extendedPeriod b θ) (heightPart b (extendedPeriod b θ))
      (tripleOperator T e ϑ r₀)) :
    IsDifferenceYangBaxterSolution (trigonometricRMatrix T e ϑ r₀) Set.univ ∧
      IsNondegenerateOn (trigonometricRMatrix T e ϑ r₀) Set.univ ∧
      IsTrigonometric (trigonometricRMatrix T e ϑ r₀) := by
  have : Nontrivial g := LieAlgebra.IsSimple.nontrivial ℂ g
  obtain ⟨c, hc, hBκ⟩ := IsSimple.exists_eq_mul_killingForm hB hB_inv
  exact hF.isTrigonometric_solution hB hB_symm hB_inv fun u ↦
    tensorOperator_comm_trigonometricRMatrix T ϑ hc hBκ he r₀ hF
      (fun n β hβ k ↦ tripleStep_pow_apply_root hθ he hEF hϑ hB_symm hB_inv hβ k)
      (le_finrank_of_isSourceChain hθ he hEF hϑ hB_symm hB_inv) u

end LieAlgebra.BelavinDrinfeld

end
