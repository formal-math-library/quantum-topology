/-
The scalars as a subalgebra of the algebra of functions on `ℤ/2 × ℤ/2` over a power series ring.
-/
import Canon.Lemmas.Hadic.QuadFun

/-!
# The scalars in the functions on `ℤ/2 × ℤ/2`

The subalgebra `⊥` of the constant functions in `Hadic.QuadFun k`: it is topologically free with
the basis `1`, the coproduct of the group maps it into its completed tensor square, and the
adjoint action of a function `f`, for the identity as antipode, is the multiplication by `f 0`.
The function `a ↦ (-1)^(a₁ a₂)` is not in its closure, and its tensor square is not in the
closure of the span of the tensors of two scalars.
-/

open PowerSeries TensorProduct

namespace Hadic.QuadFun

open Quad

variable (k : Type*) [CommRing k]

attribute [local instance] QuadFun.isAdicComplete

/-- The scalars are linearly equivalent to the ground ring. -/
noncomputable def botEquiv : k⟦X⟧ ≃ₗ[k⟦X⟧] (⊥ : Subalgebra k⟦X⟧ (QuadFun k)) :=
  LinearEquiv.ofBijective (Algebra.linearMap k⟦X⟧ (⊥ : Subalgebra k⟦X⟧ (QuadFun k)))
    ⟨fun r r' h => by
      have h1 := congrFun (congrArg Subtype.val h) 0
      exact h1, fun x => by
      obtain ⟨r, hr⟩ := Algebra.mem_bot.1 x.2
      exact ⟨r, Subtype.ext hr⟩⟩

theorem botEquiv_one : botEquiv k 1 = 1 :=
  map_one (algebraMap k⟦X⟧ (⊥ : Subalgebra k⟦X⟧ (QuadFun k)))

/-- The unit is a topological basis of the scalars. -/
theorem isTopologicalBasis_one_bot :
    IsTopologicalBasis k fun _ : Unit => (1 : (⊥ : Subalgebra k⟦X⟧ (QuadFun k))) := by
  have h := isTopologicalBasis_of_linearEquiv k (botEquiv k)
  rwa [botEquiv_one] at h

/-- The scalars are topologically free. -/
theorem isTopologicallyFree_bot [Nontrivial k] :
    IsTopologicallyFree k (⊥ : Subalgebra k⟦X⟧ (QuadFun k)) :=
  isTopologicallyFree_of_linearEquiv_pi k
    ((LinearEquiv.funUnique Unit k⟦X⟧ k⟦X⟧).trans (botEquiv k))

/-- The coproduct maps the scalars into the completed tensor square of the scalars. -/
theorem comul_mem_range_bot (x : QuadFun k) (hx : x ∈ (⊥ : Subalgebra k⟦X⟧ (QuadFun k))) :
    comul k x ∈ (completedTensorMap k (⊥ : Subalgebra k⟦X⟧ (QuadFun k)).val
      (⊥ : Subalgebra k⟦X⟧ (QuadFun k)).val).range := by
  obtain ⟨r, rfl⟩ := Algebra.mem_bot.1 hx
  refine ⟨algebraMap k⟦X⟧ (completedTensor k (⊥ : Subalgebra k⟦X⟧ (QuadFun k))
    (⊥ : Subalgebra k⟦X⟧ (QuadFun k))) r, ?_⟩
  exact ((completedTensorMap k _ _).commutes r).trans ((comul k).commutes r).symm

/-- For the identity as antipode, `∑ f₁ y f₂ = f(0) y`, where `Δ f = ∑ f₁ ⊗ f₂` is the coproduct
of the group. -/
theorem lift_mul_mulRight_comul (f y : QuadFun k) :
    completionLinearLift k (TensorProduct.lift ((LinearMap.mul k⟦X⟧ (QuadFun k)).compl₁₂
      (LinearMap.mulRight k⟦X⟧ y) LinearMap.id)) (comul k f) = f 0 • y := by
  simp only [comul_apply, map_sum, map_smul, completionLinearLift_lift_tmul]
  have h : ∀ a b : Quad, (((LinearMap.mul k⟦X⟧ (QuadFun k)).compl₁₂
      (LinearMap.mulRight k⟦X⟧ y) LinearMap.id) (dirac k a)) (dirac k b) =
        if a = b then dirac k a * y else 0 := fun a b => by
    change dirac k a * y * dirac k b = _
    rw [mul_right_comm, dirac_mul_dirac]
    split_ifs <;> simp
  simp_rw [h, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have h2 : ∀ a : Quad, a + a = 0 := by decide
  simp_rw [h2, ← Finset.smul_sum, ← Finset.sum_mul, sum_dirac, one_mul]

theorem ribbon_zero : ribbon k 0 = 1 := by
  have h : sgn 0 0 = 1 := by decide
  change ((sgn 0 0 : ℤ) : k⟦X⟧) = 1
  rw [h, Int.cast_one]

theorem ribbon_one_one : ribbon k (1, 1) = -1 := by
  have h : sgn (1, 1) (1, 1) = -1 := by decide
  change ((sgn (1, 1) (1, 1) : ℤ) : k⟦X⟧) = -1
  rw [h, Int.cast_neg, Int.cast_one]

variable [Algebra ℚ k] [Nontrivial k]

theorem two_ne_X_mul (z : k⟦X⟧) : (2 : k⟦X⟧) ≠ X * z := by
  intro h
  have h1 := congrArg (constantCoeff (R := k)) h
  rw [map_mul, constantCoeff_X, zero_mul, ← map_ofNat (C (R := k)) 2, constantCoeff_C] at h1
  rw [← map_ofNat (algebraMap ℚ k) 2, ← map_zero (algebraMap ℚ k)] at h1
  exact two_ne_zero ((algebraMap ℚ k).injective h1)

/-- The function `a ↦ (-1)^(a₁ a₂)` is not in the closure of the scalars. -/
theorem ribbon_notMem_closure_bot :
    ribbon k ∉ closure k (Subalgebra.toSubmodule (⊥ : Subalgebra k⟦X⟧ (QuadFun k))) := by
  intro h
  obtain ⟨w, hw, y, hy⟩ := h 1
  obtain ⟨r, rfl⟩ := Algebra.mem_bot.1 hw
  have h0 := congrFun hy 0
  have h1 := congrFun hy (1, 1)
  change ribbon k 0 - r = (X ^ 1 : k⟦X⟧) * y 0 at h0
  change ribbon k (1, 1) - r = (X ^ 1 : k⟦X⟧) * y (1, 1) at h1
  rw [ribbon_zero] at h0
  rw [ribbon_one_one] at h1
  refine two_ne_X_mul k (y 0 - y (1, 1)) ?_
  rw [mul_sub, ← pow_one (X : k⟦X⟧), ← h0, ← h1]
  ring

/-- The tensor square of the function `a ↦ (-1)^(a₁ a₂)` is not in the closure of the span of
the tensors of two scalars. -/
theorem tmul_ribbon_notMem_closure_span_bot :
    tmul k (ribbon k) (ribbon k) ∉ closure k (Submodule.span k⟦X⟧
      {z | ∃ x ∈ (⊥ : Subalgebra k⟦X⟧ (QuadFun k)),
        ∃ y ∈ (⊥ : Subalgebra k⟦X⟧ (QuadFun k)), tmul k x y = z}) := by
  intro h
  obtain ⟨w, hw, y, hy⟩ := h 1
  have hle : Submodule.span k⟦X⟧ {z | ∃ x ∈ (⊥ : Subalgebra k⟦X⟧ (QuadFun k)),
      ∃ y ∈ (⊥ : Subalgebra k⟦X⟧ (QuadFun k)), tmul k x y = z} ≤
      LinearMap.ker (completedTensorForm k
        ((LinearMap.proj 0 : QuadFun k →ₗ[k⟦X⟧] k⟦X⟧) - LinearMap.proj (1, 1))
        (LinearMap.proj 0)) := by
    refine Submodule.span_le.2 ?_
    rintro z ⟨x, hx, y, -, rfl⟩
    obtain ⟨r, rfl⟩ := Algebra.mem_bot.1 hx
    rw [SetLike.mem_coe, LinearMap.mem_ker, completedTensorForm_tmul]
    change (r - r) * _ = 0
    rw [sub_self, zero_mul]
  have hΦ := LinearMap.mem_ker.1 (hle hw)
  have h1 := congrArg (completedTensorForm k
      ((LinearMap.proj 0 : QuadFun k →ₗ[k⟦X⟧] k⟦X⟧) - LinearMap.proj (1, 1))
      (LinearMap.proj 0)) hy
  rw [map_sub, hΦ, sub_zero, completedTensorForm_tmul, map_smul] at h1
  change (ribbon k 0 - ribbon k (1, 1)) * ribbon k 0 = _ at h1
  rw [ribbon_zero, ribbon_one_one, pow_one, smul_eq_mul] at h1
  have e : ((1 : k⟦X⟧) - -1) * 1 = 2 := by ring
  rw [e] at h1
  exact two_ne_X_mul k _ h1

end Hadic.QuadFun
