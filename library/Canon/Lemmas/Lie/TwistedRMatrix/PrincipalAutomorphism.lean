import Canon.Lemmas.Lie.TwistedRMatrix.Formula
import Canon.Lemmas.Lie.TwistedRMatrix.Bidegree
import Canon.Lemmas.Lie.TrigonometricRMatrix.Gauge

/-!
# The Coxeter automorphism of a principal element

An automorphism followed by the exponential of a multiple of a principal element acts on every
weight space by a root of unity, the value of the weight. It is a Coxeter automorphism.

## Main results

* `FurtherNotions.exists_isCoxeterAutomorphism`: the Coxeter automorphism.
-/

noncomputable section

open Module Module.End Complex LieAlgebra LieAlgebra.BelavinDrinfeld

namespace FurtherNotions

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  {A : g ≃ₗ⁅ℂ⁆ g} {N M : ℕ} {h : LieSubalgebra ℂ g} {f : g × ℤ →+ ℚ} {x : g}

/-- The Coxeter automorphism of a principal element; its grading is the second degree. -/
theorem exists_isCoxeterAutomorphism (hx : IsPrincipalElement N M (coxeterDegree A N) h f x) :
    ∃ C : g ≃ₗ⁅ℂ⁆ g, IsCoxeterAutomorphism C M h ∧
      (∀ n m, bidegree N M (coxeterDegree A N) x n m ≤ coxeterDegree C M m) ∧
      ∀ y, ∀ c : ℂ, ⁅x, y⁆ = c • y → C y = exp (c * (2 * Real.pi * I / M)) • A y := by
  have hV := hx.order.torus
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hV.grading.ne_zero
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hx.ne_zero
  obtain ⟨φ, hφ, -, -⟩ := exists_expAdjoint_path x
  have hC : ∀ n m, ∀ v ∈ bidegree N M (coxeterDegree A N) x n m,
      φ (2 * Real.pi * I / M) (A v) = exp (2 * Real.pi * I / M) ^ m • v := by
    intro n m v hv
    rw [mem_bidegree] at hv
    have h1 : A v = exp (2 * Real.pi * I / N) ^ n • v := mem_eigenspace_iff.1 hv.1
    have h2 : φ (2 * Real.pi * I / M) v = _ := (LinearMap.congr_fun (hφ _) v).trans
      (expAdjoint_apply_of_lie_eq_smul hv.2 _)
    rw [h1, map_smul, h2, smul_smul, ← exp_int_mul, ← exp_int_mul, ← exp_add]
    congr 2
    field_simp
    ring
  refine ⟨A.trans (φ (2 * Real.pi * I / M)), ⟨hx.ne_zero, fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩,
    hV.lie_eq_zero, ?_⟩, fun n m v hv ↦ mem_eigenspace_iff.2 (hC n m v hv), fun y c hy ↦ ?_⟩
  · have h1 := hC 0 0 y (hx.loopWeight_le_bidegree (t := 0) (by simp)
      (hV.mem_loopWeight_zero.2 hy))
    rwa [zpow_zero, one_smul] at h1
  · -- a fixed point orthogonal to the torus is zero
    obtain ⟨k, hk, hky⟩ := hV.exists_killingForm_eq ((killingForm ℂ g y).comp (h.incl : h →ₗ[ℂ] g))
    have hfix : ∀ z ∈ h, φ (2 * Real.pi * I / M) (A z) = z := fun z hz ↦ by
      have h1 := hC 0 0 z (hx.loopWeight_le_bidegree (t := 0) (by simp)
        (hV.mem_loopWeight_zero.2 hz))
      rwa [zpow_zero, one_smul] at h1
    suffices y - k = 0 by rwa [sub_eq_zero.1 this]
    refine (IsKilling.killingForm_nondegenerate ℂ g).1 _ fun z ↦ ?_
    refine hx.induction_all (p := fun z ↦ killingForm ℂ g (y - k) z = 0) (map_zero _)
      (fun u v hu hv ↦ by rw [map_add, hu, hv, add_zero]) (fun n m v hv ↦ ?_) z
    by_cases hd : (M : ℤ) ∣ m
    · obtain ⟨j, rfl⟩ := hd
      obtain ⟨i, rfl⟩ : ∃ i, n = i + j * N := ⟨n - j * N, by ring⟩
      rw [show (M : ℤ) * j = 0 + j * M by ring, hx.bidegree_add_period] at hv
      refine hx.induction_bidegree (p := fun v ↦ killingForm ℂ g (y - k) v = 0) (map_zero _)
        (fun u v hu hv ↦ by rw [map_add, hu, hv, add_zero]) (fun t ht hm v hv ↦ ?_) hv
      rcases eq_or_ne v 0 with rfl | hv0
      · exact map_zero _
      obtain ⟨rfl, rfl⟩ := hx.eq_zero (isLoopWeight_of_mem ht hv hv0) (by simpa using hm)
      have h1 := hky ⟨v, hV.mem_loopWeight_zero.1 hv⟩
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
      exact h1.symm
    · have h1 : killingForm ℂ g (φ (2 * Real.pi * I / M) (A (y - k)))
          (φ (2 * Real.pi * I / M) (A v)) = killingForm ℂ g (y - k) v := by
        rw [killingForm_of_equiv_apply, killingForm_of_equiv_apply]
      have hy' : φ (2 * Real.pi * I / M) (A y) = y := hy
      rw [hC n m v hv, map_sub, map_sub, hfix k hk, hy', map_smul, smul_eq_mul] at h1
      by_contra h0
      exact hd (((Complex.isPrimitiveRoot_exp M hx.ne_zero).zpow_eq_one_iff_dvd _).1
        (mul_right_cancel₀ h0 (h1.trans (one_mul _).symm)))
  · refine hx.order.eq_top_of_simple_le fun q hq v hv ↦ LieSubalgebra.subset_lieSpan ?_
    have h1 := hC q.2 1 v (hx.loopWeight_le_bidegree (by simpa using hx.apply_simple q hq) hv)
    rwa [zpow_one] at h1
  · have hAx : A x = x := by
      have h1 : A x = exp (2 * Real.pi * I / N) ^ (0 : ℤ) • x :=
        mem_eigenspace_iff.1 (hV.le_zero x hx.mem)
      rwa [zpow_zero, one_smul] at h1
    exact (LinearMap.congr_fun (hφ _) (A y)).trans (expAdjoint_apply_of_lie_eq_smul (d := c)
      (by rw [← hAx, ← LieEquiv.map_lie, hy, map_smul]) _)

end FurtherNotions
