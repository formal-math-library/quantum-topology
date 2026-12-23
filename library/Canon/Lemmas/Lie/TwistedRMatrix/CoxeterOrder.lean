import Canon.Lemmas.Lie.AutomorphismFixedVector
import Canon.Lemmas.Lie.TwistedRMatrix.CoxeterDimension
import Canon.Lemmas.Lie.TwistedRMatrix.FixedRank
import Canon.Lemmas.Lie.TwistedRMatrix.PrincipalAutomorphism

/-!
# Coxeter automorphisms have the least order

Among the automorphisms of finite order of a simple Lie algebra that differ from a given one by an
inner automorphism and have commuting fixed points, the Coxeter automorphisms are those of least
order.

## Main results

* `FurtherNotions.isCoxeterAutomorphism_iff`: the characterisation.
-/

noncomputable section

open Module Module.End Complex LieAlgebra LieAlgebra.BelavinDrinfeld

namespace LieAlgebra.IsPrincipalElement

variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsSimple K L] {N M : ℕ} {V : ℤ → Submodule K L} {h : LieSubalgebra K L}
  {f : L × ℤ →+ ℚ} {x : L} (hx : IsPrincipalElement N M V h f x)
include hx

/-- For the order by degrees the second period is at most the first, with equality only when the
simple weights have degree one. -/
theorem le_period (hf : ∀ a, f a = a.2) :
    M ≤ N ∧ (N ≤ M → ∀ q, IsSimpleWeight V h f q → q.2 = 1) := by
  have : Fintype {a // IsSimpleWeight V h f a} := hx.order.finite_isSimpleWeight.fintype
  obtain ⟨c, hc, hcN⟩ := hx.order.exists_relation
  have hN : (N : K) ≠ 0 := Nat.cast_ne_zero.2 hx.order.torus.grading.ne_zero
  have hpos : ∀ q : {a // IsSimpleWeight V h f a}, 1 ≤ q.1.2 := fun q ↦ by
    have := q.2.2.1.2
    rw [hf] at this
    exact_mod_cast this
  have hM : (M : ℤ) = ∑ q, (c q : ℤ) := by
    have e1 := congrArg (fun p ↦ killingForm K L p.1 x + p.2 * (M / N : K)) hcN
    simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, map_sum, map_nsmul,
      LinearMap.sum_apply, LinearMap.smul_apply, Int.cast_sum, nsmul_eq_mul, Int.cast_mul,
      Int.cast_natCast, map_zero, LinearMap.zero_apply, zero_add] at e1
    rw [mul_div_cancel₀ _ hN, Finset.sum_mul, ← Finset.sum_add_distrib] at e1
    have e2 : ((M : ℤ) : K) = (∑ q, (c q : ℤ) : ℤ) := by
      push_cast
      rw [← e1]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [mul_assoc, ← mul_add, hx.apply_simple q.1 q.2, mul_one]
    exact_mod_cast e2
  have hN' : (N : ℤ) = ∑ q, (c q : ℤ) * q.1.2 := by
    have := congrArg Prod.snd hcN
    simpa [Prod.snd_sum] using this.symm
  have hle : ∀ q : {a // IsSimpleWeight V h f a}, (c q : ℤ) ≤ c q * q.1.2 := fun q ↦
    le_mul_of_one_le_right (Int.natCast_nonneg _) (hpos q)
  refine ⟨by exact_mod_cast hM.trans_le ((Finset.sum_le_sum fun q _ ↦ hle q).trans_eq hN'.symm),
    fun hNM q hq ↦ ?_⟩
  have h1 : ∑ q : {a // IsSimpleWeight V h f a}, (c q : ℤ) = ∑ q, (c q : ℤ) * q.1.2 :=
    le_antisymm (Finset.sum_le_sum fun q _ ↦ hle q) (by rw [← hM, ← hN']; exact_mod_cast hNM)
  have h2 := (Finset.sum_eq_sum_iff_of_le fun q _ ↦ hle q).1 h1 ⟨q, hq⟩ (Finset.mem_univ _)
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (hc _).ne') (h2.symm.trans (mul_one _).symm)

end LieAlgebra.IsPrincipalElement

namespace FurtherNotions

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  {C : g ≃ₗ⁅ℂ⁆ g} {h : ℕ} {H : LieSubalgebra ℂ g}

/-- An automorphism of finite order with commuting fixed points differs by an inner automorphism
from a Coxeter automorphism of at most its order with the same fixed points, and is one when the
orders agree. -/
theorem exists_isCoxeterAutomorphism_le (hh : h ≠ 0) (hC : (C : g →ₗ[ℂ] g) ^ h = 1)
    (hH : ∀ x, x ∈ H ↔ C x = x) (hlie : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0) :
    ∃ M ≤ h, (h ≤ M → IsCoxeterAutomorphism C h H) ∧ ∃ C' : g ≃ₗ⁅ℂ⁆ g,
      IsCoxeterAutomorphism C' M H ∧ ∃ φ : ℂ → g ≃ₗ⁅ℂ⁆ g, (∀ x, φ 0 x = x) ∧
        (∀ (x : g) (ξ : Dual ℂ g), Differentiable ℂ fun u ↦ ξ (φ u x)) ∧
          ∀ x, C' x = φ 1 (C x) := by
  have hV := isLoopTorus_coxeterDegree hh hC hH hlie
  have hf : IsWeightOrder h (coxeterDegree C h) H
      ((Int.castAddHom ℚ).comp (AddMonoidHom.snd g ℤ)) := by
    refine ⟨hV, ?_, by simp, fun t n ht ht0 h0 ↦ ht0 ?_, fun t n _ ↦ ⟨n, rfl⟩⟩
    · obtain ⟨x, hx0, hx⟩ :=
        exists_apply_eq_self_of_isSimple (C : g →ₗ[ℂ] g) (LieEquiv.map_lie C) C.injective
      exact ⟨x, (hH x).2 hx, hx0⟩
    · obtain rfl : n = 0 := by simpa using h0
      obtain ⟨v, hv, hv0⟩ := ht.exists_mem
      have hvH := (hH v).2 (mem_coxeterDegree_zero.1 (mem_loopWeight.1 hv).1)
      refine hV.eq_zero_of_forall_killingForm ht.1 fun y hy ↦ ?_
      have h1 := (mem_loopWeight.1 hv).2 y hy
      rwa [hlie y hy v hvH, eq_comm, smul_eq_zero, or_iff_left hv0] at h1
  obtain ⟨M, x, hx⟩ := hf.exists_isPrincipalElement
  obtain ⟨hM, hM'⟩ := hx.le_period fun _ ↦ rfl
  obtain ⟨C', hC', -, hC'x⟩ := exists_isCoxeterAutomorphism hx
  refine ⟨M, hM, fun hle ↦ ⟨hh, hH, hlie, hf.eq_top_of_simple_le fun q hq v hv ↦ ?_⟩, C', hC', ?_⟩
  · refine LieSubalgebra.subset_lieSpan ?_
    have h1 := mem_coxeterDegree.1 (mem_loopWeight.1 hv).1
    rwa [hM' hle q hq, zpow_one] at h1
  · obtain ⟨φ, hφ, hφ0, hφd⟩ := exists_expAdjoint_path x
    refine ⟨fun u ↦ φ (u * (2 * Real.pi * I / M)), by simpa using hφ0, fun y ξ ↦
      (hφd y ξ).comp (differentiable_id.mul_const _), fun y ↦ ?_⟩
    have hCx : C x = x := (hH x).1 hx.mem
    refine hx.induction_all (p := fun y ↦ C' y = φ (1 * (2 * Real.pi * I / M)) (C y)) (by simp)
      (fun u v hu hv ↦ by rw [map_add, hu, hv, map_add, map_add]) (fun n m v hv ↦ ?_) y
    have hv' := (mem_bidegree.1 hv).2
    rw [hC'x v _ hv', one_mul]
    exact ((LinearMap.congr_fun (hφ _) (C v)).trans (expAdjoint_apply_of_lie_eq_smul
      (by rw [← hCx, ← LieEquiv.map_lie, hv', map_smul]) _)).symm

/-- Commuting fixed points of an automorphism of finite order have at most the dimension of those of
any automorphism that an entire family joins to it. -/
theorem finrank_le_of_path (hh : h ≠ 0) {A : ℂ → g ≃ₗ⁅ℂ⁆ g} {H' : LieSubalgebra ℂ g} {N : ℕ}
    (hA : ∀ (x : g) (ξ : Dual ℂ g), Differentiable ℂ fun u ↦ ξ (A u x))
    (h0 : (A 0 : g →ₗ[ℂ] g) ^ h = 1) (hH : ∀ x, x ∈ H ↔ A 0 x = x)
    (hlie : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0) (hN : N ≠ 0) (h1 : (A 1 : g →ₗ[ℂ] g) ^ N = 1)
    (hH' : ∀ x, x ∈ H' ↔ A 1 x = x) : finrank ℂ H ≤ finrank ℂ H' := by
  have key : ∀ {C : g ≃ₗ⁅ℂ⁆ g} {h : ℕ} {H : LieSubalgebra ℂ g}, h ≠ 0 →
      (C : g →ₗ[ℂ] g) ^ h = 1 → (∀ x, x ∈ H ↔ C x = x) →
        maxGenEigenspace (C : g →ₗ[ℂ] g) 1 = H.toSubmodule := fun hh hC hH ↦
    Submodule.ext fun x ↦ ⟨fun hx ↦ (hH x).2 (apply_eq_self_of_pow_eq_one _ hh hC hx), fun hx ↦
      (mem_maxGenEigenspace _ _ _).2 ⟨1, by simpa [sub_eq_zero] using (hH x).1 hx⟩⟩
  have hV := isLoopTorus_coxeterDegree hh h0 hH hlie
  have h2 := finrank_fixed_le A hA (fun v hv hn ↦ ?_) 1
  · rwa [key hh h0 hH, key hN h1 hH'] at h2
  · refine eq_of_forall_lie_eq fun y ↦ ?_
    rw [hV.semisimple v ((hH v).2 hv) 0 y ((mem_maxGenEigenspace _ _ _).2 ⟨finrank ℂ g, by
      rw [zero_smul, sub_zero, hn, LinearMap.zero_apply]⟩), zero_smul, zero_lie]

/-- **Coxeter automorphisms have the least order** among the automorphisms with commuting fixed
points that differ from them by an inner automorphism. -/
theorem isCoxeterAutomorphism_iff : IsCoxeterAutomorphism C h H ↔
    h ≠ 0 ∧ (C : g →ₗ[ℂ] g) ^ h = 1 ∧ (∀ x, x ∈ H ↔ C x = x) ∧ (∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0) ∧
      ∀ (C' : g ≃ₗ⁅ℂ⁆ g) (N : ℕ), N ≠ 0 → (C' : g →ₗ[ℂ] g) ^ N = 1 →
        (∀ x y, C' x = x → C' y = y → ⁅x, y⁆ = 0) →
          (∃ φ : ℂ → g ≃ₗ⁅ℂ⁆ g, (∀ x, φ 0 x = x) ∧
            (∀ (x : g) (ξ : Dual ℂ g), Differentiable ℂ fun u ↦ ξ (φ u x)) ∧
              ∀ x, C' x = φ 1 (C x)) → h ≤ N := by
  constructor
  · intro hC
    refine ⟨hC.ne_zero, hC.pow_eq_one, hC.mem_iff, hC.lie_eq_zero, ?_⟩
    rintro C' N hN hC'N hlie ⟨φ, hφ0, hφ, hφ1⟩
    let H' : LieSubalgebra ℂ g :=
      { LinearMap.eqLocus (C' : g →ₗ[ℂ] g) LinearMap.id with
        lie_mem' := fun {x y} hx hy ↦ (LieEquiv.map_lie C' x y).trans (congrArg₂ _ hx hy) }
    have hH' : ∀ x, x ∈ H' ↔ C' x = x := fun x ↦ Iff.rfl
    have hlie' : ∀ x ∈ H', ∀ y ∈ H', ⁅x, y⁆ = 0 := fun x hx y hy ↦ hlie x y hx hy
    obtain ⟨M, hM, -, D, hD, -⟩ := exists_isCoxeterAutomorphism_le hN hC'N hH' hlie'
    have h0 : C.trans (φ 0) = C := LieEquiv.ext fun x ↦ hφ0 (C x)
    have h1 : C.trans (φ 1) = C' := LieEquiv.ext fun x ↦ (hφ1 x).symm
    have hle : finrank ℂ H ≤ finrank ℂ H' := finrank_le_of_path hC.ne_zero
      (A := fun u ↦ C.trans (φ u)) (fun x ξ ↦ hφ (C x) ξ) (by rw [h0, hC.pow_eq_one])
      (by rw [h0]; exact hC.mem_iff) hC.lie_eq_zero hN (by rw [h1, hC'N]) (by rwa [h1])
    have hge : finrank ℂ H' ≤ finrank ℂ H := finrank_le_of_path hN
      (A := fun u ↦ C.trans (φ (1 - u)))
      (fun x ξ ↦ (hφ (C x) ξ).comp (differentiable_id.const_sub 1))
      (by rw [sub_zero, h1, hC'N]) (by rwa [sub_zero, h1]) hlie' hC.ne_zero
      (by rw [sub_self, h0, hC.pow_eq_one]) (by rw [sub_self, h0]; exact hC.mem_iff)
    have hpos : 0 < finrank ℂ H := by
      obtain ⟨x, hx, hx0⟩ := hC.isPrincipalGrading.exists_ne_zero
      exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨x, hx⟩, fun e ↦ hx0 (congrArg Subtype.val e)⟩
    have h2 := hC.finrank_eq.symm.trans hD.finrank_eq
    rw [← le_antisymm hle hge, Nat.add_right_cancel_iff] at h2
    exact (Nat.eq_of_mul_eq_mul_right hpos h2).trans_le hM
  · rintro ⟨hh, hC, hH, hlie, hmin⟩
    obtain ⟨M, hM, hle, C', hC', hφ⟩ := exists_isCoxeterAutomorphism_le hh hC hH hlie
    exact hle (hmin C' M hC'.ne_zero hC'.pow_eq_one (fun x y hx hy ↦
      hC'.lie_eq_zero x ((hC'.mem_iff x).2 hx) y ((hC'.mem_iff y).2 hy)) hφ)

end FurtherNotions
