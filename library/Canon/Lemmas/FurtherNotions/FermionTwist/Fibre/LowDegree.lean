import Canon.Lemmas.FurtherNotions.FermionTwist.Fibre.Wick

/-!
# Elements of low degree in an exterior algebra

## Main definitions

* `FurtherNotions.lowDegree K M k`: the sums of products of fewer than `k` vectors.

## Main results

* `FurtherNotions.wick_sub_mem_lowDegree`: the exponential of a contraction changes a product only by
  elements of lower degree.
-/

noncomputable section

namespace FurtherNotions

open CliffordAlgebra (contractLeft involute)
open LinearMap (BilinForm)
open Module (Dual)

variable (K : Type*) [Field K] (M : Type*) {N : Type*} [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N]

/-- The sums of products of fewer than `k` vectors. -/
def lowDegree (k : ℕ) : Submodule K (ExteriorAlgebra K M) :=
  ⨆ j : Fin k, LinearMap.range (ExteriorAlgebra.ι K) ^ (j : ℕ)

variable {K M} {k : ℕ} {x : ExteriorAlgebra K M}

theorem mem_lowDegree {j : ℕ} (h : j < k)
    (hx : x ∈ LinearMap.range (ExteriorAlgebra.ι K : M →ₗ[K] _) ^ j) : x ∈ lowDegree K M k :=
  Submodule.mem_iSup_of_mem (p := fun j : Fin k => LinearMap.range (ExteriorAlgebra.ι K) ^ (j : ℕ))
    ⟨j, h⟩ hx

theorem lowDegree_le {C : Submodule K (ExteriorAlgebra K M)}
    (h : ∀ j < k, LinearMap.range (ExteriorAlgebra.ι K : M →ₗ[K] _) ^ j ≤ C) :
    lowDegree K M k ≤ C :=
  iSup_le fun j => h j j.2

theorem lowDegree_mono {j : ℕ} (h : j ≤ k) : lowDegree K M j ≤ lowDegree K M k :=
  lowDegree_le fun _ hi _ => mem_lowDegree (hi.trans_le h)

theorem ι_mul_mem_pow (m : M) (hx : x ∈ LinearMap.range (ExteriorAlgebra.ι K : M →ₗ[K] _) ^ k) :
    ExteriorAlgebra.ι K m * x ∈ LinearMap.range (ExteriorAlgebra.ι K : M →ₗ[K] _) ^ (k + 1) :=
  pow_succ' (LinearMap.range (ExteriorAlgebra.ι K : M →ₗ[K] _)) k ▸
    Submodule.mul_mem_mul ⟨m, rfl⟩ hx

theorem ι_mul_mem_lowDegree (m : M) (hx : x ∈ lowDegree K M k) :
    ExteriorAlgebra.ι K m * x ∈ lowDegree K M (k + 1) := by
  have h : lowDegree K M k ≤
      (lowDegree K M (k + 1)).comap (LinearMap.mulLeft K (ExteriorAlgebra.ι K m)) :=
    lowDegree_le fun j hj x hx => mem_lowDegree (Nat.succ_lt_succ hj) (ι_mul_mem_pow m hx)
  exact h hx

/-- An induction on products of `k` vectors. -/
theorem pow_induction {C : ℕ → ExteriorAlgebra K M → Prop} (one : ∀ r, C 0 (algebraMap K _ r))
    (add : ∀ k x y, C k x → C k y → C k (x + y))
    (ι_mul : ∀ k m x, x ∈ LinearMap.range (ExteriorAlgebra.ι K : M →ₗ[K] _) ^ k → C k x →
      C (k + 1) (ExteriorAlgebra.ι K m * x))
    (hx : x ∈ LinearMap.range (ExteriorAlgebra.ι K : M →ₗ[K] _) ^ k) : C k x := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r => exact one r
  | add x y i _ _ h h' => exact add i x y h h'
  | mem_mul m hm i x hx h =>
    obtain ⟨m, rfl⟩ := hm
    exact ι_mul i m x hx h

theorem contractLeft_mem_lowDegree (d : Dual K M)
    (hx : x ∈ LinearMap.range (ExteriorAlgebra.ι K : M →ₗ[K] _) ^ k) :
    contractLeft d x ∈ lowDegree K M k := by
  refine pow_induction (C := fun k x => contractLeft d x ∈ lowDegree K M k) (fun r => ?_)
    (fun k x y h h' => ?_) (fun k m x hx h => ?_) hx
  · rw [CliffordAlgebra.contractLeft_algebraMap]
    exact zero_mem _
  · rw [map_add]
    exact add_mem h h'
  · have e : contractLeft d (ExteriorAlgebra.ι K m * x) =
        d m • x - ExteriorAlgebra.ι K m * contractLeft d x :=
      CliffordAlgebra.contractLeft_ι_mul _ _ x
    rw [e]
    exact sub_mem (Submodule.smul_mem _ _ (mem_lowDegree k.lt_succ_self hx))
      (ι_mul_mem_lowDegree m h)

theorem contractLeft_mem_lowDegree_of_mem (d : Dual K M) (hx : x ∈ lowDegree K M k) :
    contractLeft d x ∈ lowDegree K M k := by
  have h : lowDegree K M k ≤ (lowDegree K M k).comap (contractLeft d) :=
    lowDegree_le fun j hj x hx => lowDegree_mono hj.le (contractLeft_mem_lowDegree d hx)
  exact h hx

/-- The exponential of a contraction changes a product only by elements of lower degree. -/
theorem wick_sub_mem_lowDegree {B : BilinForm K M} (hB : B.IsAlt)
    (hx : x ∈ LinearMap.range (ExteriorAlgebra.ι K : M →ₗ[K] _) ^ k) :
    wick B hB x - x ∈ lowDegree K M k := by
  refine pow_induction (C := fun k x => wick B hB x - x ∈ lowDegree K M k) (fun r => ?_)
    (fun k x y h h' => ?_) (fun k m x hx h => ?_) hx
  · rw [wick_algebraMap, sub_self]
    exact zero_mem _
  · rw [map_add, add_sub_add_comm]
    exact add_mem h h'
  · have e : contractLeft (B m) (wick B hB x) =
        contractLeft (B m) (wick B hB x - x) + contractLeft (B m) x := by
      rw [← map_add, sub_add_cancel]
    rw [wick_ι_mul, sub_right_comm, ← mul_sub, e]
    refine sub_mem (ι_mul_mem_lowDegree m h) (lowDegree_mono k.le_succ (add_mem ?_ ?_))
    · exact contractLeft_mem_lowDegree_of_mem _ h
    · exact contractLeft_mem_lowDegree _ hx

theorem wick_mem_lowDegree {B : BilinForm K M} (hB : B.IsAlt) (hx : x ∈ lowDegree K M k) :
    wick B hB x ∈ lowDegree K M k := by
  have h : lowDegree K M k ≤ (lowDegree K M k).comap (wick B hB) := lowDegree_le fun j hj x hx =>
    Submodule.mem_comap.2 ((sub_add_cancel (wick B hB x) x) ▸
      add_mem (lowDegree_mono hj.le (wick_sub_mem_lowDegree hB hx)) (mem_lowDegree hj hx))
  exact h hx

theorem map_mem_lowDegree (f : M →ₗ[K] N) (hx : x ∈ lowDegree K M k) :
    ExteriorAlgebra.map f x ∈ lowDegree K N k := by
  have h : lowDegree K M k ≤ (lowDegree K N k).comap (ExteriorAlgebra.map f).toLinearMap :=
    lowDegree_le fun j hj x hx => mem_lowDegree hj (pow_induction (C := fun k x =>
      ExteriorAlgebra.map f x ∈ LinearMap.range (ExteriorAlgebra.ι K : N →ₗ[K] _) ^ k)
        (fun r => ?_) (fun k x y h h' => ?_) (fun k m x hx h => ?_) hx)
  · exact h hx
  · rw [AlgHom.commutes, pow_zero]
    exact Submodule.algebraMap_mem r
  · rw [map_add]
    exact add_mem h h'
  · rw [map_mul, ExteriorAlgebra.map_apply_ι]
    exact ι_mul_mem_pow _ h

end FurtherNotions

end
