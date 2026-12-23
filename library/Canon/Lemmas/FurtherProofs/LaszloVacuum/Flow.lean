/-
The one-parameter group of a locally nilpotent endomorphism and its action on linear forms.
-/
import Canon.Lemmas.ConformalBlock.Coordinates.LocallyNilpotentExp
import Canon.Lemmas.FurtherProofs.LaszloVacuum.Cylinder

/-!
# Flows of locally nilpotent endomorphisms

A locally nilpotent endomorphism `D` of a complex vector space has the one-parameter group
`exp (a D)`.  The values of a linear form along it are polynomials in `a`, and a cylinder function
has along it the derivatives that the vector field of `D` gives.

## Main definition

* `LaszloVacuum.flow`: the one-parameter group.

## Main results

* `LaszloVacuum.flow_add`: it is one.
* `LaszloVacuum.IsCylinderFunction.hasDerivAt_flow`: derivatives along it.
-/

noncomputable section

open Finset Module Topology

namespace LaszloVacuum

variable {W : Type*} [AddCommGroup W] [Module ℂ W] {D : End ℂ W}

/-- Multiples of a locally nilpotent endomorphism are locally nilpotent. -/
theorem exists_smul_pow_apply_eq_zero (hD : ∀ v, ∃ n, (D ^ n) v = 0) (a : ℂ) (v : W) :
    ∃ n, ((a • D) ^ n) v = 0 := by
  obtain ⟨n, hn⟩ := hD v
  exact ⟨n, by rw [smul_pow, LinearMap.smul_apply, hn, smul_zero]⟩

/-- The one-parameter group `exp (a D)` of a locally nilpotent endomorphism `D`. -/
def flow (hD : ∀ v, ∃ n, (D ^ n) v = 0) (a : ℂ) : End ℂ W :=
  End.locExp (a • D) (exists_smul_pow_apply_eq_zero hD a)

/-- The flow on a vector as a finite sum. -/
theorem flow_apply (hD : ∀ v, ∃ n, (D ^ n) v = 0) (a : ℂ) {v : W} {n : ℕ} (hn : (D ^ n) v = 0) :
    flow hD a v = ∑ j ∈ range n, ((j.factorial : ℂ)⁻¹ * a ^ j) • (D ^ j) v := by
  rw [flow, End.locExp_apply_eq_truncExp _
    (show ((a • D) ^ n) v = 0 by rw [smul_pow, LinearMap.smul_apply, hn, smul_zero]) le_rfl,
    End.truncExp_apply]
  exact sum_congr rfl fun j _ => by rw [smul_pow, LinearMap.smul_apply, smul_smul]

/-- The flow at time zero. -/
theorem flow_zero (hD : ∀ v, ∃ n, (D ^ n) v = 0) : flow hD 0 = 1 := by
  ext v
  obtain ⟨n, hn⟩ := hD v
  rw [flow_apply hD 0 (n := n + 1) (by rw [pow_succ', End.mul_apply, hn, map_zero]),
    sum_range_succ', sum_eq_zero fun j _ => by rw [pow_succ, mul_zero, mul_zero, zero_smul]]
  simp

/-- The flow is a one-parameter group. -/
theorem flow_add (hD : ∀ v, ∃ n, (D ^ n) v = 0) (a b : ℂ) (v : W) :
    flow hD (a + b) v = flow hD a (flow hD b v) := by
  obtain ⟨n, hn⟩ := hD v
  have hw : (D ^ n) (flow hD b v) = 0 := by
    rw [flow_apply hD b hn, map_sum]
    exact sum_eq_zero fun j _ => by
      rw [map_smul, ← End.mul_apply, ← pow_add, add_comm, pow_add, End.mul_apply, hn, map_zero,
        smul_zero]
  rw [flow_apply hD a hw, flow_apply hD b hn, flow_apply hD (a + b) hn]
  have h1 : ∀ i, ((i.factorial : ℂ)⁻¹ * a ^ i) • (D ^ i) (∑ j ∈ range n,
      ((j.factorial : ℂ)⁻¹ * b ^ j) • (D ^ j) v) = ∑ j ∈ range n,
        ((i.factorial : ℂ)⁻¹ * a ^ i * ((j.factorial : ℂ)⁻¹ * b ^ j)) • (D ^ (i + j)) v := by
    intro i
    rw [map_sum, smul_sum]
    exact sum_congr rfl fun j _ => by rw [map_smul, smul_smul, ← End.mul_apply, ← pow_add]
  simp only [h1]
  rw [eq_of_sub_eq_zero ((Submodule.mem_bot ℂ).1 (sum_range_sum_range_sub_mem ⊥
    (fun i j => ((i.factorial : ℂ)⁻¹ * a ^ i * ((j.factorial : ℂ)⁻¹ * b ^ j)) • (D ^ (i + j)) v) n
    fun i j _ _ hij => by simp [End.pow_map_zero_of_le hij hn]))]
  refine sum_congr rfl fun m _ => ?_
  rw [(Commute.all a b).add_pow', mul_sum, sum_smul]
  refine sum_congr rfl fun ij hij => ?_
  have h := End.inv_factorial_mul_choose (k := ℂ) (mem_antidiagonal.1 hij)
  rw [mem_antidiagonal.1 hij, nsmul_eq_mul]
  congr 1
  linear_combination a ^ ij.1 * b ^ ij.2 * h

/-- The values of a linear form along the flow are differentiable. -/
theorem hasDerivAt_apply_flow (hD : ∀ v, ∃ n, (D ^ n) v = 0) (T : Dual ℂ W) (v : W) (a : ℂ) :
    HasDerivAt (fun b => T (flow hD b v)) (T (flow hD a (D v))) a := by
  obtain ⟨n, hn⟩ := hD v
  have hn' : (D ^ (n + 1)) v = 0 := by rw [pow_succ', End.mul_apply, hn, map_zero]
  have h1 : (fun b => T (flow hD b v)) = fun b : ℂ => ∑ j ∈ range (n + 1),
      (j.factorial : ℂ)⁻¹ * b ^ j * T ((D ^ j) v) := by
    ext b
    rw [flow_apply hD b hn', map_sum]
    exact sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
  have h2 : T (flow hD a (D v)) = ∑ j ∈ range (n + 1),
      (j.factorial : ℂ)⁻¹ * (j * a ^ (j - 1)) * T ((D ^ j) v) := by
    rw [flow_apply hD a (n := n) (by rw [← End.mul_apply, ← pow_succ, hn']), map_sum,
      sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, ← End.mul_apply, ← pow_succ, Nat.add_sub_cancel,
      Nat.factorial_succ]
    have h3 : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero j)
    push_cast at h3 ⊢
    field_simp
  rw [h1, h2]
  exact HasDerivAt.fun_sum fun j _ => ((hasDerivAt_pow j a).const_mul _).mul_const _

/-- A cylinder function is differentiable along the flow. -/
theorem IsCylinderFunction.hasDerivAt_flow {S : Set (Dual ℂ W)} {f : Dual ℂ W → ℂ}
    (hf : IsCylinderFunction S f) (hS : IsLineOpen S) (hD : ∀ v, ∃ n, (D ^ n) v = 0)
    {T : Dual ℂ W} {a : ℂ} (hT : ∀ᶠ b in 𝓝 a, T ∘ₗ flow hD b ∈ S) :
    HasDerivAt (fun b => f (T ∘ₗ flow hD b)) (LaszloVacuum.along S D f (T ∘ₗ flow hD a)) a := by
  obtain ⟨ι, _, u, H, h⟩ := hf
  have hTa : T ∘ₗ flow hD a ∈ S := hT.self_of_nhds
  rw [h.along_apply hS D hTa]
  have h1 : HasDerivAt (fun b : ℂ => fun r => (T ∘ₗ flow hD b) (u r))
      (fun r => (T ∘ₗ flow hD a) (D (u r))) a :=
    hasDerivAt_pi.2 fun r => hasDerivAt_apply_flow hD T (u r) a
  refine (((h _ hTa).1.differentiableAt.hasFDerivAt).comp_hasDerivAt a h1).congr_of_eventuallyEq ?_
  filter_upwards [hT] with b hb using (h _ hb).2

end LaszloVacuum

end
