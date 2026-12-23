/-
Families of power series indexed by `Option ι`: sums, weighted families, and the tensors of
indicator families in the completed tensor square.
-/
import Canon.Lemmas.Hadic.Linear
import Canon.Lemmas.Hadic.Sum
import Mathlib.Algebra.Algebra.Pi

/-!
# Weighted families of power series

Lemmas on the algebra `Option ι → k⟦X⟧` of the families of power series indexed by `Option ι`,
with the pointwise operations, as they are used for a subalgebra with a weighted topological
basis and a two-tensor presented by it (`Canon.Hadic.Core.Witnesses.WeightedBasis`):

* sums and `0`-convergence of families indexed by `Option ι`;
* the families `f` with `f (some n) = f none + h^(w n) b n`, for a family `b` that tends to
  `0`, are closed under sums and products and contain the constants;
* the tensors `δ_i ⊗̂ δ_j` of indicator families, and a convergent sum
  `D = ∑ t n • δ_n ⊗̂ δ_(τ n)`: its flip, and the vanishing of the product of the flip and `D`
  when `t (τ n) t n = 0` for all `n`.
-/

open PowerSeries

namespace Hadic

variable (k : Type*) [CommRing k] {ι : Type*}

/-- A family indexed by `Option ι` tends to `0` when its restriction to `ι` does. -/
theorem isZeroConvergent_option {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V]
    {x : Option ι → V} (hx : IsZeroConvergent k fun i => x (some i)) : IsZeroConvergent k x := by
  classical
  rw [isZeroConvergent_iff] at hx ⊢
  intro n
  obtain ⟨F, hF⟩ := hx n
  refine ⟨insert none (F.map Function.Embedding.some), fun i hi => ?_⟩
  cases i with
  | none => exact absurd (Finset.mem_insert_self _ _) hi
  | some j =>
    exact hF j fun hj => hi (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hj))

/-- A family indexed by `Option ι` has the sum `x none + s` when its restriction to `ι` has the
sum `s`. -/
theorem HasSum.option {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V] {x : Option ι → V} {s : V}
    (hx : HasSum k (fun i => x (some i)) s) : HasSum k x (x none + s) := by
  classical
  intro n
  obtain ⟨F, hF⟩ := hx n
  refine ⟨Finset.insertNone F, fun G hG => ?_⟩
  have hG' : F ⊆ Finset.eraseNone G := fun i hi =>
    Finset.mem_eraseNone.2 (hG (Finset.some_mem_insertNone.2 hi))
  obtain ⟨y, hy⟩ := hF _ hG'
  refine ⟨y, ?_⟩
  have hnone : none ∈ G := hG (Finset.none_mem_insertNone)
  have hsum : ∑ i ∈ G, x i = x none + ∑ i ∈ Finset.eraseNone G, x (some i) := by
    rw [← Finset.sum_insertNone, Finset.insertNone_eraseNone, Finset.insert_eq_of_mem hnone]
  rw [hsum, ← hy]
  abel

/-- In a ring, `(1 + c) (1 + d) = 1 + (c + d)` when `c d = 0`. -/
theorem one_add_mul_one_add {T : Type*} [Ring T] {c d : T} (h : c * d = 0) :
    (1 + c) * (1 + d) = 1 + (c + d) := by
  rw [add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, h, add_zero]
  abel

/-- The families `f` with `f (some n) = f none + h^(w n) b n`, for a family `b` that tends to
`0`, are closed under products. -/
theorem weighted_mul_mem (w : ι → ℕ) {f g : Option ι → k⟦X⟧}
    (hf : ∃ b : ι → k⟦X⟧, IsZeroConvergent k b ∧ ∀ n, f (some n) = f none + X ^ w n * b n)
    (hg : ∃ b : ι → k⟦X⟧, IsZeroConvergent k b ∧ ∀ n, g (some n) = g none + X ^ w n * b n) :
    ∃ b : ι → k⟦X⟧, IsZeroConvergent k b ∧
      ∀ n, (f * g) (some n) = (f * g) none + X ^ w n * b n := by
  obtain ⟨b, hb, hf⟩ := hf
  obtain ⟨b', hb', hg⟩ := hg
  refine ⟨fun n => f none * b' n + g none * b n + X ^ w n * b n * b' n, ?_, fun n => ?_⟩
  · exact ((hb'.smul k (f none)).add k (hb.smul k (g none))).add k
      (hb'.smul_left k fun n => X ^ w n * b n)
  · rw [Pi.mul_apply, Pi.mul_apply, hf, hg]
    ring

/-- The families `f` with `f (some n) = f none + h^(w n) b n`, for a family `b` that tends to
`0`, are closed under sums. -/
theorem weighted_add_mem (w : ι → ℕ) {f g : Option ι → k⟦X⟧}
    (hf : ∃ b : ι → k⟦X⟧, IsZeroConvergent k b ∧ ∀ n, f (some n) = f none + X ^ w n * b n)
    (hg : ∃ b : ι → k⟦X⟧, IsZeroConvergent k b ∧ ∀ n, g (some n) = g none + X ^ w n * b n) :
    ∃ b : ι → k⟦X⟧, IsZeroConvergent k b ∧
      ∀ n, (f + g) (some n) = (f + g) none + X ^ w n * b n := by
  obtain ⟨b, hb, hf⟩ := hf
  obtain ⟨b', hb', hg⟩ := hg
  exact ⟨fun n => b n + b' n, hb.add k hb', fun n => by
    rw [Pi.add_apply, Pi.add_apply, hf, hg]
    ring⟩

/-- The constant families have the form `f (some n) = f none + h^(w n) b n` with `b = 0`. -/
theorem weighted_algebraMap_mem (w : ι → ℕ) (r : k⟦X⟧) :
    ∃ b : ι → k⟦X⟧, IsZeroConvergent k b ∧ ∀ n, algebraMap k⟦X⟧ (Option ι → k⟦X⟧) r (some n) =
      algebraMap k⟦X⟧ (Option ι → k⟦X⟧) r none + X ^ w n * b n :=
  ⟨0, isZeroConvergent_zero k, fun n => by
    rw [Pi.zero_apply, mul_zero, add_zero]
    rfl⟩

section Tensors

variable [DecidableEq ι]

/-- The tensor `δ_i ⊗̂ δ_j` of the families with one entry `1`, at `i` and at `j`, and the others
`0`. -/
noncomputable def unitTensor (i j : Option ι) :
    completedTensor k (Option ι → k⟦X⟧) (Option ι → k⟦X⟧) :=
  tmul k (Pi.single i 1) (Pi.single j 1)

/-- The product of `δ_i ⊗̂ δ_j` and `δ_i' ⊗̂ δ_j'` vanishes when `i ≠ i'`. -/
theorem unitTensor_mul_of_ne {i i' : Option ι} (h : i ≠ i') (j j' : Option ι) :
    unitTensor k i j * unitTensor k i' j' = 0 := by
  have h0 : (Pi.single i 1 : Option ι → k⟦X⟧) * Pi.single i' 1 = 0 := by
    funext l
    rw [Pi.mul_apply, Pi.single_apply, Pi.single_apply, Pi.zero_apply]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) h
    · exact mul_zero _
    · exact zero_mul _
    · exact zero_mul _
  rw [unitTensor, unitTensor, tmul_mul_tmul, h0, zero_tmul]

variable {τ : ι → ι} {t : ι → k⟦X⟧}
  {D : completedTensor k (Option ι → k⟦X⟧) (Option ι → k⟦X⟧)}

/-- The flip of `D = ∑ t n • δ_n ⊗̂ δ_(τ n)` is `∑ t n • δ_(τ n) ⊗̂ δ_n`. -/
theorem hasSum_comm_unitTensor
    (hD : HasSum k (fun n => t n • unitTensor k (some n) (some (τ n))) D) :
    HasSum k (fun n => t n • unitTensor k (some (τ n)) (some n))
      (completedTensorComm k (Option ι → k⟦X⟧) (Option ι → k⟦X⟧) D) := by
  have h := hD.map k (completedTensorComm k (Option ι → k⟦X⟧) (Option ι → k⟦X⟧)).toLinearMap
  have e : (fun n => (completedTensorComm k (Option ι → k⟦X⟧) (Option ι → k⟦X⟧)).toLinearMap
      (t n • unitTensor k (some n) (some (τ n)))) =
      fun n => t n • unitTensor k (some (τ n)) (some n) := by
    funext n
    rw [AlgHom.toLinearMap_apply, map_smul, unitTensor, completedTensorComm_tmul, unitTensor]
  rw [e] at h
  exact h

/-- For `D = ∑ t n • δ_n ⊗̂ δ_(τ n)` with `t (τ n) t n = 0` for all `n`, the product of the flip
of `D` and `D` vanishes. -/
theorem completedTensorComm_mul_self_eq_zero (h0 : ∀ n, t (τ n) * t n = 0)
    (hD : HasSum k (fun n => t n • unitTensor k (some n) (some (τ n))) D) :
    completedTensorComm k (Option ι → k⟦X⟧) (Option ι → k⟦X⟧) D * D = 0 := by
  have hC := hasSum_comm_unitTensor k hD
  have hterm : ∀ n n' : ι, (t n' • unitTensor k (some (τ n')) (some n')) *
      (t n • unitTensor k (some n) (some (τ n))) = 0 := by
    intro n n'
    rw [smul_mul_smul_comm]
    by_cases h : τ n' = n
    · rw [← h, mul_comm, h0, zero_smul]
    · rw [unitTensor_mul_of_ne k (fun h' => h (Option.some_injective _ h')), smul_zero]
  have hprod1 : ∀ n : ι, completedTensorComm k (Option ι → k⟦X⟧) (Option ι → k⟦X⟧) D *
      (t n • unitTensor k (some n) (some (τ n))) = 0 := by
    intro n
    have h := hC.map k (LinearMap.mulRight k⟦X⟧ (t n • unitTensor k (some n) (some (τ n))))
    have e : (fun n' => LinearMap.mulRight k⟦X⟧ (t n • unitTensor k (some n) (some (τ n)))
        (t n' • unitTensor k (some (τ n')) (some n'))) = 0 := funext fun n' => hterm n n'
    rw [e] at h
    exact ((hasSum_zero k).unique k h).symm
  have h := hD.map k (LinearMap.mulLeft k⟦X⟧
    (completedTensorComm k (Option ι → k⟦X⟧) (Option ι → k⟦X⟧) D))
  have e : (fun n => LinearMap.mulLeft k⟦X⟧
      (completedTensorComm k (Option ι → k⟦X⟧) (Option ι → k⟦X⟧) D)
      (t n • unitTensor k (some n) (some (τ n)))) = 0 := funext hprod1
  rw [e] at h
  exact ((hasSum_zero k).unique k h).symm

end Tensors

end Hadic
