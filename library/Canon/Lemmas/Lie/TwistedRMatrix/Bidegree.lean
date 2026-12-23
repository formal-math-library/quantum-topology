import Canon.Lemmas.Lie.TwistedRMatrix.PrincipalElement

/-!
# The two degrees of a torus with a principal element

The principal element splits every degree by its eigenvalues, so that the weight spaces have a
second degree, the value of the weight. The second degree one is the sum of the spaces of the simple
weights.

## Main definitions

* `LieAlgebra.bidegree`: the vectors of given degrees.

## Main results

* `LieAlgebra.IsPrincipalElement.induction_bidegree`: these spaces are sums of weight spaces.
* `LieAlgebra.IsPrincipalElement.killingForm_eq_zero`: they are orthogonal unless opposite.
-/

noncomputable section

open Module Module.End LieModule

namespace LieAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {N M : ℕ} {V : ℤ → Submodule K L}
  {h : LieSubalgebra K L} {f : L × ℤ →+ ℚ} {s t u v x y : L} {m n m' n' : ℤ}

/-- The vectors of degree `n` that are eigenvectors of `ad x` for the value `m - n M / N`. -/
def bidegree (N M : ℕ) (V : ℤ → Submodule K L) (x : L) (n m : ℤ) : Submodule K L :=
  V n ⊓ eigenspace (ad K L x) (m - n * (M / N))

theorem mem_bidegree :
    v ∈ bidegree N M V x n m ↔ v ∈ V n ∧ ⁅x, v⁆ = (m - n * (M / N : K)) • v := by
  rw [bidegree, Submodule.mem_inf, mem_eigenspace_iff, ad_apply]

namespace IsPrincipalElement

variable (hx : IsPrincipalElement N M V h f x)
include hx

theorem loopWeight_le_bidegree (hm : killingForm K L t x + n * (M / N : K) = m) :
    loopWeight V h t n ≤ bidegree N M V x n m := fun v hv ↦ by
  rw [mem_loopWeight] at hv
  rw [mem_bidegree, hv.2 x hx.mem, ← hm, add_sub_cancel_right]
  exact ⟨hv.1, rfl⟩

variable [CharZero K]

theorem bidegree_add_period (n m k : ℤ) :
    bidegree N M V x (n + k * N) (m + k * M) = bidegree N M V x n m := by
  rw [bidegree, bidegree, hx.order.torus.grading.eq_of_dvd (n := n) (by simp),
    hx.apply_add_period]
  push_cast
  ring_nf

theorem lie_mem_bidegree (hu : u ∈ bidegree N M V x n m) (hv : v ∈ bidegree N M V x n' m') :
    ⁅u, v⁆ ∈ bidegree N M V x (n + n') (m + m') := by
  rw [mem_bidegree] at hu hv ⊢
  refine ⟨hx.order.torus.grading.lie_mem hu.1 hv.1, ?_⟩
  rw [leibniz_lie, hu.2, hv.2, smul_lie, lie_smul, ← add_smul]
  push_cast
  ring_nf

/-- Vectors pair to zero unless their degrees are opposite up to the periods. -/
theorem killingForm_eq_zero (hu : u ∈ bidegree N M V x n m) (hv : v ∈ bidegree N M V x n' m')
    (hne : (m + m') * N ≠ (n + n') * M) : killingForm K L u v = 0 := by
  have hN : (N : K) ≠ 0 := Nat.cast_ne_zero.2 hx.order.torus.grading.ne_zero
  rw [mem_bidegree] at hu hv
  have h1 := LieModule.traceForm_apply_lie_apply K L L u x v
  rw [← lie_skew, map_neg, LinearMap.neg_apply, hu.2, hv.2, map_smul, map_smul,
    LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at h1
  have h2 : ((m + m') * N - (n + n') * M : K) * killingForm K L u v = 0 := by
    have h3 : (m - n * (M / N : K) + (m' - n' * (M / N : K))) * killingForm K L u v = 0 := by
      linear_combination -h1
    field_simp at h3
    linear_combination h3
  refine (mul_eq_zero.1 h2).resolve_left fun h0 ↦ hne ?_
  have h4 : ((m + m') * N : K) = (n + n') * M := sub_eq_zero.1 h0
  exact_mod_cast h4

variable [FiniteDimensional K L] [IsSimple K L] [IsAlgClosed K]

/-- To prove a linear statement for the vectors of given degrees it suffices to treat weight
vectors. -/
theorem induction_bidegree {p : L → Prop} (h0 : p 0) (hadd : ∀ u v, p u → p v → p (u + v))
    (hp : ∀ t ∈ h, killingForm K L t x + n * (M / N : K) = m → ∀ v ∈ loopWeight V h t n, p v)
    (hv : v ∈ bidegree N M V x n m) : p v := by
  have hv' := hx.order.torus.mem_iSup_inf_loopWeight (W := bidegree N M V x n m)
    (fun k hk w hw ↦ ?_) inf_le_left hv
  · clear hv
    induction hv' using Submodule.iSup_induction' with
    | zero => exact h0
    | add u v _ _ hu hv => exact hadd u v hu hv
    | mem t w hw =>
      rcases eq_or_ne w 0 with rfl | hw0
      · exact h0
      refine hp t t.2 ?_ w hw.2
      have h1 := (mem_bidegree.1 hw.1).2
      rw [(mem_loopWeight.1 hw.2).2 x hx.mem] at h1
      rw [smul_left_injective K hw0 h1, sub_add_cancel]
  · rw [mem_bidegree] at hw ⊢
    refine ⟨by simpa using hx.order.torus.grading.lie_mem (hx.order.torus.le_zero k hk) hw.1, ?_⟩
    rw [leibniz_lie, hx.order.torus.lie_eq_zero x hx.mem k hk, zero_lie, zero_add, hw.2, lie_smul]

/-- To prove a linear statement it suffices to treat the vectors with two degrees. -/
theorem induction_all {p : L → Prop} (h0 : p 0) (hadd : ∀ u v, p u → p v → p (u + v))
    (hp : ∀ n m, ∀ v ∈ bidegree N M V x n m, p v) (v : L) : p v := by
  induction v using hx.order.torus.induction_loopWeight with
  | h0 => exact h0
  | hadd u w h1 h2 => exact hadd u w h1 h2
  | hp t ht n v hv =>
    rcases eq_or_ne v 0 with rfl | hv0
    · exact h0
    obtain ⟨m, hm⟩ := hx.exists_int (isLoopWeight_of_mem ht hv hv0)
    exact hp n m v (hx.loopWeight_le_bidegree hm hv)

end IsPrincipalElement

end LieAlgebra
