import Canon.Lemmas.Lie.TwistedRMatrix.Bidegree
import Canon.Lemmas.Lie.TwistedRMatrix.FamilyOrder
import Canon.Lemmas.Lie.TrigonometricRMatrix.Gauge

/-!
# Comparison of two families of operators

A family of operators and one on the grading by the second degree agree when they agree in degree
zero on the torus and the vectors of simple weight have the same partners: brackets of pairs are
pairs, and the negative degrees follow by transposition.

## Main results

* `LieAlgebra.IsSameFamily.map_eq`: the two families agree.
* `LieAlgebra.IsSameFamily.isRegradingBy`: the change of grading.
-/

noncomputable section

open Module Module.End LieModule
open LieAlgebra.BelavinDrinfeld

namespace LieAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {N M : ℕ} {V W : ℤ → Submodule K L}
  {F G : ℤ → Module.End K L} {h : LieSubalgebra K L} {f : L × ℤ →+ ℚ} {s t u v x y : L}
  {m n m' n' : ℤ}

/-- Two families, the second on a grading that refines the second degree, which agree on the torus
and have the same partners of the vectors of simple weight. -/
structure IsSameFamily (N M : ℕ) (V W : ℤ → Submodule K L) (F G : ℤ → Module.End K L)
    (h : LieSubalgebra K L) (f : L × ℤ →+ ℚ) (x : L) : Prop where
  order : IsFamilyOrder N V F h f
  principal : IsPrincipalElement N M V h f x
  cayley : IsLoopCayley (killingForm K L) M W G
  bidegree_le : ∀ n m, bidegree N M V x n m ≤ W m
  map_torus : ∀ y ∈ h, F 0 y = G 0 y
  exists_simple : ∀ q, IsSimpleWeight V h f q → ∀ e ∈ loopWeight V h q.1 q.2,
    ∃ v ∈ bidegree N M V x q.2 1, IsLoopPair V F q.2 e v ∧ IsLoopPair W G 1 e v

namespace IsSameFamily

variable [FiniteDimensional K L] [IsSimple K L] [CharZero K] [IsAlgClosed K]
  (hS : IsSameFamily N M V W F G h f x)
include hS

/-- Vectors of positive degree have a common partner. -/
theorem exists_pair (hm : 0 < m) (hy : y ∈ bidegree N M V x n m) :
    ∃ z ∈ bidegree N M V x n m, IsLoopPair V F n y z ∧ IsLoopPair W G m y z := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨(m - 1).toNat, by omega⟩
  clear hm
  have hV := hS.order.order.torus
  have hadd : ∀ n m u v, (∃ z ∈ bidegree N M V x n m, IsLoopPair V F n u z ∧ IsLoopPair W G m u z) →
      (∃ z ∈ bidegree N M V x n m, IsLoopPair V F n v z ∧ IsLoopPair W G m v z) →
      ∃ z ∈ bidegree N M V x n m, IsLoopPair V F n (u + v) z ∧ IsLoopPair W G m (u + v) z := by
    rintro n m u v ⟨z, hz, h1, h2⟩ ⟨z', hz', h1', h2'⟩
    exact ⟨z + z', add_mem hz hz', h1.add h1', h2.add h2'⟩
  have hzero : ∀ n m, ∃ z ∈ bidegree N M V x n m, IsLoopPair V F n 0 z ∧ IsLoopPair W G m 0 z :=
    fun n m ↦ ⟨0, zero_mem _, IsLoopPair.zero n, IsLoopPair.zero m⟩
  induction k generalizing n y with
  | zero =>
    refine hS.principal.induction_bidegree (hzero _ _) (hadd _ _) (fun t ht hm v hv ↦ ?_) hy
    rcases eq_or_ne v 0 with rfl | hv0
    · exact hzero _ _
    exact hS.exists_simple (t, n) (hS.principal.isSimpleWeight (isLoopWeight_of_mem ht hv hv0)
      (by simpa using hm)) v hv
  | succ k ih =>
    refine hS.principal.induction_bidegree (hzero _ _) (hadd _ _) (fun t ht hm v hv ↦ ?_) hy
    have hsp := hS.order.order.loopWeight_le_span ht hv
    clear hv
    induction hsp using Submodule.span_induction with
    | zero => exact hzero _ _
    | add u v _ _ hu hv => exact hadd _ _ u v hu hv
    | smul c u _ hu =>
      obtain ⟨z, hz, h1, h2⟩ := hu
      exact ⟨c • z, Submodule.smul_mem _ c hz, h1.smul c, h2.smul c⟩
    | mem w hw =>
      obtain ⟨q, hq, e, he, u, hu, rfl⟩ := hw
      obtain ⟨z, hz, h1, h2⟩ := hS.exists_simple q hq e he
      obtain ⟨z', hz', h1', h2'⟩ := ih (n := n - q.2) (y := u)
        (hS.principal.loopWeight_le_bidegree (by
          have h3 := hS.principal.apply_simple q hq
          rw [map_sub, LinearMap.sub_apply]
          push_cast at hm ⊢
          linear_combination hm - h3) hu)
      have h3 := hS.principal.lie_mem_bidegree hz hz'
      have h4 := h1.lie hS.order.cayley h1'
      have h5 := h2.lie hS.cayley h2'
      rw [add_sub_cancel] at h3 h4
      have h6 : (1 : ℤ) + ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
      rw [h6] at h3 h5
      exact ⟨_, h3, h4, h5⟩

/-- The families agree in positive degrees and preserve the degrees. -/
theorem map_eq_of_pos (hm : 0 < m) (hy : y ∈ bidegree N M V x n m) :
    F n y = G m y ∧ F n y ∈ bidegree N M V x n m := by
  let D : Submodule K L := bidegree N M V x n m ⊓ LinearMap.ker (F n - G m) ⊓
    (bidegree N M V x n m).comap (F n)
  suffices D = bidegree N M V x n m by
    rw [← this] at hy
    exact ⟨sub_eq_zero.1 hy.1.2, hy.2⟩
  refine Submodule.eq_of_le_of_finrank_le (inf_le_left.trans inf_le_left) ?_
  refine (Submodule.finrank_mono (t := D.map (F n)) fun u hu ↦ ?_).trans
    (Submodule.finrank_map_le (F n) D)
  obtain ⟨z, hz, h1, h2⟩ := hS.exists_pair hm hu
  refine ⟨u - z, ⟨⟨sub_mem hu hz, ?_⟩, ?_⟩, h1.2⟩
  · change F n (u - z) - G m (u - z) = 0
    rw [h1.2, h2.2, sub_self]
  · change F n (u - z) ∈ bidegree N M V x n m
    rwa [h1.2]

/-- The families agree in nonnegative degrees and preserve the degrees. -/
theorem map_eq_of_nonneg (hm : 0 ≤ m) (hy : y ∈ bidegree N M V x n m) :
    F n y = G m y ∧ F n y ∈ bidegree N M V x n m := by
  rcases hm.lt_or_eq with hm | rfl
  · exact hS.map_eq_of_pos hm hy
  refine hS.principal.induction_bidegree
    (p := fun y ↦ F n y = G 0 y ∧ F n y ∈ bidegree N M V x n 0) (by simp) (fun u v hu hv ↦ ?_)
    (fun t ht hm v hv ↦ ?_) hy
  · rw [map_add, map_add, hu.1, hv.1]
    exact ⟨rfl, hu.1 ▸ hv.1 ▸ add_mem hu.2 hv.2⟩
  · rcases eq_or_ne v 0 with rfl | hv0
    · simp
    obtain ⟨rfl, rfl⟩ := hS.principal.eq_zero (isLoopWeight_of_mem ht hv hv0) (by simpa using hm)
    have hvh := hS.order.order.torus.mem_loopWeight_zero.1 hv
    refine ⟨hS.map_torus v hvh, hS.principal.loopWeight_le_bidegree hm ?_⟩
    exact hS.order.order.torus.mem_loopWeight_zero.2
      (hS.order.order.torus.map_mem hS.order.framed hS.order.cayley hvh)

/-- Vectors of negative degree are generalised eigenvectors of the value `0`. -/
theorem mem_zero_of_neg (hm : m < 0) (hy : y ∈ bidegree N M V x n m) : y ∈ loopEigen V F 0 n := by
  have hV := hS.order.order.torus
  refine hS.principal.induction_bidegree (p := fun y ↦ y ∈ loopEigen V F 0 n) (zero_mem _)
    (fun u v hu hv ↦ add_mem hu hv) (fun t ht hm' v hv ↦ ?_) hy
  rcases eq_or_ne v 0 with rfl | hv0
  · exact zero_mem _
  have hw := isLoopWeight_of_mem ht hv hv0
  have hneg : ¬ 0 < f (t, n) := fun h ↦ by
    have := (hS.principal.pos_iff hw hm').2 h
    omega
  rcases eq_or_ne t 0 with rfl | ht0
  · have hn : 0 < -n := by
      rw [weightOrder_apply_degree, not_lt] at hneg
      rcases lt_trichotomy n 0 with hn | rfl | hn
      · omega
      · have : (m : K) = 0 := by simpa using hm'.symm
        have : m = 0 := by exact_mod_cast this
        omega
      · exact absurd hneg (not_le.2 (mul_pos (by exact_mod_cast hn) hS.order.order.pos))
    have h1 := hV.reverse.mem_one_of_pos hS.order.framed.dual hS.order.cayley.dual hn
      (show v ∈ loopWeight V h 0 (- -n) by rwa [neg_neg])
    rwa [loopOne, IsLoopCayley.eigen_dual, sub_self, neg_neg] at h1
  · refine (hV.mem_one_or_zero hS.order.framed hS.order.cayley ht ht0 hv).resolve_left fun h1 ↦
      hneg ((hS.order.isUpperWeight_iff t n hw ht0).1 ⟨ht0, hw, fun u hu ↦ ?_⟩)
    obtain ⟨a, rfl⟩ := hV.exists_eq_smul ht ht0 hv hv0 hu
    exact Submodule.smul_mem _ _ h1

/-- In negative degrees the first family preserves the degrees up to orthogonality. -/
theorem killingForm_map_eq_zero (hm : m < 0) (hy : y ∈ bidegree N M V x n m)
    (hz : v ∈ bidegree N M V x n' m') (hne : (m + m') * N ≠ (n + n') * M) :
    killingForm K L (F n y) v = 0 := by
  have hF := hS.order.cayley
  have hyV := (mem_bidegree.1 hy).1
  by_cases hd : (N : ℤ) ∣ n + n'
  · obtain ⟨k, hk⟩ := hd
    obtain rfl : n' = -n + k * N := by linear_combination hk
    obtain ⟨j, rfl⟩ : ∃ j, m' = j + k * M := ⟨m' - k * M, by ring⟩
    rw [hS.principal.bidegree_add_period] at hz
    have hne' : (m + j) * N ≠ (n + -n) * M := fun h ↦ hne (by linear_combination h)
    rcases le_or_gt 0 j with hj | hj
    · have h1 := hF.form_map hyV (mem_bidegree.1 hz).1
      rw [hS.principal.killingForm_eq_zero hy hz hne',
        hS.principal.killingForm_eq_zero hy (hS.map_eq_of_nonneg hj hz).2 hne', add_zero] at h1
      exact h1
    · exact hF.form_eq_zero_of_add_ne_one (a := 0) (b := 0) (by simp)
        (hF.map_mem_eigen (hS.mem_zero_of_neg hm hy)) (hS.mem_zero_of_neg hj hz)
  · exact hF.grading.form_eq_zero hd (hF.map_mem hyV) (mem_bidegree.1 hz).1

/-- The families agree and preserve the degrees. -/
theorem map_eq (hy : y ∈ bidegree N M V x n m) : F n y = G m y ∧ F n y ∈ bidegree N M V x n m := by
  rcases le_or_gt 0 m with hm | hm
  · exact hS.map_eq_of_nonneg hm hy
  have hF := hS.order.cayley
  have hG := hS.cayley
  have hyV := (mem_bidegree.1 hy).1
  have hyW := hS.bidegree_le _ _ hy
  have hB := IsKilling.killingForm_nondegenerate K L
  have hN : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hF.grading.ne_zero
  have hM : (M : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hG.grading.ne_zero
  constructor
  · refine sub_eq_zero.1 (hB.1 _ fun z ↦ ?_)
    refine hS.principal.induction_all (p := fun z ↦ killingForm K L (F n y - G m y) z = 0)
      (map_zero _) (fun u v hu hv ↦ by rw [map_add, hu, hv, add_zero]) (fun n' m' v hv ↦ ?_) z
    rw [map_sub, LinearMap.sub_apply]
    have hvW := hS.bidegree_le _ _ hv
    by_cases hd : (M : ℤ) ∣ m + m'
    · obtain ⟨k, hk⟩ := hd
      obtain rfl : m' = -m + k * M := by linear_combination hk
      obtain ⟨j, rfl⟩ : ∃ j, n' = j + k * N := ⟨n' - k * N, by ring⟩
      rw [hS.principal.bidegree_add_period] at hv
      have h1 := hS.map_eq_of_pos (by omega) hv
      have h2 := hG.form_map hyW (hS.bidegree_le _ _ hv)
      rw [← h1.1] at h2
      by_cases hj : j = -n
      · subst hj
        have h3 := hF.form_map hyV (mem_bidegree.1 hv).1
        linear_combination h3 - h2
      · have hne : (m + -m) * N ≠ (n + j) * M := by
          rw [add_neg_cancel, zero_mul]
          exact (mul_ne_zero (fun h ↦ hj (by linear_combination h)) hM).symm
        rw [hS.principal.killingForm_eq_zero hy hv hne,
          hS.principal.killingForm_eq_zero hy h1.2 hne, add_zero] at h2
        rw [h2, hS.killingForm_map_eq_zero hm hy hv hne, sub_zero]
    · rw [hG.grading.form_eq_zero hd (hG.map_mem hyW) hvW, sub_zero]
      by_cases hne : (m + m') * N = (n + n') * M
      · refine hF.grading.form_eq_zero (fun hd' ↦ hd ?_) (hF.map_mem hyV) (mem_bidegree.1 hv).1
        obtain ⟨k, hk⟩ := hd'
        exact ⟨k, mul_right_cancel₀ hN (by rw [hne, hk]; ring)⟩
      · exact hS.killingForm_map_eq_zero hm hy hv hne
  · refine mem_bidegree.2 ⟨hF.map_mem hyV, sub_eq_zero.1 (hB.1 _ fun z ↦ ?_)⟩
    refine hS.principal.induction_all
      (p := fun z ↦ killingForm K L (⁅x, F n y⁆ - (m - n * (M / N : K)) • F n y) z = 0) (map_zero _)
      (fun u v hu hv ↦ by rw [map_add, hu, hv, add_zero]) (fun n' m' v hv ↦ ?_) z
    rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, ← lie_skew, map_neg,
      LinearMap.neg_apply, LieModule.traceForm_apply_lie_apply, (mem_bidegree.1 hv).2, map_smul,
      smul_eq_mul, smul_eq_mul]
    by_cases hne : (m + m') * N = (n + n') * M
    · have hN' : (N : K) ≠ 0 := Nat.cast_ne_zero.2 hF.grading.ne_zero
      have h1 : (m + m' : K) * N = (n + n') * M := by exact_mod_cast hne
      have h2 : (m' - n' * (M / N : K)) + (m - n * (M / N : K)) = 0 := by
        field_simp
        linear_combination h1
      linear_combination -(killingForm K L (F n y) v) * h2
    · rw [hS.killingForm_map_eq_zero hm hy hv hne, mul_zero, mul_zero, neg_zero, sub_zero]

end IsSameFamily

/-- The change of grading from the first family to the second. -/
theorem IsSameFamily.isRegradingBy {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [IsSimple ℂ g] {V W : ℤ → Submodule ℂ g} {F G : ℤ → Module.End ℂ g} {h : LieSubalgebra ℂ g}
    {f : g × ℤ →+ ℚ} {x : g} (hS : IsSameFamily N M V W F G h f x) :
    IsRegradingBy N M V W F G ((M : ℂ)⁻¹ • x) (⋃ n, ⋃ m, (bidegree N M V x n m : Set g)) := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hS.principal.ne_zero
  have hb : ∀ {n m : ℤ} {y : g}, y ∈ bidegree N M V x n m →
      ⁅(M : ℂ)⁻¹ • x, y⁆ = ((m : ℂ) / M - (n : ℂ) / N) • y := fun hy ↦ by
    rw [smul_lie, (mem_bidegree.1 hy).2, smul_smul]
    congr 1
    field_simp
  refine ⟨Submodule.eq_top_iff'.2 fun y ↦ ?_, fun y hy ↦ ?_⟩
  · exact hS.principal.induction_all (zero_mem _) (fun u v hu hv ↦ add_mem hu hv)
      (fun n m v hv ↦ Submodule.subset_span (Set.mem_iUnion₂.2 ⟨n, m, hv⟩)) y
  · obtain ⟨n, m, hy⟩ := Set.mem_iUnion₂.1 hy
    refine ⟨n, m, (mem_bidegree.1 hy).1, hS.bidegree_le n m hy, hb hy, fun k ↦ ?_⟩
    have h1 := hS.map_eq (n := n + N * k) (m := m + M * k) (y := y) (by
      rwa [mul_comm (N : ℤ), mul_comm (M : ℤ), hS.principal.bidegree_add_period])
    refine ⟨h1.1.symm, hb ?_⟩
    have h2 := h1.2
    rw [mul_comm (N : ℤ), mul_comm (M : ℤ), hS.principal.bidegree_add_period] at h2
    rwa [mul_comm (N : ℤ)]

end LieAlgebra
