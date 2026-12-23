import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# Decompositions into eigenvectors for the powers of two

Let `A` be an endomorphism of a module over a commutative `ℚ`-algebra.  A decomposition of an
element `x` into eigenvectors of `A` for the eigenvalues `2 ^ j` is unique.  For an element
that has one, this file defines its components and the sum of the components divided by
`2 ^ j - 2` (the component with `j = 1` left out), and shows that both are carried along by
every linear map that commutes with the endomorphisms.
-/

namespace LinearMap

variable {k : Type*} [CommRing k] [Algebra ℚ k] {V W : Type*} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- The image in `k` of a nonzero rational number acts injectively. -/
theorem eq_zero_of_algebraMap_smul_eq_zero {q : ℚ} (hq : q ≠ 0) {v : V}
    (h : algebraMap ℚ k q • v = 0) : v = 0 := by
  have h1 : algebraMap ℚ k q⁻¹ • algebraMap ℚ k q • v = v := by
    rw [smul_smul, ← map_mul, inv_mul_cancel₀ hq, map_one, one_smul]
  rw [← h1, h, smul_zero]

/-- The difference of two powers of two as the image of a rational number. -/
theorem two_pow_sub_two_pow_eq_algebraMap (i j : ℕ) :
    (2 : k) ^ i - 2 ^ j = algebraMap ℚ k (2 ^ i - 2 ^ j) := by
  rw [map_sub, map_pow, map_pow, map_ofNat]

/-- Two different powers of two differ in `ℚ`. -/
theorem two_pow_sub_two_pow_ne_zero {i j : ℕ} (h : i ≠ j) : (2 : ℚ) ^ i - 2 ^ j ≠ 0 := by
  intro h0
  exact h (pow_right_injective₀ (by norm_num) (by norm_num) (sub_eq_zero.mp h0))

/-- Eigenvectors of an endomorphism for different powers of two are independent: if a finite
sum of them vanishes, each of them vanishes. -/
theorem eq_zero_of_sum_eq_zero_of_apply_eq_two_pow_smul (A : V →ₗ[k] V) (s : Finset ℕ) :
    ∀ v : ℕ → V, (∀ j ∈ s, A (v j) = (2 : k) ^ j • v j) → ∑ j ∈ s, v j = 0 →
      ∀ j ∈ s, v j = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun v _ _ j hj => absurd hj (Finset.notMem_empty j)
  | insert a s ha ih =>
    intro v hv hsum
    rw [Finset.sum_insert ha] at hsum
    have hva : v a = -∑ j ∈ s, v j := eq_neg_of_add_eq_zero_left hsum
    have h1 : ∑ j ∈ s, ((2 : k) ^ j - 2 ^ a) • v j = 0 := by
      have e1 : A (∑ j ∈ s, v j) = ∑ j ∈ s, (2 : k) ^ j • v j := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun j hj => hv j (Finset.mem_insert_of_mem hj)
      have e2 : A (v a) = (2 : k) ^ a • v a := hv a (Finset.mem_insert_self a s)
      rw [hva, map_neg, e1, smul_neg, neg_inj, Finset.smul_sum] at e2
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [e2, sub_self]
    have h2 : ∀ j ∈ s, ((2 : k) ^ j - 2 ^ a) • v j = 0 := by
      refine ih (fun j => ((2 : k) ^ j - 2 ^ a) • v j) (fun j hj => ?_) h1
      rw [map_smul, hv j (Finset.mem_insert_of_mem hj), smul_comm]
    have h3 : ∀ j ∈ s, v j = 0 := by
      intro j hj
      have hja : j ≠ a := fun h => ha (h ▸ hj)
      have h4 := h2 j hj
      rw [two_pow_sub_two_pow_eq_algebraMap] at h4
      exact eq_zero_of_algebraMap_smul_eq_zero (two_pow_sub_two_pow_ne_zero hja) h4
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [hva, Finset.sum_eq_zero h3, neg_zero]
    · exact h3 j hj

/-- `c` is a decomposition of `x` into eigenvectors of `A` for the powers of two: the entry
`c j` is an eigenvector for the eigenvalue `2 ^ j` or zero, and the entries add up to `x`. -/
def IsDyadicDecomp (A : V →ₗ[k] V) (x : V) (c : ℕ →₀ V) : Prop :=
  (∀ j, A (c j) = (2 : k) ^ j • c j) ∧ (c.sum fun _ v => v) = x

/-- A decomposition into eigenvectors for the powers of two is unique. -/
theorem IsDyadicDecomp.unique {A : V →ₗ[k] V} {x : V} {c c' : ℕ →₀ V}
    (h : IsDyadicDecomp A x c) (h' : IsDyadicDecomp A x c') : c = c' := by
  classical
  have hs : ∀ d : ℕ →₀ V, d.support ⊆ c.support ∪ c'.support →
      (d.sum fun _ v => v) = ∑ j ∈ c.support ∪ c'.support, d j :=
    fun d hd => Finsupp.sum_of_support_subset d hd _ fun _ _ => rfl
  have key := eq_zero_of_sum_eq_zero_of_apply_eq_two_pow_smul A (c.support ∪ c'.support)
    (fun j => c j - c' j) (fun j _ => by rw [map_sub, h.1 j, h'.1 j, smul_sub])
    (by rw [Finset.sum_sub_distrib, ← hs c Finset.subset_union_left,
      ← hs c' Finset.subset_union_right, h.2, h'.2, sub_self])
  refine Finsupp.ext fun j => ?_
  by_cases hj : j ∈ c.support ∪ c'.support
  · exact sub_eq_zero.mp (key j hj)
  · rw [Finset.mem_union, not_or, Finsupp.notMem_support_iff, Finsupp.notMem_support_iff] at hj
    rw [hj.1, hj.2]

/-- The decomposition of `x` into eigenvectors of `A` for the powers of two, and `0` when
there is none. -/
noncomputable def dyadicDecomp (A : V →ₗ[k] V) (x : V) : ℕ →₀ V :=
  open Classical in if h : ∃ c, IsDyadicDecomp A x c then h.choose else 0

/-- Every decomposition of `x` is the chosen one. -/
theorem IsDyadicDecomp.dyadicDecomp_eq {A : V →ₗ[k] V} {x : V} {c : ℕ →₀ V}
    (h : IsDyadicDecomp A x c) : dyadicDecomp A x = c := by
  have hex : ∃ c, IsDyadicDecomp A x c := ⟨c, h⟩
  unfold dyadicDecomp
  rw [dif_pos hex]
  exact hex.choose_spec.unique h

/-- The entries of the chosen decomposition are eigenvectors or zero. -/
theorem apply_dyadicDecomp (A : V →ₗ[k] V) (x : V) (j : ℕ) :
    A (dyadicDecomp A x j) = (2 : k) ^ j • dyadicDecomp A x j := by
  by_cases hex : ∃ c, IsDyadicDecomp A x c
  · obtain ⟨c, hc⟩ := hex
    rw [hc.dyadicDecomp_eq]
    exact hc.1 j
  · unfold dyadicDecomp
    rw [dif_neg hex, Finsupp.zero_apply, map_zero, smul_zero]

/-- The decomposition of zero is zero. -/
theorem dyadicDecomp_zero (A : V →ₗ[k] V) : dyadicDecomp A 0 = 0 :=
  IsDyadicDecomp.dyadicDecomp_eq
    ⟨fun j => by rw [Finsupp.zero_apply, map_zero, smul_zero], Finsupp.sum_zero_index⟩

omit [Algebra ℚ k] in
/-- An eigenvector for the eigenvalue `2 ^ j` is its own decomposition. -/
theorem isDyadicDecomp_single {A : V →ₗ[k] V} {x : V} {j : ℕ} (h : A x = (2 : k) ^ j • x) :
    IsDyadicDecomp A x (Finsupp.single j x) := by
  classical
  refine ⟨fun i => ?_, Finsupp.sum_single_index rfl⟩
  rw [Finsupp.single_apply]
  split_ifs with hij
  · rw [← hij]
    exact h
  · rw [map_zero, smul_zero]

omit [Algebra ℚ k] in
/-- A linear map that commutes with the endomorphisms carries decompositions to
decompositions. -/
theorem IsDyadicDecomp.map {A : V →ₗ[k] V} {B : W →ₗ[k] W} (f : V →ₗ[k] W)
    (hf : ∀ v, f (A v) = B (f v)) {x : V} {c : ℕ →₀ V} (h : IsDyadicDecomp A x c) :
    IsDyadicDecomp B (f x) (c.mapRange f (map_zero f)) := by
  refine ⟨fun j => ?_, ?_⟩
  · rw [Finsupp.mapRange_apply, ← hf, h.1 j, map_smul]
  · rw [Finsupp.sum_mapRange_index (fun _ => rfl), ← h.2, map_finsuppSum]

/-- A linear map that commutes with the endomorphisms carries the decomposition of an element
that has one to the decomposition of its image. -/
theorem dyadicDecomp_map {A : V →ₗ[k] V} {B : W →ₗ[k] W} (f : V →ₗ[k] W)
    (hf : ∀ v, f (A v) = B (f v)) {x : V} (hx : ∃ c, IsDyadicDecomp A x c) :
    dyadicDecomp B (f x) = (dyadicDecomp A x).mapRange f (map_zero f) := by
  obtain ⟨c, hc⟩ := hx
  rw [hc.dyadicDecomp_eq]
  exact (hc.map f hf).dyadicDecomp_eq

/-- The sum of the components of `x` for the eigenvalues `2 ^ j` of `A`, each divided by
`2 ^ j - 2`; the component with `j = 1` is left out. -/
noncomputable def dyadicInverse (A : V →ₗ[k] V) (x : V) : V :=
  (dyadicDecomp A x).sum fun j v => algebraMap ℚ k ((2 ^ j - 2)⁻¹) • v

/-- `dyadicInverse A` sends zero to zero. -/
theorem dyadicInverse_zero (A : V →ₗ[k] V) : dyadicInverse A 0 = 0 := by
  unfold dyadicInverse
  rw [dyadicDecomp_zero]
  exact Finsupp.sum_zero_index

/-- A linear map that commutes with the endomorphisms commutes with `dyadicInverse`, on the
elements that have a decomposition. -/
theorem dyadicInverse_map {A : V →ₗ[k] V} {B : W →ₗ[k] W} (f : V →ₗ[k] W)
    (hf : ∀ v, f (A v) = B (f v)) {x : V} (hx : ∃ c, IsDyadicDecomp A x c) :
    dyadicInverse B (f x) = f (dyadicInverse A x) := by
  unfold dyadicInverse
  rw [dyadicDecomp_map f hf hx, Finsupp.sum_mapRange_index (fun _ => smul_zero _),
    map_finsuppSum]
  exact Finsupp.sum_congr fun j _ => (map_smul f _ _).symm

/-- For an element `x` that has a decomposition, `A - 2` sends `dyadicInverse A x` to `x`
minus its component for the eigenvalue `2`. -/
theorem apply_dyadicInverse_sub {A : V →ₗ[k] V} {x : V} (hx : ∃ c, IsDyadicDecomp A x c) :
    A (dyadicInverse A x) - (2 : k) • dyadicInverse A x = x - dyadicDecomp A x 1 := by
  classical
  obtain ⟨c, hc⟩ := hx
  unfold dyadicInverse
  rw [hc.dyadicDecomp_eq, map_finsuppSum, Finsupp.sum, Finsupp.sum, Finset.smul_sum,
    ← Finset.sum_sub_distrib]
  have h1 : ∀ j ∈ c.support, A (algebraMap ℚ k ((2 ^ j - 2)⁻¹) • c j) -
      (2 : k) • algebraMap ℚ k ((2 ^ j - 2)⁻¹) • c j = c j - if j = 1 then c j else 0 := by
    intro j _
    rw [map_smul, hc.1 j, smul_comm ((2 : k)) (algebraMap ℚ k ((2 ^ j - 2)⁻¹)), ← smul_sub,
      ← sub_smul, smul_smul]
    have h2 : (2 : k) ^ j - 2 = algebraMap ℚ k (2 ^ j - 2) := by
      rw [map_sub, map_pow, map_ofNat]
    rw [h2, ← map_mul]
    split_ifs with hj
    · rw [hj, sub_self]
      norm_num
    · have h3 : (2 : ℚ) ^ j - 2 ≠ 0 := by
        have := two_pow_sub_two_pow_ne_zero (i := j) (j := 1) hj
        rwa [pow_one] at this
      rw [inv_mul_cancel₀ h3, map_one, one_smul, sub_zero]
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_ite_eq' c.support 1]
  congr 1
  · exact hc.2
  · split_ifs with h
    · rfl
    · exact (Finsupp.notMem_support_iff.mp h).symm

/-- Elements that can be brought to elements fixed by `A` by applying `A - 2 ^ r`,
`A - 2 ^ (r - 1)`, …, `A - 2` in turn have a decomposition into eigenvectors of `A` for the
powers of two. -/
theorem exists_isDyadicDecomp_of_descent {P : V → ℕ → Prop} (A : V →ₗ[k] V)
    (h0 : ∀ x, P x 0 → A x = x)
    (hs : ∀ x r, P x (r + 1) → P (A x - (2 : k) ^ (r + 1) • x) r) (r : ℕ) :
    ∀ x, P x r → ∃ c : ℕ →₀ V, IsDyadicDecomp A x c ∧ ∀ j, r < j → c j = 0 := by
  classical
  induction r with
  | zero =>
    intro x hx
    refine ⟨Finsupp.single 0 x, isDyadicDecomp_single (by rw [pow_zero, one_smul, h0 x hx]),
      fun j hj => ?_⟩
    rw [Finsupp.single_apply, if_neg (Nat.ne_of_lt hj)]
  | succ r ih =>
    intro x hx
    obtain ⟨c, hc, hcr⟩ := ih _ (hs x r hx)
    have hsupp : c.support ⊆ Finset.range (r + 1) := by
      intro j hj
      rw [Finset.mem_range]
      by_contra hjr
      exact Finsupp.mem_support_iff.mp hj (hcr j (by omega))
    have hsum : ∑ j ∈ Finset.range (r + 1), c j = A x - (2 : k) ^ (r + 1) • x := by
      rw [← hc.2]
      exact (Finsupp.sum_of_support_subset c hsupp (fun _ v => v) fun _ _ => rfl).symm
    set w : ℕ → k := fun j => algebraMap ℚ k ((2 ^ j - 2 ^ (r + 1))⁻¹) with hw
    have hwj : ∀ j ∈ Finset.range (r + 1), w j * ((2 : k) ^ j - 2 ^ (r + 1)) = 1 := by
      intro j hj
      rw [two_pow_sub_two_pow_eq_algebraMap, hw, ← map_mul,
        inv_mul_cancel₀ (two_pow_sub_two_pow_ne_zero (Nat.ne_of_lt (Finset.mem_range.mp hj))),
        map_one]
    set z : V := ∑ j ∈ Finset.range (r + 1), w j • c j with hz
    have hAz : A (x - z) = (2 : k) ^ (r + 1) • (x - z) := by
      have e1 : A z - (2 : k) ^ (r + 1) • z = A x - (2 : k) ^ (r + 1) • x := by
        rw [hz, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, ← hsum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [map_smul, hc.1 j, smul_comm ((2 : k) ^ (r + 1)) (w j), ← smul_sub, ← sub_smul,
          smul_smul, hwj j hj, one_smul]
      rw [map_sub, smul_sub]
      rw [sub_eq_sub_iff_add_eq_add] at e1 ⊢
      rw [add_comm ((2 : k) ^ (r + 1) • x) (A z), e1, add_comm]
    set d : ℕ → V := fun j => if j = r + 1 then x - z else w j • c j with hd
    have hdsupp : ∀ j, d j ≠ 0 → j ∈ Finset.range (r + 2) := by
      intro j hj
      rw [Finset.mem_range]
      by_contra hjr
      apply hj
      rw [hd]
      simp only
      rw [if_neg (by omega), hcr j (by omega), smul_zero]
    refine ⟨Finsupp.onFinset (Finset.range (r + 2)) d hdsupp, ⟨fun j => ?_, ?_⟩, fun j hj => ?_⟩
    · rw [Finsupp.onFinset_apply]
      by_cases hj : j = r + 1
      · subst hj
        rw [show d (r + 1) = x - z from if_pos rfl]
        exact hAz
      · rw [show d j = w j • c j from if_neg hj, map_smul, hc.1 j, smul_comm]
    · have hd2 : ∀ j ∈ Finset.range (r + 1), d j = w j • c j := fun j hj =>
        if_neg (Nat.ne_of_lt (Finset.mem_range.mp hj))
      rw [Finsupp.onFinset_sum _ (fun _ => rfl), Finset.sum_range_succ,
        show d (r + 1) = x - z from if_pos rfl, Finset.sum_congr rfl hd2, ← hz]
      abel
    · rw [Finsupp.onFinset_apply, hd]
      simp only
      rw [if_neg (by omega), hcr j (by omega), smul_zero]

end LinearMap
