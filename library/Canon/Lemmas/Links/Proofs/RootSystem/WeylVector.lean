import Canon.LinearAlgebra.RootSystem.WeylVector
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SeifertLatticeSum.Sectors

/-!
# The Weyl vector of `sl n`: the two definitions agree

`Canon.weylVector n` is given by its coordinates `(n - 1) / 2 - k`, and `RootPairing.weylVector` is
half the sum of the positive roots of any finite root pairing with a base. The first is the second
for the root pairing of `sl n` on the diagonal weights `ℝⁿ`, with roots `e_i - e_j` and simple roots
`e_i - e_{i+1}`.

## Main definitions

* `Published.Links.WeylVector.rootPairing`: the root pairing of `sl n`.
* `Published.Links.WeylVector.base`: its base of the roots `e_i - e_{i+1}`.

## Main results

* `Published.Links.WeylVector.weylVector_rootPairing`: the two definitions agree.
-/

noncomputable section

open Module

namespace Published.Links.WeylVector

variable (n : ℕ)

/-- The indices of the roots of `sl n`: pairs of distinct elements of `Fin n`. -/
abbrev RootIndex : Type := {p : Fin n × Fin n // p.1 ≠ p.2}

variable {n}

/-- The root `e_i - e_j`. -/
def root (p : RootIndex n) : Fin n → ℝ := Pi.single p.1.1 1 - Pi.single p.1.2 1

/-- The coroot of `e_i - e_j`: the difference of the coordinates `i` and `j`. -/
def coroot (p : RootIndex n) : Dual ℝ (Fin n → ℝ) :=
  (LinearMap.proj p.1.1 : (Fin n → ℝ) →ₗ[ℝ] ℝ) - LinearMap.proj p.1.2

/-- The coordinates of the root `e_i - e_j`. -/
theorem root_apply (p : RootIndex n) (k : Fin n) :
    root p k = (if k = p.1.1 then 1 else 0) - if k = p.1.2 then 1 else 0 := by
  simp [root, Pi.single_apply]

/-- The value of a coroot at a vector. -/
theorem coroot_apply (p : RootIndex n) (x : Fin n → ℝ) : coroot p x = x p.1.1 - x p.1.2 := rfl

/-- Different pairs of indices give different roots. -/
theorem root_injective : Function.Injective (root (n := n)) := fun p q h => by
  have hp := p.2
  have hq := q.2
  have h1 := congrFun h p.1.1
  have h2 := congrFun h p.1.2
  rw [root_apply, root_apply, if_pos rfl, if_neg hp] at h1
  rw [root_apply, root_apply, if_neg hp.symm, if_pos rfl] at h2
  refine Subtype.ext (Prod.ext ?_ ?_)
  · by_contra h3
    rw [if_neg h3] at h1
    split_ifs at h1 <;> norm_num at h1
  · by_contra h3
    rw [if_neg h3] at h2
    split_ifs at h2 <;> norm_num at h2

/-- A coroot takes the coordinates of its root as values at the coordinate vectors. -/
theorem coroot_single (p : RootIndex n) (k : Fin n) : coroot p (Pi.single k 1) = root p k := by
  rw [coroot_apply, root_apply, Pi.single_apply, Pi.single_apply]
  simp only [eq_comm]

/-- Different pairs of indices give different coroots. -/
theorem coroot_injective : Function.Injective (coroot (n := n)) := fun p q h =>
  root_injective (funext fun k => by rw [← coroot_single, h, coroot_single])

/-- The reflection in the root `e_i - e_j` exchanges the coordinates `i` and `j`. -/
theorem sub_smul_root (p : RootIndex n) (x : Fin n → ℝ) :
    x - coroot p x • root p = x ∘ Equiv.swap p.1.1 p.1.2 := by
  funext k
  have h := p.2
  simp only [Pi.sub_apply, Pi.smul_apply, root_apply, coroot_apply, Function.comp_apply,
    Equiv.swap_apply_def, smul_eq_mul]
  split_ifs with h1 h2 h2 <;> simp_all

/-- The action of a permutation of the coordinates on the roots. -/
def permuteIndex (s : Equiv.Perm (Fin n)) : Equiv.Perm (RootIndex n) :=
  (Equiv.prodCongr s s).subtypeEquiv fun _ => s.injective.ne_iff.symm

/-- The root with permuted indices is the root with permuted coordinates. -/
theorem root_permuteIndex (s : Equiv.Perm (Fin n)) (p : RootIndex n) :
    root (permuteIndex s p) = root p ∘ s.symm := by
  funext k
  rw [root_apply, Function.comp_apply, root_apply]
  change ((if k = s p.1.1 then 1 else 0) - if k = s p.1.2 then 1 else 0) = _
  simp only [Equiv.symm_apply_eq]

/-- The coroot with permuted indices evaluates vectors with permuted coordinates. -/
theorem coroot_permuteIndex (s : Equiv.Perm (Fin n)) (p : RootIndex n) (x : Fin n → ℝ) :
    coroot (permuteIndex s p) x = coroot p (x ∘ s) := rfl

variable (n) in
/-- The root pairing of `sl n`, on the weights `ℝⁿ` of the diagonal matrices: the roots are the
differences `e_i - e_j` of two distinct coordinate vectors. -/
def rootPairing : RootPairing (RootIndex n) ℝ (Fin n → ℝ) (Dual ℝ (Fin n → ℝ)) where
  toLinearMap := Dual.eval ℝ (Fin n → ℝ)
  root := ⟨root, root_injective⟩
  coroot := ⟨coroot, coroot_injective⟩
  root_coroot_two p := by
    change coroot p (root p) = 2
    rw [coroot_apply, root_apply, root_apply, if_pos rfl, if_pos rfl, if_neg p.2, if_neg p.2.symm]
    norm_num
  reflectionPerm p := permuteIndex (Equiv.swap p.1.1 p.1.2)
  reflectionPerm_root p q := by
    change root q - coroot p (root q) • root p = root (permuteIndex _ q)
    rw [sub_smul_root, root_permuteIndex, Equiv.symm_swap]
  reflectionPerm_coroot p q := by
    refine LinearMap.ext fun x => ?_
    change coroot q x - coroot q (root p) * coroot p x = coroot (permuteIndex _ q) x
    rw [coroot_permuteIndex, ← sub_smul_root, map_sub, map_smul, smul_eq_mul, mul_comm]

variable (n) in
/-- The indices of the simple roots `e_i - e_{i+1}`. -/
def simple : Finset (RootIndex n) := {p | (p.1.1 : ℕ) + 1 = p.1.2}

/-- The sum of the coordinates up to the first index of a root. On the simple roots these
functionals are the dual basis. -/
def partialSum (p : RootIndex n) : Dual ℝ (Fin n → ℝ) :=
  ∑ l with l ≤ p.1.1, (LinearMap.proj l : (Fin n → ℝ) →ₗ[ℝ] ℝ)

/-- The vector with coordinates `1` up to the first index of a root and `0` after it. -/
def fundamentalWeight (p : RootIndex n) : Fin n → ℝ := fun l => if l ≤ p.1.1 then 1 else 0

/-- The values of the partial sums of coordinates at the roots. -/
theorem partialSum_root (p q : RootIndex n) :
    partialSum p (root q) = coroot q (fundamentalWeight p) := by
  simp only [partialSum, LinearMap.sum_apply, LinearMap.proj_apply, root_apply,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and,
    coroot_apply, fundamentalWeight]

/-- The fundamental weights are dual to the simple coroots. -/
theorem coroot_fundamentalWeight {p q : RootIndex n} (hp : p ∈ simple n) (hq : q ∈ simple n) :
    coroot q (fundamentalWeight p) = if p = q then 1 else 0 := by
  have hp' : (p.1.1 : ℕ) + 1 = p.1.2 := by simpa [simple] using hp
  have hq' : (q.1.1 : ℕ) + 1 = q.1.2 := by simpa [simple] using hq
  have h : p = q ↔ (p.1.1 : ℕ) = q.1.1 := by
    rw [Subtype.ext_iff, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]
    omega
  simp only [coroot_apply, fundamentalWeight, h, Fin.le_def]
  split_ifs <;> first | omega | norm_num

/-- The difference of two members of a family of vectors, the earlier minus the later, is a sum of
consecutive differences. -/
theorem sub_mem_closure {M : Type*} [AddCommGroup M] (f : Fin n → M) (r : RootIndex n → M)
    (hr : ∀ p, r p = f p.1.1 - f p.1.2) (p : RootIndex n) (hp : p.1.1 < p.1.2) :
    r p ∈ AddSubmonoid.closure (r '' simple n) := by
  obtain ⟨⟨i, j⟩, hij⟩ := p
  obtain ⟨j, hj⟩ := j
  induction j with
  | zero => exact absurd hp (Nat.not_lt_zero _)
  | succ j ih =>
    have hp' : (i : ℕ) < j + 1 := hp
    have hsimple : (⟨(⟨j, by omega⟩, ⟨j + 1, hj⟩), by simp⟩ : RootIndex n) ∈ simple n := by
      simp [simple]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hp' with h | h
    · have h1 := ih (by omega) (Fin.ne_of_lt h) h
      have h2 := AddSubmonoid.subset_closure (Set.mem_image_of_mem r hsimple)
      convert add_mem h1 h2 using 1
      simp [hr]
    · subst h
      exact AddSubmonoid.subset_closure (Set.mem_image_of_mem r hsimple)

/-- The index of the opposite root. -/
def opposite (p : RootIndex n) : RootIndex n := ⟨(p.1.2, p.1.1), p.2.symm⟩

/-- The differences of a family of vectors are, up to sign, sums of the consecutive differences. -/
theorem sub_mem_closure_or_neg {M : Type*} [AddCommGroup M] (f : Fin n → M) (r : RootIndex n → M)
    (hr : ∀ p, r p = f p.1.1 - f p.1.2) (p : RootIndex n) :
    r p ∈ AddSubmonoid.closure (r '' simple n) ∨ -r p ∈ AddSubmonoid.closure (r '' simple n) := by
  rcases lt_or_gt_of_ne p.2 with h | h
  · exact Or.inl (sub_mem_closure f r hr p h)
  · refine Or.inr ?_
    have h' : -r p = r (opposite p) := by simp [hr, opposite]
    exact h' ▸ sub_mem_closure f r hr (opposite p) h

variable (n) in
/-- The base of the root pairing of `sl n` that consists of the simple roots `e_i - e_{i+1}`. -/
def base : (rootPairing n).Base where
  support := simple n
  linearIndepOn_root := by
    refine LinearIndependent.of_pairwise_dual_eq_zero_one _ (fun p => partialSum p.1) ?_ ?_
    · intro p q hpq
      change partialSum p.1 (root q.1) = 0
      rw [partialSum_root, coroot_fundamentalWeight p.2 q.2, if_neg (Subtype.coe_ne_coe.2 hpq)]
    · intro p
      change partialSum p.1 (root p.1) = 1
      rw [partialSum_root, coroot_fundamentalWeight p.2 p.2, if_pos rfl]
  linearIndepOn_coroot := by
    refine LinearIndependent.of_pairwise_dual_eq_zero_one _
      (fun p => Dual.eval ℝ (Fin n → ℝ) (fundamentalWeight p.1)) ?_ ?_
    · intro p q hpq
      change coroot q.1 (fundamentalWeight p.1) = 0
      rw [coroot_fundamentalWeight p.2 q.2, if_neg (Subtype.coe_ne_coe.2 hpq)]
    · intro p
      change coroot p.1 (fundamentalWeight p.1) = 1
      rw [coroot_fundamentalWeight p.2 p.2, if_pos rfl]
  root_mem_or_neg_mem := sub_mem_closure_or_neg (fun i => Pi.single i 1) root fun _ => rfl
  coroot_mem_or_neg_mem :=
    sub_mem_closure_or_neg (fun i => (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ)) coroot fun _ => rfl

/-- The linear functional that takes the value `1` on every simple root. -/
def heightFunctional : Dual ℝ (Fin n → ℝ) :=
  -∑ l : Fin n, (l : ℝ) • (LinearMap.proj l : (Fin n → ℝ) →ₗ[ℝ] ℝ)

/-- The value of the height functional at the root `e_i - e_j` is `j - i`. -/
theorem heightFunctional_root (p : RootIndex n) :
    heightFunctional (root p) = (p.1.2 : ℝ) - (p.1.1 : ℝ) := by
  simp only [heightFunctional, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, root_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, neg_sub]

/-- The height of the root `e_i - e_j` is `j - i`. -/
theorem height_base (p : RootIndex n) : (base n).height p = (p.1.2 : ℤ) - p.1.1 := by
  obtain ⟨f, -, -, hf⟩ := (base n).exists_root_eq_sum_int p
  rw [RootPairing.Base.height_eq_sum hf]
  have h : heightFunctional (root p) =
      ∑ q ∈ simple n, (f q : ℝ) * heightFunctional (root q) := by
    change root p = ∑ q ∈ simple n, f q • root q at hf
    rw [hf, map_sum]
    exact Finset.sum_congr rfl fun q _ => by rw [map_zsmul, zsmul_eq_mul]
  rw [heightFunctional_root, Finset.sum_congr rfl fun q hq => by
    have hq' : (q.1.1 : ℕ) + 1 = q.1.2 := by simpa [simple] using hq
    rw [heightFunctional_root, ← hq', Nat.cast_add_one, add_sub_cancel_left, mul_one]] at h
  exact_mod_cast h.symm

/-- The positive roots are the differences `e_i - e_j` with `i < j`. -/
theorem isPos_base_iff (p : RootIndex n) : (base n).IsPos p ↔ p.1.1 < p.1.2 := by
  rw [RootPairing.Base.isPos_iff, height_base, sub_pos, Nat.cast_lt, Fin.lt_def]

/-- **The two definitions of the Weyl vector agree**: the vector `Canon.weylVector n` is the Weyl
vector `RootPairing.weylVector` of the root pairing of `sl n`, half the sum of the positive roots
`e_i - e_j` with `i < j`. -/
theorem weylVector_rootPairing : (rootPairing n).weylVector (base n) = Canon.weylVector n := by
  classical
  funext k
  have h : (∑ p with (base n).IsPos p, root p) k = ((n : ℝ) - 1 - k) - k := by
    let F : Fin n × Fin n → ℝ := fun q =>
      if q.1 < q.2 then (if k = q.1 then 1 else 0) - (if k = q.2 then 1 else 0) else 0
    have h1 : (∑ p with (base n).IsPos p, root p) k = ∑ q, F q := by
      have h2 : ∑ q, F q = ∑ q with q.1 ≠ q.2, F q := by
        refine (Finset.sum_filter_of_ne fun q _ hq => ?_).symm
        contrapose! hq
        exact if_neg (by rw [hq]; exact lt_irrefl _)
      rw [h2, Finset.sum_subtype (p := fun q : Fin n × Fin n => q.1 ≠ q.2) _ (by simp),
        Finset.sum_apply, Finset.sum_filter]
      exact Finset.sum_congr rfl fun p _ => by rw [root_apply]; simp only [isPos_base_iff, F]
    have h2 : ∀ i j : Fin n, F (i, j) = (if k = i then if k < j then 1 else 0 else 0) -
        if k = j then if i < k then 1 else 0 else 0 := by
      intro i j
      simp only [F]
      split_ifs <;> first | rfl | omega | simp_all
    rw [h1, Fintype.sum_prod_type]
    simp only [h2, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_boole]
    rw [show ({j | k < j} : Finset (Fin n)) = Finset.Ioi k by ext; simp,
      show ({i | i < k} : Finset (Fin n)) = Finset.Iio k by ext; simp, Fin.card_Ioi, Fin.card_Iio,
      Nat.sub_sub, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    ring
  change (2 : ℝ)⁻¹ • (∑ p with (base n).IsPos p, root p) k = ((n : ℝ) - 1) / 2 - (k : ℕ)
  rw [h, smul_eq_mul]
  ring

end Published.Links.WeylVector
