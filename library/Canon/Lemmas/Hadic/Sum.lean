/-
Rules for 0-convergent families and h-adic sums in modules over a power series ring.
-/
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Canon.Hadic.Basic
import Canon.Lemmas.Hadic.Basic

/-!
# Completeness for a principal ideal, `0`-convergent families and `h`-adic sums

For an element `h` of a commutative ring: completeness for the ideal `(h)` passes to linearly
equivalent modules, to modules of functions, and to submodules that are closed and saturated.
Divisibility by powers of `X` in a power series ring is read off the coefficients.

Basic rules for `Hadic.IsZeroConvergent` and `Hadic.HasSum`: finite families, sums, scalar
multiples and images under linear maps; a family with a sum is `0`-convergent; sums are unique
in a separated module and exist for `0`-convergent families in a precomplete one.
-/

namespace Hadic

section Generic

open Finset

variable {R : Type*} [CommRing R] (h : R) {M : Type*} [AddCommGroup M] [Module R M]

/-- Completeness for the ideal `(h)` passes along a linear equivalence. -/
theorem isAdicComplete_of_linearEquiv {N : Type*} [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N)
    [IsAdicComplete (Ideal.span {h}) M] : IsAdicComplete (Ideal.span {h}) N := by
  have hH : IsHausdorff (Ideal.span {h}) N := by
    rw [isHausdorff_span_iff]
    intro x hx
    have h0 : e.symm x = 0 := (isHausdorff_span_iff h).1 inferInstance _ fun n => by
      obtain ⟨y, rfl⟩ := hx n
      exact ⟨e.symm y, map_smul _ _ _⟩
    simpa using congrArg e h0
  have hP : IsPrecomplete (Ideal.span {h}) N := by
    rw [isPrecomplete_span_iff]
    intro b
    obtain ⟨L, hL⟩ := exists_seriesLimit h fun i => e.symm (b i)
    refine ⟨e L, fun n => ?_⟩
    obtain ⟨y, hy⟩ := hL n
    refine ⟨e y, ?_⟩
    rw [← map_smul, ← hy, map_sub, map_sum]
    simp
  exact { hH, hP with }

/-- A module of functions with values in a module that is complete for `(h)` is complete for
`(h)`. -/
theorem isAdicComplete_pi (ι : Type*) [IsAdicComplete (Ideal.span {h}) M] :
    IsAdicComplete (Ideal.span {h}) (ι → M) := by
  have hH : IsHausdorff (Ideal.span {h}) (ι → M) := by
    rw [isHausdorff_span_iff]
    intro x hx
    funext i
    refine (isHausdorff_span_iff h).1 inferInstance _ fun n => ?_
    obtain ⟨y, rfl⟩ := hx n
    exact ⟨y i, rfl⟩
  have hP : IsPrecomplete (Ideal.span {h}) (ι → M) := by
    rw [isPrecomplete_span_iff]
    intro b
    have key : ∀ i : ι, ∃ L : M, ∀ n : ℕ, ∃ y : M,
        L - ∑ j ∈ range n, h ^ j • b j i = h ^ n • y := fun i =>
      exists_seriesLimit h fun j => b j i
    choose L hL using key
    refine ⟨L, fun n => ?_⟩
    choose y hy using fun i => hL i n
    refine ⟨y, funext fun i => ?_⟩
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, hy]
  exact { hH, hP with }

/-- A submodule of a module that is complete for `(h)` is itself complete for `(h)` when it is
saturated (it contains `m` whenever it contains `h • m`) and closed (it contains every element
that is congruent to elements of it modulo all powers of `h`). -/
theorem isAdicComplete_submodule [IsAdicComplete (Ideal.span {h}) M] (W : Submodule R M)
    (hsat : ∀ m : M, h • m ∈ W → m ∈ W)
    (hclosed : ∀ m : M, (∀ n : ℕ, ∃ w ∈ W, ∃ y : M, m - w = h ^ n • y) → m ∈ W) :
    IsAdicComplete (Ideal.span {h}) W := by
  have hsat' : ∀ (n : ℕ) (m : M), h ^ n • m ∈ W → m ∈ W := by
    intro n
    induction n with
    | zero => intro m hm; simpa using hm
    | succ n ih =>
      intro m hm
      refine ih m (hsat _ ?_)
      rwa [smul_smul, ← pow_succ']
  have hH : IsHausdorff (Ideal.span {h}) W := by
    rw [isHausdorff_span_iff]
    intro x hx
    apply Subtype.ext
    refine (isHausdorff_span_iff h).1 inferInstance _ fun n => ?_
    obtain ⟨y, rfl⟩ := hx n
    exact ⟨y, rfl⟩
  have hP : IsPrecomplete (Ideal.span {h}) W := by
    rw [isPrecomplete_span_iff]
    intro b
    obtain ⟨L, hL⟩ := exists_seriesLimit h fun i => (b i : M)
    have hS : ∀ n : ℕ, ∑ i ∈ range n, h ^ i • (b i : M) ∈ W := fun n =>
      W.sum_mem fun i _ => W.smul_mem _ (b i).2
    have hLW : L ∈ W := hclosed L fun n => ⟨_, hS n, hL n⟩
    refine ⟨⟨L, hLW⟩, fun n => ?_⟩
    obtain ⟨y, hy⟩ := hL n
    have hyW : y ∈ W := hsat' n y (by rw [← hy]; exact W.sub_mem hLW (hS n))
    refine ⟨⟨y, hyW⟩, Subtype.ext ?_⟩
    simpa using hy
  exact { hH, hP with }

end Generic

section PowerSeries

open PowerSeries

variable {k : Type*} [CommRing k]

/-- A power series is a multiple of `Xⁿ` iff its coefficients of index below `n` vanish. -/
theorem exists_eq_X_pow_smul_iff {n : ℕ} {f : k⟦X⟧} :
    (∃ y : k⟦X⟧, f = (X ^ n : k⟦X⟧) • y) ↔ ∀ m : ℕ, m < n → coeff m f = 0 :=
  X_pow_dvd_iff

/-- A power series that is a multiple of every power of `X` is zero. -/
theorem eq_zero_of_forall_exists_eq_X_pow_smul {f : k⟦X⟧}
    (hf : ∀ n : ℕ, ∃ y : k⟦X⟧, f = (X ^ n : k⟦X⟧) • y) : f = 0 := by
  ext m
  exact (exists_eq_X_pow_smul_iff.1 (hf (m + 1))) m (Nat.lt_succ_self m)

/-- If `Xᵐ • f` is a multiple of `Xᵐ⁺ⁿ` then `f` is a multiple of `Xⁿ`. -/
theorem exists_eq_X_pow_smul_of_smul {m n : ℕ} {f : k⟦X⟧}
    (hf : ∃ y : k⟦X⟧, (X ^ m : k⟦X⟧) • f = (X ^ (m + n) : k⟦X⟧) • y) :
    ∃ y : k⟦X⟧, f = (X ^ n : k⟦X⟧) • y := by
  obtain ⟨y, hy⟩ := hf
  refine ⟨y, X_pow_mul_cancel (k := m) ?_⟩
  rw [smul_eq_mul, smul_eq_mul, pow_add, mul_assoc] at hy
  exact hy

/-- A polynomial over `k⟦X⟧` that is a multiple of every power of `X` is zero: the polynomial
ring is separated. -/
theorem polynomial_eq_zero_of_forall_exists_eq_X_pow_smul {p : Polynomial k⟦X⟧}
    (hp : ∀ n : ℕ, ∃ y : Polynomial k⟦X⟧, p = (X ^ n : k⟦X⟧) • y) : p = 0 := by
  ext i : 1
  rw [Polynomial.coeff_zero]
  refine eq_zero_of_forall_exists_eq_X_pow_smul fun n => ?_
  obtain ⟨y, hy⟩ := hp n
  exact ⟨y.coeff i, by rw [hy, Polynomial.coeff_smul]⟩

/-- No polynomial over `k⟦X⟧` is a limit of the partial sums of the series `∑ Xⁱ Tⁱ`: the
polynomial ring is not complete. -/
theorem exists_not_exists_polynomial_sub_sum_eq_smul [Nontrivial k] (t : Polynomial k⟦X⟧) :
    ∃ n : ℕ, ¬ ∃ y : Polynomial k⟦X⟧,
      t - ∑ i ∈ Finset.range n, (X ^ i : k⟦X⟧) • (Polynomial.X : Polynomial k⟦X⟧) ^ i =
        (X ^ n : k⟦X⟧) • y := by
  refine ⟨t.natDegree + 2, ?_⟩
  rintro ⟨y, hy⟩
  have h1 := congrArg
    (fun p : Polynomial k⟦X⟧ => coeff (t.natDegree + 1) (p.coeff (t.natDegree + 1))) hy
  simp only [Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_smul,
    Polynomial.coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self t.natDegree), zero_sub,
    Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_self, if_true, map_neg, coeff_X_pow,
    coeff_X_pow_mul', if_neg (Nat.not_succ_le_self (t.natDegree + 1))] at h1
  exact one_ne_zero (neg_eq_zero.1 h1)

end PowerSeries

section Sums

open PowerSeries

variable (k : Type*) [CommRing k] {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V] {ι : Type*}

/-- A finite sum of multiples of `Xⁿ` is a multiple of `Xⁿ`. -/
theorem exists_sum_eq_smul {n : ℕ} {x : ι → V} (G : Finset ι)
    (h : ∀ i ∈ G, ∃ y : V, x i = (X ^ n : k⟦X⟧) • y) :
    ∃ y : V, ∑ i ∈ G, x i = (X ^ n : k⟦X⟧) • y := by
  classical
  induction G using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i G hi ih =>
    obtain ⟨y, hy⟩ := h i (Finset.mem_insert_self i G)
    obtain ⟨y', hy'⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    exact ⟨y + y', by rw [Finset.sum_insert hi, hy, hy', smul_add]⟩

/-- A multiple of `Xⁿ` is a multiple of `Xᵐ` for `m ≤ n`. -/
theorem exists_eq_smul_of_le {m n : ℕ} (hmn : m ≤ n) {v : V}
    (h : ∃ y : V, v = (X ^ n : k⟦X⟧) • y) : ∃ y : V, v = (X ^ m : k⟦X⟧) • y := by
  obtain ⟨y, rfl⟩ := h
  exact ⟨(X ^ (n - m) : k⟦X⟧) • y, by rw [smul_smul, ← pow_add, Nat.add_sub_cancel' hmn]⟩

/-- A family is `0`-convergent iff for every `n` its members outside some finite set of
indices are multiples of `Xⁿ`. -/
theorem isZeroConvergent_iff {x : ι → V} :
    IsZeroConvergent k x ↔
      ∀ n : ℕ, ∃ F : Finset ι, ∀ i, i ∉ F → ∃ y : V, x i = (X ^ n : k⟦X⟧) • y := by
  constructor
  · intro h n
    refine ⟨(h n).toFinset, fun i hi => ?_⟩
    by_contra hcon
    exact hi ((h n).mem_toFinset.2 hcon)
  · intro h n
    obtain ⟨F, hF⟩ := h n
    exact F.finite_toSet.subset fun i hi => by
      by_contra hcon
      exact hi (hF i hcon)

/-- Every family indexed by a finite type is `0`-convergent. -/
theorem isZeroConvergent_of_finite [Finite ι] (x : ι → V) : IsZeroConvergent k x :=
  fun _ => Set.toFinite _

/-- The zero family is `0`-convergent. -/
theorem isZeroConvergent_zero : IsZeroConvergent k (0 : ι → V) :=
  (isZeroConvergent_iff k).2 fun _ => ⟨∅, fun _ _ => ⟨0, by simp⟩⟩

/-- The sum of two `0`-convergent families is `0`-convergent. -/
theorem IsZeroConvergent.add {x y : ι → V} (hx : IsZeroConvergent k x)
    (hy : IsZeroConvergent k y) : IsZeroConvergent k (x + y) := by
  classical
  rw [isZeroConvergent_iff] at hx hy ⊢
  intro n
  obtain ⟨F, hF⟩ := hx n
  obtain ⟨F', hF'⟩ := hy n
  refine ⟨F ∪ F', fun i hi => ?_⟩
  obtain ⟨u, hu⟩ := hF i fun h => hi (Finset.mem_union_left _ h)
  obtain ⟨u', hu'⟩ := hF' i fun h => hi (Finset.mem_union_right _ h)
  exact ⟨u + u', by rw [Pi.add_apply, hu, hu', smul_add]⟩

/-- Multiplying the members of a `0`-convergent family by arbitrary scalars gives a
`0`-convergent family. -/
theorem IsZeroConvergent.smul_left {x : ι → V} (hx : IsZeroConvergent k x) (a : ι → k⟦X⟧) :
    IsZeroConvergent k fun i => a i • x i := by
  rw [isZeroConvergent_iff] at hx ⊢
  intro n
  obtain ⟨F, hF⟩ := hx n
  refine ⟨F, fun i hi => ?_⟩
  obtain ⟨u, hu⟩ := hF i hi
  exact ⟨a i • u, by rw [hu, smul_comm]⟩

/-- A scalar multiple of a `0`-convergent family is `0`-convergent. -/
theorem IsZeroConvergent.smul {x : ι → V} (hx : IsZeroConvergent k x) (c : k⟦X⟧) :
    IsZeroConvergent k (c • x) :=
  hx.smul_left k fun _ => c

/-- The negative of a `0`-convergent family is `0`-convergent. -/
theorem IsZeroConvergent.neg {x : ι → V} (hx : IsZeroConvergent k x) :
    IsZeroConvergent k (-x) := by
  have h := hx.smul k (-1)
  rwa [neg_one_smul] at h

/-- Multiplying an arbitrary family of vectors by a `0`-convergent family of scalars gives a
`0`-convergent family. -/
theorem IsZeroConvergent.smul_right {a : ι → k⟦X⟧} (ha : IsZeroConvergent k a) (e : ι → V) :
    IsZeroConvergent k fun i => a i • e i := by
  rw [isZeroConvergent_iff] at ha ⊢
  intro n
  obtain ⟨F, hF⟩ := ha n
  refine ⟨F, fun i hi => ?_⟩
  obtain ⟨u, hu⟩ := hF i hi
  exact ⟨u • e i, by rw [hu, smul_eq_mul, mul_smul]⟩

/-- Linear maps preserve `0`-convergence. -/
theorem IsZeroConvergent.map {W : Type*} [AddCommGroup W] [Module k⟦X⟧ W] {x : ι → V}
    (hx : IsZeroConvergent k x) (f : V →ₗ[k⟦X⟧] W) : IsZeroConvergent k fun i => f (x i) := by
  rw [isZeroConvergent_iff] at hx ⊢
  intro n
  obtain ⟨F, hF⟩ := hx n
  refine ⟨F, fun i hi => ?_⟩
  obtain ⟨u, hu⟩ := hF i hi
  exact ⟨f u, by rw [hu, map_smul]⟩

/-- A family that vanishes outside a finite set `F` of indices has sum `∑ i ∈ F, x i`. -/
theorem hasSum_of_eq_zero {x : ι → V} (F : Finset ι) (h : ∀ i, i ∉ F → x i = 0) :
    HasSum k x (∑ i ∈ F, x i) := fun _ =>
  ⟨F, fun G hG => ⟨0, by
    rw [smul_zero, sub_eq_zero]
    exact Finset.sum_subset hG fun i _ hi => h i hi⟩⟩

/-- A family indexed by a finite type has its finite sum as sum. -/
theorem hasSum_sum [Fintype ι] (x : ι → V) : HasSum k x (∑ i, x i) :=
  hasSum_of_eq_zero k Finset.univ fun i hi => absurd (Finset.mem_univ i) hi

/-- The zero family has sum `0`. -/
theorem hasSum_zero : HasSum k (0 : ι → V) 0 := by
  simpa using hasSum_of_eq_zero k (∅ : Finset ι) (x := (0 : ι → V)) fun _ _ => rfl

/-- Sums are additive. -/
theorem HasSum.add {x y : ι → V} {s t : V} (hx : HasSum k x s) (hy : HasSum k y t) :
    HasSum k (x + y) (s + t) := by
  classical
  intro n
  obtain ⟨F, hF⟩ := hx n
  obtain ⟨F', hF'⟩ := hy n
  refine ⟨F ∪ F', fun G hG => ?_⟩
  obtain ⟨u, hu⟩ := hF G (Finset.union_subset_left hG)
  obtain ⟨u', hu'⟩ := hF' G (Finset.union_subset_right hG)
  refine ⟨u + u', ?_⟩
  simp only [Pi.add_apply, Finset.sum_add_distrib, smul_add, ← hu, ← hu']
  abel

/-- Sums commute with multiplication by a scalar. -/
theorem HasSum.smul {x : ι → V} {s : V} (hx : HasSum k x s) (c : k⟦X⟧) :
    HasSum k (c • x) (c • s) := by
  intro n
  obtain ⟨F, hF⟩ := hx n
  refine ⟨F, fun G hG => ?_⟩
  obtain ⟨u, hu⟩ := hF G hG
  refine ⟨c • u, ?_⟩
  simp only [Pi.smul_apply, ← Finset.smul_sum, ← smul_sub, hu]
  rw [smul_comm]

/-- Sums commute with negation. -/
theorem HasSum.neg {x : ι → V} {s : V} (hx : HasSum k x s) : HasSum k (-x) (-s) := by
  have h := hx.smul k (-1)
  rwa [neg_one_smul, neg_one_smul] at h

/-- Sums commute with subtraction. -/
theorem HasSum.sub {x y : ι → V} {s t : V} (hx : HasSum k x s) (hy : HasSum k y t) :
    HasSum k (x - y) (s - t) := by
  have h := hx.add k (hy.neg k)
  rwa [← sub_eq_add_neg, ← sub_eq_add_neg] at h

/-- Linear maps preserve sums: every linear map is continuous for the `h`-adic topologies. -/
theorem HasSum.map {W : Type*} [AddCommGroup W] [Module k⟦X⟧ W] {x : ι → V} {s : V}
    (hx : HasSum k x s) (f : V →ₗ[k⟦X⟧] W) : HasSum k (fun i => f (x i)) (f s) := by
  intro n
  obtain ⟨F, hF⟩ := hx n
  refine ⟨F, fun G hG => ?_⟩
  obtain ⟨u, hu⟩ := hF G hG
  exact ⟨f u, by rw [← map_smul, ← hu, map_sub, map_sum]⟩

/-- A family that has a sum is `0`-convergent. -/
theorem HasSum.isZeroConvergent {x : ι → V} {s : V} (hx : HasSum k x s) :
    IsZeroConvergent k x := by
  classical
  rw [isZeroConvergent_iff]
  intro n
  obtain ⟨F, hF⟩ := hx n
  refine ⟨F, fun i hi => ?_⟩
  obtain ⟨u, hu⟩ := hF F (Finset.Subset.refl F)
  obtain ⟨u', hu'⟩ := hF (insert i F) (Finset.subset_insert i F)
  refine ⟨u - u', ?_⟩
  rw [smul_sub, ← hu, ← hu', Finset.sum_insert hi]
  abel

/-- In a separated module a family has at most one sum. -/
theorem HasSum.unique [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) V] {x : ι → V} {s t : V}
    (hs : HasSum k x s) (ht : HasSum k x t) : s = t := by
  classical
  rw [← sub_eq_zero]
  refine (isHausdorff_span_iff (X : k⟦X⟧)).1 inferInstance _ fun n => ?_
  obtain ⟨F, hF⟩ := hs n
  obtain ⟨F', hF'⟩ := ht n
  obtain ⟨u, hu⟩ := hF (F ∪ F') Finset.subset_union_left
  obtain ⟨u', hu'⟩ := hF' (F ∪ F') Finset.subset_union_right
  refine ⟨u - u', ?_⟩
  rw [smul_sub, ← hu, ← hu']
  abel

/-- In a precomplete module every `0`-convergent family has a sum. -/
theorem IsZeroConvergent.exists_hasSum [IsPrecomplete (Ideal.span {(X : k⟦X⟧)}) V] {x : ι → V}
    (hx : IsZeroConvergent k x) : ∃ s : V, HasSum k x s := by
  classical
  rw [isZeroConvergent_iff] at hx
  choose F hF using hx
  let G : ℕ → Finset ι := fun n => (Finset.range (n + 1)).biUnion F
  have hG : ∀ n i, i ∉ G n → ∃ y : V, x i = (X ^ n : k⟦X⟧) • y := fun n i hi =>
    hF n i fun h => hi (Finset.mem_biUnion.2 ⟨n, Finset.mem_range.2 (Nat.lt_succ_self n), h⟩)
  have hmono : ∀ {m n : ℕ}, m ≤ n → G m ⊆ G n := fun {m n} hmn =>
    Finset.biUnion_subset_biUnion_of_subset_left F
      (Finset.range_mono (Nat.succ_le_succ hmn))
  have hdiff : ∀ {m : ℕ} (H : Finset ι), G m ⊆ H →
      ∃ y : V, ∑ i ∈ H, x i - ∑ i ∈ G m, x i = (X ^ m : k⟦X⟧) • y := fun {m} H hH => by
    rw [← Finset.sum_sdiff hH, add_sub_cancel_right]
    exact exists_sum_eq_smul k _ fun i hi => hG m i (Finset.mem_sdiff.1 hi).2
  obtain ⟨L, hL⟩ := IsPrecomplete.prec inferInstance (f := fun n => ∑ i ∈ G n, x i)
    (fun {m n} hmn => SModEq.symm ((smodEq_span_pow_iff (X : k⟦X⟧)).2 (hdiff (G n) (hmono hmn))))
  refine ⟨L, fun n => ⟨G n, fun H hH => ?_⟩⟩
  obtain ⟨u, hu⟩ := (smodEq_span_pow_iff (X : k⟦X⟧)).1 (hL n).symm
  obtain ⟨u', hu'⟩ := hdiff H hH
  refine ⟨u - u', ?_⟩
  rw [smul_sub, ← hu, ← hu']
  abel

/-- In a separated and complete module every `0`-convergent family has exactly one sum. -/
theorem IsZeroConvergent.existsUnique_hasSum [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) V]
    {x : ι → V} (hx : IsZeroConvergent k x) : ∃! s : V, HasSum k x s := by
  obtain ⟨s, hs⟩ := hx.exists_hasSum k
  exact ⟨s, hs, fun t ht => ht.unique k hs⟩

/-- A family that vanishes outside a finite set of indices is `0`-convergent. -/
theorem isZeroConvergent_of_eq_zero {x : ι → V} (F : Finset ι) (h : ∀ i, i ∉ F → x i = 0) :
    IsZeroConvergent k x :=
  (isZeroConvergent_iff k).2 fun _ => ⟨F, fun i hi => ⟨0, by rw [h i hi, smul_zero]⟩⟩

/-- A family of power series is `0`-convergent when its multiple by `Xⁿ` is. -/
theorem isZeroConvergent_of_X_pow_smul {y : ι → k⟦X⟧} (n : ℕ)
    (h : IsZeroConvergent k ((X ^ n : k⟦X⟧) • y)) : IsZeroConvergent k y := by
  rw [isZeroConvergent_iff] at h ⊢
  intro m
  obtain ⟨F, hF⟩ := h (n + m)
  exact ⟨F, fun i hi => exists_eq_X_pow_smul_of_smul (hF i hi)⟩

/-- Restricting a `0`-convergent family along an injective map of index types gives a
`0`-convergent family. -/
theorem IsZeroConvergent.comp_injective {κ : Type*} {x : ι → V} (hx : IsZeroConvergent k x)
    {f : κ → ι} (hf : Function.Injective f) : IsZeroConvergent k (x ∘ f) :=
  fun n => (hx n).preimage hf.injOn

/-- Sums do not depend on the indexing: reindexing a family along a bijection keeps its sum. -/
theorem HasSum.comp_equiv {κ : Type*} {x : ι → V} {s : V} (hx : HasSum k x s) (e : κ ≃ ι) :
    HasSum k (x ∘ e) s := by
  intro n
  obtain ⟨F, hF⟩ := hx n
  refine ⟨F.map e.symm.toEmbedding, fun G hG => ?_⟩
  obtain ⟨y, hy⟩ := hF (G.map e.toEmbedding) fun i hi => by
    rw [Finset.mem_map_equiv]
    exact hG (Finset.mem_map_of_mem _ hi)
  exact ⟨y, by rw [← hy, Finset.sum_map]; rfl⟩

/-- The submodule of the `0`-convergent families in the module of all families indexed by `ι`
of elements of `V`. -/
def zeroConvergentSubmodule (ι : Type*) (V : Type*) [AddCommGroup V] [Module k⟦X⟧ V] :
    Submodule k⟦X⟧ (ι → V) where
  carrier := {x | IsZeroConvergent k x}
  add_mem' := fun hx hy => hx.add k hy
  zero_mem' := isZeroConvergent_zero k
  smul_mem' := fun c _ hx => hx.smul k c

/-- Membership in the submodule of `0`-convergent families. -/
theorem mem_zeroConvergentSubmodule {x : ι → V} :
    x ∈ zeroConvergentSubmodule k ι V ↔ IsZeroConvergent k x :=
  Iff.rfl

end Sums

section Topology

open PowerSeries Filter

variable (k : Type*) [CommRing k] (V : Type*) [AddCommGroup V] [Module k⟦X⟧ V] {ι : Type*}

/-- Mathlib's `h`-adic topology of a `k⟦X⟧`-module: the adic topology of the ideal `(X)`. -/
noncomputable abbrev adicTopology : TopologicalSpace V :=
  (Ideal.span {(X : k⟦X⟧)}).adicModuleTopology V

/-- In Mathlib's `h`-adic topology the sets `x + hⁿ V` form a basis of neighbourhoods of `x`. -/
theorem hasBasis_nhds_adicTopology (x : V) :
    (@nhds V (adicTopology k V) x).HasBasis (fun _ : ℕ => True)
      fun n => {y | ∃ z : V, y - x = (X ^ n : k⟦X⟧) • z} := by
  refine ⟨fun U => ?_⟩
  have h := @AddGroupFilterBasis.nhds_hasBasis V _
    (@ModuleFilterBasis.toAddGroupFilterBasis k⟦X⟧ V _
      (Ideal.span {(X : k⟦X⟧)}).ringFilterBasis.topology _ _
      ((Ideal.span {(X : k⟦X⟧)}).ringFilterBasis.moduleFilterBasis
        ((Ideal.span {(X : k⟦X⟧)}).adic_module_basis V))) x
  rw [h.mem_iff]
  constructor
  · rintro ⟨W, ⟨n, rfl⟩, hW⟩
    refine ⟨n, trivial, fun y hy => hW ⟨y - x, ?_, by simp⟩⟩
    obtain ⟨z, hz⟩ := hy
    exact (mem_span_pow_smul_top X).2 ⟨z, hz⟩
  · rintro ⟨n, -, hn⟩
    refine ⟨_, ⟨n, rfl⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨z, hz⟩ := (mem_span_pow_smul_top X).1 hw
    exact hn ⟨z, by simpa using hz⟩

/-- A separated module is a Hausdorff space for Mathlib's `h`-adic topology. -/
theorem t2Space_adicTopology [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) V] :
    @T2Space V (adicTopology k V) := by
  let _ := adicTopology k V
  rw [t2Space_iff_disjoint_nhds]
  intro x y hxy
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ¬ ∃ z : V, x - y = (X ^ n : k⟦X⟧) • z := by
    by_contra hcon
    push Not at hcon
    exact hxy (sub_eq_zero.1 ((isHausdorff_span_iff (X : k⟦X⟧)).1 inferInstance _ hcon))
  rw [((hasBasis_nhds_adicTopology k V x).disjoint_iff (hasBasis_nhds_adicTopology k V y))]
  refine ⟨n, trivial, n, trivial, ?_⟩
  rw [Set.disjoint_left]
  rintro z ⟨a, ha⟩ ⟨b, hb⟩
  exact hn ⟨b - a, by rw [smul_sub, ← ha, ← hb]; abel⟩

variable {V}

/-- `Hadic.HasSum` is Mathlib's `HasSum` for the `h`-adic topology. -/
theorem hasSum_iff_hasSum_adicTopology (x : ι → V) (s : V) :
    HasSum k x s ↔
      @_root_.HasSum V ι _ (adicTopology k V) x s (SummationFilter.unconditional ι) := by
  unfold _root_.HasSum
  rw [(hasBasis_nhds_adicTopology k V s).tendsto_right_iff]
  simp only [SummationFilter.unconditional, eventually_atTop, Set.mem_ofPred_eq, forall_true_left]
  refine forall_congr' fun n => exists_congr fun F => forall_congr' fun G => imp_congr_right fun _ =>
    ⟨?_, ?_⟩
  · rintro ⟨y, hy⟩
    exact ⟨-y, by rw [smul_neg, ← hy, neg_sub]⟩
  · rintro ⟨y, hy⟩
    exact ⟨-y, by rw [smul_neg, ← hy, neg_sub]⟩

/-- `Hadic.IsZeroConvergent` says that the family tends to `0` along the cofinite filter, in
Mathlib's `h`-adic topology. -/
theorem isZeroConvergent_iff_tendsto_cofinite (x : ι → V) :
    IsZeroConvergent k x ↔ Tendsto x cofinite (@nhds V (adicTopology k V) 0) := by
  rw [(hasBasis_nhds_adicTopology k V 0).tendsto_right_iff]
  simp only [IsZeroConvergent, Set.mem_ofPred_eq, forall_true_left, sub_zero, eventually_cofinite]

end Topology

end Hadic
