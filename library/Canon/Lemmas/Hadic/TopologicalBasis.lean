/-
A criterion for topological bases of complete modules over a power series ring.
-/
import Canon.Hadic.Basic
import Canon.Lemmas.Hadic.Sum

/-!
# A criterion for topological bases

A family `e` in a separated and complete `k⟦X⟧`-module `V` is a topological basis as soon as
it spans `V` modulo `X` with constant coefficients and no non-zero `0`-convergent combination
of it has sum `0`.
-/

open PowerSeries

namespace Hadic

variable {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V] {ι : Type*}

/-- Iterating `n` times a decomposition `x = s x + X • y x` of the elements of a
`k⟦X⟧`-module writes `x` as the sum of the `Xʲ • s (yʲ x)` for `j < n` plus `Xⁿ • yⁿ x`. -/
theorem eq_sum_iterate_add_smul (s y : V → V) (h : ∀ x : V, x = s x + (X : k⟦X⟧) • y x)
    (x : V) (n : ℕ) :
    x = ∑ j ∈ Finset.range n, (X ^ j : k⟦X⟧) • s (y^[j] x) + (X ^ n : k⟦X⟧) • y^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Function.iterate_succ_apply', pow_succ, mul_smul, add_assoc,
      ← smul_add, ← h]
    exact ih

/-- A power series differs from the sum of its terms of index below `n` by a multiple of
`Xⁿ`. -/
theorem exists_mk_eq_sum_add_X_pow_smul (f : ℕ → k) (n : ℕ) :
    ∃ r : k⟦X⟧, PowerSeries.mk f =
      ∑ j ∈ Finset.range n, (C (f j) : k⟦X⟧) * X ^ j + (X ^ n : k⟦X⟧) • r := by
  have h : ∃ r : k⟦X⟧,
      PowerSeries.mk f - ∑ j ∈ Finset.range n, (C (f j) : k⟦X⟧) * X ^ j = (X ^ n : k⟦X⟧) • r := by
    rw [exists_eq_X_pow_smul_iff]
    intro m hm
    rw [map_sub, map_sum, coeff_mk]
    simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range, hm, if_true, sub_self]
  obtain ⟨r, hr⟩ := h
  exact ⟨r, by rw [← hr]; abel⟩

/-- If every element of a `k⟦X⟧`-module `V` is, modulo `X • V`, a finite combination of the
family `e` with constant coefficients, then every element of `V` is the sum of a
`0`-convergent combination of `e`: iterate the hypothesis and collect the constant
coefficients into power series. -/
theorem exists_isZeroConvergent_hasSum_of_span (e : ι → V)
    (hspan : ∀ x : V, ∃ (c : ι →₀ k) (y : V),
      x = (c.sum fun i a => (C a : k⟦X⟧) • e i) + (X : k⟦X⟧) • y) (x : V) :
    ∃ a : ι → k⟦X⟧, IsZeroConvergent k a ∧ HasSum k (fun i => a i • e i) x := by
  classical
  choose c y hcy using hspan
  have hiter := eq_sum_iterate_add_smul (k := k)
    (fun z => (c z).sum fun i a => (C a : k⟦X⟧) • e i) y hcy x
  set d : ℕ → ι →₀ k := fun n => c (y^[n] x) with hd
  set F : ℕ → Finset ι := fun n => (Finset.range n).biUnion fun j => (d j).support with hF
  refine ⟨fun i => PowerSeries.mk fun n => d n i, ?_, ?_⟩
  · rw [isZeroConvergent_iff]
    intro n
    refine ⟨F n, fun i hi => ?_⟩
    rw [exists_eq_X_pow_smul_iff]
    intro m hm
    rw [coeff_mk]
    by_contra hne
    exact hi (Finset.mem_biUnion.2 ⟨m, Finset.mem_range.2 hm, Finsupp.mem_support_iff.2 hne⟩)
  · intro n
    refine ⟨F n, fun G hG => ?_⟩
    choose r hr using fun i => exists_mk_eq_sum_add_X_pow_smul (fun j => d j i) n
    refine ⟨y^[n] x - ∑ i ∈ G, r i • e i, ?_⟩
    have hS : ∀ j ∈ Finset.range n, ((d j).sum fun i a => (C a : k⟦X⟧) • e i) =
        ∑ i ∈ G, (C (d j i) : k⟦X⟧) • e i := fun j hj =>
      Finsupp.sum_of_support_subset _
        ((Finset.subset_biUnion_of_mem (fun j => (d j).support) hj).trans hG) _
        fun i _ => by simp
    have hG' : ∑ i ∈ G, (PowerSeries.mk fun n => d n i) • e i =
        ∑ j ∈ Finset.range n, (X ^ j : k⟦X⟧) • ∑ i ∈ G, (C (d j i) : k⟦X⟧) • e i +
          (X ^ n : k⟦X⟧) • ∑ i ∈ G, r i • e i := by
      simp only [Finset.smul_sum]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hr i, add_smul, Finset.sum_smul, smul_assoc]
      refine congrArg₂ _ (Finset.sum_congr rfl fun j _ => ?_) rfl
      rw [mul_comm, mul_smul]
    have hx : x - ∑ i ∈ G, (PowerSeries.mk fun n => d n i) • e i =
        (∑ j ∈ Finset.range n, (X ^ j : k⟦X⟧) • ((d j).sum fun i a => (C a : k⟦X⟧) • e i) +
          (X ^ n : k⟦X⟧) • y^[n] x) - ∑ i ∈ G, (PowerSeries.mk fun n => d n i) • e i :=
      congrArg (· - _) (hiter n)
    rw [hx, hG', Finset.sum_congr rfl fun j hj => congrArg _ (hS j hj), smul_sub]
    abel

/-- A family `e` in a separated and complete `k⟦X⟧`-module `V` is a topological basis when
every element of `V` is, modulo `X • V`, a finite combination of the family with constant
coefficients, and the only `0`-convergent family of coefficients whose combination has sum
`0` is the zero family. -/
theorem isTopologicalBasis_of_span_of_eq_zero (e : ι → V)
    (hV : IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) V)
    (hspan : ∀ x : V, ∃ (c : ι →₀ k) (y : V),
      x = (c.sum fun i a => (C a : k⟦X⟧) • e i) + (X : k⟦X⟧) • y)
    (hzero : ∀ a : ι → k⟦X⟧, IsZeroConvergent k a → HasSum k (fun i => a i • e i) 0 → a = 0) :
    IsTopologicalBasis k e := by
  refine ⟨hV, fun x => ?_⟩
  obtain ⟨a, ha, hax⟩ := exists_isZeroConvergent_hasSum_of_span e hspan x
  refine ⟨a, ⟨ha, hax⟩, fun b hb => ?_⟩
  have hsum : HasSum k (fun i => (b - a) i • e i) 0 := by
    have h := hb.2.sub k hax
    rw [sub_self] at h
    have hfun : (fun i => (b - a) i • e i) = (fun i => b i • e i) - fun i => a i • e i := by
      funext i
      simp [sub_smul]
    rw [hfun]
    exact h
  have hconv : IsZeroConvergent k (b - a) := by
    rw [sub_eq_add_neg]
    exact hb.1.add k (ha.neg k)
  exact sub_eq_zero.1 (hzero (b - a) hconv hsum)

end Hadic
