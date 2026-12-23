/-
The convergent span of a family in a complete module is the topological completion of its span.
-/
import Canon.Hadic.Convergent
import Canon.Lemmas.Hadic.Sum
import Canon.Lemmas.Hadic.PowerSeries
import Canon.Lemmas.Hadic.ModuleCompletion

/-!
# The convergent span as a topological completion

Let `V` be a `k⟦X⟧`-module that is separated and complete for the `h`-adic topology, `h = X`,
and `W` a submodule of `V`.  The inclusion of `W` extends to a linear map from the `h`-adic
completion of `W` to `V`, and the image of this map is the topological completion of `W` in
`V`.  This file shows that, for a family `b` that spans `W`, this image is the convergent span
of `b`: the set of the sums `∑ aᵢ bᵢ` with `0`-convergent coefficients.

The proof writes an element of the completion of `W` as a series `∑ Xⁿ wₙ` of elements of `W`,
expands each `wₙ` as a finite combination of the family and collects, for each index `i`, the
coefficients into one power series.
-/

open PowerSeries Finset

namespace Hadic

variable (k : Type*) [CommRing k] {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V] {ι : Type*}

/-- Every element `z` of the completion of a module `W` is a series `∑ Xⁱ wᵢ` of images of
elements of `W`: the difference of `z` and the `n`-th partial sum is a multiple of `Xⁿ`. -/
theorem exists_seq_sub_sum_toModuleCompletion (W : Type*) [AddCommGroup W] [Module k⟦X⟧ W]
    (z : moduleCompletion k W) :
    ∃ u : ℕ → W, ∀ n : ℕ, ∃ y : moduleCompletion k W,
      z - ∑ i ∈ range n, (X ^ i : k⟦X⟧) • toModuleCompletion k W (u i) =
        (X ^ n : k⟦X⟧) • y := by
  have step : ∀ x : moduleCompletion k W, ∃ p : W × moduleCompletion k W,
      x = toModuleCompletion k W p.1 + (X : k⟦X⟧) • p.2 := fun x => by
    obtain ⟨v, y, hy⟩ := exists_eq_toModuleCompletion_add_smul k W x 1
    exact ⟨(v, y), by rw [hy, pow_one]⟩
  choose p hp using step
  let s : ℕ → moduleCompletion k W := fun n => Nat.rec z (fun _ x => (p x).2) n
  have hs : ∀ n, s n = toModuleCompletion k W (p (s n)).1 + (X : k⟦X⟧) • s (n + 1) :=
    fun n => hp (s n)
  refine ⟨fun n => (p (s n)).1, fun n => ⟨s n, ?_⟩⟩
  induction n with
  | zero =>
    rw [range_zero, sum_empty, sub_zero, pow_zero, one_smul]
    rfl
  | succ n ih =>
    rw [sum_range_succ, ← sub_sub, ih, pow_succ, mul_smul, ← smul_sub]
    congr 1
    rw [sub_eq_iff_eq_add', ← hs n]

variable {k}

/-- The coefficients of a combination of a family that vanishes outside a finite set may be
summed over any larger finite set. -/
theorem sum_finsupp_smul_eq_sum (b : ι → V) (c : ι →₀ k⟦X⟧) {G : Finset ι}
    (hG : c.support ⊆ G) : (c.sum fun i r => r • b i) = ∑ i ∈ G, c i • b i := by
  rw [Finsupp.sum]
  exact sum_subset hG fun i _ hi => by rw [Finsupp.notMem_support_iff.1 hi, zero_smul]

variable (k)

/-- **The convergent span is the topological completion of the span.**  Let `V` be separated and
complete and let the family `b` span the submodule `W`.  Then the convergent span of `b` is the
image of the completion of `W` under the extension to the completion of the inclusion of `W`
into `V`. -/
theorem convergentSpan_eq_range_moduleCompletionLift
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) V] (b : ι → V) (W : Submodule k⟦X⟧ V)
    (hW : Submodule.span k⟦X⟧ (Set.range b) = W) :
    convergentSpan k b = LinearMap.range (moduleCompletionLift k W.subtype) := by
  classical
  subst hW
  set W := Submodule.span k⟦X⟧ (Set.range b) with hWdef
  refine le_antisymm ?_ ?_
  · -- a sum with `0`-convergent coefficients is the image of the sum taken in the completion
    rintro x ⟨a, ha, hx⟩
    let b' : ι → W := fun i => ⟨b i, Submodule.subset_span (Set.mem_range_self i)⟩
    obtain ⟨z, hz⟩ := (ha.smul_right k fun i => toModuleCompletion k W (b' i)).exists_hasSum k
    have hmap := hz.map k (moduleCompletionLift k W.subtype)
    have hfam : (fun i => moduleCompletionLift k W.subtype
        (a i • toModuleCompletion k W (b' i))) = fun i => a i • b i := by
      funext i
      rw [map_smul, moduleCompletionLift_toModuleCompletion]
      rfl
    rw [hfam] at hmap
    exact ⟨z, hmap.unique k hx⟩
  · -- an element of the completion is a series of elements of the span
    rintro x ⟨z, rfl⟩
    obtain ⟨u, hu⟩ := exists_seq_sub_sum_toModuleCompletion k W z
    have hx : ∀ n : ℕ, ∃ y : V, moduleCompletionLift k W.subtype z -
        ∑ i ∈ range n, (X ^ i : k⟦X⟧) • (u i : V) = (X ^ n : k⟦X⟧) • y := fun n => by
      obtain ⟨y, hy⟩ := hu n
      refine ⟨moduleCompletionLift k W.subtype y, ?_⟩
      rw [← map_smul, ← hy, map_sub, map_sum]
      congr 1
      exact sum_congr rfl fun i _ => by
        rw [map_smul, moduleCompletionLift_toModuleCompletion]
        rfl
    have hc : ∀ n : ℕ, ∃ c : ι →₀ k⟦X⟧, (c.sum fun i r => r • b i) = (u n : V) := fun n =>
      Finsupp.mem_span_range_iff_exists_finsupp.1 (u n).2
    choose c hc using hc
    have ha : ∀ (i : ι) (m : ℕ), ∃ y : k⟦X⟧, hsum (X : k⟦X⟧) (fun n => c n i) -
        ∑ n ∈ range m, (X ^ n : k⟦X⟧) • c n i = (X ^ m : k⟦X⟧) • y := fun i m =>
      hsum_spec (X : k⟦X⟧) (fun n => c n i) m
    have hsupp : ∀ (m : ℕ) (i : ι), i ∉ (range m).biUnion (fun n => (c n).support) →
        ∀ n ∈ range m, c n i = 0 := fun m i hi n hn =>
      Finsupp.notMem_support_iff.1 fun h => hi (mem_biUnion.2 ⟨n, hn, h⟩)
    refine ⟨fun i => hsum (X : k⟦X⟧) (fun n => c n i), (isZeroConvergent_iff k).2 fun m => ?_,
      fun m => ?_⟩
    · refine ⟨(range m).biUnion fun n => (c n).support, fun i hi => ?_⟩
      obtain ⟨y, hy⟩ := ha i m
      refine ⟨y, ?_⟩
      rw [← hy, sum_eq_zero fun n hn => by rw [hsupp m i hi n hn, smul_zero], sub_zero]
    · refine ⟨(range m).biUnion fun n => (c n).support, fun G hG => ?_⟩
      obtain ⟨y, hy⟩ := hx m
      choose t ht using fun i => ha i m
      refine ⟨y - ∑ i ∈ G, t i • b i, ?_⟩
      have h1 : ∑ n ∈ range m, (X ^ n : k⟦X⟧) • (u n : V) =
          ∑ i ∈ G, (∑ n ∈ range m, (X ^ n : k⟦X⟧) • c n i) • b i := by
        rw [sum_congr rfl fun i _ => sum_smul, sum_comm]
        refine sum_congr rfl fun n hn => ?_
        rw [← hc n, sum_finsupp_smul_eq_sum b (c n)
          ((subset_biUnion_of_mem (fun n => (c n).support) hn).trans hG), smul_sum]
        exact sum_congr rfl fun i _ => by rw [smul_assoc]
      have h2 : ∑ i ∈ G, hsum (X : k⟦X⟧) (fun n => c n i) • b i =
          ∑ i ∈ G, (∑ n ∈ range m, (X ^ n : k⟦X⟧) • c n i) • b i +
            (X ^ m : k⟦X⟧) • ∑ i ∈ G, t i • b i := by
        rw [smul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [smul_smul, ← smul_eq_mul (X ^ m : k⟦X⟧) (t i), ← ht i, ← add_smul, add_sub_cancel]
      rw [h2, ← h1, smul_sub, ← hy]
      abel

end Hadic
