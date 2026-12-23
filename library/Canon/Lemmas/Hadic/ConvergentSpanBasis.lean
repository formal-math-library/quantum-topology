/-
The convergent span of a scaled topological basis is a topologically free module.
-/
import Canon.Lemmas.Hadic.StabilityPrinciple

/-!
# The convergent span of a scaled topological basis

Let `V` be a complete module over `k⟦X⟧`.  The convergent span of a family in `V` is complete in
its own `X`-adic topology, which is finer than the topology of `V`.  If the family is
`X ^ p i • e i` for a topological basis `e` of `V`, it is a topological basis of its convergent
span.

## Main results

* `Hadic.isAdicComplete_convergentSpan`: a convergent span is separated and complete.
* `Hadic.IsTopologicalBasis.convergentSpan_X_pow_smul`: the topological basis `X ^ p i • e i`.
-/

open PowerSeries Finset

namespace Hadic

variable {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V] {ι : Type*}

/-- The limit of a power series with coefficients in a complete module is its sum. -/
theorem hasSum_hsum [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) V] (y : ℕ → V) :
    HasSum k (fun m => (X ^ m : k⟦X⟧) • y m) (hsum (X : k⟦X⟧) y) := by
  intro n
  refine ⟨range n, fun G hG => ?_⟩
  obtain ⟨u, hu⟩ := hsum_spec (X : k⟦X⟧) y n
  obtain ⟨v, hv⟩ := exists_sum_eq_smul k (n := n) (x := fun m => (X ^ m : k⟦X⟧) • y m)
    (G \ range n) fun i hi => ⟨(X ^ (i - n) : k⟦X⟧) • y i, by
      rw [smul_smul, ← pow_add, Nat.add_sub_cancel' (by simpa using (mem_sdiff.1 hi).2)]⟩
  refine ⟨u - v, ?_⟩
  rw [smul_sub, ← hu, ← hv, ← sum_sdiff hG]
  abel

/-- The convergent span of a family in a complete module is separated and complete in its own
`X`-adic topology. -/
theorem isAdicComplete_convergentSpan [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) V] (b : ι → V) :
    IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (convergentSpan k b) := by
  have hmem : ∀ y : ℕ → convergentSpan k b,
      hsum (X : k⟦X⟧) (fun m => (y m : V)) ∈ convergentSpan k b := fun y =>
    hasSum_smul_mem_convergentSpan (fun m => (y m).2)
      (fun n => (Set.finite_lt_nat n).subset fun i hi => by
        by_contra hcon
        exact hi ⟨X ^ (i - n), by
          rw [smul_eq_mul, ← pow_add, Nat.add_sub_cancel' (not_lt.1 hcon)]⟩)
      (hasSum_hsum fun m => (y m : V))
  refine { haus' := ?_, prec' := ?_ }
  · exact ((isHausdorff_span_iff (X : k⟦X⟧)).2 fun x hx => Subtype.ext <|
      (isHausdorff_span_iff (X : k⟦X⟧)).1 inferInstance _ fun n => by
        obtain ⟨y, hy⟩ := hx n
        exact ⟨y, by rw [hy]; rfl⟩).haus'
  · refine ((isPrecomplete_span_iff (X : k⟦X⟧)).2 fun y => ⟨⟨_, hmem y⟩, fun n => ?_⟩).prec'
    refine ⟨⟨_, hmem fun m => y (n + m)⟩, Subtype.ext ?_⟩
    have key : ∀ (n : ℕ), hsum (X : k⟦X⟧) (fun m => (y m : V)) -
        ∑ i ∈ range n, (X ^ i : k⟦X⟧) • (y i : V) =
          (X ^ n : k⟦X⟧) • hsum (X : k⟦X⟧) (fun m => (y (n + m) : V)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ, ← sub_sub, ih, hsum_succ, add_zero, smul_add, add_sub_cancel_left,
          smul_smul, ← pow_succ]
        simp only [Nat.add_assoc, Nat.add_comm 1]
    have h := key n
    push_cast
    exact h

/-- The members of a family lie in its convergent span. -/
theorem mem_convergentSpan_self (b : ι → V) (i : ι) : b i ∈ convergentSpan k b := by
  classical
  refine ⟨Pi.single i 1, isZeroConvergent_of_eq_zero k {i} fun j hj => ?_, ?_⟩
  · rw [Pi.single_eq_of_ne (by simpa using hj)]
  · have h := hasSum_of_eq_zero k {i} (x := fun j => (Pi.single i 1 : ι → k⟦X⟧) j • b j)
      fun j hj => by rw [Pi.single_eq_of_ne (by simpa using hj), zero_smul]
    simpa using h

/-- **A scaled topological basis is a topological basis of its convergent span.** -/
theorem IsTopologicalBasis.convergentSpan_X_pow_smul {e : ι → V} (he : IsTopologicalBasis k e)
    (p : ι → ℕ) : IsTopologicalBasis k
      (V := convergentSpan k fun i => (X ^ p i : k⟦X⟧) • e i)
      fun i => ⟨(X ^ p i : k⟦X⟧) • e i, mem_convergentSpan_self _ i⟩ := by
  have := he.isAdicComplete
  have hW := isAdicComplete_convergentSpan (k := k) fun i => (X ^ p i : k⟦X⟧) • e i
  refine ⟨hW, fun x => ?_⟩
  obtain ⟨a, ha, hs⟩ := x.2
  refine ⟨a, ⟨ha, ?_⟩, fun a' ha' => funext fun i => ?_⟩
  · obtain ⟨s, h⟩ := (ha.smul_right k fun i => (⟨(X ^ p i : k⟦X⟧) • e i,
      mem_convergentSpan_self _ i⟩ :
        convergentSpan k fun i => (X ^ p i : k⟦X⟧) • e i)).exists_hasSum k
    rwa [← Subtype.ext ((h.map k (Submodule.subtype _)).unique k hs)]
  · have hcoord : ∀ {c : ι → k⟦X⟧}, IsZeroConvergent k c →
        HasSum k (fun i => c i • (X ^ p i : k⟦X⟧) • e i) (x : V) →
        he.coord x i = X ^ p i * c i := fun {c} hc h => by
      have h1 := he.coord_eq (a := fun i => X ^ p i * c i) (hc.smul_left k _)
        (by simpa only [smul_smul, mul_comm] using h)
      exact congrFun h1 i
    exact X_pow_mul_cancel (k := p i)
      ((hcoord ha'.1 (ha'.2.map k (Submodule.subtype _))).symm.trans (hcoord ha hs))

end Hadic
