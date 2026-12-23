/-
Quasi-geodesic lines with the same ends in a word-hyperbolic group.
-/
import Canon.Lemmas.FurtherNotions.FlowSpace.WordLine

/-!
# Lines with the same ends

Two quasi-geodesic lines of a word-hyperbolic group that have the same ends pass near the same
elements, in the same order.  So for each element `g` there is a pair of ends such that every
quasi-geodesic line between them comes near `1` and later near `g`.

## Main results

* `FurtherNotions.FlowSpace.exists_quasigeodesic_bound`: the Morse lemma in the word metric.
* `FurtherNotions.FlowSpace.exists_ends_near`: that pair of ends.
-/

open SimpleGraph

namespace FurtherNotions.FlowSpace

variable {G : Type*} [Group G] {S : Set G}

/-- **The Morse lemma** in the word metric: a quasi-geodesic comes as near to a point as the Gromov
product of its ends allows, and its points lie almost between its ends. -/
theorem exists_quasigeodesic_bound (hG : Group.IsWordHyperbolic G) (hS : S.Finite)
    (hSg : Subgroup.closure S = ⊤) (T : ℝ) {L : ℝ} (hL : 0 ≤ L) (C : ℝ) : ∃ R : ℕ,
      ∀ (n : ℕ) (c : ℕ → G), (∀ i < n, ((mulCayley S).dist (c i) (c (i + 1)) : ℝ) ≤ T) →
        (∀ i j, i ≤ j → j ≤ n → ((j - i : ℕ) : ℝ) ≤ L * (mulCayley S).dist (c i) (c j) + C) →
        (∀ p, ∃ i ≤ n, 2 * (mulCayley S).dist p (c i) + (mulCayley S).dist (c 0) (c n) ≤
          (mulCayley S).dist p (c 0) + (mulCayley S).dist p (c n) + R) ∧
        ∀ i ≤ n, (mulCayley S).dist (c 0) (c i) + (mulCayley S).dist (c i) (c n) ≤
          (mulCayley S).dist (c 0) (c n) + R := by
  have hc := connected_mulCayley hSg
  let _ := PseudoEMetricSpace.toPseudoMetricSpace (MetricGraph.edist_ne_top hc)
  obtain ⟨δ, hδ⟩ := hG.exists_isSlimHyperbolic hS hSg
  obtain ⟨η, hη0, hη⟩ := EMetric.IsSlimHyperbolic.exists_fourPoint hδ
  have hseg := EMetric.IsSlimHyperbolic.exists_segment hδ
  have hd (a b : G) : Dist.dist (MetricGraph.ofVertex a : MetricGraph (mulCayley S))
      (MetricGraph.ofVertex b) = ((mulCayley S).dist a b : ℝ) := by
    rw [dist_edist, MetricGraph.edist_ofVertex hc, ENNReal.toReal_natCast]
  obtain ⟨R, hR⟩ := Metric.FourPoint.exists_morse_bound hη hη0 hseg T (C := C) hL
  have hR' := Nat.le_ceil (2 * (|R| + η))
  have hRR := le_abs_self R
  refine ⟨⌈2 * (|R| + η)⌉₊, fun n c hT hC => ?_⟩
  obtain ⟨f, hf0, hf1, hf⟩ := hseg (MetricGraph.ofVertex (c 0)) (MetricGraph.ofVertex (c n))
  obtain ⟨h1, h2⟩ := hR n (fun i => MetricGraph.ofVertex (c i))
    (fun i hi => by rw [hd]; exact hT i hi) (fun i j hij hj => by rw [hd]; exact hC i j hij hj)
    f hf0 hf1 hf
  refine ⟨fun p => ?_, fun i hi => ?_⟩
  · obtain ⟨t, ht, h3⟩ := Metric.FourPoint.exists_dist_le_product hη (MetricGraph.ofVertex p) _ _
      hf0 hf1 hf
    obtain ⟨i, hi, h4⟩ := h1 t ht
    refine ⟨i, hi, ?_⟩
    have h5 := dist_triangle (MetricGraph.ofVertex p : MetricGraph (mulCayley S)) (f t)
      (MetricGraph.ofVertex (c i))
    rw [Metric.FourPoint.product, hd, hd, hd] at h3
    rw [hd] at h5
    exact_mod_cast (by linarith : 2 * ((mulCayley S).dist p (c i) : ℝ) +
      (mulCayley S).dist (c 0) (c n) ≤ (mulCayley S).dist p (c 0) + (mulCayley S).dist p (c n) +
        ⌈2 * (|R| + η)⌉₊)
  · obtain ⟨t, ht, h3⟩ := h2 i hi
    have h4 := hf 0 ⟨le_rfl, dist_nonneg⟩ t ht
    have h5 := hf t ht _ ⟨dist_nonneg, le_rfl⟩
    rw [hf0, zero_sub, abs_neg, abs_of_nonneg ht.1] at h4
    rw [hf1, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.2)] at h5
    have h6 := dist_triangle (MetricGraph.ofVertex (c 0) : MetricGraph (mulCayley S)) (f t)
      (MetricGraph.ofVertex (c i))
    have h7 := dist_triangle (MetricGraph.ofVertex (c i) : MetricGraph (mulCayley S)) (f t)
      (MetricGraph.ofVertex (c n))
    rw [dist_comm (f t) (MetricGraph.ofVertex (c i)), h4, hd] at h6
    rw [h5, hd, hd] at h7
    exact_mod_cast (by linarith : ((mulCayley S).dist (c 0) (c i) : ℝ) +
      (mulCayley S).dist (c i) (c n) ≤ (mulCayley S).dist (c 0) (c n) + ⌈2 * (|R| + η)⌉₊)

/-- **Ends of lines.**  In an infinite word-hyperbolic group there is a constant `R`, and for each
`g` a quasi-geodesic line `c`, such that every quasi-geodesic line `γ` with the ends of `c` comes
within `R` of `1` and later, or at the same time, within `R` of `g`.  That `γ` has the ends of `c`
is expressed by large Gromov products at `1`. -/
theorem exists_ends_near [Infinite G] (hG : Group.IsWordHyperbolic G) (hS : S.Finite)
    (hSg : Subgroup.closure S = ⊤) (T : ℝ) {L : ℝ} (hL : 0 ≤ L) (C : ℝ) : ∃ R : ℕ, ∀ g : G,
      ∃ c : ℤ → G, (∀ i j, (mulCayley S).dist (c i) (c j) ≤ (i - j).natAbs ∧
        (i - j).natAbs ≤ (mulCayley S).dist (c i) (c j) + R) ∧ ∀ γ : ℤ → G,
          (∀ i, ((mulCayley S).dist (γ i) (γ (i + 1)) : ℝ) ≤ T) →
          (∀ i j, i ≤ j → ((j - i : ℤ) : ℝ) ≤ L * (mulCayley S).dist (γ i) (γ j) + C) →
          (∀ N : ℕ, ∃ n k : ℕ, N ≤ n ∧ N ≤ k ∧ 2 * N + (mulCayley S).dist (c n) (γ k) ≤
            (mulCayley S).dist 1 (c n) + (mulCayley S).dist 1 (γ k)) →
          (∀ N : ℕ, ∃ n k : ℕ, N ≤ n ∧ N ≤ k ∧ 2 * N + (mulCayley S).dist (c (-n)) (γ (-k)) ≤
            (mulCayley S).dist 1 (c (-n)) + (mulCayley S).dist 1 (γ (-k))) →
          ∃ i j, i ≤ j ∧ (mulCayley S).dist 1 (γ i) ≤ R ∧ (mulCayley S).dist g (γ j) ≤ R := by
  have hcon := connected_mulCayley hSg
  obtain ⟨δ, hδ⟩ := exists_fourPoint_word hG hS hSg
  obtain ⟨D, hD⟩ := exists_line_near hG hS hSg
  obtain ⟨R, hR⟩ := exists_quasigeodesic_bound hG hS hSg T hL C
  refine ⟨20 * (D + δ + R), fun g => ?_⟩
  obtain ⟨c, m, hc0, hcg, hc⟩ := hD g
  refine ⟨c, fun i j => ⟨(hc i j).1, (hc i j).2.trans (by omega)⟩, fun γ hγT hγL h₁ h₂ => ?_⟩
  -- the Morse lemma for a part of `γ`
  have hγ (a b : ℤ) (hab : a ≤ b) : (∀ p, ∃ i, a ≤ i ∧ i ≤ b ∧
      2 * (mulCayley S).dist p (γ i) + (mulCayley S).dist (γ a) (γ b) ≤
        (mulCayley S).dist p (γ a) + (mulCayley S).dist p (γ b) + R) ∧
      ∀ i, a ≤ i → i ≤ b → (mulCayley S).dist (γ a) (γ i) + (mulCayley S).dist (γ i) (γ b) ≤
        (mulCayley S).dist (γ a) (γ b) + R := by
    obtain ⟨n, rfl⟩ := Int.le.dest hab
    obtain ⟨h3, h4⟩ := hR n (fun i => γ (a + i)) (fun i _ => by
      simpa [add_assoc] using hγT (a + i)) (fun i j hij _ => by
      have := hγL (a + i) (a + j) (by omega)
      simpa [Nat.cast_sub hij] using this)
    simp only [Nat.cast_zero, add_zero] at h3 h4
    refine ⟨fun p => ?_, fun i hi hi' => ?_⟩
    · obtain ⟨i, hi, h5⟩ := h3 p
      exact ⟨a + i, by omega, by omega, h5⟩
    · obtain ⟨k, rfl⟩ := Int.le.dest hi
      exact h4 k (by omega)
  -- `γ` passes near every point of `c`
  have hnear (m : ℕ) : ∃ j, 2 * (mulCayley S).dist (c m) (γ j) ≤ D + 2 * δ + R := by
    obtain ⟨n, k, hn, hk, h3⟩ := h₁ (m + (D + 2 * δ + 1))
    obtain ⟨n', k', hn', hk', h4⟩ := h₂ (m + (D + 2 * δ + 1))
    obtain ⟨j, -, -, hj⟩ := (hγ (-k') k (by omega)).1 (c m)
    refine ⟨j, ?_⟩
    have e1 := (hc m n).1
    have e2 := (hc m (-n')).1
    have e3 := (hc n (-n')).2
    have e4 := (hc 0 m).1
    rw [hc0] at e4
    have t1 := hcon.dist_triangle (u := 1) (v := c m) (w := c n)
    have t2 := hcon.dist_triangle (u := 1) (v := c m) (w := γ k)
    have t3 := hcon.dist_triangle (u := 1) (v := c m) (w := c (-n'))
    have t4 := hcon.dist_triangle (u := 1) (v := c m) (w := γ (-k'))
    have q1 := hδ (c n) (c m) (c (-n')) (γ k)
    have q2 := hδ (c (-n')) (c m) (γ k) (γ (-k'))
    rw [SimpleGraph.dist_comm (u := c n) (v := c m)] at q1
    rw [SimpleGraph.dist_comm (u := c (-n')) (v := c m),
      SimpleGraph.dist_comm (u := γ k) (v := γ (-k'))] at q2
    omega
  -- the line `γ` passes near `1` and near `g`; in the wrong order only if `g` is near `1`
  obtain ⟨i, hi⟩ := hnear 0
  obtain ⟨j, hj⟩ := hnear m
  rw [Nat.cast_zero, hc0] at hi
  have e1 := hcon.dist_triangle (u := g) (v := c m) (w := γ j)
  rw [SimpleGraph.dist_comm (u := g) (v := c m)] at e1
  rcases le_or_gt i j with hij | hij
  · exact ⟨i, j, hij, by omega, by omega⟩
  refine ⟨i, i, le_rfl, by omega, ?_⟩
  obtain ⟨n, k, hn, hk, h3⟩ := h₁ (i.toNat + m + (D + 2 * δ + 1))
  have h4 := (hγ j k (by omega)).2 i hij.le (by omega)
  have e2 := (hc 0 m).1
  have e3 := (hc m n).1
  have e4 := (hc 0 n).2
  rw [hc0] at e2 e4
  have q := hδ 1 (c m) (c n) (γ k)
  have t1 := hcon.dist_triangle (u := 1) (v := γ i) (w := c m)
  have t2 := hcon.dist_triangle (u := γ i) (v := γ j) (w := c m)
  have t3 := hcon.dist_triangle (u := 1) (v := γ i) (w := γ k)
  have t4 := hcon.dist_triangle (u := γ j) (v := c m) (w := γ k)
  have t5 := hcon.dist_triangle (u := 1) (v := c m) (w := γ k)
  have t6 := hcon.dist_triangle (u := g) (v := c m) (w := γ i)
  have t7 := hcon.dist_triangle (u := c m) (v := 1) (w := γ i)
  rw [SimpleGraph.dist_comm (u := γ i) (v := γ j),
    SimpleGraph.dist_comm (u := γ j) (v := c m)] at t2
  rw [SimpleGraph.dist_comm (u := γ j) (v := c m)] at t4
  rw [SimpleGraph.dist_comm (u := g) (v := c m)] at t6
  rw [SimpleGraph.dist_comm (u := c m) (v := 1)] at t7
  omega

end FurtherNotions.FlowSpace
