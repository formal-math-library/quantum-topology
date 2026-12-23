import Canon.Lemmas.Checks.PrincipalGraph.RandomWalks
import Canon.Lemmas.FurtherNotions.FiniteDepth
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
# The loop value and finiteness of the principal graph

The traces of the minimal projections are a positive eigenvector of the principal graph whose
eigenvalue is the loop value `δ`.  For `δ < 2`, that is for index below four, this bounds the depth
of the vertices, so the principal graph is finite.  When the principal graph is finite, `δ` is an
algebraic integer.

## Main results

* `FurtherNotions.LoopValue.hasFiniteDepth_of_lt_two`: depth is finite for index below four.
* `FurtherNotions.LoopValue.isIntegral_of_finite`: the loop value is an algebraic integer.
-/

namespace FurtherNotions.LoopValue

open ShadedPlanar ShadedPlanar.Operations PlanarEmbedding

universe u

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
variable {O : Operations P} {δ : ℝ} (h : IsSubfactor O δ)
include h

/-- Only finitely many vertices are adjacent to a vertex. -/
theorem finite_support (v : O.GraphVertex) :
    (Function.support fun w => ((O.principalGraph h).1.adj v w : ℝ) * O.vertexDim w).Finite := by
  by_contra hinf
  have := Checks.PrincipalGraph.finsum_adj_mul_vertexDim h v
  rw [finsum_of_infinite_support hinf] at this
  exact (mul_pos h.pos_delta (vertexDim_pos h v)).ne this

/-- The weights of the neighbours of `v` in a finite set have at most the sum `δ * dim v`. -/
theorem sum_vertexDim_le (v : O.GraphVertex) (s : Finset O.GraphVertex)
    (hs : ∀ w ∈ s, (O.principalGraph h).1.adj v w ≠ 0) :
    ∑ w ∈ s, O.vertexDim w ≤ δ * O.vertexDim v := by
  classical
  set f := fun w => ((O.principalGraph h).1.adj v w : ℝ) * O.vertexDim w
  have hf : ∀ w, 0 ≤ f w := fun w => mul_nonneg (Nat.cast_nonneg _) (vertexDim_pos h w).le
  rw [← Checks.PrincipalGraph.finsum_adj_mul_vertexDim h v,
    finsum_eq_sum_of_support_subset f (s := (finite_support h v).toFinset ∪ s)
      fun w hw => Finset.mem_union_left _ ((finite_support h v).mem_toFinset.2 hw)]
  refine (Finset.sum_le_sum fun w hw => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun w _ _ => hf w)
  have h1 : (1 : ℝ) ≤ ((O.principalGraph h).1.adj v w : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (hs w hw)
  exact le_mul_of_one_le_left (vertexDim_pos h w).le h1

/-- A vertex of positive depth is adjacent to a vertex one level lower. -/
theorem exists_adj {n : ℕ} (v : O.GraphVertex) (hv : v.1 = n + 1) :
    ∃ u : O.GraphVertex, u.1 = n ∧ (O.principalGraph h).1.adj u v ≠ 0 := by
  obtain ⟨m, b⟩ := v
  obtain rfl : m = n + 1 := hv
  obtain ⟨a, ha⟩ := (graphVertexSystem h).exists_count_ne_zero b
  rw [← adj_succ h a b] at ha
  exact ⟨⟨n, a⟩, rfl, ha⟩

/-- The weights grow more slowly in every level: a vertex of depth `n + 1` has at most
`δ - n * (2 - δ)` times the weight of any vertex of depth `n` adjacent to it. -/
theorem vertexDim_le {n : ℕ} {v w : O.GraphVertex} (hv : v.1 = n) (hw : w.1 = n + 1)
    (hvw : (O.principalGraph h).1.adj v w ≠ 0) :
    O.vertexDim w ≤ (δ - n * (2 - δ)) * O.vertexDim v := by
  classical
  induction n generalizing v w with
  | zero =>
    refine (Finset.sum_singleton O.vertexDim w).symm.trans_le
      ((sum_vertexDim_le h v {w} fun w' hw' => ?_).trans_eq (by simp))
    rwa [Finset.mem_singleton.1 hw']
  | succ n ih =>
    obtain ⟨u, hu, huv⟩ := exists_adj h v hv
    have hle := ih hu hv huv
    have h2 := sum_vertexDim_le h v {u, w} fun w' hw' => by
      rcases Finset.mem_insert.1 hw' with rfl | hw'
      · rwa [(O.principalGraph h).1.adj_comm]
      · rwa [Finset.mem_singleton.1 hw']
    rw [Finset.sum_pair fun e => by rw [e, hw] at hu; omega] at h2
    have hx := vertexDim_pos h u
    have hy := vertexDim_pos h v
    set x := O.vertexDim u
    set y := O.vertexDim v
    set f : ℝ := δ - n * (2 - δ)
    have hf : 0 < f := by
      by_contra! hf
      exact absurd hle (not_le.2 ((mul_nonpos_of_nonpos_of_nonneg hf hx.le).trans_lt hy))
    have key : (2 - f) * y ≤ x := by
      have e1 : (2 - f) * f ≤ 1 := by nlinarith [sq_nonneg (f - 1)]
      rcases le_or_gt (2 - f) 0 with h0 | h0
      · exact (mul_nonpos_of_nonpos_of_nonneg h0 hy.le).trans hx.le
      · calc (2 - f) * y ≤ (2 - f) * (f * x) := mul_le_mul_of_nonneg_left hle h0.le
          _ = (2 - f) * f * x := by ring
          _ ≤ 1 * x := mul_le_mul_of_nonneg_right e1 hx.le
          _ = x := one_mul x
    have e2 : (δ - (n + 1 : ℕ) * (2 - δ)) * y = δ * y - (2 - f) * y := by
      simp only [f]
      push_cast
      ring
    rw [e2]
    linarith

/-- For a loop value below two, that is for index below four, the depth is finite. -/
theorem hasFiniteDepth_of_lt_two (hδ : δ < 2) : O.HasFiniteDepth := by
  obtain ⟨N, hN⟩ := exists_nat_gt (δ / (2 - δ))
  refine ⟨N, (FiniteDepth.basicIdeal_eq_top_iff h _).2 ⟨fun b => ?_⟩⟩
  obtain ⟨v, hv, hvb⟩ := exists_adj h (n := N) ⟨N + 1, b⟩ rfl
  have h1 := vertexDim_le h hv rfl hvb
  have h2 : δ - N * (2 - δ) < 0 := by
    rw [div_lt_iff₀ (by linarith)] at hN
    linarith
  exact absurd h1 (not_le.2 ((mul_neg_of_neg_of_pos h2 (vertexDim_pos h _)).trans
    (vertexDim_pos h _)))

/-- The loop value of a subfactor planar algebra with finite principal graph is an algebraic
integer. -/
theorem isIntegral_of_finite [Finite O.GraphVertex] : IsIntegral ℤ δ := by
  classical
  have := Fintype.ofFinite O.GraphVertex
  have hpf := isPerronFrobenius_vertexDim (graphVertexSystem h) (graphVertexSystem_rep h)
  refine isIntegral_of_smul_mem_submodule (M := ℝ)
    (Submodule.span ℤ (Set.range O.vertexDim)) (fun h0 => ?_)
    (Submodule.fg_span (Set.finite_range _)) δ fun x hx => ?_
  · have hv := vertexDim_pos h (O.principalGraph h).2
    have h1 : O.vertexDim (O.principalGraph h).2 ∈ Submodule.span ℤ (Set.range O.vertexDim) :=
      Submodule.subset_span (Set.mem_range_self _)
    rw [h0] at h1
    exact hv.ne' ((Submodule.mem_bot ℤ).1 h1)
  · induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, rfl⟩ := hx
      rw [smul_eq_mul, ← hpf.2.2 v]
      refine Submodule.sum_mem _ fun w _ => ?_
      have := Submodule.smul_mem (Submodule.span ℤ (Set.range O.vertexDim))
        ((O.depthGraph.adj v w : ℕ) : ℤ) (Submodule.subset_span ⟨w, rfl⟩)
      simpa using this
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
    | smul n x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ _ hx

end FurtherNotions.LoopValue
