/-
Induction on paths: cutting a path into small pieces.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Path

/-!
# Induction on paths

## Main results

* `Path.induction_of_small`: a property of paths that passes to composites and holds for small paths
  holds for all paths.
-/

open Set Filter Topology
open scoped unitInterval

/-- **Induction on paths.**  A property of paths holds for all of them if it passes to composites
and every point has a neighbourhood such that it holds for the paths there. -/
theorem Path.induction_of_small {X : Type*} [TopologicalSpace X]
    {P : ∀ {x y : X}, Path x y → Prop}
    (trans : ∀ {x y z : X} (p : Path x y) (q : Path y z), P p → P q → P (p.trans q))
    (small : ∀ x : X, ∃ N ∈ 𝓝 x, ∀ {y z : X} (p : Path y z), range p ⊆ N → P p)
    {x y : X} (p : Path x y) : P p := by
  choose N hN hP using small
  have key : ∀ n : ℕ, ∀ {x y : X} (p : Path x y),
      (∀ t : I, ∃ z, ∀ s : I, |(s : ℝ) - t| ≤ (1 / 2) ^ n → p s ∈ N z) → P p := by
    intro n
    induction n with
    | zero =>
      intro x y p h
      obtain ⟨z, hz⟩ := h 0
      refine hP z p (range_subset_iff.2 fun s => hz s ?_)
      rw [Icc.coe_zero, sub_zero, pow_zero, abs_of_nonneg s.2.1]
      exact s.2.2
    | succ n ih =>
      intro x y p h
      let m : I := ⟨1 / 2, by norm_num, by norm_num⟩
      let f : I → I := fun t => ⟨t / 2, by linarith [t.2.1], by linarith [t.2.2]⟩
      let g : I → I := fun t => ⟨(t + 1) / 2, by linarith [t.2.1], by linarith [t.2.2]⟩
      let p₁ : Path x (p m) := ⟨⟨fun t => p (f t), by fun_prop⟩,
        (congrArg p (Subtype.ext (by simp [f]))).trans p.source,
        congrArg p (Subtype.ext (by simp [f, m]))⟩
      let p₂ : Path (p m) y := ⟨⟨fun t => p (g t), by fun_prop⟩,
        congrArg p (Subtype.ext (by simp [g, m])),
        (congrArg p (Subtype.ext (by norm_num [g]))).trans p.target⟩
      have e : p = p₁.trans p₂ := by
        ext t
        rw [Path.trans_apply]
        split_ifs with ht
        · exact congrArg p (Subtype.ext (by simp [f]))
        · exact congrArg p (Subtype.ext (by simp [g]))
      have hd : ∀ s t c : ℝ, |s - t| ≤ (1 / 2) ^ n →
          |(s + c) / 2 - (t + c) / 2| ≤ (1 / 2) ^ (n + 1) := fun s t c hst => by
        rw [← sub_div, add_sub_add_right_eq_sub, abs_div, abs_two, pow_succ]
        linarith
      rw [e]
      refine trans _ _ (ih _ fun t => (h (f t)).imp fun z hz s hs => hz _ ?_)
        (ih _ fun t => (h (g t)).imp fun z hz s hs => hz _ (hd s t 1 hs))
      simpa using hd s t 0 hs
  obtain ⟨δ, hδ, hL⟩ := lebesgue_number_lemma_of_metric (isCompact_univ (X := I))
    (c := fun z => p ⁻¹' interior (N z)) (fun z => isOpen_interior.preimage p.continuous)
    fun t _ => mem_iUnion.2 ⟨p t, mem_interior_iff_mem_nhds.2 (hN (p t))⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  exact key n p fun t => (hL t (mem_univ t)).imp fun z hz s hs =>
    interior_subset (hz (hs.trans_lt hn))
