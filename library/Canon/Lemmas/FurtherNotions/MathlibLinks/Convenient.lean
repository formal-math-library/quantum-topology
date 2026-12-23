import Canon.Lemmas.FurtherNotions.MathlibLinks.ScalarlyBounded
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# Locally convex spaces that are convenient

The predicate `IsConvenientOn` is written for a family of linear functionals.  For the continuous
functionals of a locally convex space it says that the Mackey Cauchy sequences converge in the
topology of the space.

## Main results

* `FurtherNotions.MathlibLinks.isConvenientOn_strongDual_iff`
-/

open Filter Set Topology

namespace FurtherNotions.MathlibLinks

/-- **A locally convex space is convenient** if and only if its Mackey Cauchy sequences converge. -/
theorem isConvenientOn_strongDual_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]
    [T2Space V] : IsConvenientOn (fun (f : StrongDual ℝ V) (x : V) => f x) univ ↔
      ∀ (x : ℕ → V) (t : ℕ → ℕ → ℝ) (B : Set V), Bornology.IsVonNBounded ℝ B →
        Tendsto (fun p : ℕ × ℕ => t p.1 p.2) atTop (𝓝 0) →
          (∀ j k, ∃ b ∈ B, x j - x k = t j k • b) → ∃ a, Tendsto x atTop (𝓝 a) := by
  constructor
  · intro h x t B hB ht hx
    obtain ⟨a, -, ha⟩ := h.exists_tendsto x t B (fun _ => mem_univ _) (subset_univ _)
      ((isScalarlyBounded_strongDual_iff B).2 hB) ht hx
    refine ⟨a, tendsto_sub_nhds_zero_iff.1 fun U hU => ?_⟩
    obtain ⟨U', hU', hc, hU'U⟩ := exists_mem_nhds_isClosed_subset hU
    obtain ⟨C, ⟨hC, hconv⟩, hCU⟩ := (LocallyConvexSpace.convex_basis_zero ℝ V).mem_iff.1 hU'
    have hK := mem_of_superset hC subset_closure
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (ht.eventually ((hB hK).eventually_nhds_zero (mem_of_mem_nhds hK)))
    refine eventually_atTop.2 ⟨N.1, fun j hj => hU'U (hc.closure_subset_iff.2 hCU ?_)⟩
    by_contra hja
    obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point hconv.closure isClosed_closure hja
    refine hu.not_ge (le_of_tendsto (x := atTop) (f := fun k => f (x j - x k)) ?_ ?_)
    · simpa using (ha f).const_sub (f (x j))
    · refine eventually_atTop.2 ⟨N.2, fun k hk => (hf _ ?_).le⟩
      obtain ⟨b, hb, h⟩ := hx j k
      exact h ▸ hN (j, k) ⟨hj, hk⟩ hb
  · intro h
    refine ⟨trivial, fun _ _ _ _ => trivial, fun _ _ _ => trivial, fun f x _ y _ => map_add f x y,
      fun f c x _ => map_smul f c x, fun x _ hx => ?_, fun x t B _ _ hB ht hx => ?_⟩
    · by_contra h0
      obtain ⟨f, hf⟩ := SeparatingDual.exists_ne_zero (R := ℝ) h0
      exact hf (hx f)
    · obtain ⟨a, ha⟩ := h x t B ((isScalarlyBounded_strongDual_iff B).1 hB) ht hx
      exact ⟨a, trivial, fun f => (f.continuous.tendsto a).comp ha⟩

end FurtherNotions.MathlibLinks
