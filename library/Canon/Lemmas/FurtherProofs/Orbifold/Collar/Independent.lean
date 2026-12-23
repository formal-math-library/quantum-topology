/-
Three continuous families of vectors which are independent somewhere.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Independent vectors in continuous families

Three vectors depend continuously on a parameter.  If near each parameter the third is sometimes no
combination of the other two, and the second no multiple of the first, then on some open set all
relations between the three are those that a vanishing first vector gives.

## Main result

* `FurtherProofs.Orbifold.exists_isOpen_forall_eq_zero`
-/

open Set Filter Submodule
open scoped Topology

namespace FurtherProofs.Orbifold

variable {Ω E : Type*} [TopologicalSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] {f g h : Ω → E}

/-- The parameters at which finitely many vectors are independent. -/
private theorem isOpen_linearIndependent {n : ℕ} {v : Ω → Fin n → E} (hv : Continuous v) :
    IsOpen {t | LinearIndependent ℝ (v t)} :=
  isOpen_setOfPred_linearIndependent.preimage hv

/-- **Independent vectors.**  On some open set the only relations between the three vectors are
those in which the first is zero. -/
theorem exists_isOpen_forall_eq_zero (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    {W : Set Ω} (hW : IsOpen W) (hne : W.Nonempty)
    (h1 : ∀ t ∈ W, ∃ᶠ s in 𝓝 t, g s ∉ span ℝ {f s})
    (h2 : ∀ t ∈ W, ∃ᶠ s in 𝓝 t, h s ∉ span ℝ {f s, g s}) :
    ∃ V ⊆ W, IsOpen V ∧ V.Nonempty ∧ ∀ t ∈ V, ∀ p q r : ℝ, p • f t + q • g t + r • h t = 0 →
      p • f t = 0 ∧ q = 0 ∧ r = 0 := by
  by_cases h3 : ∃ t ∈ W, LinearIndependent ℝ ![f t, g t]
  · obtain ⟨t, ht, h3⟩ := h3
    obtain ⟨s, h4, hs, h5⟩ := ((h2 t ht).and_eventually ((hW.eventually_mem ht).and
      ((isOpen_linearIndependent (v := fun t => ![f t, g t]) (by fun_prop)).eventually_mem
        h3))).exists
    refine ⟨W ∩ {t | LinearIndependent ℝ ![h t, f t, g t]}, inter_subset_left,
      hW.inter (isOpen_linearIndependent (by fun_prop)), ⟨s, hs, linearIndependent_finCons.2
        ⟨h5, by simpa [pair_comm (g s)] using h4⟩⟩, fun t ht p q r h6 => ?_⟩
    have h7 := Fintype.linearIndependent_iff.1 ht.2 ![r, p, q] (by
      rw [← h6]
      simp [Fin.sum_univ_three]
      abel)
    exact ⟨by simp [show p = 0 from h7 1], h7 2, h7 0⟩
  push Not at h3
  have hf0 (t : Ω) (ht : t ∈ W) : f t = 0 := by
    by_contra h4
    obtain ⟨s, h5, hs, h6⟩ := ((h1 t ht).and_eventually ((hW.eventually_mem ht).and
      (hf.continuousAt.eventually_ne h4))).exists
    exact h3 s hs ((LinearIndependent.pair_iff' h6).2 fun c hc => h5 (mem_span_singleton.2 ⟨c, hc⟩))
  obtain ⟨t, ht⟩ := hne
  obtain ⟨s, h4, hs⟩ := ((h1 t ht).and_eventually (hW.eventually_mem ht)).exists
  replace h4 : g s ≠ 0 := fun h5 => h4 (h5 ▸ zero_mem _)
  obtain ⟨u, h5, hu, h6⟩ := ((h2 s hs).and_eventually ((hW.eventually_mem hs).and
    (hg.continuousAt.eventually_ne h4))).exists
  refine ⟨W ∩ {t | LinearIndependent ℝ ![g t, h t]}, inter_subset_left,
    hW.inter (isOpen_linearIndependent (by fun_prop)), ⟨u, hu, (LinearIndependent.pair_iff' h6).2
      fun c hc => h5 (mem_span_pair.2 ⟨0, c, by rw [zero_smul, zero_add, hc]⟩)⟩,
        fun t ht p q r h7 => ?_⟩
  rw [hf0 t ht.1, smul_zero, zero_add] at h7
  exact ⟨by rw [hf0 t ht.1, smul_zero], LinearIndependent.pair_iff.1 ht.2 _ _ h7⟩

end FurtherProofs.Orbifold
