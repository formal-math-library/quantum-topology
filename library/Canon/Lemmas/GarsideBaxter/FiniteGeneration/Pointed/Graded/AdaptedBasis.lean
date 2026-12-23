/-
A basis adapted to a finite decreasing filtration.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Graded.Lead
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Nat.Find

/-!
# A basis adapted to a finite decreasing filtration

A basis chosen from the deepest step upwards, each vector weighted by its depth, spans every step.

## Main statements

* `GarsideBaxter.FiniteGeneration.Pointed.exists_weightedBasis_above_eq`: a finite decreasing
  filtration from the whole space to zero is given by a weighted basis.
-/

noncomputable section

open Module

namespace GarsideBaxter.FiniteGeneration.Pointed

variable {k M : Type*} [Field k] [AddCommGroup M] [Module k M]

/-- A finite decreasing filtration has a weighted basis. -/
theorem exists_weightedBasis_above_eq (F : ℕ → Submodule k M) (hF : Antitone F) (h0 : F 0 = ⊤)
    {N : ℕ} (hN : F N = ⊥) :
    ∃ (s : Set M) (B : WeightedBasis k M s), ∀ n, B.above n = F n := by
  classical
  suffices ∀ j ≤ N, ∃ s : Set M, LinearIndepOn k id s ∧ s ⊆ F (N - j) ∧
      ∀ m, N - j ≤ m → F m ≤ Submodule.span k (s ∩ F m) by
    obtain ⟨s, hli, -, hspan⟩ := this N le_rfl
    have htop : ⊤ ≤ Submodule.span k s := by
      refine le_trans (le_of_eq h0.symm) ((hspan 0 (by omega)).trans ?_)
      exact Submodule.span_mono Set.inter_subset_left
    refine ⟨s, ⟨Basis.mk hli.linearIndependent (by simpa using htop),
      fun v => Nat.findGreatest (fun n => (v : M) ∈ F n) N⟩, fun n => ?_⟩
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨v, hv, rfl⟩
      rw [Basis.mk_apply]
      exact hF hv (Nat.findGreatest_spec (P := fun n => (v : M) ∈ F n) (Nat.zero_le N)
        (h0 ▸ Submodule.mem_top))
    · refine (hspan n (by omega)).trans (Submodule.span_le.2 ?_)
      rintro v ⟨hv, hvn⟩
      rcases le_or_gt N n with hn | hn
      · have : v = 0 := by simpa [hN] using hF hn hvn
        exact this ▸ Submodule.zero_mem _
      · refine Submodule.subset_span ⟨⟨v, hv⟩, Nat.le_findGreatest hn.le hvn, ?_⟩
        simp
  intro j
  induction j with
  | zero =>
    refine fun _ => ⟨∅, linearIndepOn_empty k id, Set.empty_subset _, fun m hm => ?_⟩
    have : F m = ⊥ := eq_bot_iff.2 (hN ▸ hF (by omega))
    simp [this]
  | succ j ih =>
    intro hj
    obtain ⟨s, hli, hsub, hspan⟩ := ih (by omega)
    have hsub' : s ⊆ F (N - (j + 1)) := hsub.trans (hF (by omega))
    refine ⟨hli.extend hsub', hli.linearIndepOn_extend hsub', hli.extend_subset hsub',
      fun m hm => ?_⟩
    rcases eq_or_lt_of_le hm with rfl | hlt
    · rw [Set.inter_eq_left.2 (hli.extend_subset hsub'), hli.span_extend_eq_span]
      exact Submodule.subset_span
    · exact (hspan m (by omega)).trans
        (Submodule.span_mono (Set.inter_subset_inter_left _ (hli.subset_extend hsub')))

end GarsideBaxter.FiniteGeneration.Pointed
