/-
Every loose graph braid can be made exact.
-/
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Proofs.Exact.Straighten
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Proofs.Kink.Step

/-!
# Exact drawings from loose ones

Kinks change the twist of one arc, or the framing defect of one component, by one.  So after
finitely many kinks nothing is twisted and the drawing can be straightened.

## Main results

* `FieldTheoryResults.SurgeryHQFT.GraphBraid.exists_isExact`: the exact drawing.
-/

open CategoryTheory TensorCat DefectTQFT HQFT

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT.GraphBraid

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}

/-- A nonzero integer gets nearer to zero by a step of one. -/
private theorem exists_step_natAbs_lt {i : ℤ} (hi : i ≠ 0) : ∃ s : ℤˣ, (i + s).natAbs < i.natAbs := by
  rcases lt_or_gt_of_ne hi with h | h
  · exact ⟨1, by rw [Units.val_one]; omega⟩
  · exact ⟨-1, by rw [Units.val_neg, Units.val_one]; omega⟩

/-- **Exact drawings.**  A loose graph braid can be changed into an exact one. -/
theorem exists_isExact (Q : GraphBraid P) (hQ : Q.IsLoose) : ∃ Q' : GraphBraid P, Q'.IsExact := by
  classical
  suffices key : ∀ (N : ℕ) (Q : GraphBraid P) (m : P.graph.Arc → ℤ), Q.IsLoose →
      (∀ a, Q.HasTwist a (m a)) →
      ∑ a, (m a).natAbs + ∑ c, (Q.framingDefect c).natAbs = N →
        ∃ Q' : GraphBraid P, Q'.IsExact by
    choose m hm using Q.exists_hasTwist hQ
    exact key _ Q m hQ hm rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro Q m hQ hm hN
  by_cases ha : ∀ a, m a = 0
  · by_cases hc : ∀ c, Q.framingDefect c = 0
    · exact Q.exists_isExact_of_twist_eq_zero hQ (fun a => ha a ▸ hm a) hc
    · push Not at hc
      obtain ⟨c₀, hc₀⟩ := hc
      obtain ⟨s, hs⟩ := exists_step_natAbs_lt hc₀
      obtain ⟨Q', hQ', hm', h, hd⟩ := Q.exists_kinkStep_link hQ hm c₀ s
      refine ih _ ?_ Q' m hQ' hm' rfl
      rw [← hN, Nat.add_lt_add_iff_left,
        ← (finCongr h).symm.sum_comp fun c => (Q'.framingDefect c).natAbs]
      refine Finset.sum_lt_sum (fun c _ => ?_) ⟨c₀, Finset.mem_univ _, ?_⟩
      · rw [hd]
        by_cases hcc : c = c₀
        · subst hcc; simpa using hs.le
        · simp [hcc]
      · rw [hd]
        simpa using hs
  · push Not at ha
    obtain ⟨a₀, ha₀⟩ := ha
    obtain ⟨s, hs⟩ := exists_step_natAbs_lt ha₀
    obtain ⟨Q', hQ', hm', h, hd⟩ := Q.exists_kinkStep_arc hQ hm a₀ s
    refine ih _ ?_ Q' _ hQ' hm' rfl
    rw [← hN, ← (finCongr h).symm.sum_comp fun c => (Q'.framingDefect c).natAbs]
    refine Nat.add_lt_add_of_lt_of_le (Finset.sum_lt_sum (fun a _ => ?_) ⟨a₀, Finset.mem_univ _, ?_⟩)
      (le_of_eq (Finset.sum_congr rfl fun c _ => by simp [hd]))
    · by_cases hcc : a = a₀
      · subst hcc; simpa using hs.le
      · simp [hcc]
    · simpa using hs

end FieldTheoryResults.SurgeryHQFT.GraphBraid

end
