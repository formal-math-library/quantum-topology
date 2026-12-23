/-
The joining orbits of a flow with boxes are kept by late changes.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.ShortActions

/-!
# Finitely many feet that keep the boxes joined

The boxes of a flow are joined by finitely many orbits from sources to sinks.  A flow that is
unchanged along these joins the boxes too.

## Main results

* `RimField.FlowBoxes.IsJoinedIn.exists_feet`
-/

noncomputable section

open Filter Topology
open Canon (ClosedOrientedManifold LinearZeroFlow)

namespace FurtherProofs.TautFoliation.RimField.FlowBoxes

variable {M : ClosedOrientedManifold 3} {N : ℕ} {B : FlowBoxes M.carrier N} {h : B.Settles}
  {h' : B.reverse.Settles} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*}
  [TopologicalSpace X] [ChartedSpace E X] {C : X × ℝ → M.carrier}

/-- **Finitely many feet keep the boxes joined.** -/
theorem IsJoinedIn.exists_feet {P : Set M.carrier} (hj : B.IsJoinedIn (toLinearZeroFlow h h') P)
    (hC : IsFlowCollar E (toLinearZeroFlow h h') C) : ∃ F : Set X, F.Finite ∧
      (∀ z ∈ F, z ∉ lowerFeet (toLinearZeroFlow h h') C) ∧
      ∀ (H' : LinearZeroFlow M) (C' : X × ℝ → M.carrier), IsFlowCollar E H' C' →
        (∀ z ∈ F, ∀ t, C' (z, t) = C (z, t)) → B.IsJoinedIn H' P := by
  let r (H : LinearZeroFlow M) (i j : Fin N) : Prop := ∃ x ∈ P,
    Tendsto (fun t => H.flow t x) atBot (𝓝 (B.point i (0, 1))) ∧
      Tendsto (fun t => H.flow t x) atTop (𝓝 (B.point j (0, -1)))
  have key (i j : Fin N) : r (toLinearZeroFlow h h') i j →
      ∃ z ∉ lowerFeet (toLinearZeroFlow h h') C, ∀ (H' : LinearZeroFlow M) (C' : X × ℝ → M.carrier),
        IsFlowCollar E H' C' → (∀ t, C' (z, t) = C (z, t)) → r H' i j := fun ⟨x, hx, h1, h2⟩ => by
    have h0 : B.point i (0, 1) ∈ (toLinearZeroFlow h h').zeros 0 :=
      (B.finite_zerosOf 0).mem_toFinset.2 ⟨i, rfl⟩
    obtain ⟨⟨z, s⟩, rfl⟩ := hC.mem_range_of_tendsto h0 zero_le_one
      ((B.finite_zerosOf 3).mem_toFinset.2 ⟨j, rfl⟩) (by norm_num) h1 h2
    rw [hC.tendsto_atBot_iff] at h1
    rw [hC.tendsto_atTop_iff] at h2
    refine ⟨z, fun ⟨q, hq, hz⟩ => ?_, fun H' C' hC' hz => ⟨_, hx, ?_⟩⟩
    · exact zero_ne_one (LinearZeroFlow.eq_of_mem_zeros h0 (tendsto_nhds_unique hz h1 ▸ hq))
    · rw [← hz, hC'.tendsto_atBot_iff, hC'.tendsto_atTop_iff]
      exact ⟨h1.congr fun t => (hz t).symm, h2.congr fun t => (hz t).symm⟩
  choose z hz hz' using fun p : {p : Fin N × Fin N // r (toLinearZeroFlow h h') p.1 p.2} =>
    key p.1.1 p.1.2 p.2
  exact ⟨Set.range z, Set.finite_range z, Set.forall_mem_range.2 hz, fun H' C' hC' hF i j =>
    (hj i j).mono fun i j hij => hz' ⟨(i, j), hij⟩ H' C' hC' (hF _ ⟨_, rfl⟩)⟩

end FurtherProofs.TautFoliation.RimField.FlowBoxes

end
