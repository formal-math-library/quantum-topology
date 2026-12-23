/-
The last change of a flow with boxes.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.Kept
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.ShortActions
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.ShortChanged
import Canon.Lemmas.FurtherProofs.TautFoliation.TwoFlows.Proofs.LateChange

/-!
# The last change of a flow with boxes

The discs of the saddles of a flow with boxes are made transverse by a small change between the
graphs.  It keeps the lines over the middle discs, and over any closed set off the crossings that
are not transverse.  The one-form and the weight of the flow serve for the changed flow too, and the
short orbits still have the least integral.

## Main results

* `RimField.FlowBoxes.HasShortActions.exists_isLateChange`
-/

noncomputable section

open Set Filter Metric Topology
open Canon (LinearZeroFlow ClosedOrientedManifold)
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation.RimField.FlowBoxes

variable {M : ClosedOrientedManifold 3} {N : ℕ} {B : FlowBoxes M.carrier N} {X : Type}
  [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  [T2Space X] [CompactSpace X] [Nonempty X] {C : X × ℝ → M.carrier}
  {l : (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {g : M.carrier → ℝ}

/-- **The last change of a flow with boxes.** -/
theorem HasShortActions.exists_isLateChange {o : Manifold.Orientation (𝓡 3) M.carrier}
    {h : B.Settles} {h' : B.reverse.Settles} {b : Bool} (ha : HasShortActions o h h' b l g)
    (hl : B.HasLines) (hl' : B.reverse.HasLines)
    (ho : ∀ i, ∀ x ∈ (B.chart i).source, (Manifold.Orientation.ofOther M.orientation).PreservesAt
      (Manifold.Orientation.euclidean 3) (B.chart i) x)
    (hC : IsFlowCollar (EuclideanSpace ℝ (Fin 2)) (toLinearZeroFlow h h') C)
    {σ u : M.carrier → M.carrier} (hu : IsOrbitSystem (toLinearZeroFlow h h') σ u)
    (hub : ∀ w : RimSaddle B.turning,
      u (B.point w.1 (w.2, 0)) = B.point w.1 (shortOrbit (B.isTurning w.1) b w.2 0, 0))
    {K : Set X} (hK : IsClosed K) (hKd : Disjoint K (unboxedFeet (toLinearZeroFlow h h') C)) :
    ∃ (H' : LinearZeroFlow M) (C' : X × ℝ → M.carrier),
      IsLateChange (toLinearZeroFlow h h') C H' C'
        (K ∪ ⋃ i, closure (B.middleFeet C i (ball 0 1))) ∧ IsWeight H' l g ∧
      ∀ τ y, IsOrbitSystem H' τ y → (∀ q ∈ H'.zeros 1, ∃ t, H'.flow t (y q) = u q) ∨
        (∑ q ∈ H'.zeros 1, orbitIntegral H' l (u q)) <
          ∑ q ∈ H'.zeros 1, orbitIntegral H' l (y q) := by
  have hH := hasBranchesToExtrema h h' hl hl'
  have hg := ha.isWeight
  obtain ⟨δ, hδ, hgap⟩ := ha.exists_gap σ u hu hub
  obtain ⟨K₁, hK₁, hK₁d, U, hU, ρ, hρ, key⟩ := exists_forall_changed h h' hl hl' ho hC hH
    hg.isSmoothForm (fun q hq => hq.elim (hg.eq_zero_one q) (hg.eq_zero_two q)) hu hub hδ hgap
  obtain ⟨O, hO, hQO, hkept⟩ := hg.exists_changed hC hH (Q := unboxedFeet (toLinearZeroFlow h h') C)
    fun z ⟨q, hq, q', hq', h1, h2, _⟩ t => ha.extDeriv_eq_zero q hq q' hq' _
      (hC.tendsto_atBot_iff.2 h1) (hC.tendsto_atTop_iff.2 h2)
  set P := K ∪ ⋃ i, closure (B.middleFeet C i (ball 0 1))
  have hP : IsClosed P := hK.union (isClosed_iUnion_of_finite fun i => isClosed_closure)
  have hPd : Disjoint P (unboxedFeet (toLinearZeroFlow h h') C) := disjoint_union_left.2
    ⟨hKd, disjoint_iUnion_left.2 fun i => disjoint_unboxedFeet h h' hl hl' ho hC i⟩
  obtain ⟨S, hS, hPS, hSO, hbox⟩ := exists_isClosed_of_disjoint (hC.isClosed_unboxedFeet hH)
    (hP.union hK₁) (disjoint_union_left.2 ⟨hPd, hK₁d⟩) hO hQO
  obtain ⟨H', Φ, hz, hH', hbox', hC', h0, h1, hΦU, hΦS, hΦb, hf, hint⟩ :=
    hC.exists_change hH hS hbox hU hg.isSmoothForm hρ
  refine ⟨H', fun p => C (Φ p.2 p.1, p.2), ⟨hz, hH', hbox', hC',
    fun z t ht => by simp only [h0 t ht], ?_, C '' (closure Sᶜ ×ˢ Icc 0 1),
    (isClosed_closure.isCompact.prod isCompact_Icc).image hC.continuous, image_subset_range _ _,
    fun x hx => hf fun h => hx (image_mono (prod_mono_left subset_closure) h)⟩,
    hkept S H' Φ hSO hz hC' h0 h1 hΦS (fun t => (hΦb t).1) hf,
    key H' Φ hz hC' h0 h1 hΦU (fun t z hz => hΦS t z (interior_subset (hPS (.inr hz)))) hint⟩
  filter_upwards [isOpen_interior.mem_nhdsSet.2 fun z hz => hPS (.inl hz)] with z hz t
  simp only [hΦS t z (interior_subset hz)]

end FurtherProofs.TautFoliation.RimField.FlowBoxes

end
