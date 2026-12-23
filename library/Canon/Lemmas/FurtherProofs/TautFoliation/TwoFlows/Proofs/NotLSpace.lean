/-
Two flows with the same boxes and opposite areas are not on an L-space.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.Ends
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.Joined
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.JoinedFeet
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.Opposite
import Canon.Lemmas.FurtherProofs.TautFoliation.Comparison.Proofs.RimDiagrams
import Canon.Lemmas.FurtherProofs.TautFoliation.TwoFlows.Proofs.Diagrams
import Canon.Lemmas.FurtherProofs.TautFoliation.TwoFlows.Proofs.LastChange

/-!
# Two flows with the same boxes and opposite areas

Two flows with the same boxes have diagrams that are isotopic off common marks.  If the short orbits
of the first flow in one direction have the least integrals of a form with non-negative areas, their
generator is a term of no boundary.  If those of the second flow in the other direction have the
least integrals of a form with non-positive areas, their generator is a cycle.  The marks see which
generators these are, so the manifold is no L-space.

## Main results

* `FurtherProofs.TautFoliation.RimField.TwoFlows.not_isLSpace`
-/

noncomputable section

open Set Filter Function Topology Manifold Metric
open Canon (LinearZeroFlow)
open HeegaardFloer FloerAnalysis
open GaugeAnalysis.ContactExistence (IsNonnegAt IsPositiveAt)
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation.RimField.TwoFlows

variable {M : Canon.ClosedOrientedManifold 3} {N : ℕ}
  {l l' : (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {g g' : M.carrier → ℝ}

/-- **Two flows with the same boxes and opposite areas** are not on an L-space, if the second short
orbits of the first flow and the first short orbits of the second flow have the least integrals. -/
theorem not_isLSpace [ConnectedSpace M.carrier] (T : TwoFlows M N) (hN : 2 ≤ N)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (ho : ∀ i, ∀ x ∈ (T.boxes.chart i).source,
      (Manifold.Orientation.ofOther M.orientation).PreservesAt
        (Manifold.Orientation.euclidean 3) (T.boxes.chart i) x)
    (h : FlowBoxes.HasShortActions (Manifold.Orientation.ofOther M.orientation) T.settles
      T.settles_reverse true l g)
    (h' : FlowBoxes.HasShortActions (-Manifold.Orientation.ofOther M.orientation)
      T.settles_partner T.settles_partner_reverse false l' g') : ¬ IsLSpace M.carrier := by
  have hl := T.hasLines.hasLines
  have hl' := T.hasLines_reverse.hasLines
  have hp := T.hasLinesIn_partner.hasLines
  have hp' := T.hasLinesIn_partner_reverse.hasLines
  have : LocallyPathConnectedSpace M.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M.carrier
  have hnull := Diag.isNull_of_isRationalHomologySphere hM
  -- one surface for both flows
  obtain ⟨X, _, _, _, _, _, _, C₀, hC₀⟩ := exists_isFlowCollar T.hasBranchesToExtrema_first
  obtain ⟨C₁, C₂, hC₁, hC₂, h0⟩ := hC₀.exists_shared T.hasBranchesToExtrema_first T.zeros_eq
    T.isOpen_common T.lowGraph_subset T.highGraph_subset T.eqOn_field
  have h00 : ∀ z, C₁ (z, 0) = C₂ (z, 0) := fun z => h0 z 0 le_rfl
  -- lines that are kept
  obtain ⟨F, hF, hFc, hFl⟩ := T.exists_lineFeet hC₁
  obtain ⟨F₁, hF₁, hF₁l, hj₁⟩ := h.isJoinedIn.exists_feet hC₁
  obtain ⟨F₂, hF₂, hF₂l, hj₂⟩ := h'.isJoinedIn.exists_feet hC₂
  have hFC : ∀ z ∈ F, ∀ t, C₂ (z, t) = C₁ (z, t) := fun z hz =>
    hC₁.eq_of_forall_mem hC₂ T.eqOn_field (h00 z).symm (hFc z hz).1
  have hd₁ : Disjoint (F ∪ F₁) (unboxedFeet T.first C₁) := disjoint_left.2
    fun z hz ⟨q, hq, _, _, h1, _⟩ => hz.elim (fun hz => (hFc z hz).2 ⟨q, hq, h1⟩)
      fun hz => hF₁l z hz ⟨q, hq, h1⟩
  have hd₂ : Disjoint (F ∪ F₂) (unboxedFeet T.second C₂) := disjoint_left.2
    fun z hz ⟨q, hq, _, _, h1, _⟩ => hz.elim (fun hz => (hFc z hz).2 ⟨q, hq, by
      simpa only [comingFrom, mem_ofPred_eq, hFC z hz] using h1⟩) fun hz => hF₂l z hz ⟨q, hq, h1⟩
  -- the last changes
  obtain ⟨σ₁, u₁, hu₁, hub₁⟩ := FlowBoxes.exists_isOrbitSystem T.settles T.settles_reverse true
  obtain ⟨σ₂, u₂, hu₂, hub₂⟩ :=
    FlowBoxes.exists_isOrbitSystem T.settles_partner T.settles_partner_reverse false
  obtain ⟨H₁, C₁', hc₁, hg₁, hleast₁⟩ :=
    h.exists_isLateChange hl hl' ho hC₁ hu₁ hub₁ (hF.union hF₁).isClosed hd₁
  obtain ⟨H₂, C₂', hc₂, hg₂, hleast₂⟩ :=
    h'.exists_isLateChange hp hp' ho hC₂ hu₂ hub₂ (hF.union hF₂).isClosed hd₂
  -- the diagrams
  obtain ⟨D, D', R, R', Φ, Φ', e, τ, τ', W, hD, hD', hB, hB', hw, hw', hR, hR', hW, hcommon,
      hmiddle, hPW, hiso⟩ := T.exists_diagrams hC₁ hC₂ hc₁ hc₂ h0
    (fun i z hz => .inr (mem_iUnion.2 ⟨i, hz⟩))
    (fun i z hz => .inr (mem_iUnion.2 ⟨i, (middleFeet_eq hC₁ hC₂ h00 i).symm ▸ hz⟩))
  -- the marks
  obtain ⟨z, hz, hv, hh, hh'⟩ := T.exists_marks hnull ho hD hB hB' hw hw' e.toHomeomorph hW hcommon
    hmiddle (fun i j hij => by
      obtain ⟨y, hy, h1, h2⟩ := hFl i j hij
      have h3 := (eventually_nhdsSet_iff_forall.1 hc₂.eventually_eq y (.inl (.inl hy))).self_of_nhds
      have h4 : ∀ t, R.collar (Φ.symm y, t) = C₁ (y, t) := fun t => by
        rw [hR, Φ.apply_symm_apply, h3, hFC y hy]
      refine ⟨Φ.symm y, hPW _ ?_ ?_, ?_, ?_⟩
      · rw [Φ.apply_symm_apply]
        exact ⟨.inl (.inl hy), .inl (.inl hy)⟩
      · rw [Φ.apply_symm_apply]
        exact (hFc y hy).1
      · simpa only [comingFrom, mem_ofPred_eq, h4] using h1
      · simpa only [goingTo, mem_ofPred_eq, h4] using h2) (m := 4 * D.d + 1) (by omega)
  -- the areas
  obtain ⟨hadm', η', F', G', hη', hpos', hF', hG', hFG'⟩ := hB'.exists_area
    hc₁.hasBranchesToExtrema hg₁ h.isNonnegAt (hj₁ H₁ C₁' hc₁.isFlowCollar fun y hy =>
      (eventually_nhdsSet_iff_forall.1 hc₁.eventually_eq y (.inl (.inr hy))).self_of_nhds)
    τ' hw' hD' hnull
  have hwedge : wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) (differential (𝓡 3) g')
      (extDeriv (𝓡 3) ((-1 : ℝ) • l')) = (-1 : ℝ) • wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ)
        (differential (𝓡 3) g') (extDeriv (𝓡 3) l') := by
    rw [Manifold.extDeriv_smul, wedgeOne_smul_right]
  obtain ⟨hadm, η, F'', G'', hη, hpos, hF, hG, hFG⟩ := hB.exists_area hc₂.hasBranchesToExtrema
    (hg₂.const_smul (-1)) (fun x hx => by
      rw [hwedge, isNonnegAt_neg_one_smul_iff]
      exact h'.isNonnegAt x hx) (by
      simp only [hwedge, isPositiveAt_neg_one_smul_iff]
      exact hj₂ H₂ C₂' hc₂.isFlowCollar fun y hy =>
        (eventually_nhdsSet_iff_forall.1 hc₂.eventually_eq y (.inl (.inr hy))).self_of_nhds)
    τ hw hD hnull
  refine not_isLSpace_of_rims (z := z) (z' := z.map e.toHomeomorph.toEquiv.toEmbedding)
    (M := (4 * D.d + 1 : ℕ)) hM hD' hadm hadm' (Fin.equiv_iff_eq.1 ⟨τ'⟩ ▸ hN)
    (hB.toRims τ hw hp hp' ho) (hB'.toRims τ' hw' hl hl' ho) (fun p hp => (hz p hp).2) ?_ hv ?_
    (by push_cast; omega) hh hh'
    (fun A J hJ => hB.hatDifferential_single_state_empty hD hnull A hJ τ hw hp hp' ho hu₂ hleast₂
      hη hpos hF hG hub₂ fun p hp q hq z hz hz' => ?_)
    fun A J hJ z => hB'.hatDifferential_apply_state_univ hD' hnull A hJ τ' hw' hl hl' ho hu₁ hleast₁
      hη' hpos' hF' hG' hub₁ hFG' z
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hp
    have h1 : ∀ t, R'.collar (e x, t) = R.collar (x, t) := hcommon x (hz x hx).1
    have h2 := hB'.zeros_eq.trans (T.zeros_eq.symm.trans hB.zeros_eq.symm)
    refine fun h3 => (hz x hx).2 (h3.imp (fun h => R.iUnion_range_lower.superset ?_) fun h =>
      R.iUnion_range_upper.superset ?_)
    · have h4 : e x ∈ lowerFeet H₁ R'.collar := R'.iUnion_range_lower.subset h
      simpa only [lowerFeet, comingFrom, mem_ofPred_eq, h1, h2] using h4
    · have h4 : e x ∈ upperFeet H₁ R'.collar := R'.iUnion_range_upper.subset h
      simpa only [upperFeet, goingTo, mem_ofPred_eq, h1, h2] using h4
  · rw [Finset.coe_map]
    exact hiso z z.finite_toSet hz
  · have h1 := hFG p hp q hq z hz hz'
    have h2 : orbitIntegral H₂ ((-1 : ℝ) • l') (R.collar (z, 0)) =
        -1 * orbitIntegral H₂ l' (R.collar (z, 0)) := MeasureTheory.integral_const_mul _ _
    linarith

end FurtherProofs.TautFoliation.RimField.TwoFlows

end
