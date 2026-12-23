/-
Diagrams of flows whose boxes are joined by orbits of positive area are admissible.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.Admissible
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.ShortActions
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.OuterPieces
import Canon.Lemmas.FurtherProofs.TautFoliation.TwoFlows.Proofs.Marks

/-!
# The area form of a diagram that reads the boxes of a changed flow

Let a function `g` and a one-form `l` be a weight for a flow, and let `dg ∧ dl` be non-negative off
the orbits through the middle discs of the boxes.  Then the area form of the diagram is non-negative
off the regions of the basepoints.  If orbits on which `dg ∧ dl` is somewhere positive join all the
boxes, the diagram is admissible.

## Main results

* `RimField.FlowBoxes.ReadsBoxes.exists_area`
-/

open Set Filter Topology Manifold HeegaardFloer FloerAnalysis
open GaugeAnalysis.ContactExistence (IsNonnegAt IsPositiveAt)
open Canon (LinearZeroFlow)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.TautFoliation.RimField.FlowBoxes

variable {M : Canon.ClosedOrientedManifold 3} {N : ℕ} {B : FlowBoxes M.carrier N}
  {h : B.Settles} {h' : B.reverse.Settles}

namespace ReadsBoxes

variable {H : LinearZeroFlow M} {D : PointedDiagram} {R : FlowReading H D}
  {C : D.Surface × ℝ → M.carrier} (hB : ReadsBoxes h h' R C)
include hB

/-- What holds on the orbits of the changed flow that miss the middle discs holds on the lines of
the diagram over the other feet. -/
theorem collar_mem_of_notMem_middleFeet {P : Set M.carrier} (hP : ∀ x, (∀ t i w, ‖w‖ < 1 →
      (toLinearZeroFlow h h').flow t x ≠ B.point i (w, 0)) → x ∈ P) {z : D.Surface}
    (hz : ∀ i, z ∉ B.middleFeet C i (Metric.ball 0 1)) (t : ℝ) : R.collar (z, t) ∈ P := by
  refine hP _ fun s i w hw hs => hz i ?_
  obtain ⟨⟨z', r⟩, hr⟩ : B.point i (w, 0) ∈ range C :=
    hB.isFlowCollar.range_eq ▸ notMem_graphs_of_middle h h' i hw
  have hz' : z' ∈ B.middleFeet C i (Metric.ball 0 1) := ⟨r, w, mem_ball_zero_iff.2 hw, hr⟩
  have h1 := (hB.eventually_eq _ z' (subset_closure hz')).self_of_nhds (-s + r)
  have h2 : R.collar (z, t) = C (z', -s + r) := by
    rw [← hB.isFlowCollar.flow_collar, hr, ← hs, ← (toLinearZeroFlow h h').isFlow.map_add,
      neg_add_cancel, (toLinearZeroFlow h h').isFlow.map_zero]
  obtain rfl : z = z' := congrArg Prod.fst (R.isFlowCollar.injective (h2.trans h1.symm))
  exact hz'

/-- The orbits through the middle disc of a box come from its source and go to its sink. -/
theorem mem_comingFrom_of_middle {i : Fin N} {z : D.Surface}
    (hz : z ∈ B.middleFeet C i (Metric.ball 0 1)) :
    z ∈ comingFrom R.collar (B.point i (0, 1)) ∧ z ∈ goingTo R.collar (B.point i (0, -1)) := by
  have h1 := (hB.eventually_eq _ _ (subset_closure hz)).self_of_nhds
  have h2 := FlowBoxes.mem_comingFrom_of_middle hB.isFlowCollar hz
  simp only [comingFrom, goingTo, mem_ofPred_eq, h1] at h2 ⊢
  exact h2

variable {l : (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {g : M.carrier → ℝ}

/-- **The area form of a diagram that reads the boxes of a changed flow**, and its admissibility. -/
theorem exists_area (hH : H.HasBranchesToExtrema) (hg : IsWeight H l g)
    (hsign : ∀ x, (∀ t i w, ‖w‖ < 1 → (toLinearZeroFlow h h').flow t x ≠ B.point i (w, 0)) →
      IsNonnegAt (Manifold.Orientation.ofOther M.orientation) (wedgeOne (𝓡 3)
        (ContinuousLinearMap.mul ℝ ℝ) (differential (𝓡 3) g) (extDeriv (𝓡 3) l)) x)
    (hj : B.IsJoinedIn H {x | IsPositiveAt (Manifold.Orientation.ofOther M.orientation)
      (wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) (differential (𝓡 3) g) (extDeriv (𝓡 3) l)) x})
    (e : Fin D.k ≃ Fin N) (hw : ∀ m, D.w m ∈ B.middleFeet C (e m) (Metric.ball 0 1))
    {M' : Type*} [TopologicalSpace M'] [T2Space M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
    [IsManifold (𝓡 3) ∞ M'] {o : Manifold.Orientation (𝓡 3) M'} (hD : D.IsDiagramOf o)
    (hM : ∀ u : C(M', Circle), Bruschlinsky.IsNull u) :
    D.IsAdmissible ∧
      ∃ (η : (x : D.Surface) → TangentSpace 𝓘(ℝ, ℂ) x [⋀^Fin 1]→L[ℝ] ℝ) (F G : D.Surface → ℝ),
        IsSmoothForm 𝓘(ℝ, ℂ) η ∧ IsAreaNonneg D η ∧ IsPrimitiveAlong D.lower η F ∧
        IsPrimitiveAlong D.upper η G ∧ ∀ p ∈ H.zeros 1, ∀ q ∈ H.zeros 2, ∀ x,
          x ∈ comingFrom R.collar p → x ∈ goingTo R.collar q →
            F x - G x = orbitIntegral H l (R.collar (x, 0)) := by
  obtain ⟨η, F, G, hη, hF, hG, hFG, hpos⟩ := R.exists_areaForm hH hg
  have hnonneg : IsAreaNonneg D η := fun p hp hpw => by
    refine (hpos p (hB.collar_mem_of_notMem_middleFeet hsign fun i hi => ?_)).1
    have h1 := hB.baseRegion_eq (hw (e.symm i))
    rw [e.apply_symm_apply] at h1
    rw [← h1] at hi
    exact hpw (e.symm i) (connectedComponentIn_eq hi ▸ w_mem_baseRegion (e.symm i))
  refine ⟨isAdmissible_of_joined hη hnonneg hF hG hD hM fun m m' => ?_,
    η, F, G, hη, hnonneg, hF, hG, hFG⟩
  have h0 : ∀ i, B.point i (0, 1) ∈ H.zeros 0 := fun i =>
    hB.zeros_eq ▸ (B.finite_zerosOf 0).mem_toFinset.2 ⟨i, rfl⟩
  have h3 : ∀ i, B.point i (0, -1) ∈ H.zeros 3 := fun i =>
    hB.zeros_eq ▸ (B.finite_zerosOf 3).mem_toFinset.2 ⟨i, rfl⟩
  have hbase := fun m => hB.mem_comingFrom_of_middle (hw m)
  rw [← e.symm_apply_apply m, ← e.symm_apply_apply m']
  have key := hj (e m) (e m')
  generalize e m = i, e m' = j at key ⊢
  induction key with
  | rel i j hij =>
    obtain ⟨x, hx, h1, h2⟩ := hij
    by_cases hne : i = j
    · exact hne ▸ .refl _
    obtain ⟨⟨z, t⟩, rfl⟩ :=
      R.isFlowCollar.mem_range_of_tendsto (h0 i) zero_le_one (h3 j) (by norm_num) h1 h2
    replace h1 := R.isFlowCollar.tendsto_atBot_iff.1 h1
    replace h2 := R.isFlowCollar.tendsto_atTop_iff.1 h2
    have hi := hbase (e.symm i)
    have hj := hbase (e.symm j)
    rw [e.apply_symm_apply] at hi hj
    refine .rel _ _ ⟨z, (R.lower_piece_eq (h0 _) hi.1).symm ▸ h1,
      (R.upper_piece_eq (h3 _) hj.2).symm ▸ h2, (hpos z fun t =>
        hB.collar_mem_of_notMem_middleFeet hsign (fun k hk => hne ?_) t).2 ⟨t, hx⟩⟩
    obtain ⟨h4, h5⟩ := hB.mem_comingFrom_of_middle hk
    exact (eq_of_point_eq (B.mem_box_axis (by norm_num)) (B.mem_box_axis (by norm_num))
      (tendsto_nhds_unique h1 h4)).1.trans (eq_of_point_eq (B.mem_box_axis (by norm_num))
        (B.mem_box_axis (by norm_num)) (tendsto_nhds_unique h5 h2)).1
  | refl => exact .refl _
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h h' => exact h.trans _ _ _ h'

end ReadsBoxes

end FurtherProofs.TautFoliation.RimField.FlowBoxes

end
