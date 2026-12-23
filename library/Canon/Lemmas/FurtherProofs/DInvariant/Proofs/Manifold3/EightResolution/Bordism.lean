import Canon.Lemmas.Bordism.BicollarRegion
import Canon.Lemmas.Manifold3.EightResolution.Link
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.LevelBicollar.LevelManifold

/-!
# The filling of the link

The sublevel `ρ ≤ 1` of the resolution is a compact region whose frontier, the link, has the
bicollar `(u, x) ↦ Θ (-u) x`.  So it is a bordism from the empty manifold to the link.

## Main results

* `FurtherProofs.DInvariant.Manifold3.EightResolution.Resolution.boundaryLink`: the link as a
  closed oriented manifold.
* `FurtherProofs.DInvariant.Manifold3.EightResolution.Resolution.exists_bordism`: the bordism with
  its inclusion into the resolution. -/

open Set Topology Filter

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.Manifold3

open FurtherProofs.DInvariant

namespace EightResolution

open _root_.Manifold3.EightResolution

namespace Resolution

open _root_.Manifold3.EightResolution.Resolution

variable (T : Resolution)

/-- The link as a closed oriented three-manifold. -/
def boundaryLink : BordismB.ClosedOrientedManifold 3 :=
  { carrier := T.Link, orientation := T.linkOrientation }

/-- The sublevel is connected. -/
theorem isConnected_sublevel : IsConnected {x | T.stage.rho x ≤ 1} := by
  obtain ⟨x₀⟩ : Nonempty T.Link := inferInstance
  have : ConnectedSpace T.stage.carrier := { toNonempty := ⟨x₀.1⟩ }
  have h : {x | T.stage.rho x ≤ 1} = range T.stage.retract := by
    ext x
    refine ⟨fun hx => ⟨x, T.stage.retract_of_le hx⟩, ?_⟩
    rintro ⟨y, rfl⟩
    exact T.stage.retract_mem y
  rw [h]
  exact isConnected_range T.stage.continuous_retract

/-- The frontier of the sublevel is in the level. -/
theorem frontier_sublevel_subset :
    frontier {x | T.stage.rho x ≤ 1} ⊆ {x | T.stage.rho x = 1} :=
  frontier_le_subset_eq T.stage.continuous_rho continuous_const

/-- **The sublevel `ρ ≤ 1` is a bordism from the empty manifold to the link.** -/
theorem exists_bordism :
    ∃ (W : BordismB (BordismB.ClosedOrientedManifold.empty 3) T.boundaryLink)
      (j : W.carrier → T.stage.carrier),
      ConnectedSpace W.carrier ∧ ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ j ∧ Function.Injective j ∧
        range j = {x | T.stage.rho x ≤ 1} ∧
        (∀ w : W.carrier, W.orientation.PreservesAt T.stage.orientation j w) ∧
        ∀ w : W.carrier, (𝓡∂ 4).IsInteriorPoint w ↔ T.stage.rho (j w) < 1 := by
  let N : BordismB.ClosedOrientedManifold 3 := T.boundaryLink
  let β₁ : ℝ × (BordismB.ClosedOrientedManifold.empty 3).carrier → T.stage.carrier :=
    fun q => isEmptyElim q.2
  have hcol : ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < 1 →
      (BordismB.halfLine.prod N.orientation).PreservesAt (-T.stage.orientation)
        (fun q : EuclideanHalfSpace 1 × N.carrier => T.collar (q.1.1 0, q.2)) p :=
    fun p _ => Manifold.Orientation.PreservesAt.halfCollar
      (T.reverses_collar (Manifold.halfLineCoord p.1, p.2))
      ((T.isLocalDiffeomorph_collar _).contMDiffAt.mdifferentiableAt (by simp))
  have hmem : ∀ p : ℝ × T.Link, |p.1| < 1 →
      (T.collar p ∈ {x | T.stage.rho x ≤ 1} ↔ 0 ≤ p.1) := by
    intro p _
    rw [mem_ofPred_eq, rho_collar, Real.exp_le_one_iff]
    constructor <;> intro h <;> linarith
  have key := @BordismB.exists_of_bicollars 3 T.stage.carrier _
    (inferInstanceAs (ChartedSpace (EuclideanHalfSpace 4) T.stage.carrier))
    (inferInstanceAs (IsManifold (𝓡∂ 4) ∞ T.stage.carrier)) _ T.stage.orientation
    (BordismB.ClosedOrientedManifold.empty 3) N β₁ T.collar {x | T.stage.rho x ≤ 1} 1
  obtain ⟨W, j, hj, hinj, hrange, hintW, himg, ε, hε, -, hout⟩ :=
    key one_pos (Stage.isCompact_sublevel T.m_eq) (fun x _ => T.stage.isInteriorPoint x)
      (fun p => isEmptyElim p.2) (fun p _ => T.isLocalDiffeomorph_collar p)
      (fun p => isEmptyElim p.2) T.injective_collar.injOn
      (Set.disjoint_left.2 fun x hx => isEmptyElim (Classical.choose hx).2)
      (fun p => isEmptyElim p.2) hcol (fun p => isEmptyElim p.2) hmem
      (fun x hx => Or.inr ⟨((0 : ℝ), (⟨x, T.frontier_sublevel_subset hx⟩ : T.Link)), rfl,
        by simp [collar, T.stage.flow_zero]⟩)
  have hj' : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ j := hj
  refine ⟨W, j, ?_, hj', hinj, hrange, ?_, ?_⟩
  · have hemb : IsEmbedding j := (hj'.continuous.isClosedEmbedding hinj).isEmbedding
    have h1 : IsConnected (j '' univ) := by
      rw [image_univ, hrange]
      exact T.isConnected_sublevel
    exact connectedSpace_iff_univ.2
      ⟨h1.nonempty.of_image, hemb.isInducing.isPreconnected_image.1 h1.isPreconnected⟩
  · intro w
    by_cases hw : (𝓡∂ 4).IsInteriorPoint w
    · exact (hintW w hw).2
    · have hwb : w ∈ (𝓡∂ (3 + 1)).boundary W.carrier :=
        ((𝓡∂ (3 + 1)).isInteriorPoint_or_isBoundaryPoint w).resolve_left hw
      rw [W.boundary_eq] at hwb
      rcases hwb with ⟨p, -, -⟩ | ⟨p, hp0, rfl⟩
      · exact isEmptyElim p.2
      · have hp0' : p.1.1 0 = 0 := hp0
        have hp1 : p.1.1 0 < 1 := by rw [hp0']; norm_num
        have hp2 : p.1.1 0 < ε := by rw [hp0']; exact hε
        have hopen : IsOpen {q : EuclideanHalfSpace 1 × N.carrier | q.1.1 0 < ε} :=
          isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const
        have h1 : (BordismB.halfLine.prod N.orientation).PreservesAt (-T.stage.orientation)
            (j ∘ W.outCollar) p := by
          refine (hcol p hp1).congr_of_eventuallyEq ?_
          filter_upwards [hopen.mem_nhds hp2] with q hq
          exact (hout q hq).symm
        have h2 : (BordismB.halfLine.prod N.orientation).PreservesAt (-W.orientation)
            W.outCollar p := W.reverses_outCollar p
        have h3 := Manifold.Orientation.PreservesAt.of_comp_right h2 h1
          ((hj' _).mdifferentiableAt (by simp))
          ((W.isLocalDiffeomorph_outCollar p).contMDiffAt.mdifferentiableAt (by simp))
        exact Manifold.Orientation.preservesAt_neg_neg_iff.1 h3
  · intro w
    have hint_eq : j '' (𝓡∂ (3 + 1)).interior W.carrier = {x | T.stage.rho x < 1} := by
      refine himg.trans (Subset.antisymm ?_ ?_)
      · intro x hx
        have hle : T.stage.rho x ≤ 1 := interior_subset (s := {x | T.stage.rho x ≤ 1}) hx
        refine lt_of_le_of_ne hle fun h => ?_
        -- the level is in the closure of the complement
        have hc : Continuous fun u : ℝ => T.stage.flow u x :=
          T.stage.continuous_flow.comp (continuous_id.prodMk continuous_const)
        have hnhds : {u : ℝ | T.stage.flow u x ∈ interior {y | T.stage.rho y ≤ 1}} ∈ 𝓝 (0 : ℝ) :=
          (isOpen_interior.preimage hc).mem_nhds (by simpa [T.stage.flow_zero] using hx)
        obtain ⟨u, hu, hu0⟩ := (Filter.nonempty_of_mem
          (Filter.inter_mem (nhdsWithin_le_nhds hnhds)
            (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))))
        have h1 : T.stage.rho (T.stage.flow u x) ≤ 1 := interior_subset
            (s := {y | T.stage.rho y ≤ 1}) hu
        rw [Stage.rho_flow, h, mul_one, Real.exp_le_one_iff] at h1
        rw [mem_Ioi] at hu0
        linarith
      · exact interior_maximal (fun x (hx : T.stage.rho x < 1) => le_of_lt hx)
          (isOpen_lt T.stage.continuous_rho continuous_const)
    constructor
    · intro hw
      have h : j w ∈ j '' (𝓡∂ (3 + 1)).interior W.carrier := ⟨w, hw, rfl⟩
      rw [hint_eq] at h
      exact h
    · intro hw
      have h : j w ∈ j '' (𝓡∂ (3 + 1)).interior W.carrier := by
        rw [hint_eq]
        exact hw
      obtain ⟨w', hw', h'⟩ := h
      rw [← hinj h']
      exact hw'

end Resolution

end EightResolution

end FurtherProofs.DInvariant.Manifold3
