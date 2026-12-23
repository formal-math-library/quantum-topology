/-
The wound triple of a frame of a surgery on a binding.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Frame.Proofs.FrameTunnels
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.TopAssembly
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Admissible
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Proofs.MeridianCore
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Proofs.SubordinatePosition

/-!
# The wound triple of a frame

Let a frame of the surface of a surgery on a binding have tips beside the longitude.  With the
basepoint between two turns of the returning longitude the lower circles, the wound family and the
cores are an admissible triple, placed at a side of the surgered manifold, in subordinate position
and showing the framing of the binding.  So only its product remains to be computed.

## Main results

* `FurtherProofs.ContactClass.BookFrame.IsFrame.isTurnedTriple_bump`: the triple.
* `FurtherProofs.ContactClass.BookFrame.IsFrame.hasNonzeroTriple`: what its product gives.
-/

open Set Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
open HeegaardFloer
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff Real ENNReal

noncomputable section

namespace FurtherProofs.ContactClass

/-- The meridian meets the lower circle of angle one in one point. -/
theorem IsFrameAngle.range_inter_range {E : Type*} [TopologicalSpace E] [ChartedSpace ℂ E] {d : ℕ}
    {F : WindingFrame E d} {i₀ : Fin d} {A : C(E, Circle)} (h : IsFrameAngle F i₀ A) :
    range (F.lower i₀) ∩ range (F.core F.μ) = {F.core F.μ 1} := by
  refine subset_antisymm ?_ (singleton_subset_iff.2
    ⟨(h.eq_one_iff _).1 (h.core_self 1), mem_range_self _⟩)
  rintro _ ⟨hp, u, rfl⟩
  rw [mem_singleton_iff, ← h.core_self u, (h.eq_one_iff _).2 hp]

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S} {F : WindingFrame B.Surface (B.number + 1)}

/-- **The wound triple of a frame** is placed at a side of the surgered manifold, in subordinate
position and with the binding as a dual core. -/
theorem BookFrame.IsFrame.isTurnedTriple_bump (hF : B.IsFrame F) {N : ℕ}
    (htip : HasTipsBeside F (Fin.last B.number) N) (hN : 0 < N) {A : C(B.Surface, Circle)}
    (hA : IsFrameAngle F (Fin.last B.number) A) {n j : ℕ} (hj : 0 < j) (hjn : j + 1 < n)
    (hw : F.bumpPoint n j ∉
      circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core) :
    IsTurnedTriple B.dual (F.bumpTriple n hw) B.upperBodyᶜ B.placed ∧
      MOV.IsSide (M := (reversed S.result).toClosed) B.upperBodyᶜ ∧
      MOV.IsSide (M := (reversed X).toClosed) (B.dual.toBase '' B.upperBodyᶜ) ∧
      (∀ m, HasSubordinatePosition F.core (F.wound (bumpShift n)) ((F.bumpTriple n hw).w m) 1) ∧
      TurnedTwoHandleTriple.IsDualCore (B.dual.toBase '' B.upperBodyᶜ)ᶜ
        (fun i => B.dual.toBase ∘ B.placed ∘ F.core i) (range (K 0)) := by
  obtain ⟨δ, σ, hT⟩ := hF.exists_isTubeFrame
  have : CompactSpace B.Surface := B.isOfType.compactSpace
  have : ConnectedSpace B.Surface := B.isOfType.connectedSpace
  obtain ⟨ht, -⟩ := WindingFrame.bumpPoint_height (n := n) (j := j) (by omega)
  have hadm := F.isAdmissible_bump (hw := hw) hj hjn
    (htip.isAdmissibleDiagram hN hA.range_inter_range ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  obtain ⟨h₁, h₂, h₃⟩ := isTurnedTriple_wound B.dual (v := -2) (by simp) B.backTube_tube_apply hT
    B.isCollar B.preservesOrientation_backTube B.isTunnelCharts B.isSmoothHandlebody
    B.complexOrientation_eq B.preserves (F.isWoundProfile_bumpShift n)
    (fun _ => bumpShift_eq_zero n) _ hadm
  have hU : B.dual.toBase '' (B.dual.toBase ⁻¹' (tunnelBody (backTube B.tube) B.tunnel)ᶜ) =
      (tunnelBody (backTube B.tube) B.tunnel)ᶜ := image_preimage_eq _ B.dual.toBase.surjective
  refine ⟨h₁, h₂, hU.symm ▸ h₃, fun m => ?_, ?_⟩
  · refine F.hasSubordinatePosition_wound (isShift_bumpShift n) fun i hi p hp he => hi ?_
    exact F.band_disjoint i F.μ p _ (hp.trans_lt (by norm_num))
      (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) he
  · have he : B.dual.toBase ∘ B.placed = B.inclusion :=
      funext fun p => B.dual.toBase.apply_symm_apply _
    have hι : Topology.IsEmbedding B.inclusion :=
      (((contMDiff_level B.isCollar.isLocalDiffeomorph).continuous.comp
        B.toLevel.continuous).isClosedEmbedding fun x y e =>
          B.toLevel.injective (congrArg Prod.fst (B.isCollar.injective e))).isEmbedding
    rw [show B.dual.toBase '' B.upperBodyᶜ = _ from hU, compl_compl]
    have h := hT.isDualCore hι B.isTunnelCharts
      ((B.toLevel.surjective.range_comp _).trans B.isCollar.range_level)
    rw [← he] at h
    exact h

/-- **The triple of a frame** is as wanted, if its product is not zero. -/
theorem BookFrame.IsFrame.hasNonzeroTriple [Fact (1 ≤ (3 : ℝ≥0∞))] (hF : B.IsFrame F) {N : ℕ}
    (htip : HasTipsBeside F (Fin.last B.number) N) (hN : 0 < N) {A : C(B.Surface, Circle)}
    (hA : IsFrameAngle F (Fin.last B.number) A) {n j : ℕ} (hj : 0 < j) (hjn : j + 1 < n)
    (hQ : HasNonzeroProduct ((F.isWoundProfile_bumpShift n).triple
      (F.bumpPoint_notMem (j := j) (by omega))) 0 1 2
      (placedGenerators B.upperBodyᶜ B.placed S.canonicalClass)) : HasNonzeroTriple S := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hF.isTurnedTriple_bump htip hN hA hj hjn _
  exact ⟨B.dual, _, _, _, h₁, B.outEnd_eq, h₂, h₃, h₄, h₅, hQ⟩

end FurtherProofs.ContactClass

end
