/-
Every bordered manifold has an admissible diagram.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.BorderedBordism
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.IsotopyTransfer
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.DiagramExistence.AlphaBody
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.DiagramExistence.DiagramRepresents
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.DiagramExistence.LandedExistence
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.DiagramExistence.SaddleOrbits

/-!
# Existence of diagrams

A bordered manifold is a bordism from its parametrised boundary to nothing.  A height on it with
one maximum, with the parametrisation moved to a landed one, gives a diagram which represents it;
moving the β-circles makes the diagram admissible.

These are lemmas of `Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.Existence`, over fewer
files.

## Main results

* `BorderedFloer.exists_represents_of_isTopHeight`, `exists_represents_bordism`.
* `BorderedFloer.IsBorderedManifold.exists_bordism`.
* `BorderedFloer.IsBorderedManifold.exists_isAdmissible_represents`: **every bordered manifold
  has an admissible diagram**.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Function Filter Metric
open FurtherProofs.ImmersedCurves BorderedFloer

noncomputable section

namespace FurtherProofs.ImmersedCurves

namespace BorderedFloer

open _root_.Canon

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- **The diagram of a height** on a bordism to nothing with its start parametrised.  It has
positive genus if the height has a saddle. -/
theorem exists_represents_of_isTopHeight {M N : BordismB.ClosedOrientedManifold 2}
    {W : BordismB M N} [IsEmpty N.carrier] {f : W.carrier → ℝ}
    {v : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q} {δ low high : ℝ} {top : W.carrier}
    (hh : IsTopHeight W f v δ low high top) (ψ : Z.Surface ≃ₜ M.carrier)
    (hφ : IsBorderedManifold Z W.orientation
      fun x => W.inCollar (Manifold.halfLineMk 0, ψ x)) :
    ∃ H : AnalyticBorderedDiagram Z,
      H.Represents W.orientation (fun x => W.inCollar (Manifold.halfLineMk 0, ψ x)) ∧
        ∀ p, Canon.IsCriticalPoint (𝓡∂ 3) f p → p ≠ top → 0 < H.genus := by
  have := hφ.connectedSpace
  have : Nonempty M.carrier := ⟨ψ (Z.planePoint 0)⟩
  have : ConnectedSpace (closedBall (0 : ℂ) 1) := isConnected_iff_connectedSpace.1
    ((convex_closedBall _ _).isConnected ⟨0, mem_closedBall_self zero_le_one⟩)
  have : ConnectedSpace M.carrier :=
    (ψ.surjective.comp (Quot.mk_surjective (r := Z.IsGlued))).connectedSpace
      (ψ.continuous.comp continuous_quot_mk)
  obtain ⟨v', Θ, F⟩ := hh.exists_isMiddleFlow (c := (low + high) / 2)
    ⟨by linarith [hh.low_lt], by linarith [hh.low_lt]⟩
  obtain ⟨G, hG, hG0, hland, hor⟩ := F.exists_isLanded ψ hφ.orientation
  obtain ⟨n, e, b, hs⟩ := F.exists_isUpperSlabs
  obtain ⟨m, a, hn, ha, had, hau, hbody, hdisc, hcore⟩ := F.exists_alphaBody hland hs
  have hcol : ∀ x, column W f δ ((low + high) / 2) Θ 0 x =
      W.inCollar (Manifold.halfLineMk 0, x) := fun x => by simp [column, F.height.pos]
  obtain ⟨β, hβ⟩ := W.exists_homeomorph_boundary
  have hφ' : IsBorderedManifold Z W.orientation
      fun x => column W f δ ((low + high) / 2) Θ 0 ((ψ.trans (G 1)) x) := by
    simp only [hcol, Homeomorph.trans_apply]
    refine ⟨hφ.compactSpace, hφ.connectedSpace, ⟨?_, ?_⟩, hor⟩
    · have := Topology.IsEmbedding.subtypeVal.comp ((ψ.trans (G 1)).trans β).isEmbedding
      simpa only [comp_def, Homeomorph.trans_apply, hβ] using this
    · have := ((ψ.trans (G 1)).trans β).surjective.range_comp
        (Subtype.val : (𝓡∂ 3).boundary W.carrier → W.carrier)
      simpa only [comp_def, Homeomorph.trans_apply, hβ, Subtype.range_coe_subtype,
        Set.ofPred_mem_eq] using this
  obtain ⟨H, rfl, hH⟩ :=
    F.exists_represents_of_lowerBody hs hland hφ' (hn.trans (add_comm m k)) ha had hau hbody
      hdisc hcore
  refine ⟨H, AnalyticBorderedDiagram.Represents.of_boundary_isotopy hφ
    (fun t => β.symm.trans ((G t).trans β))
    (β.continuous.comp (hG.comp (continuous_fst.prodMk (β.symm.continuous.comp continuous_snd))))
    (fun y => by simp [hG0]) (fun x y hy => ?_) hH, fun p hp hpt => ?_⟩
  · have hy' : β.symm y = ψ x := by
      rw [β.symm_apply_eq]
      exact Subtype.ext (hy.trans (hβ _).symm)
    show (β (G 1 (β.symm y)) : W.carrier) = _
    rw [hy', hβ, hcol]
    rfl
  · show 0 < k + H.alphaCount
    obtain ⟨-, -, i, ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi, -⟩, -⟩ := hh.critical p hp
    · exact absurd hi hpt
    · obtain ⟨q, hq⟩ := F.exists_tendsto_low hp hi
      obtain ⟨i, -⟩ := mem_iUnion.1 (hau.superset ⟨hq.1, p, hp, hi, hq.2⟩)
      exact Nat.add_pos_right k i.pos
    · obtain ⟨q, hq⟩ := F.exists_tendsto_high hp hi
      obtain ⟨i, -⟩ := mem_iUnion.1 (hs.iUnion_range_circle.superset ⟨hq.1, p, hp, hi, hq.2⟩)
      have := i.pos
      omega

/-- A bordism to nothing with its start parametrised has a diagram. -/
theorem exists_represents_bordism {M N : BordismB.ClosedOrientedManifold 2} (W : BordismB M N)
    [IsEmpty N.carrier] (ψ : Z.Surface ≃ₜ M.carrier)
    (hφ : IsBorderedManifold Z W.orientation
      fun x => W.inCollar (Manifold.halfLineMk 0, ψ x)) :
    ∃ H : AnalyticBorderedDiagram Z,
      H.Represents W.orientation fun x => W.inCollar (Manifold.halfLineMk 0, ψ x) := by
  have := hφ.connectedSpace
  have : Nonempty M.carrier := ⟨ψ (Z.planePoint 0)⟩
  obtain ⟨f, v, δ, low, high, top, hh⟩ := exists_isTopHeight W
  obtain ⟨H, hH, -⟩ := exists_represents_of_isTopHeight hh ψ hφ
  exact ⟨H, hH⟩

section Manifold

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanHalfSpace 3) Y]
  [IsManifold (𝓡∂ 3) ∞ Y] {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : Z.Surface → Y}

/-- **A bordered manifold is a bordism** from its parametrised boundary to nothing: the diagrams of
the bordism are diagrams of the manifold. -/
theorem IsBorderedManifold.exists_bordism (h : IsBorderedManifold Z o φ) :
    ∃ (M : BordismB.ClosedOrientedManifold 2)
      (W : BordismB M (BordismB.ClosedOrientedManifold.empty 2)) (ψ : Z.Surface ≃ₜ M.carrier),
      IsBorderedManifold Z W.orientation
          (fun x => W.inCollar (Manifold.halfLineMk 0, ψ x)) ∧
        ∀ H : AnalyticBorderedDiagram Z,
          H.Represents W.orientation (fun x => W.inCollar (Manifold.halfLineMk 0, ψ x)) →
            H.Represents o φ := by
  obtain ⟨N', _, _, _, _, oN, φN, G, hN, hloc, hint, hpres, hGφ⟩ := h.exists_smallModel
  have := hN.compactSpace
  obtain ⟨M, c, hM, hc, hci, hcp, hc0⟩ := exists_bordismB_boundary oN
  let W : BordismB M (BordismB.ClosedOrientedManifold.empty 2) :=
    { carrier := N'
      orientation := oN
      inCollar := c
      outCollar := fun p => isEmptyElim p.2
      isLocalDiffeomorph_inCollar := hc
      injective_inCollar := hci
      preserves_inCollar := hcp
      isLocalDiffeomorph_outCollar := fun p => isEmptyElim p.2
      injective_outCollar := fun p => isEmptyElim p.2
      reverses_outCollar := fun p => isEmptyElim p.2
      disjoint_range := Set.disjoint_right.2 fun z hz => by
        obtain ⟨p, -⟩ := hz
        exact isEmptyElim p.2
      boundary_eq := by
        refine Subset.antisymm (fun y hy => .inl ?_) (union_subset ?_ ?_)
        · exact ⟨(Manifold.halfLineMk 0, hM.symm ⟨y, hy⟩), by simp [Manifold.halfLineMk],
            (hc0 _).trans (congrArg Subtype.val (hM.apply_symm_apply ⟨y, hy⟩))⟩
        · rintro _ ⟨⟨t, x⟩, ht, rfl⟩
          obtain rfl : t = Manifold.halfLineMk 0 := Subtype.ext (PiLp.ext fun i => by
            rw [Subsingleton.elim i 0]
            simpa [Manifold.halfLineMk] using (ht : t.1 0 = 0))
          rw [hc0]
          exact (hM x).2
        · rintro _ ⟨p, -, rfl⟩
          exact isEmptyElim p.2 }
  have hmem : ∀ x, φN x ∈ (𝓡∂ 3).boundary N' := fun x =>
    hN.isEmbedding_boundary.2 ▸ mem_range_self x
  set ψ : Z.Surface ≃ₜ M.carrier := (hN.isEmbedding_boundary.1.toHomeomorph.trans
    (Homeomorph.setCongr hN.isEmbedding_boundary.2)).trans hM.symm
  have hψ : ∀ x, W.inCollar (Manifold.halfLineMk 0, ψ x) = φN x := fun x => by
    show c (_, ψ x) = _
    rw [hc0]
    simp only [ψ, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
    rfl
  refine ⟨M, W, ψ, by simpa only [hψ] using hN, fun H hH => ?_⟩
  rw [funext hψ] at hH
  exact hH.comp_homeomorph G hint (fun y _ => hloc y) (fun y _ => hpres y) hGφ h

/-- **Every bordered manifold has an admissible diagram.** -/
theorem IsBorderedManifold.exists_isAdmissible_represents (h : IsBorderedManifold Z o φ) :
    ∃ H : AnalyticBorderedDiagram Z, H.Represents o φ ∧ H.IsAdmissible := by
  obtain ⟨M, W, ψ, hW, hrep⟩ := h.exists_bordism
  obtain ⟨H, hH⟩ := exists_represents_bordism W ψ hW
  obtain ⟨H', hadm, hH'⟩ := H.exists_isAdmissible_represents
  exact ⟨H', hH' Y o φ (hrep H hH), hadm⟩

end Manifold

end BorderedFloer

end FurtherProofs.ImmersedCurves
