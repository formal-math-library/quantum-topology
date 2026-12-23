import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.Proofs.BendBall
import Canon.Lemmas.Links2.Proofs.DiagramStage.BendStep
import Canon.Lemmas.Manifold.RadialSqueeze

/-!
# Stages stabilised at a bend are official stabilisations

The coordinates in which the proofs stabilise a stage are sheared and stretched to coordinates on an
open ball in which the old surface is a plane and the new one differs from it only in the unit ball.

## Main statements

* `Published2.Links.DiagramStage.IsStandardStabilisation.isLocalStabilisation`
* `Published2.Links.DiagramStage.isLocalStabilisation_of_isBendStep`
-/

open Set FloerAnalysis Canon.BirthModel FurtherTheory.FloerNaturality.Placement
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.DiagramStage

open HeegaardDiagram

variable {M : Canon.ClosedOrientedManifold 3}

/-- **Flat coordinates at a bend.** Near a bend there are coordinates on an open ball in which the
old surface is a plane and all that the bend changes lies in the unit ball. -/
theorem exists_flatCoordinates {K U V : Set M.carrier} {ψ : OpenPartialHomeomorph M.carrier Space}
    (h : MOV.IsBendChart K U V ψ) : ∃ φ : Space → M.carrier,
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ ∧ Function.Injective φ ∧ range φ ⊆ ψ.source ∧
      (∀ v, φ v ∈ closure U ↔ v 2 ≤ 0) ∧
      (∀ p, ‖p‖ ≤ 46 → ψ.symm p ∈ φ '' Metric.closedBall 0 1) ∧
      ∀ x ∉ φ '' Metric.closedBall 0 1, x ∈ V ↔ x ∈ U := by
  obtain ⟨hψ, hball, hin, hout, -⟩ := h
  obtain ⟨s, σ, hs, hσ, hsb, hσs, hsσ, hsc, hsr⟩ :=
    Manifold.exists_radialSqueeze (E := Space) (b := 90) (c := 80) (by norm_num) (by norm_num)
  have ht : ∀ v, bendShear.symm (s ((80 : ℝ) • v)) ∈ ψ.target := fun v =>
    hball (mem_closedBall_zero_iff.2 (norm_bendShear_symm_le (hsb _).le))
  let Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) Space M.carrier ∞ :=
    { toFun := fun v => ψ.symm (bendShear.symm (s ((80 : ℝ) • v)))
      invFun := fun x => (80 : ℝ)⁻¹ • σ (bendShear (ψ x))
      source := univ
      target := ψ.source ∩ ψ ⁻¹' (bendShear ⁻¹' Metric.ball 0 90)
      map_source' := fun v _ => ⟨ψ.map_target (ht v), by
        simp only [mem_preimage, ψ.right_inv (ht v), Homeomorph.apply_symm_apply]
        exact mem_ball_zero_iff.2 (hsb _)⟩
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun v _ => by
        simp only [ψ.right_inv (ht v), Homeomorph.apply_symm_apply, hσs]
        exact inv_smul_smul₀ (by norm_num) v
      right_inv' := fun x hx => by
        have h1 := hsσ _ (mem_ball_zero_iff.1 hx.2)
        simp only [smul_inv_smul₀ (show (80 : ℝ) ≠ 0 by norm_num), h1, Homeomorph.symm_apply_apply,
          ψ.left_inv hx.1]
      open_source := isOpen_univ
      open_target := ψ.isOpen_inter_preimage (Metric.isOpen_ball.preimage bendShear.continuous)
      contMDiffOn_toFun := (contMDiffOn_symm_of_mem_maximalAtlas hψ).comp
        (contDiff_bendShear_symm.comp (hs.comp (contDiff_const_smul _))).contMDiff.contMDiffOn
        fun v _ => ht v
      contMDiffOn_invFun := ((contDiff_const_smul _).contMDiff.comp_contMDiffOn
        hσ.contMDiffOn).comp (contDiff_bendShear.contMDiff.comp_contMDiffOn
          ((contMDiffOn_of_mem_maximalAtlas hψ).mono inter_subset_left)) fun x hx => hx.2 }
  have hnear : ∀ p, ‖p‖ ≤ 46 → ψ.symm p ∈ Φ '' Metric.closedBall 0 1 := fun p hp => by
    have h1 := norm_bendShear_le hp
    refine ⟨(80 : ℝ)⁻¹ • bendShear p, mem_closedBall_zero_iff.2 ?_, ?_⟩
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg (by norm_num)]
      linarith
    · show ψ.symm (bendShear.symm (s ((80 : ℝ) • (80 : ℝ)⁻¹ • bendShear p))) = _
      rw [smul_inv_smul₀ (by norm_num), hsc _ h1, Homeomorph.symm_apply_apply]
  refine ⟨Φ, fun v => ⟨Φ, mem_univ v, fun _ _ => rfl⟩, fun v w hvw =>
    Φ.injOn (mem_univ v) (mem_univ w) hvw, ?_, fun v => ?_, hnear, fun x hx => ?_⟩
  · rintro - ⟨v, rfl⟩
    exact ψ.map_target (ht v)
  · obtain ⟨r, hr, hrv⟩ := hsr ((80 : ℝ) • v)
    have h1 : bendShear (ψ (Φ v)) 2 = r * (80 * v 2) := by
      show bendShear (ψ (ψ.symm (bendShear.symm (s ((80 : ℝ) • v))))) 2 = _
      rw [ψ.right_inv (ht v), Homeomorph.apply_symm_apply, hrv]
      rfl
    rw [Bridge.Stable.mem_closure_iff_nonpos hψ (contDiff_flat 1 (-1))
      (fun p _ => Bridge.Stable.fderiv_flat_ne_zero p) (fun y hy => (hin y hy).1)
      (ψ.map_target (ht v)), le_iff_lt_or_eq, (flat_iff_bendShear _).1, (flat_iff_bendShear _).2,
      ← le_iff_lt_or_eq, h1, ← not_lt, mul_pos_iff_of_pos_left hr,
      mul_pos_iff_of_pos_left (by norm_num), not_lt]
  · refine Bridge.Stable.mem_iff_of_notMem_core hin hout fun hxs => ?_
    by_contra! hlt
    exact hx (ψ.left_inv hxs ▸ hnear _ hlt.le)

/-- A standard stabilisation of an embedded diagram is an official stabilisation. -/
theorem IsStandardStabilisation.isLocalStabilisation {o : Manifold.Orientation (𝓡 3) M.carrier}
    {D D' : EmbeddedDiagram o} (h : IsStandardStabilisation D D') : D.IsLocalStabilisation D' := by
  obtain ⟨ψ, hψ, hl, hu, hw, -, hw', hl', hu'⟩ := h
  obtain ⟨φ, hφ, hinj, hsub, hlow, hnear, hout⟩ := exists_flatCoordinates hψ
  have hcl : ∀ D : EmbeddedDiagram o, closure D.upperBodyᶜ = D.lowerBody := fun D => by
    have hs := D.isDiagram.isPointed.isHeegaardSplitting
    rw [← MOV.interior_fst_eq hs, (MOV.closure_interior_fst hs).1]
  have hC : IsClosed (φ '' Metric.closedBall 0 1) :=
    ((isCompact_closedBall _ _).image hφ.contMDiff.continuous).isClosed
  have hout' : D'.upperBodyᶜ \ φ '' Metric.closedBall 0 1 =
      D.upperBodyᶜ \ φ '' Metric.closedBall 0 1 :=
    ext fun x => and_congr_left fun hx => hout x hx
  have hoval : ∀ {σ : ℝ}, σ ^ 2 = 1 → ∀ i : Fin 3,
      ψ.symm '' range (BendLevel.ovalLoop σ i) ⊆ φ '' Metric.closedBall 0 1 := by
    rintro σ hσ i - ⟨-, ⟨u, rfl⟩, rfl⟩
    exact hnear _ ((norm_ovalDisc_le hσ i (u : ℂ)).trans (by norm_num))
  refine ⟨φ, hφ, hinj, fun v => hcl D ▸ hlow v, fun i => (hl i).mono_left hsub,
    fun i => (hu i).mono_left hsub, hw.mono_left hsub, ?_, ?_, hw', _, _, ψ.symm 0,
    union_subset (hoval (by norm_num) 1) (hoval (by norm_num) 2), ?_, hl', hu'⟩
  · rw [← hcl, ← hcl]
    have key : ∀ S : Set M.carrier, closure S \ φ '' Metric.closedBall 0 1 =
        closure (S \ φ '' Metric.closedBall 0 1) \ φ '' Metric.closedBall 0 1 := fun S =>
      Subset.antisymm (fun x hx => ⟨by
        have := hC.isOpen_compl.inter_closure (t := S) ⟨hx.2, hx.1⟩
        rwa [inter_comm, ← sdiff_eq] at this, hx.2⟩)
        (sdiff_subset_sdiff_left (closure_mono sdiff_subset))
    rw [key, hout', ← key]
  · exact ext fun x => and_congr_left fun hx => not_iff_not.1 (hout x hx)
  · rw [← ψ.symm.injOn.image_inter (range_ovalLoop_subset hψ (by norm_num) 1)
      (range_ovalLoop_subset hψ (by norm_num) 2), BendLevel.inter_ovalLoop, image_singleton]

/-- **Stages stabilised at a bend.** A bend of a stage is an official stabilisation of its embedded
diagram. -/
theorem isLocalStabilisation_of_isBendStep [ConnectedSpace M.carrier] {A B : MOV.Stage M}
    (hA : MOV.IsSide A.side) (hB : MOV.IsSide B.side) (h : MOV.Stage.IsBendStep A B) :
    (ofStage A hA).IsLocalStabilisation (ofStage B hB) :=
  ((isBendStep_iff hA hB).1 h).isLocalStabilisation

end Published2.Links.DiagramStage
