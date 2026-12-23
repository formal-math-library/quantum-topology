/-
Surgery steps between stabilised diagrams, and sequences of surgery steps.
-/
import Canon.Lemmas.FurtherProofs.RibbonDiagrams.Proofs.CommonStabilisation
import Canon.Lemmas.FurtherProofs.RibbonDiagrams.SurgeryStep

/-!
# Surgery steps and stabilisations

A surgery step is kept by stabilisations next to the basepoint, as the disc of the connected sum
can be chosen off the circles of the step and off their moves.

## Main results

* `FurtherProofs.RibbonDiagrams.IsSurgeryStep.stabilised`: stabilising once.
* `FurtherProofs.RibbonDiagrams.IsSurgeryStep.isStabilisedLevel`: stabilising many times.
-/

noncomputable section

open Set Function Topology Metric
open scoped Manifold ContDiff

namespace FurtherProofs.RibbonDiagrams

open FloerAnalysis FloerAnalysis.MOV FloerAnalysis.Stab
open HeegaardFloer (AngleTorus velocity)

/-- An exchange off the coordinate disc is one on the connected sum. -/
theorem isDualExchange_modelCircles {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}
    {γ γ' : Fin D.d → Circle → D.Surface} {δ : Circle → AngleTorus} (hk : D.k = 1)
    (hc : (c.coord 0).target = ball 0 4) (hδ : IsTorusCircle δ)
    (hw : Disjoint (range D.w) (c.coord 0).source)
    (h : IsDualExchange (range D.w ∪ (c.coord 0).source) γ γ') :
    IsDualExchange (oldMap c '' range D.w) (modelCircles D c γ δ) (modelCircles D c γ' δ) := by
  obtain ⟨hb, hg, j, hj, ⟨p, hp⟩, hx⟩ := h
  have hsrc : ∀ {β : Fin D.d → Circle → D.Surface}, IsSystem (range D.w ∪ (c.coord 0).source) β →
      ∀ i t, β i t ∈ (oldMap c).source := fun h i t => by
    rw [oldMap_source]
    exact notMem_small_disc c fun hm => disjoint_left.1 (h.disjoint_avoid i) ⟨t, rfl⟩ (.inr hm)
  refine ⟨isSystem_modelCircles hk hc hδ hw hb, isSystem_modelCircles hk hc hδ hw hg, j.castSucc,
    fun i hi => ?_, ⟨oldMap c p, ?_⟩, fun s t hst => ?_⟩
  · revert hi
    refine Fin.lastCases (fun _ => ?_) (fun i hi => ?_) i
    · simp [modelCircles]
    · simp only [modelCircles, Fin.snoc_castSucc]
      rw [hj i fun h => hi (congrArg Fin.castSucc h)]
  · simp only [modelCircles, Fin.snoc_castSucc, range_comp]
    rw [← ((oldMap c).injOn.mono (union_subset (range_subset_iff.2 (hsrc hb j))
      (range_subset_iff.2 (hsrc hg j)))).image_inter subset_union_left subset_union_right, hp,
      image_singleton]
  · simp only [modelCircles, Fin.snoc_castSucc] at hst ⊢
    rw [velocity_oldMap_comp c (hsrc hb j), velocity_oldMap_comp c (hsrc hg j)]
    exact hx s t ((oldMap c).injOn (hsrc hb j s) (hsrc hg j t) hst)

variable {D D' D₁ D₁' : PointedDiagram} {r : ℕ}

/-- A surgery step keeps the number of basepoints. -/
theorem IsSurgeryStep.k_eq (h : IsSurgeryStep D D') : D.k = D'.k := by
  obtain ⟨-, φ, -, -, -, hw, -⟩ := h
  exact k_eq_of_image φ.injective.injOn hw

/-- **Stabilisations next to the basepoint keep surgery steps.** -/
theorem IsSurgeryStep.stabilised (hk : D.k = 1) (h : IsSurgeryStep D D')
    (h₁ : IsNearStabilisation D D₁) (h₁' : IsNearStabilisation D' D₁') : IsSurgeryStep D₁ D₁' := by
  have hk' : D'.k = 1 := h.k_eq.symm.trans hk
  obtain ⟨hd, φ, b, g, hφ, hw, hl, hb, hx, hg⟩ := h
  obtain ⟨Tl, hTl, hTlw, hjl⟩ :=
    exists_systemsJoined_modelCircles (D := carriedDiagram hk hk' hd φ hw) hk' hl
  obtain ⟨Tb, hTb, hTbw, hjb⟩ :=
    exists_systemsJoined_modelCircles (D := carriedDiagram hk hk' hd φ hw) hk' hb
  obtain ⟨Tg, hTg, hTgw, hjg⟩ :=
    exists_systemsJoined_modelCircles (D := carriedDiagram hk hk' hd φ hw) hk' hg
  have hcl : IsClosed ((⋃ i, range (b i)) ∪ ⋃ i, range (g i)) :=
    (isClosed_iUnion_range hx.1).union (isClosed_iUnion_range hx.2.1)
  have hcw : Disjoint ((⋃ i, range (b i)) ∪ ⋃ i, range (g i)) (range D'.w) :=
    (disjoint_iUnion_left.2 hx.1.disjoint_avoid).union_left
      (disjoint_iUnion_left.2 hx.2.1.disjoint_avoid)
  obtain ⟨c, hc, hE, hE', hT, h, h'⟩ := exists_common_disc hk hk' hd hφ hw h₁ h₁'
    (((hTl.union hTb).union hTg).union hcl)
    (((hTlw.union_left hTbw).union_left hTgw).union_left hcw)
  obtain ⟨hT, hTbg⟩ := disjoint_union_right.1 hT
  obtain ⟨hT, hTg'⟩ := disjoint_union_right.1 hT
  obtain ⟨hTl', hTb'⟩ := disjoint_union_right.1 hT
  have hsw : Disjoint (c.coord 0).source (range D'.w) := hE.mono_right subset_union_right
  refine IsSurgeryStep.congr ?_ h h'
  refine ⟨rfl, Diffeomorph.refl 𝓘(ℝ, ℂ) (ModelSurface c) ∞,
    modelCircles (carriedDiagram hk hk' hd φ hw) c b torusUpper,
    modelCircles (carriedDiagram hk hk' hd φ hw) c g torusUpper,
    isOrientationPreservingOn_refl (modelDiagram (carriedDiagram hk hk' hd φ hw) c hc hE),
    image_id _, ?_, ?_, ?_, ?_⟩
  · have := hjl c hc (disjoint_union_right.2 ⟨hTl', hsw⟩) torusLower isTorusCircle_torusLower
    rw [← range_comp] at this
    exact this
  · have := hjb c hc (disjoint_union_right.2 ⟨hTb', hsw⟩) torusUpper isTorusCircle_torusUpper
    rw [← range_comp] at this
    exact this
  · have := isDualExchange_modelCircles (D := carriedDiagram hk hk' hd φ hw) hk' hc
      isTorusCircle_torusUpper hsw.symm ⟨isSystem_union hx.1 (disjoint_union_right.1 hTbg).1,
        isSystem_union hx.2.1 (disjoint_union_right.1 hTbg).2, hx.2.2⟩
    rw [← range_comp] at this
    exact this
  · have := hjg c hc (disjoint_union_right.2 ⟨hTg', hsw⟩) torusUpper isTorusCircle_torusUpper
    rw [← range_comp] at this
    exact this

/-- **Stabilising many times keeps surgery steps.** -/
theorem IsSurgeryStep.isStabilisedLevel (hk : D.k = 1) (h : IsSurgeryStep D D')
    (h₁ : IsStabilisedLevel r D D₁) (h₁' : IsStabilisedLevel r D' D₁') : IsSurgeryStep D₁ D₁' := by
  induction r generalizing D D' with
  | zero => exact h.congr (AreLevel.symm h₁) h₁'
  | succ r ih =>
    obtain ⟨E, hE, h₁⟩ := h₁
    obtain ⟨E', hE', h₁'⟩ := h₁'
    exact ih (hE.k_eq.symm.trans hk) (h.stabilised hk hE hE') h₁ h₁'

end FurtherProofs.RibbonDiagrams

end
