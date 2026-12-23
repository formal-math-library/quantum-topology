/-
The map of the isotopy between two diagrams near a third.
-/
import Canon.Lemmas.FloerLinks.SmallMove.MatchedMap
import Canon.Lemmas.FloerLinks.SmallMove.MovedFoam
import Canon.Lemmas.FloerLinks.SmallMove.Pieces
import Canon.Lemmas.FoamCategories.Lasagna.CarriedDiagram
import Canon.Lemmas.FoamCategories.Lasagna.RenumberMap

/-!
# Maps of small moves

Two uncoloured diagrams whose segments correspond to those of one diagram, all ends near theirs,
are joined by an isotopy of the plane with a map: its trace on every resolution is the moved
straight foam.

* `FloerLinks.SmallMove.carriesDiagram_of_plain`: when an isotopy carries a diagram.
* `FloerLinks.SmallMove.exists_isTracingMap_smallMove_plain`: the map, with what the isotopy
  does to the segments.
-/

noncomputable section

open Set AffineMap GlFoam FoamCat

namespace FloerLinks.SmallMove

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {D : DrawnDiagram}

/-- An isotopy whose last map takes the ends of segments and, affinely, the plain segments to the
corresponding ones carries the one diagram onto the other. -/
theorem carriesDiagram_of_plain {D' : DrawnDiagram} {ψ : PlaneIsotopy}
    {ε : Fin D.numEdges ≃ Fin D'.numEdges} {σ : Fin D.numCrossings ≃ Fin D'.numCrossings}
    (h : IsCarrying (ψ.toFun 1).toEquiv ε σ)
    (hline : ∀ e, D.IsPlain e → ∀ u ∈ Icc (0 : ℝ) 1,
      ψ.toFun 1 (lineMap (D.tail e) (D.head e) u) = lineMap (D'.tail (ε e)) (D'.head (ε e)) u) :
    CarriesDiagram D D' ψ σ := by
  refine ⟨fun c => ?_, h.positive, ?_,
    fun e e' he he' s t s' t' hs ht hs' ht' h₁ h₂ hst => ?_⟩
  · rw [h.over, h.under]
    exact ⟨h.tail _, h.head _, h.tail _, h.head _⟩
  · have himage : ∀ e, D.IsPlain e → ψ.toFun 1 '' segment ℝ (D.tail e) (D.head e) =
        segment ℝ (D'.tail (ε e)) (D'.head (ε e)) := fun e he => by
      rw [segment_eq_image_lineMap, segment_eq_image_lineMap, image_image]
      exact image_congr fun u hu => hline e he u hu
    simp only [plainSupport, image_iUnion₂]
    ext x
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
    refine ⟨fun ⟨e, he, hx⟩ => ⟨ε e, (h.isPlain_iff e).2 he, himage e he ▸ hx⟩,
      fun ⟨e', he, hx⟩ => ?_⟩
    obtain ⟨e, rfl⟩ := ε.surjective e'
    exact ⟨e, (h.isPlain_iff e).1 he, (himage e ((h.isPlain_iff e).1 he)).symm ▸ hx⟩
  · rw [hline e he s hs] at h₁
    rw [hline e he t ht] at h₂
    obtain rfl : ε e = e' := eq_of_lineMap_eq_lineMap he' hs ht hs' ht' hst h₁ h₂
    have hinj := lineMap_injective ℝ (D'.tail_ne_head (ε e))
    exact hinj h₁ ▸ hinj h₂ ▸ hst

/-- **Small moves.**  Any two uncoloured diagrams with the segments and crossings of `D`, their
ends near those in `D`, are joined by an isotopy of the plane with a map; at time one it takes
tail to tail and head to head and is affine on the plain segments. -/
theorem exists_isTracingMap_smallMove_plain (hD : D.IsUncoloured) (N : ℕ) :
    ∃ η > 0, ∀ (D₁ D₂ : DrawnDiagram), D₁.IsUncoloured → D₂.IsUncoloured →
      ∀ (ε₁ : Fin D.numEdges ≃ Fin D₁.numEdges) (σ₁ : Fin D.numCrossings ≃ Fin D₁.numCrossings)
        (ε₂ : Fin D.numEdges ≃ Fin D₂.numEdges) (σ₂ : Fin D.numCrossings ≃ Fin D₂.numCrossings),
      (∀ c, D₁.overEdge (σ₁ c) = ε₁ (D.overEdge c)) →
      (∀ c, D₁.underEdge (σ₁ c) = ε₁ (D.underEdge c)) →
      (∀ e, ‖D₁.tail (ε₁ e) - D.tail e‖ < η ∧ ‖D₁.head (ε₁ e) - D.head e‖ < η) →
      (∀ c, D₂.overEdge (σ₂ c) = ε₂ (D.overEdge c)) →
      (∀ c, D₂.underEdge (σ₂ c) = ε₂ (D.underEdge c)) →
      (∀ e, ‖D₂.tail (ε₂ e) - D.tail e‖ < η ∧ ‖D₂.head (ε₂ e) - D.head e‖ < η) →
      ∃ (ψ : PlaneIsotopy) (F : GradedChainMap N D₁ D₂ 0),
        IsTracingMap ψ (σ₁.symm.trans σ₂) F ∧
        (∀ e, ψ.toFun 1 (D₁.tail (ε₁ e)) = D₂.tail (ε₂ e) ∧
          ψ.toFun 1 (D₁.head (ε₁ e)) = D₂.head (ε₂ e)) ∧
        ∀ e, D.IsPlain e → ∀ u ∈ Icc (0 : ℝ) 1,
          ψ.toFun 1 (lineMap (D₁.tail (ε₁ e)) (D₁.head (ε₁ e)) u) =
            lineMap (D₂.tail (ε₂ e)) (D₂.head (ε₂ e)) u := by
  classical
  choose ρr hρr hfoam using fun r : D.State => exists_movedFoam (D.resolution r)
  obtain ⟨ρ, hρ, hρle⟩ : ∃ ρ > 0, ∀ r, ρ ≤ ρr r := by
    rcases isEmpty_or_nonempty D.State with hE | hE
    · exact ⟨1, one_pos, isEmptyElim⟩
    · obtain ⟨r₀, hr₀⟩ := Finite.exists_min ρr
      exact ⟨ρr r₀, hρr r₀, hr₀⟩
  obtain ⟨η, hη, hcarrier⟩ := exists_carrier hD hρ
  refine ⟨η, hη, fun D₁ D₂ hD₁ hD₂ ε₁ σ₁ ε₂ σ₂ ho₁ hu₁ hc₁ ho₂ hu₂ hc₂ => ?_⟩
  obtain ⟨π, ψ, hlow, hhigh, h₁, h₂, hpiece⟩ :=
    hcarrier D₁ D₂ ε₁ σ₁ ε₂ σ₂ ho₁ hu₁ hc₁ ho₂ hu₂ hc₂
  have h := IsCarrying.between h₁ h₂ hD hD₁
  have hline : ∀ e, D.IsPlain e → ∀ u ∈ Icc (0 : ℝ) 1,
      ψ.toFun 1 (lineMap (D₁.tail (ε₁ e)) (D₁.head (ε₁ e)) u) =
        lineMap (D₂.tail (ε₂ e)) (D₂.head (ε₂ e)) u := fun e he u hu => by
    obtain ⟨-, hfan, -⟩ := hpiece (.inl e) fun e' h' => by cases h'; exact he
    have := hfan.apply_one hu
    change ψ.toFun 1 (lineMap (π (D.tail e)) (π (D.head e)) u) =
      lineMap (ψ.toFun 1 (π (D.tail e))) (ψ.toFun 1 (π (D.head e))) u at this
    rwa [show π (D.tail e) = _ from h₁.tail e, show π (D.head e) = _ from h₁.head e,
      show ψ.toFun 1 (D₁.tail (ε₁ e)) = _ from (congrArg (ψ.toFun 1) (h₁.tail e)).symm.trans
        (h₂.tail e),
      show ψ.toFun 1 (D₁.head (ε₁ e)) = _ from (congrArg (ψ.toFun 1) (h₁.head e)).symm.trans
        (h₂.head e)] at this
  have hcarry : CarriesDiagram D₁ D₂ ψ (σ₁.symm.trans σ₂) :=
    carriesDiagram_of_plain h fun e he u hu => by
      obtain ⟨e, rfl⟩ := ε₁.surjective e
      simpa using hline e ((h₁.isPlain_iff e).1 he) u hu
  let φ := fun r : D.State => (h₁.resolutionEquiv hD hD₁ N r).symm ≪≫ₗ
    (IsSubdivision.refl (D.resolution r)).stateSpaceEquiv (N := N) (k := ℤ) ≪≫ₗ
      h₂.resolutionEquiv hD hD₂ N r
  have hseg : ∀ r i, ∀ e, D.pieceAt r i = .inl e → D.IsPlain e := fun r i e he =>
    D.isPlain_of_present r (he ▸ D.pieceThickness_pieceAt r i)
  have htrace : ∀ r, ∃ W : FoamBetween (D₁.resolution (h₁.codeMatch.stateEquiv hD hD₁ r))
      (D₂.resolution (h₂.codeMatch.stateEquiv hD hD₂ r)),
      IsTraceFoam ψ W ∧ StateSpace.foamMap N ℤ W = (φ r).toLinearMap := by
    intro r
    obtain ⟨W, hW, hmap⟩ := hfoam r _ _ π.toEquiv ψ hlow hhigh
      (fun i => (hpiece _ (hseg r i)).1) (fun i => (hpiece _ (hseg r i)).2.1)
      (fun i v hv => ⟨((hpiece _ (hseg r i)).2.2 v hv).1.trans_le (hρle r),
        ((hpiece _ (hseg r i)).2.2 v hv).2.trans_le (hρle r)⟩)
      (h₁.isRenaming_resolution hD hD₁ r) (h₂.isRenaming_resolution hD hD₂ r)
    refine ⟨W, hW, LinearMap.ext fun x => ?_⟩
    have := LinearMap.congr_fun (hmap N (DrawnDiagram.isDualWeb_resolution D N r)
      (DrawnDiagram.isDualWeb_resolution D₁ N _) (DrawnDiagram.isDualWeb_resolution D₂ N _))
      ((h₁.resolutionEquiv hD hD₁ N r).symm x)
    change StateSpace.foamMap N ℤ W
      (h₁.resolutionEquiv hD hD₁ N r ((h₁.resolutionEquiv hD hD₁ N r).symm x)) = _ at this
    rw [LinearEquiv.apply_symm_apply] at this
    exact this
  have hstep : ∀ (c : Fin D.numCrossings) (r r' : D.State) (hs : D.IsStepAt c r r'),
      (StateSpace.foamMap N ℤ
        (D₂.stepFoam ((h₂.codeMatch.isStepAt_iff hD hD₂ c r r').2 hs))).comp (φ r).toLinearMap =
      (φ r').toLinearMap.comp (StateSpace.foamMap N ℤ
        (D₁.stepFoam ((h₁.codeMatch.isStepAt_iff hD hD₁ c r r').2 hs))) := by
    intro c r r' hs
    refine LinearMap.ext fun x => ?_
    obtain ⟨x, rfl⟩ := (h₁.resolutionEquiv hD hD₁ N r).surjective x
    have a₁ := LinearMap.congr_fun (h₁.foamMap_stepFoam_resolutionEquiv hD hD₁ N c r r' hs) x
    have a₂ := LinearMap.congr_fun (h₂.foamMap_stepFoam_resolutionEquiv hD hD₂ N c r r' hs)
      ((IsSubdivision.refl (D.resolution r)).stateSpaceEquiv (N := N) (k := ℤ) x)
    have a₀ := LinearMap.congr_fun (FoamCat.foamMap_stepFoam_comm hD N
      (IsSubdivision.refl (D.resolution r)) (IsSubdivision.refl (D.resolution r')) rfl Iff.rfl
      hs hs) x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at a₀ a₁ a₂
    simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply, a₁]
    rw [a₂, a₀]
  have hpart : ∀ r j, (StateSpace.part N ℤ
      (D₁.resolution (h₁.codeMatch.stateEquiv hD hD₁ r)) j).map
        ((φ r).toLinearMap.restrictScalars ℤ) =
      StateSpace.part N ℤ (D₂.resolution (h₂.codeMatch.stateEquiv hD hD₂ r)) j := by
    intro r j
    set s := (IsSubdivision.refl (D.resolution r)).stateSpaceEquiv (N := N) (k := ℤ) with hs
    rw [← map_part_renameEquiv (DrawnDiagram.isDualWeb_resolution D N r)
      (DrawnDiagram.isDualWeb_resolution D₁ N _) (h₁.isRenaming_resolution hD hD₁ r) j,
      ← map_part_renameEquiv (DrawnDiagram.isDualWeb_resolution D N r)
      (DrawnDiagram.isDualWeb_resolution D₂ N _) (h₂.isRenaming_resolution hD hD₂ r) j]
    refine Submodule.ext fun y => ⟨?_, ?_⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨s x, ((IsSubdivision.refl (D.resolution r)).stateSpaceEquiv_mem_part_iff x j).2 hx,
        ?_⟩
      show h₂.resolutionEquiv hD hD₂ N r (s x) = φ r (h₁.resolutionEquiv hD hD₁ N r x)
      simp only [φ, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
      rfl
    · rintro ⟨x, hx, rfl⟩
      refine ⟨h₁.resolutionEquiv hD hD₁ N r (s.symm x), ⟨s.symm x,
        ((IsSubdivision.refl (D.resolution r)).stateSpaceEquiv_mem_part_iff (s.symm x) j).1
          (by rw [← hs, s.apply_symm_apply]; exact hx), rfl⟩, ?_⟩
      show φ r (h₁.resolutionEquiv hD hD₁ N r (s.symm x)) = h₂.resolutionEquiv hD hD₂ N r x
      simp only [φ, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, ← hs,
        s.apply_symm_apply]
  obtain ⟨F, hF⟩ := exists_isTracingMap_of_matches h₁.codeMatch h₂.codeMatch h.codeMatch
    (fun c => congrArg σ₂ (σ₁.symm_apply_apply c)) hD hD₁ hD₂ ψ hcarry φ htrace hstep hpart
  exact ⟨ψ, F, hF, fun e => ⟨(congrArg (ψ.toFun 1) (h₁.tail e)).symm.trans (h₂.tail e),
    (congrArg (ψ.toFun 1) (h₁.head e)).symm.trans (h₂.head e)⟩, hline⟩

end FloerLinks.SmallMove
