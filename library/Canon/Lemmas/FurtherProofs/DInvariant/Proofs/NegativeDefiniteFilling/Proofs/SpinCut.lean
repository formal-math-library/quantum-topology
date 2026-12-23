import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.ChernClass.ChernSquare
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Domain.Additive
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Domain.EndPieces
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Domain.Pullback
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.OneTwo
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Proofs.MovePunctures
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Proofs.PositiveFrame

/-!
# Cutting `Spin^c` structures

A structure of a gluing is represented by a pair without punctures on the seam, as the seam has no
interior.  Its pull-backs to the pieces have one field on the seam, read in the frame of the
bicollar, the fields of the pair on the two ends, and the pulled back first Chern classes, so
along rational homology spheres the squares add.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.endField_seam_of_isGluing`: the two fields on the seam.
* `FurtherProofs.DInvariant.FloerAnalysis.hasSpinCuts_of_isGluing`.
-/

open scoped Manifold ContDiff

open Set Function AlgebraicTopology

open FloerAnalysis.LoopSurgery FurtherProofs.DInvariant.FloerAnalysis.LoopSurgery

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis

open _root_.FloerAnalysis

open FurtherProofs.DInvariant

@[reducible] private def E3 : Type := EuclideanSpace ℝ (Fin 3)

@[reducible] private def E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {A B C : BordismB.ClosedOrientedManifold 3} {W₁ : BordismB A B} {W₂ : BordismB B C}
  {W : BordismB A C} {j₁ : W₁.carrier → W.carrier} {j₂ : W₂.carrier → W.carrier}
  (h : BordismB.IsGluing W₁ W₂ W j₁ j₂)

include h

/-- The seam has no interior. -/
theorem interior_seam_eq_empty :
    interior (range fun y => j₁ (W₁.outCollar (Manifold.halfLineMk 0, y))) = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨y, rfl⟩ := interior_subset hx
  let β := fun t : ℝ => BordismB.bicollar W₁ W₂ j₁ j₂ (t, y)
  have hβ : Continuous β :=
    h.contMDiff_bicollar.continuous.comp (continuous_id.prodMk continuous_const)
  have h0 : β 0 = j₁ (W₁.outCollar (Manifold.halfLineMk 0, y)) := by
    show BordismB.bicollar W₁ W₂ j₁ j₂ (0, y) = _
    rw [BordismB.IsGluing.bicollar_of_nonpos le_rfl, neg_zero]
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    ((isOpen_interior.preimage hβ).mem_nhds
      (show (0 : ℝ) ∈ β ⁻¹' interior (range fun y => j₁ (W₁.outCollar (Manifold.halfLineMk 0, y)))
        by rw [mem_preimage, h0]; exact hx))
  obtain ⟨y', hy'⟩ := interior_subset (hball (show r / 2 ∈ Metric.ball (0 : ℝ) r by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith))
  simp only [β] at hy'
  rw [h.bicollar_of_nonneg (by positivity)] at hy'
  obtain ⟨y'', -, hy''⟩ := (h.eq_iff _ _).1 hy'
  have := congrArg Manifold.halfLineCoord (Prod.mk.inj (W₂.injective_inCollar hy'')).1
  rw [Manifold.halfLineCoord_mk_of_nonneg (by positivity),
    Manifold.halfLineCoord_mk_of_nonneg le_rfl] at this
  linarith

/-- **The pull-backs of a structure of a gluing have one field on the seam.** -/
theorem endField_seam_of_isGluing {e : ∀ y : B.carrier, E3 →L[ℝ] TangentSpace (𝓡 3) y}
    (he : IsPositiveFrame B.orientation e)
    (J : ∀ x : W.carrier, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x) :
    endField (fun y => W₁.outCollar (Manifold.halfLineMk 0, y)) e
        (fun y => collarFrame 1 W₁.outCollar e (Manifold.halfLineMk 0, y)) (pullbackJ j₁ J) =
      endField (fun y => W₂.inCollar (Manifold.halfLineMk 0, y)) e
        (fun y => collarFrame (-1) W₂.inCollar e (Manifold.halfLineMk 0, y))
        (pullbackJ j₂ J) := by
  funext y
  refine congrArg (e y) (congrArg upright ?_)
  set x := BordismB.bicollar W₁ W₂ j₁ j₂ (0, y) with hx
  have h0 : Manifold.halfLineCoord (Manifold.halfLineMk 0) = 0 :=
    Manifold.halfLineCoord_mk_of_nonneg le_rfl
  have hA := (isTubeReading_bicollar h he).comp
    (g := fun y => ((0 : ℝ), y)) (continuous_const.prodMk continuous_id)
  have hx₁ : j₁ (W₁.outCollar (Manifold.halfLineMk 0, y)) = x := by
    rw [hx, BordismB.IsGluing.bicollar_of_nonpos le_rfl, neg_zero]
  have hx₂ : j₂ (W₂.inCollar (Manifold.halfLineMk 0, y)) = x := by
    rw [hx, h.bicollar_of_nonneg le_rfl]
  have key : ∀ s, s = (0 : ℝ) → ∀ v, (bicollarFrame W₁ W₂ j₁ j₂ e (s, y) v : E4) =
      bicollarFrame W₁ W₂ j₁ j₂ e ((0 : ℝ), y) v := fun s hs v => by rw [hs]
  have keyJ : ∀ z, z = x → ∀ u : E4,
      ((J z : E4 →L[ℝ] E4) u : E4) = (J x : E4 →L[ℝ] E4) u := fun z hz u => by rw [hz]
  let p : EuclideanHalfSpace 1 × B.carrier := (Manifold.halfLineMk 0, y)
  let L₁ : E4 →L[ℝ] E4 := mfderiv (𝓡∂ 4) (𝓡∂ 4) j₁ (W₁.outCollar p)
  let L₂ : E4 →L[ℝ] E4 := mfderiv (𝓡∂ 4) (𝓡∂ 4) j₂ (W₂.inCollar p)
  have hL₁ : ∀ v, L₁ (collarFrame 1 W₁.outCollar e p v) =
      (bicollarFrame W₁ W₂ j₁ j₂ e ((0 : ℝ), y) v : E4) := fun v =>
    (mfderiv_left_collarFrame h p v).trans (key (-Manifold.halfLineCoord p.1)
      (show -Manifold.halfLineCoord (Manifold.halfLineMk 0) = 0 by rw [h0, neg_zero]) v)
  have hL₂ : ∀ v, L₂ (collarFrame (-1) W₂.inCollar e p v) =
      (bicollarFrame W₁ W₂ j₁ j₂ e ((0 : ℝ), y) v : E4) := fun v =>
    (mfderiv_right_collarFrame h p v).trans (key (Manifold.halfLineCoord p.1) h0 v)
  have hJ₁ : ∀ u, (J x : E4 →L[ℝ] E4) (L₁ u) = L₁ (pullbackJ j₁ J (W₁.outCollar p) u) := fun u =>
    (keyJ _ hx₁ (L₁ u)).symm.trans (mfderiv_pullbackJ h.preserves_left J _ u).symm
  have hJ₂ : ∀ u, (J x : E4 →L[ℝ] E4) (L₂ u) = L₂ (pullbackJ j₂ J (W₂.inCollar p) u) := fun u =>
    (keyJ _ hx₂ (L₂ u)).symm.trans (mfderiv_pullbackJ h.preserves_right J _ u).symm
  exact (tubeRead_eq_of_intertwine (J' := J x)
    (isEndFrame_outEnd W₁ (Manifold.halfLineMk 0) he).reading hA y L₁ hL₁ hJ₁).symm.trans
    (tubeRead_eq_of_intertwine (J' := J x)
      (isEndFrame_inEnd W₂ (Manifold.halfLineMk 0) he).reading hA y L₂ hL₂ hJ₂)

/-- **Structures of a gluing along rational homology spheres cut at the seam**, and their squares
and the second Betti numbers add. -/
theorem hasSpinCuts_of_isGluing (hA : Manifold3.IsRationalHomologySphere (𝓡 3) A.carrier)
    (hB : Manifold3.IsRationalHomologySphere (𝓡 3) B.carrier)
    (hC : Manifold3.IsRationalHomologySphere (𝓡 3) C.carrier) : HasSpinCuts W₁ W₂ W := by
  refine ⟨finrank_eq_add_of_isGluing h hB hA, ?_⟩
  have : ConnectedSpace A.carrier := hA.2.2.2.2.1
  have : ConnectedSpace B.carrier := hB.2.2.2.2.1
  have : ConnectedSpace C.carrier := hC.2.2.2.2.1
  rintro _ t t'' q ha hc ⟨S₀, c, d, rfl, hc', hd, hq⟩
  obtain ⟨S, hS, hSK⟩ := S₀.exists_spinC_eq_disjoint (interior_seam_eq_empty h)
  rw [← hS] at ha hc
  replace hc' := (AlmostComplexPair.isChernClass_iff_of_spinC_eq hS c).2 hc'
  obtain ⟨eA, heA⟩ := exists_isPositiveFrame A
  obtain ⟨eB, heB⟩ := exists_isPositiveFrame B
  obtain ⟨eC, heC⟩ := exists_isPositiveFrame C
  have hz : (0 : EuclideanHalfSpace 1) = Manifold.halfLineMk 0 :=
    Subtype.ext (PiLp.ext fun i => by fin_cases i; simp [Manifold.halfLineMk]; rfl)
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := by rw [← hz]; rfl
  have hP₁ : ∀ w, j₁ w ∈ S.punctures → (𝓡∂ 4).IsInteriorPoint w := fun w hw => by
    refine ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => ?_
    refine ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1 (S.isInterior _ hw)
      ((h.left_mem_boundary_iff w).2 ⟨hb, fun hm => hSK _ hw ?_⟩)
    obtain ⟨y, rfl⟩ := (BordismB.IsGluing.mem_outSeam_iff W₁ w).1 hm
    exact ⟨y, rfl⟩
  have hP₂ : ∀ w, j₂ w ∈ S.punctures → (𝓡∂ 4).IsInteriorPoint w := fun w hw => by
    refine ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => ?_
    refine ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1 (S.isInterior _ hw)
      ((h.right_mem_boundary_iff w).2 ⟨hb, fun hm => hSK _ hw ?_⟩)
    obtain ⟨y, rfl⟩ := (BordismB.IsGluing.mem_inSeam_iff W₂ w).1 hm
    exact ⟨y, (h.eq_iff _ _).2 ⟨y, rfl, rfl⟩⟩
  let S₁ : AlmostComplexPair W₁.orientation :=
    S.pullback h.preserves_left h.injective_left h.contMDiff_left hP₁
  let S₂ : AlmostComplexPair W₂.orientation :=
    S.pullback h.preserves_right h.injective_right h.contMDiff_right hP₂
  obtain ⟨r₁, r₂, hW, hr₁, hr₂⟩ := exists_isCupSquare_pieces h hB hA hC d
  refine ⟨S₁.spinC, S₂.spinC, Manifold.VectorFieldClass.mk _
      ((isEndFrame_outEnd W₁ (Manifold.halfLineMk 0) heB).isRelativeVectorField_endField
        (isBoundaryPiece_outEnd W₁ h0) S₁),
    r₁, r₂, ?_, ?_, ?_, ?_,
    ⟨S₁, _, _, rfl, hc'.pullback h.preserves_left, hd.map _, hr₁⟩,
    ⟨S₂, _, _, rfl, hc'.pullback h.preserves_right, hd.map _, hr₂⟩,
    hq.unique (isRelativeRestrictionBijective_bordism W hA hC) hW⟩
  · refine ((isEndFrame_inEnd W₁ 0 heA).restrictsTo_iff (isBoundaryPiece_inEnd W₁ rfl) S₁ t).2 ?_
    rw [((isEndFrame_inEnd W 0 heA).restrictsTo_iff (isBoundaryPiece_inEnd W rfl) S t).1 ha]
    congr 1
    exact endField_inEnd_of_isGluing h heA S.J S₁.J fun y v =>
      (mfderiv_pullbackJ h.preserves_left S.J _ v).symm
  · rw [hz]
    exact ((isEndFrame_outEnd W₁ _ heB).restrictsTo_iff (isBoundaryPiece_outEnd W₁ h0) S₁ _).2 rfl
  · rw [hz]
    refine ((isEndFrame_inEnd W₂ _ heB).restrictsTo_iff (isBoundaryPiece_inEnd W₂ h0) S₂ _).2 ?_
    congr 1
    exact endField_seam_of_isGluing h heB S.J
  · refine ((isEndFrame_outEnd W₂ 0 heC).restrictsTo_iff
      (isBoundaryPiece_outEnd W₂ rfl) S₂ t'').2 ?_
    rw [((isEndFrame_outEnd W 0 heC).restrictsTo_iff (isBoundaryPiece_outEnd W rfl) S t'').1 hc]
    congr 1
    exact endField_outEnd_of_isGluing h heC S.J S₂.J fun y v =>
      (mfderiv_pullbackJ h.preserves_right S.J _ v).symm

end FurtherProofs.DInvariant.FloerAnalysis

end
