/-
Closed births, deaths and saddles with the marks of their frames.
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedSteps.Box
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedSteps.Circle
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedSteps.Saddle
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Marks.Matched

/-!
# The marks of closed births, deaths and saddles

A birth, a death or a saddle between two frames of a movie of tangles, closed by the mirror image of
one frame, is one of links, in the same region of the plane.  Off this region the closed frames have
the same marks.

## Main results

* `FurtherTheorems.TangleCobordism.exists_markedBirth`,
  `FurtherTheorems.TangleCobordism.exists_markedDeath`,
  `FurtherTheorems.TangleCobordism.exists_markedSaddle`.
-/

open Set KhovanovRozansky FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleCobordism

open TangleB (proj planeEquiv)

/-- A round disc in the coordinates of Euclidean space. -/
theorem image_openDisc {c : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ) :
    planeEquiv '' openDisc c ρ = Metric.ball (planeEquiv c) ρ := by
  ext x
  obtain ⟨p, rfl⟩ := planeEquiv.surjective x
  rw [planeEquiv.injective.mem_set_image, Metric.mem_ball, dist_eq_norm,
    ← pow_lt_pow_iff_left₀ (norm_nonneg _) hρ.le two_ne_zero, norm_planeEquiv_sub_sq]
  rfl

/-- An open round disc lies in the closed one. -/
theorem openDisc_subset (c : ℝ × ℝ) (ρ : ℝ) : openDisc c ρ ⊆ disc c ρ := fun p h =>
  show (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 ≤ ρ ^ 2 from le_of_lt h

/-- An affine square in the coordinates of Euclidean space. -/
theorem image_square (e : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)) :
    planeEquiv '' (e '' Icc (-1, -1) (1, 1)) = euclideanAffine e '' Knot.unitSquare := by
  have h : planeEquiv '' Icc (-1, -1) (1, 1) = Knot.unitSquare := by
    ext x
    obtain ⟨p, rfl⟩ := planeEquiv.surjective x
    rw [planeEquiv.injective.mem_set_image]
    simp only [Knot.unitSquare, mem_ofPred_eq, TangleB.planeEquiv_apply_zero,
      TangleB.planeEquiv_apply_one, abs_le, mem_Icc, Prod.le_def]
    tauto
  rw [← h, image_image, image_image]
  exact image_congr fun p _ => (euclideanAffine_planeEquiv e p).symm

/-- An open square is the interior of the closed one. -/
theorem square_eq_interior :
    (Ioo (-1) 1 ×ˢ Ioo (-1) 1 : Set (ℝ × ℝ)) = interior (Icc (-1, -1) (1, 1)) := by
  rw [← Icc_prod_Icc, interior_prod_eq, interior_Icc]

/-- An open affine square in the coordinates of Euclidean space. -/
theorem image_openSquare (e : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ)) :
    planeEquiv '' (e '' (Ioo (-1) 1 ×ˢ Ioo (-1) 1)) =
      interior (euclideanAffine e '' Knot.unitSquare) := by
  rw [← image_square, square_eq_interior]
  exact (congrArg _ ((AffineEquiv.toContinuousAffineEquiv e).toHomeomorph.image_interior _)).trans
    (planeEquiv.toHomeomorph.image_interior _)

/-- Frames that agree off a region, read backwards. -/
theorem agreeOff_of_flip {a b : ℕ} {ε : Fin a ⊕ Fin b → Bool} {G G' : Frame ε}
    {R : G.diagram.Mark → G'.diagram.Mark → Prop} {U V : Set (ℝ × ℝ)}
    (h : AgreeOff G' G (flip R) U V) : AgreeOff G G' R ∅ V :=
  ⟨fun x y => (h.1 y x).trans
    ⟨fun h1 => ⟨h1.1.symm, h1.1 ▸ h1.2⟩, fun h1 => ⟨h1.1.symm, h1.1 ▸ h1.2⟩⟩,
    h.2.2.1, h.2.1, fun _ _ h1 => h1.1.elim⟩

variable {a b : ℕ} {ε : Fin a ⊕ Fin b → Bool} {F G G' : Frame ε}
  {X Y : Σ P : Diagram.PD, P.Orientation} {K : Knot.Frame X} {K' : Knot.Frame Y} {ι ι' : Type*}
  [Finite ι] [Finite ι'] {M : PlacedMarks (framePlacement K) ι}
  {M' : PlacedMarks (framePlacement K') ι'} {c : ClosureDatum F.diagram G.diagram M.linkMarking}
  {c' : ClosureDatum F.diagram G'.diagram M'.linkMarking} {A : Set ((ℝ × ℝ × ℝ) × ℝ)} {r t : ℝ}
  {R : G.diagram.Mark → G'.diagram.Mark → Prop} {E : Knot.LinkCobordism K.link K'.link}

/-- The closed birth of a circle, with marks. -/
theorem exists_markedBirth (hM : IsClosedMarks M c) (hM' : IsClosedMarks M' c')
    (hE : IsClosedPart F.tangle A r t E) (hA : StaysInBox F.tangle.width F.tangle.height A)
    (hw : G.tangle.width = F.tangle.width) (hh : G.tangle.height = F.tangle.height)
    (h : IsCircleStep A G G' r t R (· < ·)) :
    ∃ (hR : IsMarkMatching R) (p : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) (s : Knot.MovieStep X Y),
      s.kind = .birth ∧ IsBirthStepIn K K' E s p ρ ∧
      MarksMatchedOff M M' (c.matchMarks c' hR) (Metric.ball p ρ) ∧
      ∃! x, planePoint K' (M'.mark (M'.linkIndex x)) ∈ Metric.ball p ρ := by
  obtain ⟨p, ρ, s, hs, h1, h2, h3, h4⟩ :=
    exists_isBirthStep (F := K) (F' := K') (hasRays F.isPlaced.1) hA hw hh hE h
  have hρ : 0 < ρ := let ⟨_, _, _, h, _⟩ := h1; h
  rw [show G.rectangle = F.rectangle by rw [Frame.rectangle, hw, hh]; rfl] at h2
  have h5 := (openDisc_subset p ρ).trans h2
  have hR := isMarkMatching_of_agreeOff hM hM' h5 h3
  refine ⟨hR, planeEquiv p, ρ, s, hs, h1, ?_, ?_⟩ <;> rw [← image_openDisc hρ]
  · exact marksMatchedOff hM hM' h5 h3 hR
  · exact hM'.existsUnique_mark h5 h4

/-- The closed death of a circle, with marks. -/
theorem exists_markedDeath (hM : IsClosedMarks M c) (hM' : IsClosedMarks M' c')
    (hE : IsClosedPart F.tangle A r t E) (hA : StaysInBox F.tangle.width F.tangle.height A)
    (hw : G'.tangle.width = F.tangle.width) (hh : G'.tangle.height = F.tangle.height)
    (h : IsCircleStep A G' G r t (flip R) (· > ·)) :
    ∃ (hR : IsMarkMatching R) (p : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) (s : Knot.MovieStep X Y),
      s.kind = .death ∧ IsDeathStepIn K K' E s p ρ ∧
      MarksMatchedOff M M' (c.matchMarks c' hR) (Metric.ball p ρ) ∧
      ∃! x, planePoint K (M.mark (M.linkIndex x)) ∈ Metric.ball p ρ := by
  obtain ⟨p, ρ, s, hs, h1, h2, h3, h4⟩ :=
    exists_isDeathStep (F := K) (F' := K') (hasRays F.isPlaced.1) hA hw hh hE h
  have hρ : 0 < ρ := let ⟨_, _, _, h, _⟩ := h1; h
  rw [show G'.rectangle = F.rectangle by rw [Frame.rectangle, hw, hh]; rfl] at h2
  have h5 := (openDisc_subset p ρ).trans h2
  have hR := isMarkMatching_of_agreeOff hM hM' h5 (agreeOff_of_flip h3)
  refine ⟨hR, planeEquiv p, ρ, s, hs, h1, ?_, ?_⟩ <;> rw [← image_openDisc hρ]
  · exact marksMatchedOff hM hM' h5 (agreeOff_of_flip h3) hR
  · exact hM.existsUnique_mark h5 h4

/-- The closed saddle, with marks. -/
theorem exists_markedSaddle (hM : IsClosedMarks M c) (hM' : IsClosedMarks M' c')
    (hE : IsClosedPart F.tangle A r t E) (hA : StaysInBox F.tangle.width F.tangle.height A)
    (hw : G.tangle.width = F.tangle.width) (hh : G.tangle.height = F.tangle.height)
    (h : FurtherTheorems.TangleMovie.IsSaddleStep A G G' r t R) :
    ∃ (hR : IsMarkMatching R) (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
      (s : Knot.MovieStep X Y), s.kind = .saddle ∧ IsSaddleStepIn K K' E s e ∧
      MarksAgreeOff M M' (c.matchMarks c' hR) (e '' Knot.unitSquare)
        (interior (e '' Knot.unitSquare)) := by
  obtain ⟨e, s, hs, h1, h2, h3, h4, h5⟩ :=
    exists_isSaddleStep (F := K) (F' := K') (hasRays F.isPlaced.1) hA hw hh hE h
  rw [show G.rectangle = F.rectangle by rw [Frame.rectangle, hw, hh]; rfl] at h2
  have h6 : e '' (Ioo (-1) 1 ×ˢ Ioo (-1) 1) ⊆ e '' Icc (-1, -1) (1, 1) :=
    image_mono (square_eq_interior ▸ interior_subset)
  have hR := isMarkMatching_of_agreeOff hM hM' (h6.trans h2) h3
  refine ⟨hR, euclideanAffine e, s, hs, h1, ?_⟩
  rw [← image_openSquare, ← image_square]
  exact marksAgreeOff hM hM' h2 h6 h3 hR h4 h5

end FurtherTheorems.TangleCobordism
