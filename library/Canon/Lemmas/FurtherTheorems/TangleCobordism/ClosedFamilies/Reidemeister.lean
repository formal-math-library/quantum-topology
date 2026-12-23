/-
Closed Reidemeister moves.
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedFamilies.Ends
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedFamilies.Generic
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedFamilies.Isotopy
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedFamilies.Moves
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Disc
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Marks.ClosedMarks
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Marks.SameCurves

/-!
# Closed Reidemeister moves

A Reidemeister move between two frames of a movie of tangles, closed by the mirror image of a frame,
is a Reidemeister move of links.  The closed frames need not be run alike outside the disc of the
move, since the components of the two tangles may have different numbers.  So the move leads to the
second frame with the numbers of the first one, and a rest follows.

## Main results

* `FurtherTheorems.TangleCobordism.exists_closedReidemeister`
-/

open Set Diagram
open scoped Manifold ContDiff Topology

namespace FurtherTheorems.TangleCobordism

open TangleB (proj toDiagramSpace planeEquiv)
open FurtherTheorems.TangleMovie (disc openDisc Frame)

section Links

variable {k l k₀ l₀ : ℕ} {T₀ : TangleB k₀ l₀} {T T' : TangleB k l} {a b : Fin k ≃ Fin k₀}
  {c : ℝ × ℝ} {ρ : ℝ}

/-- The disc in the coordinates of the diagrams of links. -/
theorem image_disc_eq (hρ : 0 ≤ ρ) :
    planeEquiv '' disc c ρ = Metric.closedBall (planeEquiv c) ρ := by
  ext q
  rw [← planeEquiv.apply_symm_apply q, planeEquiv.injective.mem_set_image,
    planeEquiv_mem_closedBall_iff hρ]

/-- The interior of the disc in the coordinates of the diagrams of links. -/
theorem image_openDisc_eq (hρ : 0 ≤ ρ) :
    planeEquiv '' openDisc c ρ = Metric.ball (planeEquiv c) ρ := by
  ext q
  rw [← planeEquiv.apply_symm_apply q, planeEquiv.injective.mem_set_image,
    planeEquiv_mem_ball_iff hρ]

/-- The points of the diagram over a disc, in space. -/
theorem toDiagramSpace_mem_vertCylinder_closedBall (hρ : 0 ≤ ρ) (p : ℝ × ℝ × ℝ) :
    toDiagramSpace p ∈ Knot.vertCylinder (Metric.closedBall (planeEquiv c) ρ) ↔
      proj p ∈ disc c ρ := by
  rw [Knot.vertCylinder, mem_preimage, TangleB.vertProj_toDiagramSpace,
    planeEquiv_mem_closedBall_iff hρ]

/-- When a tangle changes over a disc only, so does the closed tangle. -/
theorem closeLink_eq_off_disc (h₀ : HasRays T₀) (h : HasRays T) (h' : HasRays T')
    (hab : EndsAgree T₀ T a b) (hab' : EndsAgree T₀ T' a b) (hρ : 0 ≤ ρ)
    (hT : ∀ i s, (proj (T.curve i s) ∉ disc c ρ → T'.curve i s = T.curve i s) ∧
      (proj (T.curve i s) ∈ disc c ρ → proj (T'.curve i s) ∈ disc c ρ))
    (i : Fin (numCyc (closePerm l l₀ a b))) (s : ℝ) :
    (closeLink h₀ h hab i s ∉ Knot.vertCylinder (Metric.closedBall (planeEquiv c) ρ) →
        closeLink h₀ h' hab' i s = closeLink h₀ h hab i s) ∧
      (closeLink h₀ h hab i s ∈ Knot.vertCylinder (Metric.closedBall (planeEquiv c) ρ) →
        closeLink h₀ h' hab' i s ∈ Knot.vertCylinder (Metric.closedBall (planeEquiv c) ρ)) := by
  obtain ⟨j, u, -, -, h1⟩ := exists_par_eq (V := EuclideanSpace ℝ (Fin 3)) (closePerm l l₀ a b) i s
  have h2 : closeLink h₀ h hab i s = closePiece T₀ T j u := h1 (closePiece T₀ T)
  have h3 : closeLink h₀ h' hab' i s = closePiece T₀ T' j u := h1 (closePiece T₀ T')
  rw [h2, h3, closePiece, closePiece, toDiagramSpace_mem_vertCylinder_closedBall hρ,
    toDiagramSpace_mem_vertCylinder_closedBall hρ]
  rcases j with j | j
  · rw [boxPiece_inl, boxPiece_inl]
    exact ⟨fun h4 => congrArg _ ((hT _ _).1 h4), (hT _ _).2⟩
  · rw [boxPiece_inr, boxPiece_inr]
    exact ⟨fun _ => rfl, id⟩

end Links

section Radius

variable {k l : ℕ} {T T' : TangleB k l} {c : ℝ × ℝ} {ρ : ℝ}

/-- The sign of the radius of a disc does not matter. -/
theorem meetsDisc_abs {m : ℕ} {A : Fin m → TangleMovie.SubArc k l} :
    TangleMovie.MeetsDisc T c |ρ| A ↔ TangleMovie.MeetsDisc T c ρ A := by
  simp only [TangleMovie.MeetsDisc, disc, openDisc, sq_abs]

end Radius

/-- Between frames on links that run alike the link rests. -/
theorem isMovedBy_stillCobordism {X Y : Σ P : PD, P.Orientation} {K : Knot.Frame X}
    {K' : Knot.Frame Y} {e : Fin K.n ≃ Fin K'.n} {φ : Fin K.n → ℝ → ℝ}
    (h : RunsLike K.link K'.link e φ) : IsMovedBy K K' (stillCobordism h) id :=
  ⟨fun _ => K.link, _, _, isParallel_of_moved (H := fun _ => id)
    (fun i => (K.link.contDiff i).comp contDiff_snd) rfl h.symm (fun _ _ => Function.injective_id)
    fun _ _ i s => (K.isProjectionOf.1 i s).symm, fun _ _ _ => by
      rw [mem_stillCobordism, h.carrier_eq], fun _ _ => ⟨_, K.isProjectionOf⟩,
    fun i s => (K.isProjectionOf.1 i s).symm⟩

variable {n m k₁ l₁ : ℕ} {ε : Fin n ⊕ Fin m → Bool} {F G G' : Frame ε} {T₁ : TangleB k₁ l₁}
  {S : TangleMovie.TangleCobordism F.tangle T₁} {u v : Fin G.numArcs ≃ Fin F.numArcs}
  {u' v' : Fin G'.numArcs ≃ Fin F.numArcs} {he : EndsAgree F.tangle G.tangle u v}
  {he' : EndsAgree F.tangle G'.tangle u' v'} {r t : ℝ}
  {R : G.diagram.Mark → G'.diagram.Mark → Prop}
  {E : Knot.LinkCobordism (closedFrame he).link (closedFrame he').link}

/-- **A Reidemeister move of a tangle, closed.** It leads to the second frame, on a tangle with the
numbers of the first frame, and a rest follows. -/
theorem exists_closedReidemeister (hE : IsClosedPart F.tangle S.carrier r t E) (hrt : r < t)
    (hr : ∀ᶠ τ in 𝓝 r, S.HasLevel G.tangle τ) (ht : ∀ᶠ τ in 𝓝 t, S.HasLevel G'.tangle τ)
    (h : TangleMovie.IsReidemeisterStep S.carrier G G' r t R) :
    ∃ (T : TangleB G.numArcs G.numCircles)
      (hT : G'.IsTangle T ∧ T.width = G'.tangle.width ∧ T.height = G'.tangle.height)
      (he₂ : EndsAgree F.tangle (onTangle G' T hT).tangle u v) (c : ℝ × ℝ) (ρ : ℝ)
      (E' : Knot.LinkCobordism (closedFrame he).link (closedFrame he₂).link)
      (I : Knot.LinkCobordism (closedFrame he₂).link (closedFrame he').link)
      (s : Knot.MovieStep _ _), s.kind = .reidemeister ∧
      IsReidemeisterStepIn (closedFrame he) (closedFrame he₂) E' s (planeEquiv c) ρ ∧
      IsMovedBy (closedFrame he₂) (closedFrame he') I id ∧ E.IsotopicB (E'.stack I) ∧ 0 ≤ ρ ∧
      disc c ρ ⊆ F.rectangle ∧ TangleMovie.AgreeOff G G' R (disc c ρ) (openDisc c ρ) ∧
      G.HasFewMarks (openDisc c ρ) ∧ G'.HasFewMarks (openDisc c ρ) := by
  obtain ⟨Φ, c, ρ₀, t₀, hT, ht₀, hd, hgen, hoff, hm, hag, hf, hf'⟩ := h
  have hρ := abs_nonneg ρ₀
  have hm' : TangleMovie.AddsKink G.tangle (Φ t) c |ρ₀| ∨
      TangleMovie.AddsKink (Φ t) G.tangle c |ρ₀| ∨ TangleMovie.AddsBigon G.tangle (Φ t) c |ρ₀| ∨
      TangleMovie.AddsBigon (Φ t) G.tangle c |ρ₀| ∨
      TangleMovie.SlidesTriangle G.tangle (Φ t) c |ρ₀| := by
    simpa only [TangleMovie.AddsKink, TangleMovie.AddsBigon, TangleMovie.SlidesTriangle,
      meetsDisc_abs] using hm
  rw [show disc c ρ₀ = disc c |ρ₀| by simp only [disc, sq_abs]] at hd hoff hag
  rw [show openDisc c ρ₀ = openDisc c |ρ₀| by simp only [openDisc, sq_abs]] at hag hf hf'
  clear hm
  obtain ⟨hw, hh, -⟩ := hr.self_of_nhds
  obtain ⟨hw', hh', -⟩ := ht.self_of_nhds
  have hF := hasRays F.isPlaced.1
  have hG := hasRays G.isPlaced.1
  have htt : t ∈ Icc r t := ⟨hrt.le, le_rfl⟩
  have hend : ∀ p ∈ TangleB.endLines G.tangle.width G.tangle.height, proj p ∉ disc c |ρ₀| :=
    fun p hp h1 => by
      obtain ⟨-, h2⟩ := hd h1
      rcases hp.2.2.2 with h3 | h3
      · exact h2.1.ne' h3
      · exact h2.2.ne h3
  have hcl : IsClosable F.tangle Φ u v r t := isClosable_of_isTrace hF hT hw he fun τ hτ i =>
    ⟨(hoff τ hτ (Sum.inl i) 0).1 (hend _ (G.tangle.arc_zero_mem i)),
      (hoff τ hτ (Sum.inl i) 1).1 (hend _ (G.tangle.arc_one_mem i))⟩
  obtain ⟨θ, hI, Λ, hθ1, hθt, hΛ, hsm, h0, hlev, e₁, φ₁, h1⟩ := exists_closedFamily (h₀ := hF)
    (hF := hG) (hG := hasRays G'.isPlaced.1) (hab := he) (hab' := he') hrt hr ht hT hcl hE
    (RunsLike.refl _) (RunsLike.refl _) ht₀
  have hΛ' : ∀ u, Λ u = hcl.link (hI u) := fun u => Knot.Link.ext (hΛ u)
  have hP : G'.IsTangle (Φ t) ∧ (Φ t).width = G'.tangle.width ∧ (Φ t).height = G'.tangle.height :=
    ⟨hT.2.2.1, (hcl.width_eq t).trans hw'.symm, (hcl.endsAgree t htt).height.trans hh'.symm⟩
  have hK : closeLink hF (hcl.hasRays t htt) (hcl.endsAgree t htt) = Λ 1 :=
    ((hΛ' 1).trans (hcl.link_eq (hI 1) (congrArg Φ hθ1))).symm
  have he₂ := hcl.endsAgree t htt
  have hdF : disc c |ρ₀| ⊆ F.rectangle := by
    rwa [TangleMovie.Frame.rectangle, hw, hh] at hd
  have ht1 : 0 < t - r := sub_pos.2 hrt
  rw [← hK] at h1
  refine ⟨Φ t, hP, he₂, c, |ρ₀|, withEnds E (RunsLike.refl _) h1.symm, stillCobordism h1.symm,
    (.reidemeister, Knot.CarriesDart (closedFrame he) (closedFrame (G := onTangle G' (Φ t) hP) he₂)
      Λ (Equiv.refl _), fun j j' => _ = _, fun j d => _ = _, fun d j => _ = _), rfl,
    ⟨Λ, Equiv.refl _, (closedFrame (G := onTangle G' (Φ t) hP) he₂).diagram, (t₀ - r) / (t - r),
      ⟨hsm, h0, fun i s => ?_, hlev⟩, ?_, div_pos (sub_pos.2 ht₀.1) ht1,
      (div_lt_one ht1).2 (by linarith [ht₀.2]), fun τ hτ => ?_, fun τ hτ i s => ?_, ?_,
      fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩,
    isMovedBy_stillCobordism h1.symm, isotopicB_stack_stillCobordism E h1.symm, hρ, hdF, hag,
    hf, hf'⟩
  · rw [← hK]
    rfl
  · rw [← hK]
    exact (closedFrame (G := onTangle G' (Φ t) hP) he₂).isProjectionOf
  · rw [hΛ']
    refine (exists_isProjectionOf_closeLink_iff F.isPlaced.2.1).trans
      ((hgen _ (hI τ)).trans (not_congr ((hθt τ hτ).trans ?_)))
    rw [eq_div_iff ht1.ne']
    exact ⟨fun h2 => by linarith, fun h2 => by linarith⟩
  · rw [hΛ']
    exact closeLink_eq_off_disc hF hG (hcl.hasRays _ (hI τ)) he (hcl.endsAgree _ (hI τ)) hρ
      (hoff _ (hI τ)) i s
  · have h2 := closeLink_eq_off_disc hF hG (hcl.hasRays t htt) he he₂ hρ (hoff t htt)
    exact exists_move (liesOn_closeLink hF hG he (RunsLike.refl _))
      (liesOn_closeLink hF (hcl.hasRays t htt) he₂ (RunsLike.refl _))
      (closedFrame he).isProjectionOf
      (closedFrame (G := onTangle G' (Φ t) hP) he₂).isProjectionOf hρ hdF G.isPlaced.2.1
      (fun y s => (hoff t htt y s).1) (fun j s hs => (h2 j s).1 fun h3 => hs (by
        rw [(closedFrame he).isProjectionOf.1]
        exact h3)) hm'

end FurtherTheorems.TangleCobordism
